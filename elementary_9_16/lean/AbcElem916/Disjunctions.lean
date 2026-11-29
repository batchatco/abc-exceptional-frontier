module

public import AbcElem916.CertSpec
public import AbcElem916.Basic
public import AbcElem916.AdditiveEnergy
public import AbcElem916.Lattice2D
public import AbcElem916.Anatomy
public import AbcElem916.DisjunctionHelpers
public import AbcElem916.SplitLattice

/-!
# Unthinned Cofactor-Divisor Collisions (`qcoll`) & Master Disjunction Soundness (`AbcElem916.Disjunctions`)

Completes Section 3 of the paper by proving:
1. `qcoll_sound`: Theorem 3.5 (`SplitSpec.qcoll`), covering both Variant `ap` (`isAc = false`,
   Method A') and Variant `ac` (`isAc = true`, dyadic `gcd(y₁, y₂)` Method A + Method C geometric mean);
2. `splitBranches60_sound`: Master soundness theorem dispatching all four elementary disjunction
   families (`.gon`, `.cl`, `.diffcl`, `.qcoll`) uniformly on every non-empty cell of `dyadicShell Y`.
-/

@[expose] public section

namespace AbcElem916

open Finset

set_option exponentiation.threshold 512

/-! ## 1. Algebraic & Row-Evaluation Helpers for `qcoll` -/

/-- Elementary geometric-mean trade-off for Method A + Method C:
    if `0 ≤ x`, `x ≤ a₁ + a₂`, and `x ≤ c`, then `x ≤ 2 * a₂ + √(2 * a₁ * c)`. -/
private lemma min_add_tradeoff {x a₁ a₂ c : ℝ}
    (hx : 0 ≤ x) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (_hc : 0 ≤ c)
    (hA : x ≤ a₁ + a₂) (hC : x ≤ c) :
    x ≤ 2 * a₂ + Real.sqrt (2 * a₁ * c) := by
  by_cases hle : x ≤ 2 * a₂
  · linarith [Real.sqrt_nonneg (2 * a₁ * c)]
  · have hgt : 2 * a₂ < x := not_le.mp hle
    have hx_2a1 : x ≤ 2 * a₁ := by linarith
    have hsq : x ^ (2 : ℕ) ≤ 2 * a₁ * c := by
      calc x ^ (2 : ℕ) = x * x := sq x
        _ ≤ (2 * a₁) * c := mul_le_mul hx_2a1 hC hx (by positivity)
        _ = 2 * a₁ * c := by ring
    have hsqrt : x ≤ Real.sqrt (2 * a₁ * c) := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hx] at h
    linarith

/-- Evaluate `addRp vec cf` in `SplitSpec.qcoll` (`(v (vIdx i) / cellMultRad v i pMults) ^ cf`). -/
private lemma eval_addRp (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {i : ℕ} (hi : i < 3) (pMults : List ℕ) (hp6 : ∀ h ∈ pMults, 1 ≤ h ∧ h ≤ 6)
    (cf : Int) (hlen : vec.length = numVars) :
    let out := pMults.foldl (fun w h => addTerm w (blockIdx i h) (-cf)) (addTerm vec (vIdx i) cf)
    out.length = numVars ∧
    evalCoeffs out v 0 =
      (v (vIdx i) * (cellMultRad v i pMults)⁻¹) ^ cf * evalCoeffs vec v 0 := by
  have hv_idx : vIdx i < numVars := by dsimp [vIdx, numVars]; omega
  let vec0 := addTerm vec (vIdx i) cf
  have hv0_len : vec0.length = numVars := by dsimp [vec0]; rw [length_addTerm]; exact hlen
  have hv0_eval : evalCoeffs vec0 v 0 = (v (vIdx i)) ^ cf * evalCoeffs vec v 0 := by
    dsimp [vec0]; rw [evalCoeffs_addTerm vec hv (vIdx i) cf 0 (hlen ▸ hv_idx), Nat.zero_add]
  have hfold : ∀ (sub : List ℕ) (w0 : List Int), (∀ h ∈ sub, 1 ≤ h ∧ h ≤ 6) → w0.length = numVars →
      let res := sub.foldl (fun w h => addTerm w (blockIdx i h) (-cf)) w0
      res.length = numVars ∧
      evalCoeffs res v 0 = ((cellMultRad v i sub)⁻¹) ^ cf * evalCoeffs w0 v 0 := by
    intro sub
    induction sub with
    | nil => intro w0 _ hw0; simp [cellMultRad, hw0]
    | cons h rest ih =>
      intro w0 hsub hw0
      have hh := hsub h List.mem_cons_self
      have hrest := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hb_idx : blockIdx i h < numVars := by dsimp [blockIdx, numVars]; omega
      let w1 := addTerm w0 (blockIdx i h) (-cf)
      have hw1_len : w1.length = numVars := by dsimp [w1]; rw [length_addTerm]; exact hw0
      have hw1_eval : evalCoeffs w1 v 0 = ((v (blockIdx i h))⁻¹) ^ cf * evalCoeffs w0 v 0 := by
        dsimp [w1]
        rw [evalCoeffs_addTerm w0 hv (blockIdx i h) (-cf) 0 (hw0 ▸ hb_idx), Nat.zero_add,
            zpow_neg, inv_zpow]
      obtain ⟨hr_len, hr_eval⟩ := ih w1 hrest hw1_len
      refine ⟨hr_len, ?_⟩
      rw [List.foldl_cons, hr_eval, hw1_eval]
      unfold cellMultRad
      have hne0 : (h == 0) = false := beq_false_of_ne (by omega)
      rw [List.foldr_cons, hne0]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_inv, mul_zpow]
      ring_nf
  obtain ⟨hf_len, hf_eval⟩ := hfold pMults vec0 hp6 hv0_len
  refine ⟨hf_len, ?_⟩
  rw [hf_eval, hv0_eval, mul_zpow]
  ring_nf

/-- Evaluate `pMults.foldl (fun w h => addTerm w (blockIdx i h) 60) vec` in `qb2Init`. -/
private lemma eval_addPMults60 (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {i : ℕ} (hi : i < 3) (pMults : List ℕ) (hp6 : ∀ h ∈ pMults, 1 ≤ h ∧ h ≤ 6)
    (hlen : vec.length = numVars) :
    let out := pMults.foldl (fun w h => addTerm w (blockIdx i h) 60) vec
    out.length = numVars ∧
    evalCoeffs out v 0 = (cellMultRad v i pMults) ^ (60 : ℕ) * evalCoeffs vec v 0 := by
  have heq : pMults.foldl (fun w h => addTerm w (blockIdx i h) 60) vec =
      pMults.foldl (fun w h => if h == 0 then addTerm w (remIdx i) 60 else addTerm w (blockIdx i h) 60) vec := by
    have haux : ∀ (sub : List ℕ) (w0 : List Int), (∀ h ∈ sub, 1 ≤ h ∧ h ≤ 6) →
        sub.foldl (fun w h => addTerm w (blockIdx i h) 60) w0 =
        sub.foldl (fun w h => if h == 0 then addTerm w (remIdx i) 60 else addTerm w (blockIdx i h) 60) w0 := by
      intro sub; induction sub with
      | nil => simp
      | cons h rest ih =>
        intro w0 hsub
        have hh1 : 1 ≤ h := (hsub h List.mem_cons_self).1
        have hbeq : (h == 0) = false := beq_false_of_ne (by omega)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    exact haux pMults vec hp6
  dsimp only
  rw [heq]
  exact eval_addMultRad60 vec hv hi pMults (fun h hh => (hp6 h hh).2) hlen

/-- Evaluate `addMkU vec cm cu` in `SplitSpec.qcoll`. -/
private lemma eval_addMkU (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {k m : ℕ} (hk : k < 3) (ek : List ℕ) (hle6 : ∀ h ∈ ek, h ≤ 6)
    (cm cu : Int) (hlen : vec.length = numVars) :
    let out := ek.foldl (fun w h =>
      if h == 0 then addTerm (addTerm w (remIdx k) (cm + cu)) (wIdx k) cu
      else addTerm w (blockIdx k h) (cm + cu * ((h / m : ℕ) : Int))) vec
    out.length = numVars ∧
    evalCoeffs out v 0 =
      (cellMultRad v k ek) ^ cm * (cellMultBase v k m ek) ^ cu * evalCoeffs vec v 0 := by
  induction ek generalizing vec with
  | nil => simp [cellMultRad, cellMultBase, hlen]
  | cons h rest ih =>
    have hh6 : h ≤ 6 := hle6 h List.mem_cons_self
    have hrest6 : ∀ x ∈ rest, x ≤ 6 := fun x hx => hle6 x (List.mem_cons_of_mem _ hx)
    dsimp only at ih ⊢
    rw [List.foldl_cons]
    let vec1 := if h == 0 then addTerm (addTerm vec (remIdx k) (cm + cu)) (wIdx k) cu
      else addTerm vec (blockIdx k h) (cm + cu * ((h / m : ℕ) : Int))
    have hv1_len : vec1.length = numVars := by
      dsimp [vec1]; split_ifs <;> simp [length_addTerm, hlen]
    have hv1_eval : evalCoeffs vec1 v 0 =
        (if h == 0 then v (remIdx k) else v (blockIdx k h)) ^ cm *
        (if h == 0 then v (remIdx k) * v (wIdx k) else v (blockIdx k h) ^ (h / m)) ^ cu *
        evalCoeffs vec v 0 := by
      by_cases hh0 : h = 0
      · subst hh0; dsimp [vec1]
        have hr : remIdx k < numVars := by dsimp [remIdx, numVars]; omega
        have hw : wIdx k < numVars := by dsimp [wIdx, numVars]; omega
        rw [evalCoeffs_addTerm _ hv (wIdx k) cu 0 (by rw [length_addTerm, hlen]; exact hw),
            evalCoeffs_addTerm vec hv (remIdx k) (cm + cu) 0 (hlen ▸ hr),
            Nat.zero_add, zpow_add₀ (hv _).ne', mul_zpow]
        ring_nf
      · have hbeq : (h == 0) = false := beq_false_of_ne hh0
        have hite : vec1 = addTerm vec (blockIdx k h) (cm + cu * ((h / m : ℕ) : Int)) := by
          dsimp [vec1]; rw [hbeq]; rfl
        have hrhs1 : (if h == 0 then v (remIdx k) else v (blockIdx k h)) = v (blockIdx k h) := by
          rw [hbeq]; rfl
        have hrhs2 : (if h == 0 then v (remIdx k) * v (wIdx k) else v (blockIdx k h) ^ (h / m)) =
            v (blockIdx k h) ^ (h / m) := by
          rw [hbeq]; rfl
        have hb : blockIdx k h < numVars := by dsimp [blockIdx, numVars]; omega
        rw [hite, hrhs1, hrhs2,
            evalCoeffs_addTerm vec hv (blockIdx k h) _ 0 (hlen ▸ hb), Nat.zero_add,
            zpow_add₀ (hv _).ne', ← zpow_natCast (v (blockIdx k h)) (h / m), ← zpow_mul]
        congr 2
        congr 1
        ring
    obtain ⟨hout_len, hout_eval⟩ := ih vec1 hrest6 hv1_len
    refine ⟨hout_len, ?_⟩
    rw [hout_eval, hv1_eval]
    unfold cellMultRad cellMultBase
    rw [List.foldr_cons, List.foldr_cons, mul_zpow, mul_zpow]
    ring_nf

/-- Fixed-`j` difference relation: for any permutation `(i, j, k)` of `{0, 1, 2}`, there is a sign
    `sgn_ik ∈ {1, -1}` such that whenever `slotVal j u₁ = slotVal j u₂` on `cellTriples Y c`,
    `(slotVal i u₁ : ℤ) - (slotVal i u₂ : ℤ) = sgn_ik * ((slotVal k u₁ : ℤ) - (slotVal k u₂ : ℤ))`. -/
private lemma fixed_j_diff_sign {Y : ℕ} {c : CellIdx} (hc : c ∈ cellGrid Y)
    {i j k : ℕ} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ sgn_ik : ℤ, (sgn_ik = 1 ∨ sgn_ik = -1) ∧
      ∀ u₁ ∈ cellTriples Y c, ∀ u₂ ∈ cellTriples Y c,
        slotVal j u₁ = slotVal j u₂ →
        (slotVal i u₁ : ℤ) - (slotVal i u₂ : ℤ) =
          sgn_ik * ((slotVal k u₁ : ℤ) - (slotVal k u₂ : ℤ)) := by
  have hstr := cell_abc_structure hc
  let la := (permSlots c.1).1
  let lb := (permSlots c.1).2.1
  let lc := (permSlots c.1).2.2
  by_cases hj_c : j = lc
  · -- `j = lc`: `{i, k} = {la, lb}`, so `n_i + n_k = n_j`, hence `n_i₁ - n_i₂ = -(n_k₁ - n_k₂)`
    refine ⟨-1, Or.inr rfl, fun u₁ hu₁ u₂ hu₂ hj_eq => ?_⟩
    have hab1 : slotVal la u₁ + slotVal lb u₁ = slotVal lc u₁ := (hstr.2.2.2.2.2.2.2.2.1 u₁ hu₁).1
    have hab2 : slotVal la u₂ + slotVal lb u₂ = slotVal lc u₂ := (hstr.2.2.2.2.2.2.2.2.1 u₂ hu₂).1
    have hi_ab : i = la ∨ i = lb := by
      rcases hstr.2.2.2.2.2.2.2.1 i hi with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h.trans hj_c.symm) hij
    have hk_ab : k = la ∨ k = lb := by
      rcases hstr.2.2.2.2.2.2.2.1 k hk with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h.trans hj_c.symm) hjk.symm
    rw [hj_c] at hj_eq
    rcases hi_ab with hi0 | hi0 <;> rcases hk_ab with hk0 | hk0
    · exact absurd (hi0.trans hk0.symm) hik
    · rw [hi0, hk0]; omega
    · rw [hi0, hk0]; omega
    · exact absurd (hi0.trans hk0.symm) hik
  · -- `j ∈ {la, lb}`: one of `{i, k}` is `lc` and the other is `{la, lb} \ {j}`, so `n_i₁ - n_i₂ = n_k₁ - n_k₂`!
    refine ⟨1, Or.inl rfl, fun u₁ hu₁ u₂ hu₂ hj_eq => ?_⟩
    have hab1 : slotVal la u₁ + slotVal lb u₁ = slotVal lc u₁ := (hstr.2.2.2.2.2.2.2.2.1 u₁ hu₁).1
    have hab2 : slotVal la u₂ + slotVal lb u₂ = slotVal lc u₂ := (hstr.2.2.2.2.2.2.2.2.1 u₂ hu₂).1
    have hj_ab : j = la ∨ j = lb := by
      rcases hstr.2.2.2.2.2.2.2.1 j hj with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hj_c
    rcases hj_ab with hj0 | hj0
    · have hi_bc : i = lb ∨ i = lc := by
        rcases hstr.2.2.2.2.2.2.2.1 i hi with h | h | h
        · exact absurd (h.trans hj0.symm) hij
        · exact Or.inl h
        · exact Or.inr h
      have hk_bc : k = lb ∨ k = lc := by
        rcases hstr.2.2.2.2.2.2.2.1 k hk with h | h | h
        · exact absurd (h.trans hj0.symm) hjk.symm
        · exact Or.inl h
        · exact Or.inr h
      rw [hj0] at hj_eq
      rcases hi_bc with hi0 | hi0 <;> rcases hk_bc with hk0 | hk0
      · exact absurd (hi0.trans hk0.symm) hik
      · rw [hi0, hk0]; omega
      · rw [hi0, hk0]; omega
      · exact absurd (hi0.trans hk0.symm) hik
    · have hi_ac : i = la ∨ i = lc := by
        rcases hstr.2.2.2.2.2.2.2.1 i hi with h | h | h
        · exact Or.inl h
        · exact absurd (h.trans hj0.symm) hij
        · exact Or.inr h
      have hk_ac : k = la ∨ k = lc := by
        rcases hstr.2.2.2.2.2.2.2.1 k hk with h | h | h
        · exact Or.inl h
        · exact absurd (h.trans hj0.symm) hjk.symm
        · exact Or.inr h
      rw [hj0] at hj_eq
      rcases hi_ac with hi0 | hi0 <;> rcases hk_ac with hk0 | hk0
      · exact absurd (hi0.trans hk0.symm) hik
      · rw [hi0, hk0]; omega
      · rw [hi0, hk0]; omega
      · exact absurd (hi0.trans hk0.symm) hik

/-! ## 2. Family 4: Unthinned Cofactor-Divisor Collision (`qcoll_sound`) -/

set_option maxHeartbeats 1600000 in
/-- Theorem 3.5 (`qcoll`): Soundness of `SplitSpec.qcoll` (both Variant `ap` and Variant `ac`). -/
theorem qcoll_sound {Y : ℕ} {c : CellIdx} {η' C_rad C_crt C_div1 C_log : ℝ}
    (hY : 1 ≤ Y) (hc : c ∈ cellGrid Y) (hne : (cellTriples Y c).Nonempty)
    (hη' : 0 < η') (hC_rad1 : 1 ≤ C_rad) (hC_crt1 : 1 ≤ C_crt)
    (hC_div1_1 : 1 ≤ C_div1) (hC_log1 : 1 ≤ C_log)
    (hrad_bd : ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η')
    (hcrt_bd : ∀ Q : ℕ, 1 ≤ Q → ((12 ^ Q.primeFactors.card : ℕ) : ℝ) ≤ C_crt * (Q : ℝ) ^ η')
    (hdiv1_bd : ∀ D : ℕ, 1 ≤ D → D ≤ Y → (D.divisors.card : ℝ) ≤ C_div1 * (Y : ℝ) ^ η')
    (hlog_bd : ((Nat.log 2 Y + 2 : ℕ) : ℝ) ≤ C_log * (Y : ℝ) ^ η')
    {isAc : Bool} {i j k p qMask m : ℕ} {ek : List ℕ} {brs : List LinRow}
    (hsp : splitBranches60 (.qcoll isAc i j k p qMask m ek) = some brs) :
    ∃ b ∈ brs,
      RowHolds Y
        (((2 ^ 180 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2) ^ 60 * (Y : ℝ) ^ (1080 * η'))
        (cellVec Y c) b := by
  classical
  unfold splitBranches60 at hsp
  dsimp only at hsp
  cases hguard : ((i < 3 && j < 3 && k < 3 && i != j && i != k && j != k) &&
      (p == 2 || p == 3 || p == 5) && checkQMaskDisjoint qMask p && 1 ≤ m && m ≤ 6 &&
      checkMultList ek m true)
  · rw [hguard] at hsp; simp at hsp
  · rw [hguard] at hsp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsp
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hguard
    have hi3 : i < 3 := hguard.1.1.1.1.1.1.1.1.1.1
    have hj3 : j < 3 := hguard.1.1.1.1.1.1.1.1.1.2
    have hk3 : k < 3 := hguard.1.1.1.1.1.1.1.1.2
    have hij : i ≠ j := hguard.1.1.1.1.1.1.1.2
    have hik : i ≠ k := hguard.1.1.1.1.1.1.2
    have hjk : j ≠ k := hguard.1.1.1.1.1.2
    have hp_bool : (p == 2 || p == 3 || p == 5) = true := hguard.1.1.1.1.2
    have hq_disj : checkQMaskDisjoint qMask p = true := hguard.1.1.1.2
    have hm1 : 1 ≤ m := hguard.1.1.2
    have hm6 : m ≤ 6 := hguard.1.2
    have hek_chk : checkMultList ek m true = true := hguard.2
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hp_bool
      rcases hp_bool with (h | h) | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
    have hp2 : 2 ≤ p := by rcases hp_cases with rfl | rfl | rfl <;> omega
    obtain ⟨hnod_ek, _, hel_ek⟩ := checkMultList_spec hek_chk
    have hle6_ek : ∀ h ∈ ek, h ≤ 6 := fun h hh => by
      have q := hel_ek h hh; by_cases hh0 : h = 0 <;> [omega; (simp only [hh0, ↓reduceIte] at q; exact q.2.1)]
    let pMults := [1, 2, 3, 4, 5, 6].filter fun h => h % p == 0
    have hpMults_props : pMults.Nodup ∧ pMults.contains 0 = false ∧
        (∀ h ∈ pMults, 1 ≤ h ∧ h ≤ 6) ∧
        (∀ h ∈ pMults, if h = 0 then p = 1 else p ≤ h ∧ h ≤ 6 ∧ h % p = 0) := by
      dsimp [pMults]
      rcases hp_cases with rfl | rfl | rfl <;> decide
    have hqMask_dvd : ∀ n : ℕ, maskVal qMask n ∣ multCofactor pMults n := by
      intro n
      apply maskVal_dvd_multCofactor n (fun _ => hpMults_props.2.1)
      intro h hh hbit
      unfold checkQMaskDisjoint at hq_disj
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at hq_disj
      have hh_c : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by have := Finset.mem_Icc.mp hh; omega
      dsimp [pMults]
      rcases hp_cases with rfl | rfl | rfl <;>
      rcases hh_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try decide) <;>
      (rw [hbit] at hq_disj; simp at hq_disj)
    have hstr := cell_abc_structure hc
    obtain ⟨sgn_ik, hsgn_ik, hdiff_ik⟩ := fixed_j_diff_sign hc hi3 hj3 hk3 hij hik hjk
    let v := cellVec Y c
    have hv_pos : ∀ idx, 0 < v idx := cellVec_pos Y c
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
    have hC_rad_pos : 0 < C_rad := zero_lt_one.trans_le hC_rad1
    have hC_crt_pos : 0 < C_crt := zero_lt_one.trans_le hC_crt1
    have hC_div1_pos : 0 < C_div1 := zero_lt_one.trans_le hC_div1_1
    have hC_log_pos : 0 < C_log := zero_lt_one.trans_le hC_log1
    have hvd_pos : 0 < v dIdx := hv_pos _
    have hvi_pos : 0 < v (vIdx i) := hv_pos _
    have hvj_pos : 0 < v (vIdx j) := hv_pos _
    have hvk_pos : 0 < v (vIdx k) := hv_pos _
    let T := cellTriples Y c
    let M_ip : ℝ := cellMultRad v i pMults
    let R_ip : ℝ := v (vIdx i) / M_ip
    let M_q : ℝ := cellMaskRad v i qMask
    let S_q : ℝ := cellMaskSize v i qMask
    let M_k : ℝ := cellMultRad v k ek
    let B_k : ℝ := cellMultBase v k m ek
    have hMip_pos : 0 < M_ip := cellMultRad_pos hv_pos _ _
    have hRip_pos : 0 < R_ip := div_pos (hv_pos _) hMip_pos
    have hMq_pos : 0 < M_q := cellMaskRad_pos hv_pos _ _
    have hSq_pos : 0 < S_q := cellMaskSize_pos hv_pos _ _
    have hMk_pos : 0 < M_k := cellMultRad_pos hv_pos _ _
    have hBk_pos : 0 < B_k := cellMultBase_pos hv_pos _ _ _
    let K_big : ℝ := (2 ^ 180 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2
    have hK_big1 : 1 ≤ K_big := by
      dsimp [K_big]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC_rad1))
            hC_crt1)
          (one_le_pow₀ hC_div1_1))
        (one_le_pow₀ hC_log1)
    let E_big : ℝ := K_big ^ 60 * (Y : ℝ) ^ (1080 * η')
    -- Step 1: Group `T` by `gMap u := (r_i u, slotVal j u)`
    let r_i (u : ℕ × ℕ × ℕ) : ℕ := multCofactor pMults (slotVal i u)
    let x_i (u : ℕ × ℕ × ℕ) : ℕ := multBase p pMults (slotVal i u)
    let gMap (u : ℕ × ℕ × ℕ) : ℕ × ℕ := (r_i u, slotVal j u)
    let GSet := T.image gMap
    have hG_card : (GSet.card : ℝ) ≤ (2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j) := by
      have hsub : GSet ⊆ (T.image r_i) ×ˢ slotNatSet T j := by
        intro g hg; rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩
      have hcr := card_image_multCofactor_le (c := c) hY (by positivity) hη'.le hrad_bd hi3 (by omega)
        hpMults_props.1 hpMults_props.2.2.2
      have hcj : ((slotNatSet T j).card : ℝ) ≤ 128 * C_rad * (Y : ℝ) ^ η' * v (vIdx j) := by
        let Vj := 2 ^ expRad (cellExp c j)
        have hV1 : 1 ≤ 128 * Vj := by have := Nat.one_le_pow (expRad (cellExp c j)) 2 (by decide); omega
        dsimp only [v]; rw [cellVec_vIdx Y c hj3]
        have hbd := hrad_bd Y (128 * Vj) hY hV1 (slotNatSet T j) fun val hval => by
          rcases Finset.mem_image.mp hval with ⟨u, hu, rfl⟩
          have hb := slot_dyadic_bounds hu hj3
          exact ⟨hb.1, hb.2.1, hb.2.2.2.2.2.2.2⟩
        calc ((slotNatSet T j).card : ℝ) ≤ C_rad * ((128 * Vj : ℕ) : ℝ) * (Y : ℝ) ^ η' := hbd
          _ = 128 * C_rad * (Y : ℝ) ^ η' * (Vj : ℝ) := by push_cast; ring
      have hprod : (GSet.card : ℝ) ≤ ((T.image r_i).card : ℝ) * ((slotNatSet T j).card : ℝ) := by
        have h := Finset.card_le_card hsub; simp only [Finset.card_product] at h; exact_mod_cast h
      have hrpow2 : (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (2 * η') := by
        rw [← Real.rpow_add hY_pos]; congr 1; ring
      calc (GSet.card : ℝ)
          ≤ (256 * C_rad * (Y : ℝ) ^ η' * R_ip) * (128 * C_rad * (Y : ℝ) ^ η' * v (vIdx j)) :=
            hprod.trans (mul_le_mul hcr hcj (Nat.cast_nonneg _) (by positivity))
        _ = (2 ^ 15 : ℝ) * C_rad ^ 2 * ((Y : ℝ) ^ η' * (Y : ℝ) ^ η') * R_ip * v (vIdx j) := by ring
        _ = (2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j) := by rw [hrpow2]
    -- Evaluate `qb0` (shared between `isAc = true` and `isAc = false`)
    let addRp (vec : List Int) (cf : Int) : List Int :=
      pMults.foldl (fun w h => addTerm w (blockIdx i h) (-cf)) (addTerm vec (vIdx i) cf)
    let addMkU (vec : List Int) (cm cu : Int) : List Int :=
      ek.foldl (fun w h =>
        if h == 0 then addTerm (addTerm w (remIdx k) (cm + cu)) (wIdx k) cu
        else addTerm w (blockIdx k h) (cm + cu * ((h / m : ℕ) : Int))) vec
    let qb0 := addRp (addTerms zeroVec [(dIdx, 60), (vIdx j, -60)]) (-60)
    have hqb0_eval : qb0.length = numVars ∧
        evalCoeffs qb0 v 0 = (v dIdx * R_ip⁻¹ * (v (vIdx j))⁻¹) ^ (60 : ℕ) := by
      let init0 := addTerms zeroVec [(dIdx, 60), (vIdx j, -60)]
      have hi0_len : init0.length = numVars := by dsimp [init0]; rw [length_addTerms]; simp [zeroVec]
      have hi0_ev : evalCoeffs init0 v 0 = (v dIdx * (v (vIdx j))⁻¹) ^ (60 : ℕ) := by
        dsimp [init0]
        rw [evalCoeffs_addTerms zeroVec hv_pos _
          (by intro q hq; simp only [zeroVec, List.length_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
              rcases hq with rfl | rfl <;> (dsimp [dIdx, vIdx, numVars]; omega)),
          evalCoeffs_zeroVec]
        simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow60_eq, zpow_neg60_eq]; ring
      have hrp := eval_addRp init0 hv_pos hi3 pMults hpMults_props.2.2.1 (-60) hi0_len
      refine ⟨hrp.1, ?_⟩
      dsimp only [qb0]; rw [hrp.2, hi0_ev, zpow_neg60_eq]
      dsimp [R_ip]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
    -- Check Branch 0 (`v dIdx ≤ 2 * GSet.card`)
    by_cases hle_2G : v dIdx ≤ 2 * (GSet.card : ℝ)
    · have hhold_qb0 : RowHolds Y E_big v (qb0, 0) := by
        refine ⟨hqb0_eval.1, ?_⟩
        rw [hqb0_eval.2, zpow_zero, mul_one]
        have hquot : v dIdx * R_ip⁻¹ * (v (vIdx j))⁻¹ ≤ K_big * (Y : ℝ) ^ (18 * η') := by
          have h1 : v dIdx ≤ ((2 ^ 16 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η')) * (R_ip * v (vIdx j)) := by
            calc v dIdx ≤ 2 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) :=
                  hle_2G.trans (mul_le_mul_of_nonneg_left hG_card (by norm_num))
              _ = ((2 ^ 16 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η')) * (R_ip * v (vIdx j)) := by ring
          have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (mul_pos hRip_pos hvj_pos).le)
          rw [mul_assoc _ (R_ip * v (vIdx j)), mul_inv_cancel₀ (mul_pos hRip_pos hvj_pos).ne', mul_one] at h2
          have h3 : v dIdx * R_ip⁻¹ * (v (vIdx j))⁻¹ ≤ (2 ^ 16 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') := by
            rw [mul_inv] at h2
            linarith [show v dIdx * ((v (vIdx j))⁻¹ * R_ip⁻¹) = v dIdx * R_ip⁻¹ * (v (vIdx j))⁻¹ by ring]
          have hc_le : (2 ^ 16 : ℝ) * C_rad ^ 2 ≤ K_big := by
            dsimp [K_big]
            have h1 : (2 ^ 16 : ℝ) * C_rad ^ 2 ≤ (2 ^ 180 : ℝ) * C_rad ^ 10 :=
              mul_le_mul (by norm_num) (pow_le_pow_right₀ hC_rad1 (by decide)) (by positivity) (by norm_num)
            have h2 : 1 ≤ C_crt * C_div1 ^ 4 * C_log ^ 2 :=
              one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le hC_crt1 (one_le_pow₀ hC_div1_1))
                (one_le_pow₀ hC_log1)
            calc (2 ^ 16 : ℝ) * C_rad ^ 2
                = ((2 ^ 16 : ℝ) * C_rad ^ 2) * 1 := (mul_one _).symm
              _ ≤ ((2 ^ 180 : ℝ) * C_rad ^ 10) * (C_crt * C_div1 ^ 4 * C_log ^ 2) :=
                  mul_le_mul h1 h2 zero_le_one (by positivity)
              _ = (2 ^ 180 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2 := by ring
          exact h3.trans (mul_le_mul hc_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
            (by positivity) (by positivity))
        calc (v dIdx * R_ip⁻¹ * (v (vIdx j))⁻¹) ^ (60 : ℕ)
            ≤ (K_big * (Y : ℝ) ^ (18 * η')) ^ (60 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hquot 60
          _ = E_big := by
              dsimp [E_big]; rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (18 * η')) 60, ← Real.rpow_mul hY_pos.le]
              congr 2; ring
      cases hisAc : isAc
      · rw [hisAc] at hsp; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsp
        rw [← hsp]; exact ⟨(qb0, 0), List.mem_cons_self, hhold_qb0⟩
      · rw [hisAc] at hsp; simp only [↓reduceIte, Option.some.injEq] at hsp
        rw [← hsp]; exact ⟨(qb0, 0), List.mem_cons_self, hhold_qb0⟩
    · -- `2 * GSet.card < v dIdx`: Cauchy–Schwarz reduces `v dIdx ^ 2` to off-diagonal collisions `Off_q`!
      have hgt_2G : 2 * (GSet.card : ℝ) < v dIdx := not_le.mp hle_2G
      let Off_q := (T ×ˢ T).filter fun p => p.1 ≠ p.2 ∧ gMap p.1 = gMap p.2
      have hT_sq_off : (v dIdx) ^ (2 : ℕ) ≤ 2 * (GSet.card : ℝ) * (Off_q.card : ℝ) := by
        let f (g : ℕ × ℕ) : ℕ := (T.filter fun u => gMap u = g).card
        have hsum_f : T.card = ∑ g ∈ GSet, f g :=
          Finset.card_eq_sum_card_fiberwise (fun _ hu => Finset.mem_image_of_mem gMap hu)
        have hcs : (∑ g ∈ GSet, f g * 1) ^ 2 ≤ (∑ g ∈ GSet, f g ^ 2) * (∑ _g ∈ GSet, 1 ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq GSet f (fun _ => 1)
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← hsum_f] at hcs
        -- Relate `∑ g ∈ GSet, f g ^ 2` to `((T ×ˢ T).filter fun p => gMap p.1 = gMap p.2).card`
        let SameG := (T ×ˢ T).filter fun p => gMap p.1 = gMap p.2
        have hSame_eq : SameG.card = ∑ g ∈ GSet, f g ^ 2 := by
          have hmaps : (SameG : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo (fun p => gMap p.1) GSet := by
            intro p hp
            exact Finset.mem_image_of_mem gMap (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          rw [Finset.card_eq_sum_card_fiberwise hmaps]
          refine Finset.sum_congr rfl fun g _ => ?_
          dsimp [f]; rw [sq, ← Finset.card_product]
          refine Finset.card_bij (fun p _ => p)
            (fun p hp => by
              have hf := Finset.mem_filter.mp hp
              have hs := Finset.mem_filter.mp hf.1
              have hp12 := Finset.mem_product.mp hs.1
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp12.1, hf.2⟩,
                Finset.mem_filter.mpr ⟨hp12.2, hs.2.symm.trans hf.2⟩⟩)
            (fun _ _ _ _ h => h)
            (fun p hp => by
              have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
              have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
              exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hp1.1, hp2.1⟩, hp1.2.trans hp2.2.symm⟩, hp1.2⟩, rfl⟩)
        have hSame_split : SameG.card ≤ T.card + Off_q.card := by
          have hsub : SameG ⊆ ((T ×ˢ T).filter fun p => p.1 = p.2) ∪ Off_q := by
            intro p hp
            have hs := Finset.mem_filter.mp hp
            by_cases heq : p.1 = p.2
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hs.1, heq⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hs.1, heq, hs.2⟩))
          have hdiag : ((T ×ˢ T).filter fun p => p.1 = p.2).card = T.card := by
            refine Finset.card_bij (fun p _ => p.1)
              (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
              (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext heq
                (((Finset.mem_filter.mp hp₁).2).symm.trans (heq.trans (Finset.mem_filter.mp hp₂).2)))
              (fun u hu => ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by rw [hdiag]))
        have hcs_r : (T.card : ℝ) ^ (2 : ℕ) ≤ ((T.card : ℝ) + (Off_q.card : ℝ)) * (GSet.card : ℝ) := by
          have hnat : T.card ^ 2 ≤ (T.card + Off_q.card) * GSet.card :=
            hcs.trans (Nat.mul_le_mul_right _ (hSame_eq ▸ hSame_split))
          exact_mod_cast hnat
        dsimp only [v] at hgt_2G ⊢
        rw [cellVec_dIdx hne] at hgt_2G ⊢
        have hmul_tg : 0 ≤ (T.card : ℝ) * ((T.card : ℝ) - 2 * (GSet.card : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith [show (T.card : ℝ) * ((T.card : ℝ) - 2 * (GSet.card : ℝ)) =
            (T.card : ℝ) ^ (2 : ℕ) - 2 * (T.card : ℝ) * (GSet.card : ℝ) by ring,
          show ((T.card : ℝ) + (Off_q.card : ℝ)) * (GSet.card : ℝ) =
            (T.card : ℝ) * (GSet.card : ℝ) + (GSet.card : ℝ) * (Off_q.card : ℝ) by ring]
      -- Core properties of every collision pair `p ∈ Off_q`
      let M1 : ℝ := C_div1 * (Y : ℝ) ^ η'
      have hM1_ge1 : 1 ≤ M1 := one_le_mul_of_one_le_of_one_le hC_div1_1 (Real.one_le_rpow hY1 hη'.le)
      have hoff_props : ∀ pr ∈ Off_q,
          let u₁ := pr.1; let u₂ := pr.2
          let Q₁ := maskVal qMask (slotVal i u₁)
          u₁ ∈ T ∧ u₂ ∈ T ∧
          x_i u₁ ≠ x_i u₂ ∧
          slotVal k u₁ ≠ slotVal k u₂ ∧
          (slotVal i u₁ : ℤ) - (slotVal i u₂ : ℤ) =
            sgn_ik * ((slotVal k u₁ : ℤ) - (slotVal k u₂ : ℤ)) ∧
          (r_i u₁ : ℤ) * ((x_i u₁ : ℤ) ^ p - (x_i u₂ : ℤ) ^ p) =
            (slotVal i u₁ : ℤ) - (slotVal i u₂ : ℤ) ∧
          1 ≤ Q₁ ∧ Q₁ ≤ Y ∧ S_q ≤ (Q₁ : ℝ) ∧
          Nat.Coprime (slotVal k u₁) Q₁ ∧ Nat.Coprime (slotVal k u₂) Q₁ ∧
          (Q₁ : ℤ) ∣ ((slotVal k u₁ : ℤ) - (slotVal k u₂ : ℤ)) := by
        intro pr hpr
        have hf := Finset.mem_filter.mp hpr
        have hu₁ := (Finset.mem_product.mp hf.1).1
        have hu₂ := (Finset.mem_product.mp hf.1).2
        have hne_u := hf.2.1
        have hri_eq : r_i pr.1 = r_i pr.2 := congrArg Prod.fst hf.2.2
        have hj_eq : slotVal j pr.1 = slotVal j pr.2 := congrArg Prod.snd hf.2.2
        have hm_i1 : r_i pr.1 * (x_i pr.1) ^ p = slotVal i pr.1 :=
          multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hu₁ hi3).1; omega) hpMults_props.2.2.2
        have hm_i2 : r_i pr.2 * (x_i pr.2) ^ p = slotVal i pr.2 :=
          multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hu₂ hi3).1; omega) hpMults_props.2.2.2
        have hxi_ne : x_i pr.1 ≠ x_i pr.2 := by
          intro hxe
          have hi_eq : slotVal i pr.1 = slotVal i pr.2 := by rw [← hm_i1, ← hm_i2, hri_eq, hxe]
          exact hne_u (hstr.2.2.2.2.2.2.2.2.2 i hi3 j hj3 hij pr.1 hu₁ pr.2 hu₂ hi_eq hj_eq)
        have hdiff_s := hdiff_ik pr.1 hu₁ pr.2 hu₂ hj_eq
        have hri_diff : (r_i pr.1 : ℤ) * ((x_i pr.1 : ℤ) ^ p - (x_i pr.2 : ℤ) ^ p) =
            (slotVal i pr.1 : ℤ) - (slotVal i pr.2 : ℤ) := by
          have z1 : (slotVal i pr.1 : ℤ) = (r_i pr.1 : ℤ) * (x_i pr.1 : ℤ) ^ p := by exact_mod_cast hm_i1.symm
          have z2 : (slotVal i pr.2 : ℤ) = (r_i pr.1 : ℤ) * (x_i pr.2 : ℤ) ^ p := by
            rw [hri_eq]; exact_mod_cast hm_i2.symm
          rw [z1, z2]; ring
        have hnk_ne : slotVal k pr.1 ≠ slotVal k pr.2 := by
          intro hke
          rw [hke, sub_self, mul_zero] at hdiff_s
          rw [hdiff_s] at hri_diff
          have hri_ne : (r_i pr.1 : ℤ) ≠ 0 := by exact_mod_cast (multCofactor_pos pMults _).ne'
          have hpow0 := (mul_eq_zero.mp hri_diff).resolve_left hri_ne
          have hpow_z : ((x_i pr.1 ^ p : ℕ) : ℤ) = ((x_i pr.2 ^ p : ℕ) : ℤ) := by
            push_cast; linarith
          have hpow_eq : (x_i pr.1) ^ p = (x_i pr.2) ^ p := Nat.cast_injective hpow_z
          exact hxi_ne (Nat.pow_left_injective (by omega) hpow_eq)
        let Q₁ := maskVal qMask (slotVal i pr.1)
        have hQ1 : 1 ≤ Q₁ := maskVal_pos _ _
        have hQ_le_Y : Q₁ ≤ Y :=
          (maskVal_le_self qMask (slot_dyadic_bounds hu₁ hi3).1).trans (slot_dyadic_bounds hu₁ hi3).2.1
        have hSq_le : S_q ≤ (Q₁ : ℝ) := by
          dsimp only [S_q, v, Q₁]
          rw [← natMaskSize_eq_cellMaskSize hu₁ hi3 qMask]
          exact_mod_cast (slot_mask_bounds hu₁ hi3 qMask).2.1.1
        have hQ_dvd_ri : Q₁ ∣ r_i pr.1 := hqMask_dvd (slotVal i pr.1)
        have hQ_dvd_i1 : Q₁ ∣ slotVal i pr.1 :=
          maskVal_dvd_self qMask (by have := (slot_dyadic_bounds hu₁ hi3).1; omega)
        have hQ_dvd_i2 : Q₁ ∣ slotVal i pr.2 := by
          rw [← hm_i2, ← hri_eq]; exact dvd_mul_of_dvd_left hQ_dvd_ri _
        have hcop_k1Q : Nat.Coprime (slotVal k pr.1) Q₁ :=
          ((hstr.2.2.2.2.2.2.2.2.1 pr.1 hu₁).2.2.2.2 k hk3 i hi3 hik.symm).coprime_dvd_right hQ_dvd_i1
        have hcop_k2Q : Nat.Coprime (slotVal k pr.2) Q₁ :=
          ((hstr.2.2.2.2.2.2.2.2.1 pr.2 hu₂).2.2.2.2 k hk3 i hi3 hik.symm).coprime_dvd_right hQ_dvd_i2
        have hQ_dvd_kdiff : (Q₁ : ℤ) ∣ ((slotVal k pr.1 : ℤ) - (slotVal k pr.2 : ℤ)) := by
          have hd_i : (Q₁ : ℤ) ∣ ((slotVal i pr.1 : ℤ) - (slotVal i pr.2 : ℤ)) :=
            dvd_sub (Int.ofNat_dvd.mpr hQ_dvd_i1) (Int.ofNat_dvd.mpr hQ_dvd_i2)
          rw [hdiff_s] at hd_i
          rcases hsgn_ik with hs | hs
          · rwa [hs, one_mul] at hd_i
          · rw [hs, neg_one_mul] at hd_i; exact dvd_neg.mp hd_i
        exact ⟨hu₁, hu₂, hxi_ne, hnk_ne, hdiff_s, hri_diff, hQ1, hQ_le_Y, hSq_le,
          hcop_k1Q, hcop_k2Q, hQ_dvd_kdiff⟩
      -- Master `(nk₁, nk₂)` fiber bound: any subset `Sub ⊆ Off_q` with constant `(slotVal k pr.1, slotVal k pr.2)` has `card ≤ M1 ^ 2`!
      have hfiber_k_pair : ∀ (nk₁ nk₂ : ℕ),
          ((Off_q.filter fun pr => slotVal k pr.1 = nk₁ ∧ slotVal k pr.2 = nk₂).card : ℝ) ≤ M1 ^ (2 : ℕ) := by
        intro nk₁ nk₂
        let F_k := Off_q.filter fun pr => slotVal k pr.1 = nk₁ ∧ slotVal k pr.2 = nk₂
        change (F_k.card : ℝ) ≤ M1 ^ (2 : ℕ)
        by_cases hFk_ne : F_k.Nonempty
        · obtain ⟨pr₀, hpr₀⟩ := hFk_ne
          have hf₀ := Finset.mem_filter.mp hpr₀
          have hp₀ := hoff_props pr₀ hf₀.1
          let diff_z : ℤ := sgn_ik * ((nk₁ : ℤ) - (nk₂ : ℤ))
          have hdiff_ne : diff_z ≠ 0 := by
            dsimp [diff_z]
            have hne_nk : (nk₁ : ℤ) - (nk₂ : ℤ) ≠ 0 := by
              have := hf₀.2.1 ▸ hf₀.2.2 ▸ hp₀.2.2.2.1; omega
            rcases hsgn_ik with hs | hs <;> (rw [hs]; omega)
          have hdiff_abs_le_Y : diff_z.natAbs ≤ Y := by
            have hk1_b := slot_dyadic_bounds hp₀.1 hk3
            have hk2_b := slot_dyadic_bounds hp₀.2.1 hk3
            have hk1_eq := hf₀.2.1
            have hk2_eq := hf₀.2.2
            dsimp [diff_z]
            rcases hsgn_ik with hs | hs <;> (rw [hs]; omega)
          have hmaps_r : (F_k : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
              (fun pr => r_i pr.1) diff_z.natAbs.divisors := by
            intro pr hpr
            have hf := Finset.mem_filter.mp hpr
            have hpp := hoff_props pr hf.1
            have hdvd_z : (r_i pr.1 : ℤ) ∣ diff_z :=
              ⟨(x_i pr.1 : ℤ) ^ p - (x_i pr.2 : ℤ) ^ p, by
                dsimp [diff_z]; rw [← hf.2.1, ← hf.2.2, ← hpp.2.2.2.2.1, ← hpp.2.2.2.2.2.1]⟩
            exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd_z),
              Int.natAbs_ne_zero.mpr hdiff_ne⟩
          have hfib_r : ∀ r₀ ∈ diff_z.natAbs.divisors,
              ((F_k.filter fun pr => r_i pr.1 = r₀).card : ℝ) ≤ M1 := by
            intro r₀ _
            let F_kr := F_k.filter fun pr => r_i pr.1 = r₀
            change (F_kr.card : ℝ) ≤ M1
            by_cases hFkr_ne : F_kr.Nonempty
            · obtain ⟨q₀, hq₀⟩ := hFkr_ne
              have hq₀_f := Finset.mem_filter.mp hq₀
              have hq₀_fk := Finset.mem_filter.mp hq₀_f.1
              have hp_q₀ := hoff_props q₀ hq₀_fk.1
              let w₀ : ℤ := (x_i q₀.1 : ℤ) ^ p - (x_i q₀.2 : ℤ) ^ p
              have hw₀_ne : w₀ ≠ 0 := by
                intro hw0
                have hpeq_z : ((x_i q₀.1 ^ p : ℕ) : ℤ) = ((x_i q₀.2 ^ p : ℕ) : ℤ) := by
                  dsimp [w₀] at hw0; push_cast; linarith
                have hpeq : (x_i q₀.1) ^ p = (x_i q₀.2) ^ p := Nat.cast_injective hpeq_z
                exact hp_q₀.2.2.1 (Nat.pow_left_injective (by omega) hpeq)
              have hr₀_mul : (r₀ : ℤ) * w₀ = diff_z := by
                dsimp [w₀, diff_z]
                rw [← hq₀_f.2, hp_q₀.2.2.2.2.2.1, hp_q₀.2.2.2.2.1, hq₀_fk.2.1, hq₀_fk.2.2]
              have hw₀_abs_le_Y : w₀.natAbs ≤ Y := by
                have hdvd_w : w₀.natAbs ∣ diff_z.natAbs :=
                  Int.natAbs_dvd_natAbs.mpr ⟨(r₀ : ℤ), by rw [← hr₀_mul, mul_comm]⟩
                exact (Nat.le_of_dvd (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdiff_ne)) hdvd_w).trans hdiff_abs_le_Y
              have hinj_xx : F_kr.card ≤
                  ((Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun xx => (xx.1 : ℤ) ^ p - (xx.2 : ℤ) ^ p = w₀).card := by
                refine Finset.card_le_card_of_injOn (fun pr => (x_i pr.1, x_i pr.2)) ?_ ?_
                · intro pr hpr
                  have hf_r := Finset.mem_filter.mp hpr
                  have hf_k := Finset.mem_filter.mp hf_r.1
                  have hpp := hoff_props pr hf_k.1
                  have hx1_le_Y : x_i pr.1 ≤ Y := by
                    have hm_i : r_i pr.1 * (x_i pr.1) ^ p = slotVal i pr.1 :=
                      multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hpp.1 hi3).1; omega) hpMults_props.2.2.2
                    exact ((Nat.le_self_pow (by omega) _).trans
                      ((Nat.le_mul_of_pos_left _ (multCofactor_pos _ _)).trans_eq hm_i)).trans
                      (slot_dyadic_bounds hpp.1 hi3).2.1
                  have hx2_le_Y : x_i pr.2 ≤ Y := by
                    have hm_i : r_i pr.2 * (x_i pr.2) ^ p = slotVal i pr.2 :=
                      multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hpp.2.1 hi3).1; omega) hpMults_props.2.2.2
                    exact ((Nat.le_self_pow (by omega) _).trans
                      ((Nat.le_mul_of_pos_left _ (multCofactor_pos _ _)).trans_eq hm_i)).trans
                      (slot_dyadic_bounds hpp.2.1 hi3).2.1
                  have hmul_eq : (r₀ : ℤ) * ((x_i pr.1 : ℤ) ^ p - (x_i pr.2 : ℤ) ^ p) = (r₀ : ℤ) * w₀ := by
                    rw [hr₀_mul, ← hf_r.2, hpp.2.2.2.2.2.1, hpp.2.2.2.2.1, hf_k.2.1, hf_k.2.2]
                  have hr₀_ne0 : (r₀ : ℤ) ≠ 0 := by
                    have : 0 < r₀ := hq₀_f.2 ▸ multCofactor_pos pMults _
                    omega
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨Finset.mem_Icc.mpr ⟨multBase_pos p pMults _, hx1_le_Y⟩,
                     Finset.mem_Icc.mpr ⟨multBase_pos p pMults _, hx2_le_Y⟩⟩,
                    mul_left_cancel₀ hr₀_ne0 hmul_eq⟩
                · intro pr₁ hp₁ pr₂ hp₂ heq
                  simp only [Prod.mk.injEq] at heq
                  have hr₁ := Finset.mem_filter.mp hp₁
                  have hr₂ := Finset.mem_filter.mp hp₂
                  have hk₁ := Finset.mem_filter.mp hr₁.1
                  have hk₂ := Finset.mem_filter.mp hr₂.1
                  have hpp₁ := hoff_props pr₁ hk₁.1
                  have hpp₂ := hoff_props pr₂ hk₂.1
                  have hri1_2 : r_i pr₁.1 = r_i pr₁.2 := congrArg Prod.fst (Finset.mem_filter.mp hk₁.1).2.2
                  have hri2_2 : r_i pr₂.1 = r_i pr₂.2 := congrArg Prod.fst (Finset.mem_filter.mp hk₂.1).2.2
                  have hi_eq1 : slotVal i pr₁.1 = slotVal i pr₂.1 := by
                    have m1 := multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hpp₁.1 hi3).1; omega)
                      hpMults_props.2.2.2 (n := slotVal i pr₁.1)
                    have m2 := multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hpp₂.1 hi3).1; omega)
                      hpMults_props.2.2.2 (n := slotVal i pr₂.1)
                    change r_i pr₁.1 * (x_i pr₁.1) ^ p = _ at m1
                    change r_i pr₂.1 * (x_i pr₂.1) ^ p = _ at m2
                    rw [← m1, ← m2, hr₁.2, hr₂.2, heq.1]
                  have hi_eq2 : slotVal i pr₁.2 = slotVal i pr₂.2 := by
                    have m1 := multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hpp₁.2.1 hi3).1; omega)
                      hpMults_props.2.2.2 (n := slotVal i pr₁.2)
                    have m2 := multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hpp₂.2.1 hi3).1; omega)
                      hpMults_props.2.2.2 (n := slotVal i pr₂.2)
                    change r_i pr₁.2 * (x_i pr₁.2) ^ p = _ at m1
                    change r_i pr₂.2 * (x_i pr₂.2) ^ p = _ at m2
                    rw [← m1, ← m2, ← hri1_2, ← hri2_2, hr₁.2, hr₂.2, heq.2]
                  exact Prod.ext
                    (hstr.2.2.2.2.2.2.2.2.2 i hi3 k hk3 hik pr₁.1 hpp₁.1 pr₂.1 hpp₂.1 hi_eq1 (hk₁.2.1.trans hk₂.2.1.symm))
                    (hstr.2.2.2.2.2.2.2.2.2 i hi3 k hk3 hik pr₁.2 hpp₁.2.1 pr₂.2 hpp₂.2.1 hi_eq2 (hk₁.2.2.trans hk₂.2.2.symm))
              have hdiv_w : (w₀.natAbs.divisors.card : ℝ) ≤ M1 :=
                hdiv1_bd w₀.natAbs (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hw₀_ne)) hw₀_abs_le_Y
              exact (Nat.cast_le.mpr (hinj_xx.trans (card_pow_diff_eq_le_divisors Y hp2 hw₀_ne))).trans hdiv_w
            · rw [Finset.not_nonempty_iff_eq_empty.mp hFkr_ne, Finset.card_empty, Nat.cast_zero]
              exact zero_le_one.trans hM1_ge1
          rw [Finset.card_eq_sum_card_fiberwise hmaps_r, Nat.cast_sum]
          have hdiv_d : (diff_z.natAbs.divisors.card : ℝ) ≤ M1 :=
            hdiv1_bd diff_z.natAbs (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdiff_ne)) hdiff_abs_le_Y
          calc _ ≤ ∑ _r₀ ∈ diff_z.natAbs.divisors, M1 := Finset.sum_le_sum hfib_r
            _ = (diff_z.natAbs.divisors.card : ℝ) * M1 := by simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ M1 * M1 := mul_le_mul_of_nonneg_right hdiv_d (zero_le_one.trans hM1_ge1)
            _ = M1 ^ (2 : ℕ) := (sq M1).symm
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFk_ne, Finset.card_empty, Nat.cast_zero]
          positivity
      -- Factor `slotVal k u = κ_k u * (y_k u)^m`
      let κ_k (u : ℕ × ℕ × ℕ) : ℕ := multCofactor ek (slotVal k u)
      let y_k (u : ℕ × ℕ × ℕ) : ℕ := multBase m ek (slotVal k u)
      have hk_decomp : ∀ u ∈ T,
          κ_k u * (y_k u) ^ m = slotVal k u ∧ 1 ≤ κ_k u ∧ 1 ≤ y_k u ∧ y_k u ≤ Y ∧
          (y_k u : ℝ) ≤ 4194304 * B_k := by
        intro u hu
        have hm_eq := multCofactor_mul_pow_eq hm1 (by have := (slot_dyadic_bounds hu hk3).1; omega) hel_ek (n := slotVal k u)
        have hy_le_Y : y_k u ≤ Y :=
          ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_left _ (multCofactor_pos _ _)).trans_eq hm_eq)).trans
            (slot_dyadic_bounds hu hk3).2.1
        exact ⟨hm_eq, multCofactor_pos ek _, multBase_pos m ek _, hy_le_Y,
          (slot_mult_bounds hu hk3 hnod_ek hel_ek).1.2⟩
      -- Reusable slot/mask/cofactor image bounds
      have hQ_img_bd : (((T.image fun u => maskVal qMask (slotVal i u)).card : ℝ)) ≤
          128 * C_rad * (Y : ℝ) ^ η' * M_q :=
        card_image_maskVal_le (c := c) hY hrad_bd hi3 qMask
      have hκk_img_bd : (((T.image κ_k).card : ℝ)) ≤
          256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k) :=
        card_image_multCofactor_le (c := c) hY (by positivity) hη'.le hrad_bd hk3 hm1 hnod_ek hel_ek
      have hslot_k_bd : ((slotNatSet T k).card : ℝ) ≤ 128 * C_rad * (Y : ℝ) ^ η' * v (vIdx k) := by
        let Vk := 2 ^ expRad (cellExp c k)
        have hV1 : 1 ≤ 128 * Vk := by have := Nat.one_le_pow (expRad (cellExp c k)) 2 (by decide); omega
        dsimp only [v]; rw [cellVec_vIdx Y c hk3]
        have hbd := hrad_bd Y (128 * Vk) hY hV1 (slotNatSet T k) fun val hval => by
          rcases Finset.mem_image.mp hval with ⟨u, hu, rfl⟩
          have hb := slot_dyadic_bounds hu hk3
          exact ⟨hb.1, hb.2.1, hb.2.2.2.2.2.2.2⟩
        calc ((slotNatSet T k).card : ℝ) ≤ C_rad * ((128 * Vk : ℕ) : ℝ) * (Y : ℝ) ^ η' := hbd
          _ = 128 * C_rad * (Y : ℝ) ^ η' * (Vk : ℝ) := by push_cast; ring
      -- Split on `isAc = false` (`ap`) vs `isAc = true` (`ac`)
      cases hisAc : isAc
      · -- Variant `ap` (`isAc = false`, Method A')
        rw [hisAc] at hsp
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsp
        let init12 := addTerms zeroVec [(dIdx, 120), (vIdx j, -60), (vIdx k, -120)]
        have hi12_len : init12.length = numVars := by dsimp [init12]; rw [length_addTerms]; simp [zeroVec]
        have hi12_ev : evalCoeffs init12 v 0 =
            ((v dIdx) ^ (2 : ℕ) * (v (vIdx j))⁻¹ * ((v (vIdx k)) ^ (2 : ℕ))⁻¹) ^ (60 : ℕ) := by
          dsimp [init12]
          rw [evalCoeffs_addTerms zeroVec hv_pos _
            (by intro q hq; simp only [zeroVec, List.length_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                rcases hq with rfl | rfl | rfl <;> (dsimp [dIdx, vIdx, numVars]; omega)),
            evalCoeffs_zeroVec]
          simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow120_eq, zpow_neg60_eq, zpow_neg120_eq]; ring
        let qb1 := addMkU (addMaskTerms (addRp init12 (-60)) i qMask (-60) 0) 60 0
        let qb2 := addMkU (addMaskTerms (addRp init12 (-60)) i qMask (-60) 60) 60 (-60)
        rw [← hsp]
        -- Bound `Off_q.card` by Method A': fiber over `(Q₁, slotVal k u₁, κ_k u₂, y_k u₂)`
        let apKey (pr : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) × ℕ :=
          ((maskVal qMask (slotVal i pr.1), slotVal k pr.1, κ_k pr.2), y_k pr.2)
        let APKeys := Off_q.image apKey
        have hmaps_ap : (Off_q : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo apKey APKeys :=
          fun _ h => Finset.mem_image_of_mem apKey h
        have hfib_ap : ∀ ak ∈ APKeys, ((Off_q.filter fun pr => apKey pr = ak).card : ℝ) ≤ M1 ^ (2 : ℕ) := by
          intro ak _
          have hsub : Off_q.filter (fun pr => apKey pr = ak) ⊆
              Off_q.filter (fun pr => slotVal k pr.1 = ak.1.2.1 ∧ slotVal k pr.2 = ak.1.2.2 * ak.2 ^ m) := by
            intro pr hpr
            have hf := Finset.mem_filter.mp hpr
            have hpp := hoff_props pr hf.1
            have hak1 : slotVal k pr.1 = ak.1.2.1 := congrArg (fun x => x.1.2.1) hf.2
            have hak_c : κ_k pr.2 = ak.1.2.2 := congrArg (fun x => x.1.2.2) hf.2
            have hak_y : y_k pr.2 = ak.2 := congrArg Prod.snd hf.2
            have hk2 : slotVal k pr.2 = ak.1.2.2 * ak.2 ^ m := by
              rw [← hak_c, ← hak_y, (hk_decomp pr.2 hpp.2.1).1]
            exact Finset.mem_filter.mpr ⟨hf.1, hak1, hk2⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hfiber_k_pair _ _)
        -- Bound `APKeys.card`: project onto `APBase := Off_q.image (fun pr => (apKey pr).1)`
        let APBase := Off_q.image (fun pr => (apKey pr).1)
        have hAPBase_card : (APBase.card : ℝ) ≤
            (2 ^ 22 : ℝ) * C_rad ^ 3 * (Y : ℝ) ^ (3 * η') * M_q * v (vIdx k) * (v (vIdx k) / M_k) := by
          have hsub : APBase ⊆
              (T.image fun u => maskVal qMask (slotVal i u)) ×ˢ slotNatSet T k ×ˢ T.image κ_k := by
            intro b hb; rcases Finset.mem_image.mp hb with ⟨pr, hpr, rfl⟩
            have hpp := hoff_props pr hpr
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpp.1,
              Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpp.1, Finset.mem_image_of_mem _ hpp.2.1⟩⟩
          have hprod : (APBase.card : ℝ) ≤
              ((T.image fun u => maskVal qMask (slotVal i u)).card : ℝ) *
              (((slotNatSet T k).card : ℝ) * ((T.image κ_k).card : ℝ)) := by
            have h := Finset.card_le_card hsub; simp only [Finset.card_product] at h; exact_mod_cast h
          have hrpow3 : (Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (3 * η') := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
          calc (APBase.card : ℝ)
              ≤ (128 * C_rad * (Y : ℝ) ^ η' * M_q) *
                ((128 * C_rad * (Y : ℝ) ^ η' * v (vIdx k)) * (256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k))) :=
                hprod.trans (mul_le_mul hQ_img_bd
                  (mul_le_mul hslot_k_bd hκk_img_bd (Nat.cast_nonneg _) (by positivity))
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity))
            _ = (2 ^ 22 : ℝ) * C_rad ^ 3 * ((Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η') *
                  M_q * v (vIdx k) * (v (vIdx k) / M_k) := by ring
            _ = (2 ^ 22 : ℝ) * C_rad ^ 3 * (Y : ℝ) ^ (3 * η') * M_q * v (vIdx k) * (v (vIdx k) / M_k) := by
                rw [hrpow3]
        have hAP_y_fib : ∀ base ∈ APBase,
            ((APKeys.filter fun ak => ak.1 = base).card : ℝ) ≤
              C_crt * (Y : ℝ) ^ η' * (1 + 4194304 * B_k / S_q) := by
          intro base hbase
          rcases Finset.mem_image.mp hbase with ⟨pr₀, hpr₀, hbase_eq⟩
          have hp₀ := hoff_props pr₀ hpr₀
          let Q := base.1
          let nk₁ := base.2.1
          let κ₂ := base.2.2
          have hQ_eq : Q = maskVal qMask (slotVal i pr₀.1) := (congrArg Prod.fst hbase_eq).symm
          have hnk1_eq : nk₁ = slotVal k pr₀.1 := (congrArg (fun x => x.2.1) hbase_eq).symm
          have hκ2_eq : κ₂ = κ_k pr₀.2 := (congrArg (fun x => x.2.2) hbase_eq).symm
          have hQ1 : 1 ≤ Q := by rw [hQ_eq]; exact hp₀.2.2.2.2.2.2.1
          have hQ_le_Y : Q ≤ Y := by rw [hQ_eq]; exact hp₀.2.2.2.2.2.2.2.1
          have hSq_le_Q : S_q ≤ (Q : ℝ) := by rw [hQ_eq]; exact hp₀.2.2.2.2.2.2.2.2.1
          have hcop_nkQ : Nat.Coprime nk₁ Q := by rw [hnk1_eq, hQ_eq]; exact hp₀.2.2.2.2.2.2.2.2.2.1
          have hcop_κ2Q : Nat.Coprime κ₂ Q := by
            rw [hκ2_eq, hQ_eq]
            exact (hp₀.2.2.2.2.2.2.2.2.2.2.1).coprime_dvd_left
              ⟨(y_k pr₀.2) ^ m, (hk_decomp pr₀.2 hp₀.2.1).1.symm⟩
          obtain ⟨Roots, hRoots_card, _, hRoots_lat⟩ :=
            exists_crt_lattice Q m κ₂ nk₁ hQ1 hm1 hcop_κ2Q hcop_nkQ 1 (Or.inl rfl)
          let Y2Set : Finset ℕ := (APKeys.filter fun ak => ak.1 = base).image Prod.snd
          have hcard_y2 : (APKeys.filter fun ak => ak.1 = base).card = Y2Set.card := by
            symm; apply Finset.card_image_of_injOn
            intro a₁ ha₁ a₂ ha₂ heq
            exact Prod.ext ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm) heq
          have hY2_union : Y2Set ⊆ Roots.biUnion (fun t =>
              Y2Set.filter fun y₂ => inCongLat Q (t : ℤ) ((y₂ : ℤ), 1)) := by
            intro y₂ hy₂
            rcases Finset.mem_image.mp hy₂ with ⟨ak, hak, rfl⟩
            have hak_f := Finset.mem_filter.mp hak
            rcases Finset.mem_image.mp hak_f.1 with ⟨pr, hpr, rfl⟩
            have hpp := hoff_props pr hpr
            have hQ_pr : maskVal qMask (slotVal i pr.1) = Q := congrArg Prod.fst hak_f.2
            have hnk_pr : slotVal k pr.1 = nk₁ := congrArg (fun x => x.2.1) hak_f.2
            have hκ2_pr : κ_k pr.2 = κ₂ := congrArg (fun x => x.2.2) hak_f.2
            have hcop_y2Q : Nat.Coprime (y_k pr.2) Q := by
              rw [← hQ_pr]
              exact (hpp.2.2.2.2.2.2.2.2.2.2.1).coprime_dvd_left
                ⟨κ_k pr.2 * (y_k pr.2) ^ (m - 1), by
                  rw [← (hk_decomp pr.2 hpp.2.1).1]
                  (conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]); ring⟩
            have hdvd_y2 : (Q : ℤ) ∣ ((κ₂ : ℤ) * (y_k pr.2 : ℤ) ^ m - 1 * (nk₁ : ℤ) * (1 : ℤ) ^ m) := by
              have hd := hQ_pr ▸ hpp.2.2.2.2.2.2.2.2.2.2.2
              have hk2_z : (slotVal k pr.2 : ℤ) = (κ₂ : ℤ) * (y_k pr.2 : ℤ) ^ m := by
                rw [← hκ2_pr]; exact_mod_cast (hk_decomp pr.2 hpp.2.1).1.symm
              rw [hnk_pr, hk2_z] at hd
              simpa using hd.neg_right
            obtain ⟨t, ht_in, ht_lat⟩ := hRoots_lat (y_k pr.2) 1 hcop_y2Q (Nat.coprime_one_left Q) hdvd_y2
            exact Finset.mem_biUnion.mpr ⟨t, ht_in, Finset.mem_filter.mpr ⟨hy₂, ht_lat⟩⟩
          have hsub_t : ∀ t ∈ Roots,
              ((Y2Set.filter fun (y₂ : ℕ) => inCongLat Q (t : ℤ) ((y₂ : ℤ), 1)).card : ℝ) ≤
                1 + 4194304 * B_k / S_q := by
            intro t _
            have hap := card_nat_ap_le hQ1 (H := 4194304 * B_k) (by positivity) (t : ℤ)
              (Y2Set.filter fun (y₂ : ℕ) => inCongLat Q (t : ℤ) ((y₂ : ℤ), 1)) fun y₂ hy₂ => by
                have hf := Finset.mem_filter.mp hy₂
                rcases Finset.mem_image.mp hf.1 with ⟨ak, hak, rfl⟩
                rcases Finset.mem_image.mp (Finset.mem_filter.mp hak).1 with ⟨pr, hpr, rfl⟩
                exact ⟨(hk_decomp pr.2 (hoff_props pr hpr).2.1).2.2.2.2, hf.2⟩
            have hdiv : 4194304 * B_k / (Q : ℝ) ≤ 4194304 * B_k / S_q :=
              div_le_div_of_nonneg_left (by positivity) hSq_pos hSq_le_Q
            linarith
          have hRoots_r : (Roots.card : ℝ) ≤ C_crt * (Y : ℝ) ^ η' := by
            have h2m_12 : (2 * m) ^ Q.primeFactors.card ≤ 12 ^ Q.primeFactors.card :=
              Nat.pow_le_pow_left (by omega) _
            exact (by exact_mod_cast hRoots_card.trans h2m_12 : (Roots.card : ℝ) ≤ _).trans
              ((hcrt_bd Q hQ1).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ_le_Y) hη'.le) (by positivity)))
          rw [hcard_y2]
          calc (Y2Set.card : ℝ)
              ≤ ((Roots.biUnion fun t => Y2Set.filter fun (y₂ : ℕ) => inCongLat Q (t : ℤ) ((y₂ : ℤ), 1)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hY2_union
            _ ≤ ∑ t ∈ Roots, ((Y2Set.filter fun (y₂ : ℕ) => inCongLat Q (t : ℤ) ((y₂ : ℤ), 1)).card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ Roots, (1 + 4194304 * B_k / S_q) := Finset.sum_le_sum hsub_t
            _ = (Roots.card : ℝ) * (1 + 4194304 * B_k / S_q) := by simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C_crt * (Y : ℝ) ^ η') * (1 + 4194304 * B_k / S_q) :=
                mul_le_mul_of_nonneg_right hRoots_r (by positivity)
        have hmaps_base : (APKeys : Set ((ℕ × ℕ × ℕ) × ℕ)).MapsTo Prod.fst APBase := by
          intro ak hak; rcases Finset.mem_image.mp hak with ⟨pr, hpr, rfl⟩
          exact Finset.mem_image_of_mem _ hpr
        have hAPKeys_card : (APKeys.card : ℝ) ≤
            (2 ^ 45 : ℝ) * C_rad ^ 3 * C_crt * (Y : ℝ) ^ (4 * η') * M_q * v (vIdx k) * (v (vIdx k) / M_k) *
            max 1 (B_k / S_q) := by
          have hmax_ap : 1 + 4194304 * B_k / S_q ≤ (2 ^ 23 : ℝ) * max 1 (B_k / S_q) := by
            by_cases h1 : B_k / S_q ≤ 1
            · rw [max_eq_left h1]
              have : 4194304 * B_k / S_q = 4194304 * (B_k / S_q) := by ring
              rw [this]; linarith
            · rw [max_eq_right (le_of_lt (not_le.mp h1))]
              have : 4194304 * B_k / S_q = 4194304 * (B_k / S_q) := by ring
              rw [this]; linarith
          have hrpow4 : (Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η' = (Y : ℝ) ^ (4 * η') := by
            rw [← Real.rpow_add hY_pos]; congr 1; ring
          rw [Finset.card_eq_sum_card_fiberwise hmaps_base, Nat.cast_sum]
          calc _ ≤ ∑ _b ∈ APBase, (C_crt * (Y : ℝ) ^ η' * (1 + 4194304 * B_k / S_q)) :=
                Finset.sum_le_sum hAP_y_fib
            _ = (APBase.card : ℝ) * (C_crt * (Y : ℝ) ^ η' * (1 + 4194304 * B_k / S_q)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 ^ 22 : ℝ) * C_rad ^ 3 * (Y : ℝ) ^ (3 * η') * M_q * v (vIdx k) * (v (vIdx k) / M_k)) *
                (C_crt * (Y : ℝ) ^ η' * ((2 ^ 23 : ℝ) * max 1 (B_k / S_q))) :=
                mul_le_mul hAPBase_card (mul_le_mul_of_nonneg_left hmax_ap (by positivity))
                  (by positivity) (by positivity)
            _ = (2 ^ 45 : ℝ) * C_rad ^ 3 * C_crt * ((Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η') *
                  M_q * v (vIdx k) * (v (vIdx k) / M_k) * max 1 (B_k / S_q) := by ring
            _ = _ := by rw [hrpow4]
        -- Combine `Off_q.card ≤ APKeys.card * M1^2` and `(v dIdx)^2 ≤ 2 * G * Off_q.card`
        have hvd_sq_ap : (v dIdx) ^ (2 : ℕ) ≤
            K_big * (Y : ℝ) ^ (18 * η') *
            (R_ip * v (vIdx j) * M_q * (v (vIdx k)) ^ (2 : ℕ) * M_k⁻¹) * max 1 (B_k / S_q) := by
          have hoff_ap : (Off_q.card : ℝ) ≤ (APKeys.card : ℝ) * M1 ^ (2 : ℕ) := by
            rw [Finset.card_eq_sum_card_fiberwise hmaps_ap, Nat.cast_sum]
            exact (Finset.sum_le_sum hfib_ap).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul])
          have hrpow8 : (Y : ℝ) ^ (2 * η') * (Y : ℝ) ^ (4 * η') * ((Y : ℝ) ^ η') ^ (2 : ℕ) = (Y : ℝ) ^ (8 * η') := by
            rw [← Real.rpow_natCast ((Y : ℝ) ^ η') 2, ← Real.rpow_mul hY_pos.le,
                ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
          have hc_le : (2 ^ 61 : ℝ) * C_rad ^ 5 * C_crt * C_div1 ^ 2 ≤ K_big := by
            dsimp [K_big]
            have h1 : (2 ^ 61 : ℝ) * C_rad ^ 5 ≤ (2 ^ 180 : ℝ) * C_rad ^ 10 :=
              mul_le_mul (by norm_num) (pow_le_pow_right₀ hC_rad1 (by decide)) (by positivity) (by norm_num)
            have h2 : C_div1 ^ 2 * 1 ≤ C_div1 ^ 4 * C_log ^ 2 :=
              mul_le_mul (pow_le_pow_right₀ hC_div1_1 (by decide)) (one_le_pow₀ hC_log1) zero_le_one (by positivity)
            calc (2 ^ 61 : ℝ) * C_rad ^ 5 * C_crt * C_div1 ^ 2
                = ((2 ^ 61 : ℝ) * C_rad ^ 5) * C_crt * (C_div1 ^ 2 * 1) := by ring
              _ ≤ ((2 ^ 180 : ℝ) * C_rad ^ 10) * C_crt * (C_div1 ^ 4 * C_log ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity) (by positivity)
              _ = (2 ^ 180 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2 := by ring
          calc (v dIdx) ^ (2 : ℕ)
              ≤ 2 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) *
                (((2 ^ 45 : ℝ) * C_rad ^ 3 * C_crt * (Y : ℝ) ^ (4 * η') * M_q * v (vIdx k) * (v (vIdx k) / M_k) *
                  max 1 (B_k / S_q)) * M1 ^ (2 : ℕ)) :=
                hT_sq_off.trans (mul_le_mul (mul_le_mul_of_nonneg_left hG_card (by norm_num))
                  (hoff_ap.trans (mul_le_mul_of_nonneg_right hAPKeys_card (sq_nonneg M1)))
                  (Nat.cast_nonneg _) (by positivity))
            _ = ((2 ^ 61 : ℝ) * C_rad ^ 5 * C_crt * C_div1 ^ 2) *
                ((Y : ℝ) ^ (2 * η') * (Y : ℝ) ^ (4 * η') * ((Y : ℝ) ^ η') ^ (2 : ℕ)) *
                (R_ip * v (vIdx j) * M_q * (v (vIdx k)) ^ (2 : ℕ) * M_k⁻¹) * max 1 (B_k / S_q) := by
                dsimp [M1]; simp only [div_eq_mul_inv]; ring
            _ ≤ K_big * (Y : ℝ) ^ (18 * η') *
                (R_ip * v (vIdx j) * M_q * (v (vIdx k)) ^ (2 : ℕ) * M_k⁻¹) * max 1 (B_k / S_q) := by
                rw [hrpow8]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul hc_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
                      (by positivity) (by positivity))
                    (by positivity))
                  (le_max_of_le_left zero_le_one)
        -- Dispatch `B_k / S_q ≤ 1` (`qb1`) vs `1 < B_k / S_q` (`qb2`)
        have hrp12 := eval_addRp init12 hv_pos hi3 pMults hpMults_props.2.2.1 (-60) hi12_len
        have hrpow1080 : ((Y : ℝ) ^ (18 * η')) ^ (60 : ℕ) = (Y : ℝ) ^ (1080 * η') := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ (18 * η')) 60, ← Real.rpow_mul hY_pos.le]; congr 1; ring
        by_cases hBk_Sq : B_k / S_q ≤ 1
        · -- `(qb1, 0)`
          refine ⟨(qb1, 0), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have hm_len : (addMaskTerms (addRp init12 (-60)) i qMask (-60) 0).length = numVars := by
            rw [length_addMaskTerms]; exact hrp12.1
          have hmku := eval_addMkU (m := m) _ hv_pos hk3 ek hle6_ek 60 0 hm_len
          refine ⟨hmku.1, ?_⟩
          change evalCoeffs qb1 v 0 ≤ E_big * (Y : ℝ) ^ (0 : Int)
          dsimp only [qb1]
          rw [hmku.2, evalCoeffs_addMaskTerms _ hv_pos hi3 qMask (-60) 0 hrp12.1,
              hrp12.2, hi12_ev]
          simp only [zpow60_eq, zpow_neg60_eq, zpow_zero, mul_one]
          rw [max_eq_left hBk_Sq, mul_one] at hvd_sq_ap
          let den_ap1 : ℝ := R_ip * v (vIdx j) * M_q * (v (vIdx k)) ^ (2 : ℕ) * M_k⁻¹
          have hden1_pos : 0 < den_ap1 := by dsimp [den_ap1]; positivity
          have hquot : (v dIdx) ^ (2 : ℕ) * den_ap1⁻¹ ≤ K_big * (Y : ℝ) ^ (18 * η') := by
            rw [← div_eq_mul_inv, div_le_iff₀ hden1_pos]; exact hvd_sq_ap
          refine le_trans (b := ((v dIdx) ^ (2 : ℕ) * den_ap1⁻¹) ^ (60 : ℕ)) (le_of_eq ?_) ?_
          · dsimp [den_ap1, R_ip, M_k, M_q, M_ip]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
          calc ((v dIdx) ^ (2 : ℕ) * den_ap1⁻¹) ^ (60 : ℕ)
              ≤ (K_big * (Y : ℝ) ^ (18 * η')) ^ (60 : ℕ) := pow_le_pow_left₀ (by positivity) hquot 60
            _ = E_big := by dsimp [E_big]; rw [mul_pow, hrpow1080]
        · -- `(qb2, 0)`
          refine ⟨(qb2, 0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          have hm_len : (addMaskTerms (addRp init12 (-60)) i qMask (-60) 60).length = numVars := by
            rw [length_addMaskTerms]; exact hrp12.1
          have hmku := eval_addMkU (m := m) _ hv_pos hk3 ek hle6_ek 60 (-60) hm_len
          refine ⟨hmku.1, ?_⟩
          change evalCoeffs qb2 v 0 ≤ E_big * (Y : ℝ) ^ (0 : Int)
          dsimp only [qb2]
          rw [hmku.2, evalCoeffs_addMaskTerms _ hv_pos hi3 qMask (-60) 60 hrp12.1,
              hrp12.2, hi12_ev]
          simp only [zpow60_eq, zpow_neg60_eq, zpow_zero, mul_one]
          rw [max_eq_right (le_of_lt (not_le.mp hBk_Sq))] at hvd_sq_ap
          let den_ap2 : ℝ := R_ip * v (vIdx j) * M_q * (v (vIdx k)) ^ (2 : ℕ) * M_k⁻¹ * B_k * S_q⁻¹
          have hden2_pos : 0 < den_ap2 := by dsimp [den_ap2]; positivity
          have hquot : (v dIdx) ^ (2 : ℕ) * den_ap2⁻¹ ≤ K_big * (Y : ℝ) ^ (18 * η') := by
            rw [← div_eq_mul_inv, div_le_iff₀ hden2_pos]
            calc (v dIdx) ^ (2 : ℕ)
                ≤ K_big * (Y : ℝ) ^ (18 * η') * (R_ip * v (vIdx j) * M_q * (v (vIdx k)) ^ (2 : ℕ) * M_k⁻¹) * (B_k / S_q) := hvd_sq_ap
              _ = K_big * (Y : ℝ) ^ (18 * η') * den_ap2 := by dsimp [den_ap2]; rw [div_eq_mul_inv]; ring
          refine le_trans (b := ((v dIdx) ^ (2 : ℕ) * den_ap2⁻¹) ^ (60 : ℕ)) (le_of_eq ?_) ?_
          · dsimp [den_ap2, R_ip, M_k, B_k, M_q, S_q, M_ip]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
          calc ((v dIdx) ^ (2 : ℕ) * den_ap2⁻¹) ^ (60 : ℕ)
              ≤ (K_big * (Y : ℝ) ^ (18 * η')) ^ (60 : ℕ) := pow_le_pow_left₀ (by positivity) hquot 60
            _ = E_big := by dsimp [E_big]; rw [mul_pow, hrpow1080]
      · -- Variant `ac` (`isAc = true`, dyadic `gcd(y₁, y₂)` Method A + Method C)
        rw [hisAc] at hsp
        simp only [↓reduceIte, Option.some.injEq] at hsp
        let init12 := addTerms zeroVec [(dIdx, 120), (vIdx j, -60), (vIdx k, -120)]
        have hi12_len : init12.length = numVars := by dsimp [init12]; rw [length_addTerms]; simp [zeroVec]
        have hi12_ev : evalCoeffs init12 v 0 =
            ((v dIdx) ^ (2 : ℕ) * (v (vIdx j))⁻¹ * ((v (vIdx k)) ^ (2 : ℕ))⁻¹) ^ (60 : ℕ) := by
          dsimp [init12]
          rw [evalCoeffs_addTerms zeroVec hv_pos _
            (by intro q hq; simp only [zeroVec, List.length_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                rcases hq with rfl | rfl | rfl <;> (dsimp [dIdx, vIdx, numVars]; omega)),
            evalCoeffs_zeroVec]
          simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow120_eq, zpow_neg60_eq, zpow_neg120_eq]; ring
        let qb1 := addMkU (addMaskTerms (addRp init12 (-60)) i qMask (-60) 60) 120 (-120)
        let init24 := addTerms zeroVec [(dIdx, 240), (vIdx i, -180), (vIdx j, -120), (vIdx k, -180)]
        have hi24_len : init24.length = numVars := by dsimp [init24]; rw [length_addTerms]; simp [zeroVec]
        have hi24_ev : evalCoeffs init24 v 0 =
            ((v dIdx) ^ (4 : ℕ) * ((v (vIdx i)) ^ (3 : ℕ))⁻¹ *
             ((v (vIdx j)) ^ (2 : ℕ))⁻¹ * ((v (vIdx k)) ^ (3 : ℕ))⁻¹) ^ (60 : ℕ) := by
          dsimp [init24]
          rw [evalCoeffs_addTerms zeroVec hv_pos _
            (by intro q hq; simp only [zeroVec, List.length_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                rcases hq with rfl | rfl | rfl | rfl <;> (dsimp [dIdx, vIdx, numVars]; omega)),
            evalCoeffs_zeroVec]
          simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow240_eq, zpow_neg180_eq, zpow_neg120_eq]; ring
        let qb2Init := pMults.foldl (fun w h => addTerm w (blockIdx i h) 60) init24
        let qb2 := addMkU (addMaskTerms qb2Init i qMask (-60) 0) 180 (-60)
        rw [← hsp]
        -- Dyadic partition of `Off_q` by `δ := Nat.log 2 (Nat.gcd (y_k pr.1) (y_k pr.2))`
        let d_y (pr : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ := Nat.gcd (y_k pr.1) (y_k pr.2)
        let δ_y (pr : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ := Nat.log 2 (d_y pr)
        let Shells := Finset.range (Nat.log 2 Y + 2)
        have hmaps_δ : (Off_q : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo δ_y Shells := by
          intro pr hpr
          have hpp := hoff_props pr hpr
          have hk1 := hk_decomp pr.1 hpp.1
          have hd_le_Y : d_y pr ≤ Y := (Nat.le_of_dvd hk1.2.2.1 (Nat.gcd_dvd_left _ _)).trans hk1.2.2.2.1
          exact Finset.mem_range.mpr ((Nat.log_mono_right hd_le_Y).trans_lt (by omega))
        -- Additional slot/base image bounds for Method C (`slotNatSet T i` and `T.image x_i`)
        have hslot_i_bd : ((slotNatSet T i).card : ℝ) ≤ 128 * C_rad * (Y : ℝ) ^ η' * v (vIdx i) := by
          let Vi := 2 ^ expRad (cellExp c i)
          have hV1 : 1 ≤ 128 * Vi := by have := Nat.one_le_pow (expRad (cellExp c i)) 2 (by decide); omega
          dsimp only [v]; rw [cellVec_vIdx Y c hi3]
          have hbd := hrad_bd Y (128 * Vi) hY hV1 (slotNatSet T i) fun val hval => by
            rcases Finset.mem_image.mp hval with ⟨u, hu, rfl⟩
            have hb := slot_dyadic_bounds hu hi3
            exact ⟨hb.1, hb.2.1, hb.2.2.2.2.2.2.2⟩
          calc ((slotNatSet T i).card : ℝ) ≤ C_rad * ((128 * Vi : ℕ) : ℝ) * (Y : ℝ) ^ η' := hbd
            _ = 128 * C_rad * (Y : ℝ) ^ η' * (Vi : ℝ) := by push_cast; ring
        have hxi_img_bd : (((T.image x_i).card : ℝ)) ≤ 256 * C_rad * (Y : ℝ) ^ η' * M_ip :=
          card_image_multBase_rad_le (c := c) hY (by positivity) hrad_bd hi3 (by omega)
            hpMults_props.1 hpMults_props.2.1 hpMults_props.2.2.2
        -- Define uniform constants `K_A`, `K_C` and shell-independent bounds `BoundA2`, `BoundAC`
        let K_A : ℝ := (2 ^ 74 : ℝ) * C_rad ^ 3 * C_crt * C_div1 ^ 2
        let K_C : ℝ := (2 ^ 45 : ℝ) * C_rad ^ 3 * C_div1
        let W_A : ℝ := M_q * (v (vIdx k) / M_k) ^ (2 : ℕ)
        let W_C : ℝ := v (vIdx i) * M_ip * (v (vIdx k) / M_k) * B_k
        have hKA_pos : 0 < K_A := by dsimp [K_A]; positivity
        have hKC_pos : 0 < K_C := by dsimp [K_C]; positivity
        have hWA_pos : 0 < W_A := by dsimp [W_A]; positivity
        have hWC_pos : 0 < W_C := by dsimp [W_C]; positivity
        -- Bound each shell `Off_δ := Off_q.filter (fun pr => δ_y pr = δ)`
        have hshell_bd : ∀ δ ∈ Shells,
            ((Off_q.filter fun pr => δ_y pr = δ).card : ℝ) ≤
              2 * (K_A * (Y : ℝ) ^ (6 * η') * W_A * (B_k ^ (2 : ℕ) / S_q)) +
              Real.sqrt (2 * (K_A * K_C) * (Y : ℝ) ^ (10 * η') * W_A * W_C) := by
          intro δ _
          let Off_δ := Off_q.filter fun pr => δ_y pr = δ
          let two_δ : ℝ := ((2 ^ δ : ℕ) : ℝ)
          have htwo_δ_ge1 : 1 ≤ two_δ := by dsimp [two_δ]; exact_mod_cast Nat.one_le_pow δ 2 (by decide)
          have htwo_δ_pos : 0 < two_δ := zero_lt_one.trans_le htwo_δ_ge1
          let w1_y (pr : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ := y_k pr.1 / d_y pr
          let w2_y (pr : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ := y_k pr.2 / d_y pr
          have hd_shell_props : ∀ pr ∈ Off_δ,
              2 ^ δ ≤ d_y pr ∧ d_y pr < 2 * 2 ^ δ ∧
              d_y pr * w1_y pr = y_k pr.1 ∧ d_y pr * w2_y pr = y_k pr.2 ∧
              1 ≤ w1_y pr ∧ 1 ≤ w2_y pr ∧ Nat.Coprime (w1_y pr) (w2_y pr) ∧
              (w1_y pr : ℝ) ≤ 4194304 * B_k / two_δ ∧ (w2_y pr : ℝ) ≤ 4194304 * B_k / two_δ := by
            intro pr hpr
            have hf := Finset.mem_filter.mp hpr
            have hpp := hoff_props pr hf.1
            have hk1 := hk_decomp pr.1 hpp.1
            have hk2 := hk_decomp pr.2 hpp.2.1
            have hd_pos : 0 < d_y pr := Nat.gcd_pos_of_pos_left _ hk1.2.2.1
            have hlo : 2 ^ δ ≤ d_y pr := hf.2 ▸ Nat.pow_log_le_self 2 hd_pos.ne'
            have hhi : d_y pr < 2 * 2 ^ δ := by
              have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (d_y pr)
              change d_y pr < 2 ^ (δ_y pr).succ at hlt
              rw [hf.2, pow_succ'] at hlt
              exact hlt
            have hm1_w : d_y pr * w1_y pr = y_k pr.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
            have hm2_w : d_y pr * w2_y pr = y_k pr.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
            have hw1_pos : 1 ≤ w1_y pr := by
              by_contra h0; have hw0 : w1_y pr = 0 := by omega
              rw [hw0, mul_zero] at hm1_w; have := hk1.2.2.1; omega
            have hw2_pos : 1 ≤ w2_y pr := by
              by_contra h0; have hw0 : w2_y pr = 0 := by omega
              rw [hw0, mul_zero] at hm2_w; have := hk2.2.2.1; omega
            have hcop_w : Nat.Coprime (w1_y pr) (w2_y pr) := Nat.coprime_div_gcd_div_gcd hd_pos
            have hw1_le : (w1_y pr : ℝ) ≤ 4194304 * B_k / two_δ := by
              rw [le_div_iff₀ htwo_δ_pos]
              have h1 : (two_δ : ℝ) * (w1_y pr : ℝ) ≤ (d_y pr : ℝ) * (w1_y pr : ℝ) :=
                mul_le_mul_of_nonneg_right (by dsimp [two_δ]; exact_mod_cast hlo) (Nat.cast_nonneg _)
              have h2 : (d_y pr : ℝ) * (w1_y pr : ℝ) = (y_k pr.1 : ℝ) := by exact_mod_cast hm1_w
              exact (by linarith : (w1_y pr : ℝ) * two_δ ≤ (y_k pr.1 : ℝ)).trans hk1.2.2.2.2
            have hw2_le : (w2_y pr : ℝ) ≤ 4194304 * B_k / two_δ := by
              rw [le_div_iff₀ htwo_δ_pos]
              have h1 : (two_δ : ℝ) * (w2_y pr : ℝ) ≤ (d_y pr : ℝ) * (w2_y pr : ℝ) :=
                mul_le_mul_of_nonneg_right (by dsimp [two_δ]; exact_mod_cast hlo) (Nat.cast_nonneg _)
              have h2 : (d_y pr : ℝ) * (w2_y pr : ℝ) = (y_k pr.2 : ℝ) := by exact_mod_cast hm2_w
              exact (by linarith : (w2_y pr : ℝ) * two_δ ≤ (y_k pr.2 : ℝ)).trans hk2.2.2.2.2
            exact ⟨hlo, hhi, hm1_w, hm2_w, hw1_pos, hw2_pos, hcop_w, hw1_le, hw2_le⟩
          -- Method A bound on `Off_δ.card`
          let a1_term : ℝ := K_A * (Y : ℝ) ^ (6 * η') * W_A * two_δ
          let a2_term : ℝ := K_A * (Y : ℝ) ^ (6 * η') * W_A * (B_k ^ (2 : ℕ) / S_q)
          have hMethodA : (Off_δ.card : ℝ) ≤ a1_term + a2_term := by
            let mAKey (pr : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) :=
              ((maskVal qMask (slotVal i pr.1), κ_k pr.1, κ_k pr.2, d_y pr), (w1_y pr, w2_y pr))
            let MAKeys := Off_δ.image mAKey
            have hmaps_mA : (Off_δ : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo mAKey MAKeys :=
              fun _ h => Finset.mem_image_of_mem mAKey h
            have hfib_mA : ∀ ak ∈ MAKeys, ((Off_δ.filter fun pr => mAKey pr = ak).card : ℝ) ≤ M1 ^ (2 : ℕ) := by
              intro ak _
              have hsub : Off_δ.filter (fun pr => mAKey pr = ak) ⊆
                  Off_q.filter (fun pr =>
                    slotVal k pr.1 = ak.1.2.1 * (ak.1.2.2.2 * ak.2.1) ^ m ∧
                    slotVal k pr.2 = ak.1.2.2.1 * (ak.1.2.2.2 * ak.2.2) ^ m) := by
                intro pr hpr
                have hf := Finset.mem_filter.mp hpr
                have hf_q := (Finset.mem_filter.mp hf.1).1
                have hpp := hoff_props pr hf_q
                have hsp_pr := hd_shell_props pr hf.1
                have hc1 : κ_k pr.1 = ak.1.2.1 := congrArg (fun x => x.1.2.1) hf.2
                have hc2 : κ_k pr.2 = ak.1.2.2.1 := congrArg (fun x => x.1.2.2.1) hf.2
                have hd0 : d_y pr = ak.1.2.2.2 := congrArg (fun x => x.1.2.2.2) hf.2
                have hw1 : w1_y pr = ak.2.1 := congrArg (fun x => x.2.1) hf.2
                have hw2 : w2_y pr = ak.2.2 := congrArg (fun x => x.2.2) hf.2
                have hk1_eq : slotVal k pr.1 = ak.1.2.1 * (ak.1.2.2.2 * ak.2.1) ^ m := by
                  rw [← hc1, ← hd0, ← hw1, hsp_pr.2.2.1, (hk_decomp pr.1 hpp.1).1]
                have hk2_eq : slotVal k pr.2 = ak.1.2.2.1 * (ak.1.2.2.2 * ak.2.2) ^ m := by
                  rw [← hc2, ← hd0, ← hw2, hsp_pr.2.2.2.1, (hk_decomp pr.2 hpp.2.1).1]
                exact Finset.mem_filter.mpr ⟨hf_q, hk1_eq, hk2_eq⟩
              exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hfiber_k_pair _ _)
            let MABase := Off_δ.image (fun pr => (mAKey pr).1)
            have hMABase_card : (MABase.card : ℝ) ≤
                (2 ^ 23 : ℝ) * C_rad ^ 3 * (Y : ℝ) ^ (3 * η') * W_A * two_δ := by
              have hsub : MABase ⊆
                  (T.image fun u => maskVal qMask (slotVal i u)) ×ˢ
                  T.image κ_k ×ˢ T.image κ_k ×ˢ Finset.Icc (2 ^ δ) (2 * 2 ^ δ - 1) := by
                intro b hb; rcases Finset.mem_image.mp hb with ⟨pr, hpr, rfl⟩
                have hpp := hoff_props pr (Finset.mem_filter.mp hpr).1
                have hds := hd_shell_props pr hpr
                exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpp.1,
                  Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpp.1,
                  Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpp.2.1,
                    Finset.mem_Icc.mpr ⟨hds.1, by dsimp [mAKey]; have := hds.2.1; omega⟩⟩⟩⟩
              have hd_card : ((Finset.Icc (2 ^ δ) (2 * 2 ^ δ - 1)).card : ℝ) = two_δ := by
                rw [Nat.card_Icc]
                have : 2 * 2 ^ δ - 1 + 1 - 2 ^ δ = 2 ^ δ := by
                  have := Nat.one_le_pow δ 2 (by decide); omega
                rw [this]
              have hprod : (MABase.card : ℝ) ≤
                  ((T.image fun u => maskVal qMask (slotVal i u)).card : ℝ) *
                  (((T.image κ_k).card : ℝ) * (((T.image κ_k).card : ℝ) * two_δ)) := by
                have h := Finset.card_le_card hsub
                simp only [Finset.card_product] at h
                rw [← hd_card]; exact_mod_cast h
              have hrpow3 : (Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (3 * η') := by
                rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
              calc (MABase.card : ℝ)
                  ≤ (128 * C_rad * (Y : ℝ) ^ η' * M_q) *
                    ((256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k)) *
                     ((256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k)) * two_δ)) :=
                    hprod.trans (mul_le_mul hQ_img_bd
                      (mul_le_mul hκk_img_bd (mul_le_mul_of_nonneg_right hκk_img_bd htwo_δ_pos.le)
                        (mul_nonneg (Nat.cast_nonneg _) htwo_δ_pos.le) (by positivity))
                      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) htwo_δ_pos.le)) (by positivity))
                _ = (2 ^ 23 : ℝ) * C_rad ^ 3 * ((Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η') * W_A * two_δ := by
                    dsimp [W_A]; ring
                _ = _ := by rw [hrpow3]
            -- For each `base ∈ MABase`, count primitive `(w₁, w₂)` via `exists_crt_lattice` + `card_prim_sheared_lattice_le`
            let H_w : ℝ := 4194304 * B_k / two_δ
            have hHw_pos : 0 < H_w := div_pos (by positivity) htwo_δ_pos
            have hMA_w_fib : ∀ base ∈ MABase,
                ((MAKeys.filter fun ak => ak.1 = base).card : ℝ) ≤
                  C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q)) := by
              intro base hbase
              rcases Finset.mem_image.mp hbase with ⟨pr₀, hpr₀, hbase_eq⟩
              have hp₀ := hoff_props pr₀ (Finset.mem_filter.mp hpr₀).1
              have hds₀ := hd_shell_props pr₀ hpr₀
              let Q := base.1
              let κ₁ := base.2.1
              let κ₂ := base.2.2.1
              let d₀ := base.2.2.2
              have hQ_eq : Q = maskVal qMask (slotVal i pr₀.1) := (congrArg Prod.fst hbase_eq).symm
              have hκ1_eq : κ₁ = κ_k pr₀.1 := (congrArg (fun x => x.2.1) hbase_eq).symm
              have hκ2_eq : κ₂ = κ_k pr₀.2 := (congrArg (fun x => x.2.2.1) hbase_eq).symm
              have hd_eq : d₀ = d_y pr₀ := (congrArg (fun x => x.2.2.2) hbase_eq).symm
              have hQ1 : 1 ≤ Q := by rw [hQ_eq]; exact hp₀.2.2.2.2.2.2.1
              have hQ_le_Y : Q ≤ Y := by rw [hQ_eq]; exact hp₀.2.2.2.2.2.2.2.1
              have hSq_le_Q : S_q ≤ (Q : ℝ) := by rw [hQ_eq]; exact hp₀.2.2.2.2.2.2.2.2.1
              have hcop_κ1Q : Nat.Coprime κ₁ Q := by
                rw [hκ1_eq, hQ_eq]
                exact (hp₀.2.2.2.2.2.2.2.2.2.1).coprime_dvd_left ⟨(y_k pr₀.1) ^ m, (hk_decomp pr₀.1 hp₀.1).1.symm⟩
              have hcop_κ2Q : Nat.Coprime κ₂ Q := by
                rw [hκ2_eq, hQ_eq]
                exact (hp₀.2.2.2.2.2.2.2.2.2.2.1).coprime_dvd_left ⟨(y_k pr₀.2) ^ m, (hk_decomp pr₀.2 hp₀.2.1).1.symm⟩
              have hcop_dQ : Nat.Coprime (d₀ ^ m) Q := by
                rw [hd_eq, hQ_eq]
                apply Nat.Coprime.pow_left m
                have hd0_dvd_y : d_y pr₀ ∣ y_k pr₀.1 := ⟨w1_y pr₀, hds₀.2.2.1.symm⟩
                have hy_dvd_k : (y_k pr₀.1) ^ m ∣ slotVal k pr₀.1 :=
                  ⟨κ_k pr₀.1, by rw [← (hk_decomp pr₀.1 hp₀.1).1, mul_comm]⟩
                exact (hp₀.2.2.2.2.2.2.2.2.2.1).coprime_dvd_left
                  (dvd_trans (dvd_pow (n := m) hd0_dvd_y (by omega)) hy_dvd_k)
              obtain ⟨Roots, hRoots_card, _, hRoots_lat⟩ :=
                exists_crt_lattice Q m κ₁ κ₂ hQ1 hm1 hcop_κ1Q hcop_κ2Q 1 (Or.inl rfl)
              let WSet : Finset (ℕ × ℕ) := (MAKeys.filter fun ak => ak.1 = base).image Prod.snd
              have hW_eq : (MAKeys.filter fun ak => ak.1 = base).card = WSet.card := by
                symm; apply Finset.card_image_of_injOn
                intro a₁ ha₁ a₂ ha₂ heq
                exact Prod.ext ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm) heq
              have hW_union : WSet ⊆ Roots.biUnion (fun t =>
                  WSet.filter fun ww => inCongLat Q (t : ℤ) ((ww.1 : ℤ), (ww.2 : ℤ))) := by
                intro ww hww
                rcases Finset.mem_image.mp hww with ⟨ak, hak, rfl⟩
                have hak_f := Finset.mem_filter.mp hak
                rcases Finset.mem_image.mp hak_f.1 with ⟨pr, hpr, rfl⟩
                have hpp := hoff_props pr (Finset.mem_filter.mp hpr).1
                have hds := hd_shell_props pr hpr
                have hQ_pr : maskVal qMask (slotVal i pr.1) = Q := congrArg Prod.fst hak_f.2
                have hκ1_pr : κ_k pr.1 = κ₁ := congrArg (fun x => x.2.1) hak_f.2
                have hκ2_pr : κ_k pr.2 = κ₂ := congrArg (fun x => x.2.2.1) hak_f.2
                have hd_pr : d_y pr = d₀ := congrArg (fun x => x.2.2.2) hak_f.2
                have hcop_w1Q : Nat.Coprime (w1_y pr) Q := by
                  rw [← hQ_pr]
                  have hw1_dvd_y : w1_y pr ∣ y_k pr.1 := ⟨d_y pr, by rw [← hds.2.2.1, mul_comm]⟩
                  have hy_dvd_k : (y_k pr.1) ^ m ∣ slotVal k pr.1 :=
                    ⟨κ_k pr.1, by rw [← (hk_decomp pr.1 hpp.1).1, mul_comm]⟩
                  exact (hpp.2.2.2.2.2.2.2.2.2.1).coprime_dvd_left
                    (dvd_trans (dvd_pow (n := m) hw1_dvd_y (by omega)) hy_dvd_k)
                have hcop_w2Q : Nat.Coprime (w2_y pr) Q := by
                  rw [← hQ_pr]
                  have hw2_dvd_y : w2_y pr ∣ y_k pr.2 := ⟨d_y pr, by rw [← hds.2.2.2.1, mul_comm]⟩
                  have hy_dvd_k : (y_k pr.2) ^ m ∣ slotVal k pr.2 :=
                    ⟨κ_k pr.2, by rw [← (hk_decomp pr.2 hpp.2.1).1, mul_comm]⟩
                  exact (hpp.2.2.2.2.2.2.2.2.2.2.1).coprime_dvd_left
                    (dvd_trans (dvd_pow (n := m) hw2_dvd_y (by omega)) hy_dvd_k)
                have hdvd_w : (Q : ℤ) ∣ ((κ₁ : ℤ) * (w1_y pr : ℤ) ^ m - 1 * (κ₂ : ℤ) * (w2_y pr : ℤ) ^ m) := by
                  have hd_k : (Q : ℤ) ∣ ((slotVal k pr.1 : ℤ) - (slotVal k pr.2 : ℤ)) := by
                    rw [← hQ_pr]; exact hpp.2.2.2.2.2.2.2.2.2.2.2
                  have hk1_z : (slotVal k pr.1 : ℤ) = ((d₀ ^ m : ℕ) : ℤ) * ((κ₁ : ℤ) * (w1_y pr : ℤ) ^ m) := by
                    rw [← hκ1_pr, ← hd_pr, ← (hk_decomp pr.1 hpp.1).1, ← hds.2.2.1]
                    push_cast; ring
                  have hk2_z : (slotVal k pr.2 : ℤ) = ((d₀ ^ m : ℕ) : ℤ) * ((κ₂ : ℤ) * (w2_y pr : ℤ) ^ m) := by
                    rw [← hκ2_pr, ← hd_pr, ← (hk_decomp pr.2 hpp.2.1).1, ← hds.2.2.2.1]
                    push_cast; ring
                  rw [hk1_z, hk2_z, ← mul_sub] at hd_k
                  simpa using int_dvd_of_coprime_mul hcop_dQ hd_k
                obtain ⟨t, ht_in, ht_lat⟩ := hRoots_lat (w1_y pr) (w2_y pr) hcop_w1Q hcop_w2Q hdvd_w
                exact Finset.mem_biUnion.mpr ⟨t, ht_in, Finset.mem_filter.mpr ⟨hww, ht_lat⟩⟩
              have hsub_t : ∀ t ∈ Roots,
                  ((WSet.filter fun ww => inCongLat Q (t : ℤ) ((ww.1 : ℤ), (ww.2 : ℤ))).card : ℝ) ≤
                    1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q) := by
                intro t _
                let SubW := WSet.filter fun ww => inCongLat Q (t : ℤ) ((ww.1 : ℤ), (ww.2 : ℤ))
                let PrimW := SubW.image (fun ww => ((ww.1 : ℤ), (ww.2 : ℤ)))
                have hSubW_eq : SubW.card = PrimW.card := by
                  symm; apply Finset.card_image_of_injOn
                  intro w₁ _ w₂ _ heq
                  simp only [Prod.mk.injEq, Int.ofNat_inj] at heq
                  exact Prod.ext heq.1 heq.2
                have hPrimW : ∀ pt ∈ PrimW, 0 < pt.2 ∧ Int.gcd pt.1 pt.2 = 1 ∧
                    inCongLat Q (t : ℤ) pt ∧ |(pt.1 : ℝ) - 0 * (pt.2 : ℝ)| ≤ H_w ∧ |(pt.2 : ℝ)| ≤ H_w := by
                  intro pt hpt
                  rcases Finset.mem_image.mp hpt with ⟨ww, hww, rfl⟩
                  have hf_w := Finset.mem_filter.mp hww
                  rcases Finset.mem_image.mp hf_w.1 with ⟨ak, hak, rfl⟩
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp hak).1 with ⟨pr, hpr, rfl⟩
                  have hds := hd_shell_props pr hpr
                  refine ⟨by dsimp; exact_mod_cast hds.2.2.2.2.2.1, hds.2.2.2.2.2.2.1, hf_w.2, ?_, ?_⟩
                  · dsimp; rw [zero_mul, sub_zero, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hds.2.2.2.2.2.2.2.1
                  · dsimp; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hds.2.2.2.2.2.2.2.2
                have hlat := card_prim_sheared_lattice_le Q hQ1 (t : ℤ) 0 H_w H_w hHw_pos hHw_pos PrimW hPrimW
                rw [hSubW_eq]
                have hdiv_Q : 36 * H_w * H_w / (Q : ℝ) ≤ (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q) := by
                  have h1 : 36 * H_w * H_w / (Q : ℝ) ≤ 36 * H_w * H_w / S_q :=
                    div_le_div_of_nonneg_left (by positivity) hSq_pos hSq_le_Q
                  have h2 : 36 * H_w * H_w / S_q = (36 * 4194304 * 4194304 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q) := by
                    dsimp [H_w]; ring
                  have h3 : (36 * 4194304 * 4194304 : ℝ) ≤ (2 ^ 50 : ℝ) := by norm_num
                  exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h3 (sq_nonneg B_k)) (by positivity)))
                linarith
              have hRoots_r : (Roots.card : ℝ) ≤ C_crt * (Y : ℝ) ^ η' := by
                have h2m_12 : (2 * m) ^ Q.primeFactors.card ≤ 12 ^ Q.primeFactors.card :=
                  Nat.pow_le_pow_left (by omega) _
                exact (by exact_mod_cast hRoots_card.trans h2m_12 : (Roots.card : ℝ) ≤ _).trans
                  ((hcrt_bd Q hQ1).trans (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ_le_Y) hη'.le) (by positivity)))
              rw [hW_eq]
              calc (WSet.card : ℝ)
                  ≤ ((Roots.biUnion fun t => WSet.filter fun ww => inCongLat Q (t : ℤ) ((ww.1 : ℤ), (ww.2 : ℤ))).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card hW_union
                _ ≤ ∑ t ∈ Roots, ((WSet.filter fun ww => inCongLat Q (t : ℤ) ((ww.1 : ℤ), (ww.2 : ℤ))).card : ℝ) := by
                    exact_mod_cast Finset.card_biUnion_le
                _ ≤ ∑ _t ∈ Roots, (1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q)) := Finset.sum_le_sum hsub_t
                _ = (Roots.card : ℝ) * (1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q)) := by
                    simp only [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (C_crt * (Y : ℝ) ^ η') * (1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q)) :=
                    mul_le_mul_of_nonneg_right hRoots_r (by positivity)
            have hmaps_mA_base : (MAKeys : Set ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ))).MapsTo Prod.fst MABase := by
              intro ak hak; rcases Finset.mem_image.mp hak with ⟨pr, hpr, rfl⟩
              exact Finset.mem_image_of_mem _ hpr
            have hMAKeys_card : (MAKeys.card : ℝ) ≤
                ((2 ^ 23 : ℝ) * C_rad ^ 3 * (Y : ℝ) ^ (3 * η') * W_A * two_δ) *
                (C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q))) := by
              rw [Finset.card_eq_sum_card_fiberwise hmaps_mA_base, Nat.cast_sum]
              calc _ ≤ ∑ _b ∈ MABase, (C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q))) :=
                    Finset.sum_le_sum hMA_w_fib
                _ = (MABase.card : ℝ) * _ := by simp only [Finset.sum_const, nsmul_eq_mul]
                _ ≤ _ := mul_le_mul_of_nonneg_right hMABase_card (by positivity)
            have hrpow6 : (Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η' * ((Y : ℝ) ^ η') ^ (2 : ℕ) = (Y : ℝ) ^ (6 * η') := by
              rw [← Real.rpow_natCast ((Y : ℝ) ^ η') 2, ← Real.rpow_mul hY_pos.le,
                  ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
            have hcancel_δ : two_δ * ((2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q)) ≤
                (2 ^ 50 : ℝ) * (B_k ^ (2 : ℕ) / S_q) := by
              have h1 : two_δ * ((2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q)) =
                  ((2 ^ 50 : ℝ) * (B_k ^ (2 : ℕ) / S_q)) / two_δ := by
                simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
                calc two_δ * ((2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) * (two_δ⁻¹ ^ (2 : ℕ) * S_q⁻¹))
                    = (two_δ * two_δ⁻¹) * ((2 ^ 50 : ℝ) * (B_k ^ (2 : ℕ) * S_q⁻¹) * two_δ⁻¹) := by ring
                  _ = ((2 ^ 50 : ℝ) * (B_k ^ (2 : ℕ) * S_q⁻¹)) * two_δ⁻¹ := by
                      rw [mul_inv_cancel₀ htwo_δ_pos.ne', one_mul]
              rw [h1]
              exact div_le_self (by positivity) htwo_δ_ge1
            rw [Finset.card_eq_sum_card_fiberwise hmaps_mA, Nat.cast_sum]
            calc _ ≤ ∑ _ak ∈ MAKeys, M1 ^ (2 : ℕ) := Finset.sum_le_sum hfib_mA
              _ = (MAKeys.card : ℝ) * M1 ^ (2 : ℕ) := by simp only [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (((2 ^ 23 : ℝ) * C_rad ^ 3 * (Y : ℝ) ^ (3 * η') * W_A * two_δ) *
                   (C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q)))) *
                  M1 ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hMAKeys_card (sq_nonneg M1)
              _ = ((2 ^ 23 : ℝ) * C_rad ^ 3 * C_crt * C_div1 ^ 2) *
                  ((Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η' * ((Y : ℝ) ^ η') ^ (2 : ℕ)) * W_A *
                  (two_δ + two_δ * ((2 ^ 50 : ℝ) * B_k ^ (2 : ℕ) / (two_δ ^ (2 : ℕ) * S_q))) := by
                  dsimp [M1]; ring
              _ ≤ ((2 ^ 23 : ℝ) * C_rad ^ 3 * C_crt * C_div1 ^ 2) * (Y : ℝ) ^ (6 * η') * W_A *
                  (two_δ + (2 ^ 50 : ℝ) * (B_k ^ (2 : ℕ) / S_q)) := by
                  rw [hrpow6]
                  exact mul_le_mul_of_nonneg_left (by linarith [hcancel_δ]) (by positivity)
              _ ≤ a1_term + a2_term := by
                  dsimp [a1_term, a2_term, K_A]
                  have hpos_f : 0 ≤ C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A := by positivity
                  have t1 : (2 ^ 23 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) * two_δ ≤
                      (2 ^ 74 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) * two_δ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hpos_f) htwo_δ_pos.le
                  have t2 : (2 ^ 73 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) *
                      (B_k ^ (2 : ℕ) / S_q) ≤
                      (2 ^ 74 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) *
                      (B_k ^ (2 : ℕ) / S_q) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hpos_f) (by positivity)
                  linarith [show ((2 ^ 23 : ℝ) * C_rad ^ 3 * C_crt * C_div1 ^ 2) * (Y : ℝ) ^ (6 * η') * W_A *
                      (two_δ + (2 ^ 50 : ℝ) * (B_k ^ (2 : ℕ) / S_q)) =
                      (2 ^ 23 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) * two_δ +
                      (2 ^ 73 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) *
                        (B_k ^ (2 : ℕ) / S_q) by ring,
                    show (2 ^ 74 : ℝ) * C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A * two_δ +
                      (2 ^ 74 : ℝ) * C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A * (B_k ^ (2 : ℕ) / S_q) =
                      (2 ^ 74 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) * two_δ +
                      (2 ^ 74 : ℝ) * (C_rad ^ 3 * C_crt * C_div1 ^ 2 * (Y : ℝ) ^ (6 * η') * W_A) *
                        (B_k ^ (2 : ℕ) / S_q) by ring]
          -- Method C bound on `Off_δ.card`: map `pr ∈ Off_δ` INJECTIVELY to `((slotVal i pr.1, x_i pr.2), (d_y pr, κ_k pr.1, w1_y pr))`!
          let c_term : ℝ := K_C * (Y : ℝ) ^ (4 * η') * W_C / two_δ
          have hMethodC : (Off_δ.card : ℝ) ≤ c_term := by
            let mCBase := Off_δ.image (fun pr => (slotVal i pr.1, x_i pr.2))
            have hmCBase_card : (mCBase.card : ℝ) ≤
                (2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * v (vIdx i) * M_ip := by
              have hsub : mCBase ⊆ slotNatSet T i ×ˢ T.image x_i := by
                intro b hb; rcases Finset.mem_image.mp hb with ⟨pr, hpr, rfl⟩
                have hpp := hoff_props pr (Finset.mem_filter.mp hpr).1
                exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpp.1, Finset.mem_image_of_mem _ hpp.2.1⟩
              have hprod : (mCBase.card : ℝ) ≤ ((slotNatSet T i).card : ℝ) * ((T.image x_i).card : ℝ) := by
                have h := Finset.card_le_card hsub; simp only [Finset.card_product] at h; exact_mod_cast h
              have hrpow2 : (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (2 * η') := by
                rw [← Real.rpow_add hY_pos]; congr 1; ring
              calc (mCBase.card : ℝ)
                  ≤ (128 * C_rad * (Y : ℝ) ^ η' * v (vIdx i)) * (256 * C_rad * (Y : ℝ) ^ η' * M_ip) :=
                    hprod.trans (mul_le_mul hslot_i_bd hxi_img_bd (Nat.cast_nonneg _) (by positivity))
                _ = (2 ^ 15 : ℝ) * C_rad ^ 2 * ((Y : ℝ) ^ η' * (Y : ℝ) ^ η') * v (vIdx i) * M_ip := by ring
                _ = _ := by rw [hrpow2]
            have hmaps_mC : (Off_δ : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                (fun pr => (slotVal i pr.1, x_i pr.2)) mCBase :=
              fun _ h => Finset.mem_image_of_mem _ h
            have hfib_mC : ∀ ix ∈ mCBase,
                ((Off_δ.filter fun pr => (slotVal i pr.1, x_i pr.2) = ix).card : ℝ) ≤
                  M1 * (256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k)) * (4194304 * B_k / two_δ) := by
              intro ix hix
              rcases Finset.mem_image.mp hix with ⟨pr₀, hpr₀, hix_eq⟩
              have hp₀ := hoff_props pr₀ (Finset.mem_filter.mp hpr₀).1
              let ni₁ := ix.1
              let x₂ := ix.2
              let ni₂ := multCofactor pMults ni₁ * x₂ ^ p
              let Δ_i : ℕ := ((ni₁ : ℤ) - (ni₂ : ℤ)).natAbs
              have hni2_eq : ∀ pr ∈ Off_δ, (slotVal i pr.1, x_i pr.2) = ix → slotVal i pr.2 = ni₂ := by
                intro pr hpr heq_ix
                have hf_q := (Finset.mem_filter.mp hpr).1
                have hpp := hoff_props pr hf_q
                have hri_eq : r_i pr.1 = r_i pr.2 := congrArg Prod.fst (Finset.mem_filter.mp hf_q).2.2
                have hm2 : r_i pr.2 * (x_i pr.2) ^ p = slotVal i pr.2 :=
                  multCofactor_mul_pow_eq (by omega) (by have := (slot_dyadic_bounds hpp.2.1 hi3).1; omega) hpMults_props.2.2.2
                rw [← hm2, ← hri_eq]
                have h1 : slotVal i pr.1 = ni₁ := congrArg Prod.fst heq_ix
                have h2 : x_i pr.2 = x₂ := congrArg Prod.snd heq_ix
                dsimp [r_i, ni₂]
                rw [h1, h2]
              have hΔ_bounds : 1 ≤ Δ_i ∧ Δ_i ≤ Y := by
                have hni1_0 : slotVal i pr₀.1 = ni₁ := congrArg Prod.fst hix_eq
                have hni2_0 : slotVal i pr₀.2 = ni₂ := hni2_eq pr₀ hpr₀ hix_eq
                have hdiff0 := hp₀.2.2.2.2.1
                rw [hni1_0, hni2_0] at hdiff0
                have hne_k := hp₀.2.2.2.1
                have hne_i : (ni₁ : ℤ) - (ni₂ : ℤ) ≠ 0 := by
                  rw [hdiff0]
                  rcases hsgn_ik with hs | hs <;> (rw [hs]; omega)
                have hb1 := slot_dyadic_bounds hp₀.1 hi3
                have hb2 := slot_dyadic_bounds hp₀.2.1 hi3
                rw [hni1_0] at hb1; rw [hni2_0] at hb2
                refine ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne_i), ?_⟩
                dsimp [Δ_i]; omega
              -- Map `F_ix` INJECTIVELY into `Δ_i.divisors ×ˢ T.image κ_k ×ˢ Icc 1 (Nat.floor (4194304 * B_k / two_δ))`!
              let WMax : ℕ := Nat.floor (4194304 * B_k / two_δ)
              let F_ix := Off_δ.filter fun pr => (slotVal i pr.1, x_i pr.2) = ix
              have hinj_mC : F_ix.card ≤ (Δ_i.divisors ×ˢ T.image κ_k ×ˢ Finset.Icc 1 WMax).card := by
                refine Finset.card_le_card_of_injOn (fun pr => (d_y pr, κ_k pr.1, w1_y pr)) ?_ ?_
                · intro pr hpr
                    -- Membership in `Δ_i.divisors ×ˢ T.image κ_k ×ˢ Icc 1 WMax`
                  have hf := Finset.mem_filter.mp hpr
                  have hf_q := (Finset.mem_filter.mp hf.1).1
                  have hpp := hoff_props pr hf_q
                  have hds := hd_shell_props pr hf.1
                  have hd_dvd_k1 : d_y pr ∣ slotVal k pr.1 := by
                    have hd_y1 : d_y pr ∣ y_k pr.1 := ⟨w1_y pr, hds.2.2.1.symm⟩
                    have hy1_k1 : (y_k pr.1) ^ m ∣ slotVal k pr.1 :=
                      ⟨κ_k pr.1, by rw [← (hk_decomp pr.1 hpp.1).1, mul_comm]⟩
                    exact dvd_trans (dvd_pow (n := m) hd_y1 (by omega)) hy1_k1
                  have hd_dvd_k2 : d_y pr ∣ slotVal k pr.2 := by
                    have hd_y2 : d_y pr ∣ y_k pr.2 := ⟨w2_y pr, hds.2.2.2.1.symm⟩
                    have hy2_k2 : (y_k pr.2) ^ m ∣ slotVal k pr.2 :=
                      ⟨κ_k pr.2, by rw [← (hk_decomp pr.2 hpp.2.1).1, mul_comm]⟩
                    exact dvd_trans (dvd_pow (n := m) hd_y2 (by omega)) hy2_k2
                  have hd_dvd_Δ : d_y pr ∣ Δ_i := by
                    have hni1_pr : slotVal i pr.1 = ni₁ := congrArg Prod.fst hf.2
                    have hd_z : (d_y pr : ℤ) ∣ ((ni₁ : ℤ) - (ni₂ : ℤ)) := by
                      rw [← hni1_pr, ← hni2_eq pr hf.1 hf.2, hpp.2.2.2.2.1]
                      exact dvd_mul_of_dvd_right
                        (dvd_sub (Int.ofNat_dvd.mpr hd_dvd_k1) (Int.ofNat_dvd.mpr hd_dvd_k2)) _
                    exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd_z)
                  exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                    ⟨Nat.mem_divisors.mpr ⟨hd_dvd_Δ, by omega⟩,
                     Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpp.1,
                       Finset.mem_Icc.mpr ⟨hds.2.2.2.2.1, Nat.le_floor hds.2.2.2.2.2.2.2.1⟩⟩⟩)
                · intro pr₁ hp₁ pr₂ hp₂ heq
                  simp only [Prod.mk.injEq] at heq
                  have hf₁ := Finset.mem_filter.mp hp₁
                  have hf₂ := Finset.mem_filter.mp hp₂
                  have hf_q₁ := (Finset.mem_filter.mp hf₁.1).1
                  have hf_q₂ := (Finset.mem_filter.mp hf₂.1).1
                  have hpp₁ := hoff_props pr₁ hf_q₁
                  have hpp₂ := hoff_props pr₂ hf_q₂
                  have hds₁ := hd_shell_props pr₁ hf₁.1
                  have hds₂ := hd_shell_props pr₂ hf₂.1
                  have hi1_eq : slotVal i pr₁.1 = slotVal i pr₂.1 :=
                    (congrArg Prod.fst hf₁.2).trans (congrArg Prod.fst hf₂.2).symm
                  have hk1_eq : slotVal k pr₁.1 = slotVal k pr₂.1 := by
                    rw [← (hk_decomp pr₁.1 hpp₁.1).1, ← (hk_decomp pr₂.1 hpp₂.1).1,
                        ← hds₁.2.2.1, ← hds₂.2.2.1, heq.1, heq.2.1, heq.2.2]
                  have hu1_eq : pr₁.1 = pr₂.1 :=
                    hstr.2.2.2.2.2.2.2.2.2 i hi3 k hk3 hik pr₁.1 hpp₁.1 pr₂.1 hpp₂.1 hi1_eq hk1_eq
                  have hi2_eq : slotVal i pr₁.2 = slotVal i pr₂.2 :=
                    (hni2_eq pr₁ hf₁.1 hf₁.2).trans (hni2_eq pr₂ hf₂.1 hf₂.2).symm
                  have hj2_eq : slotVal j pr₁.2 = slotVal j pr₂.2 := by
                    have hj1 : slotVal j pr₁.2 = slotVal j pr₁.1 :=
                      (congrArg Prod.snd (Finset.mem_filter.mp hf_q₁).2.2).symm
                    have hj2 : slotVal j pr₂.2 = slotVal j pr₂.1 :=
                      (congrArg Prod.snd (Finset.mem_filter.mp hf_q₂).2.2).symm
                    rw [hj1, hj2, hu1_eq]
                  have hu2_eq : pr₁.2 = pr₂.2 :=
                    hstr.2.2.2.2.2.2.2.2.2 i hi3 j hj3 hij pr₁.2 hpp₁.2.1 pr₂.2 hpp₂.2.1 hi2_eq hj2_eq
                  exact Prod.ext hu1_eq hu2_eq
              have hdiv_Δ : (Δ_i.divisors.card : ℝ) ≤ M1 := hdiv1_bd Δ_i hΔ_bounds.1 hΔ_bounds.2
              have hWMax_le : ((Finset.Icc 1 WMax).card : ℝ) ≤ 4194304 * B_k / two_δ := by
                rw [Nat.card_Icc]
                by_cases hW0 : WMax = 0
                · rw [hW0]; simp; positivity
                · have : WMax + 1 - 1 = WMax := by omega
                  rw [this]
                  exact Nat.floor_le (by positivity)
              calc (F_ix.card : ℝ)
                  ≤ ((Δ_i.divisors ×ˢ T.image κ_k ×ˢ Finset.Icc 1 WMax).card : ℝ) := by exact_mod_cast hinj_mC
                _ = (Δ_i.divisors.card : ℝ) * (((T.image κ_k).card : ℝ) * ((Finset.Icc 1 WMax).card : ℝ)) := by
                    simp only [Finset.card_product, Nat.cast_mul]
                _ ≤ M1 * ((256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k)) * (4194304 * B_k / two_δ)) :=
                    mul_le_mul hdiv_Δ
                      (mul_le_mul hκk_img_bd hWMax_le (Nat.cast_nonneg _) (by positivity))
                      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (zero_le_one.trans hM1_ge1)
                _ = _ := by ring
            have hrpow4 : (Y : ℝ) ^ (2 * η') * (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (4 * η') := by
              rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
            rw [Finset.card_eq_sum_card_fiberwise hmaps_mC, Nat.cast_sum]
            calc _ ≤ ∑ _ix ∈ mCBase, (M1 * (256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k)) * (4194304 * B_k / two_δ)) :=
                  Finset.sum_le_sum hfib_mC
              _ = (mCBase.card : ℝ) * _ := by simp only [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * v (vIdx i) * M_ip) *
                  (M1 * (256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx k) / M_k)) * (4194304 * B_k / two_δ)) :=
                  mul_le_mul_of_nonneg_right hmCBase_card (by positivity)
              _ = ((2 ^ 45 : ℝ) * C_rad ^ 3 * C_div1) *
                  ((Y : ℝ) ^ (2 * η') * (Y : ℝ) ^ η' * (Y : ℝ) ^ η') * W_C / two_δ := by
                  dsimp [M1, W_C]; ring
              _ = c_term := by dsimp [c_term, K_C]; rw [hrpow4]
          -- Apply `min_add_tradeoff`!
          have hprod_ac : 2 * a1_term * c_term =
              2 * (K_A * K_C) * (Y : ℝ) ^ (10 * η') * W_A * W_C := by
            have hrpow10 : (Y : ℝ) ^ (6 * η') * (Y : ℝ) ^ (4 * η') = (Y : ℝ) ^ (10 * η') := by
              rw [← Real.rpow_add hY_pos]; congr 1; ring
            dsimp [a1_term, c_term]
            have h1 : 2 * (K_A * (Y : ℝ) ^ (6 * η') * W_A * two_δ) *
                (K_C * (Y : ℝ) ^ (4 * η') * W_C / two_δ) =
                2 * (K_A * K_C) * ((Y : ℝ) ^ (6 * η') * (Y : ℝ) ^ (4 * η')) * W_A * W_C *
                (two_δ / two_δ) := by ring
            rw [h1, div_self htwo_δ_pos.ne', mul_one, hrpow10]
          have htr := min_add_tradeoff (Nat.cast_nonneg _) (by dsimp [a1_term]; positivity)
            (by dsimp [a2_term]; positivity) (by dsimp [c_term]; positivity) hMethodA hMethodC
          rwa [hprod_ac] at htr
        -- Sum over `Shells` (`(Shells.card : ℝ) ≤ C_log * Y^η'`)
        let S_1 : ℝ := (C_log * (Y : ℝ) ^ η') * (2 * (K_A * (Y : ℝ) ^ (6 * η') * W_A * (B_k ^ (2 : ℕ) / S_q)))
        let S_2 : ℝ := (C_log * (Y : ℝ) ^ η') * Real.sqrt (2 * (K_A * K_C) * (Y : ℝ) ^ (10 * η') * W_A * W_C)
        have hOff_sum_ac : (Off_q.card : ℝ) ≤ S_1 + S_2 := by
          rw [Finset.card_eq_sum_card_fiberwise hmaps_δ, Nat.cast_sum]
          have hsh_card : (Shells.card : ℝ) ≤ C_log * (Y : ℝ) ^ η' := by
            dsimp [Shells]; rw [Finset.card_range]; exact hlog_bd
          let shTerm : ℝ :=
            2 * (K_A * (Y : ℝ) ^ (6 * η') * W_A * (B_k ^ (2 : ℕ) / S_q)) +
            Real.sqrt (2 * (K_A * K_C) * (Y : ℝ) ^ (10 * η') * W_A * W_C)
          calc _ ≤ ∑ _δ ∈ Shells, shTerm := Finset.sum_le_sum hshell_bd
            _ = (Shells.card : ℝ) * shTerm := by simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C_log * (Y : ℝ) ^ η') * shTerm :=
                mul_le_mul_of_nonneg_right hsh_card (by dsimp [shTerm]; positivity)
            _ = S_1 + S_2 := by dsimp [S_1, S_2, shTerm]; ring
        have hrpow1080 : ((Y : ℝ) ^ (18 * η')) ^ (60 : ℕ) = (Y : ℝ) ^ (1080 * η') := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ (18 * η')) 60, ← Real.rpow_mul hY_pos.le]; congr 1; ring
        -- Either `S_2 ≤ S_1` (`Off_q.card ≤ 2 * S_1`, giving `(qb1, 0)`) or `S_1 < S_2` (`Off_q.card ≤ 2 * S_2`, giving `(qb2, 0)`)!
        by_cases hS_cmp : S_2 ≤ S_1
        · -- Branch 1 (`(qb1, 0)`): `(v dIdx)^2 ≤ 4 * GSet.card * S_1`
          refine ⟨(qb1, 0), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have hrp12 := eval_addRp init12 hv_pos hi3 pMults hpMults_props.2.2.1 (-60) hi12_len
          have hm_len : (addMaskTerms (addRp init12 (-60)) i qMask (-60) 60).length = numVars := by
            rw [length_addMaskTerms]; exact hrp12.1
          have hmku := eval_addMkU (m := m) _ hv_pos hk3 ek hle6_ek 120 (-120) hm_len
          refine ⟨hmku.1, ?_⟩
          change evalCoeffs qb1 v 0 ≤ E_big * (Y : ℝ) ^ (0 : Int)
          dsimp only [qb1]
          rw [hmku.2, evalCoeffs_addMaskTerms _ hv_pos hi3 qMask (-60) 60 hrp12.1,
              hrp12.2, hi12_ev]
          simp only [zpow120_eq, zpow_neg120_eq, zpow_neg60_eq, zpow60_eq, zpow_zero, mul_one]
          let den_ac1 : ℝ := R_ip * v (vIdx j) * M_q * (v (vIdx k)) ^ (2 : ℕ) * (M_k ^ (2 : ℕ))⁻¹ * B_k ^ (2 : ℕ) * S_q⁻¹
          have hden1_pos : 0 < den_ac1 := by dsimp [den_ac1]; positivity
          have hquot : (v dIdx) ^ (2 : ℕ) * den_ac1⁻¹ ≤ K_big * (Y : ℝ) ^ (18 * η') := by
            rw [← div_eq_mul_inv, div_le_iff₀ hden1_pos]
            have hoff_le : (Off_q.card : ℝ) ≤ 2 * S_1 := by linarith
            have hrpow9 : (Y : ℝ) ^ (2 * η') * (Y : ℝ) ^ η' * (Y : ℝ) ^ (6 * η') = (Y : ℝ) ^ (9 * η') := by
              rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
            have hc_le : (2 ^ 92 : ℝ) * C_rad ^ 5 * C_crt * C_div1 ^ 2 * C_log ≤ K_big := by
              dsimp [K_big]
              have : C_rad ^ 5 ≤ C_rad ^ 10 := pow_le_pow_right₀ hC_rad1 (by decide)
              have : C_div1 ^ 2 ≤ C_div1 ^ 4 := pow_le_pow_right₀ hC_div1_1 (by decide)
              have : C_log ≤ C_log ^ 2 := le_self_pow₀ hC_log1 (by decide)
              have hprod_ge : C_rad ^ 5 * C_crt * C_div1 ^ 2 * C_log ≤
                  C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2 :=
                mul_le_mul
                  (mul_le_mul
                    (mul_le_mul_of_nonneg_right ‹C_rad ^ 5 ≤ C_rad ^ 10› (by positivity))
                    ‹C_div1 ^ 2 ≤ C_div1 ^ 4› (by positivity) (by positivity))
                  ‹C_log ≤ C_log ^ 2› (by positivity) (by positivity)
              have h92 : (2 ^ 92 : ℝ) ≤ (2 ^ 180 : ℝ) := by norm_num
              calc (2 ^ 92 : ℝ) * C_rad ^ 5 * C_crt * C_div1 ^ 2 * C_log
                  = (2 ^ 92 : ℝ) * (C_rad ^ 5 * C_crt * C_div1 ^ 2 * C_log) := by ring
                _ ≤ (2 ^ 180 : ℝ) * (C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2) :=
                    mul_le_mul h92 hprod_ge (by positivity) (by norm_num)
                _ = (2 ^ 180 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2 := by ring
            calc (v dIdx) ^ (2 : ℕ)
                ≤ 2 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) * (2 * S_1) :=
                  hT_sq_off.trans (mul_le_mul (mul_le_mul_of_nonneg_left hG_card (by norm_num))
                    hoff_le (Nat.cast_nonneg _) (by positivity))
              _ = ((2 ^ 92 : ℝ) * C_rad ^ 5 * C_crt * C_div1 ^ 2 * C_log) *
                  ((Y : ℝ) ^ (2 * η') * (Y : ℝ) ^ η' * (Y : ℝ) ^ (6 * η')) * den_ac1 := by
                  dsimp [S_1, K_A, W_A, den_ac1]; simp only [div_eq_mul_inv, mul_pow]; ring
              _ ≤ K_big * (Y : ℝ) ^ (18 * η') * den_ac1 := by
                  rw [hrpow9]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hc_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
                      (by positivity) (by positivity)) hden1_pos.le
          refine le_trans (b := ((v dIdx) ^ (2 : ℕ) * den_ac1⁻¹) ^ (60 : ℕ)) (le_of_eq ?_) ?_
          · dsimp [den_ac1, R_ip, M_k, B_k, M_q, S_q, M_ip]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
          calc ((v dIdx) ^ (2 : ℕ) * den_ac1⁻¹) ^ (60 : ℕ)
              ≤ (K_big * (Y : ℝ) ^ (18 * η')) ^ (60 : ℕ) := pow_le_pow_left₀ (by positivity) hquot 60
            _ = E_big := by dsimp [E_big]; rw [mul_pow, hrpow1080]
        · -- Branch 2 (`(qb2, 0)`): `S_1 < S_2`, so `(v dIdx)^4 ≤ (4 * GSet.card * S_2)^2`!
          refine ⟨(qb2, 0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          have hqb2_i := eval_addPMults60 init24 hv_pos hi3 pMults hpMults_props.2.2.1 hi24_len
          have hm_len : (addMaskTerms qb2Init i qMask (-60) 0).length = numVars := by
            rw [length_addMaskTerms]; exact hqb2_i.1
          have hmku := eval_addMkU (m := m) _ hv_pos hk3 ek hle6_ek 180 (-60) hm_len
          refine ⟨hmku.1, ?_⟩
          change evalCoeffs qb2 v 0 ≤ E_big * (Y : ℝ) ^ (0 : Int)
          dsimp only [qb2, qb2Init]
          rw [hmku.2, evalCoeffs_addMaskTerms _ hv_pos hi3 qMask (-60) 0 hqb2_i.1,
              hqb2_i.2, hi24_ev]
          simp only [zpow180_eq, zpow_neg60_eq, zpow_zero, mul_one]
          let den_ac2 : ℝ := (v (vIdx i)) ^ (3 : ℕ) * M_ip⁻¹ * (v (vIdx j)) ^ (2 : ℕ) *
            M_q * (v (vIdx k)) ^ (3 : ℕ) * (M_k ^ (3 : ℕ))⁻¹ * B_k
          have hden2_pos : 0 < den_ac2 := by dsimp [den_ac2]; positivity
          have hquot : (v dIdx) ^ (4 : ℕ) * den_ac2⁻¹ ≤ K_big * (Y : ℝ) ^ (18 * η') := by
            rw [← div_eq_mul_inv, div_le_iff₀ hden2_pos]
            have hoff_le : (Off_q.card : ℝ) ≤ 2 * S_2 := by linarith
            have hvd_sq2 : (v dIdx) ^ (2 : ℕ) ≤ 4 * (GSet.card : ℝ) * S_2 := by
              calc (v dIdx) ^ (2 : ℕ) ≤ 2 * (GSet.card : ℝ) * (2 * S_2) :=
                    hT_sq_off.trans (mul_le_mul_of_nonneg_left hoff_le
                      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
                _ = 4 * (GSet.card : ℝ) * S_2 := by ring
            have hvd_pow4 : (v dIdx) ^ (4 : ℕ) ≤
                (4 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) * S_2) ^ (2 : ℕ) := by
              have h1 : (v dIdx) ^ (2 : ℕ) ≤
                  4 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) * S_2 :=
                hvd_sq2.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hG_card (by norm_num)) (by dsimp [S_2]; positivity))
              calc (v dIdx) ^ (4 : ℕ) = ((v dIdx) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
                _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
            have hS2_sq : S_2 ^ (2 : ℕ) =
                C_log ^ 2 * ((Y : ℝ) ^ η') ^ (2 : ℕ) * (2 * (K_A * K_C) * (Y : ℝ) ^ (10 * η') * W_A * W_C) := by
              dsimp [S_2]
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hrpow16 : ((Y : ℝ) ^ (2 * η')) ^ (2 : ℕ) * ((Y : ℝ) ^ η') ^ (2 : ℕ) * (Y : ℝ) ^ (10 * η') =
                (Y : ℝ) ^ (16 * η') := by
              rw [← Real.rpow_natCast ((Y : ℝ) ^ (2 * η')) 2, ← Real.rpow_mul hY_pos.le,
                  ← Real.rpow_natCast ((Y : ℝ) ^ η') 2, ← Real.rpow_mul hY_pos.le,
                  ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
            have halg_den : R_ip ^ (2 : ℕ) * (v (vIdx j)) ^ (2 : ℕ) * W_A * W_C = den_ac2 := by
              dsimp [R_ip, W_A, W_C, den_ac2]
              simp only [div_eq_mul_inv]
              have hMip_cancel : M_ip⁻¹ ^ (2 : ℕ) * M_ip = M_ip⁻¹ := by
                rw [sq, mul_assoc, inv_mul_cancel₀ hMip_pos.ne', mul_one]
              have hMk3 : M_k⁻¹ ^ (2 : ℕ) * M_k⁻¹ = (M_k ^ (3 : ℕ))⁻¹ := by
                rw [← inv_pow]; ring
              calc (v (vIdx i) * M_ip⁻¹) ^ (2 : ℕ) * (v (vIdx j)) ^ (2 : ℕ) *
                    (M_q * (v (vIdx k) * M_k⁻¹) ^ (2 : ℕ)) * (v (vIdx i) * M_ip * (v (vIdx k) * M_k⁻¹) * B_k)
                  = (v (vIdx i)) ^ (3 : ℕ) * (M_ip⁻¹ ^ (2 : ℕ) * M_ip) * (v (vIdx j)) ^ (2 : ℕ) *
                    M_q * (v (vIdx k)) ^ (3 : ℕ) * (M_k⁻¹ ^ (2 : ℕ) * M_k⁻¹) * B_k := by ring
                _ = (v (vIdx i)) ^ (3 : ℕ) * M_ip⁻¹ * (v (vIdx j)) ^ (2 : ℕ) *
                    M_q * (v (vIdx k)) ^ (3 : ℕ) * (M_k ^ (3 : ℕ))⁻¹ * B_k := by
                    rw [hMip_cancel, hMk3]
            calc (v dIdx) ^ (4 : ℕ)
                ≤ 16 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) ^ (2 : ℕ) * S_2 ^ (2 : ℕ) := by
                  linarith [hvd_pow4, show (4 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) * S_2) ^ (2 : ℕ) =
                    16 * ((2 ^ 15 : ℝ) * C_rad ^ 2 * (Y : ℝ) ^ (2 * η') * R_ip * v (vIdx j)) ^ (2 : ℕ) * S_2 ^ (2 : ℕ) by ring]
              _ = ((2 ^ 154 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 3 * C_log ^ 2) *
                  (((Y : ℝ) ^ (2 * η')) ^ (2 : ℕ) * ((Y : ℝ) ^ η') ^ (2 : ℕ) * (Y : ℝ) ^ (10 * η')) *
                  (R_ip ^ (2 : ℕ) * (v (vIdx j)) ^ (2 : ℕ) * W_A * W_C) := by
                  rw [hS2_sq]; dsimp [K_A, K_C]; ring
              _ = ((2 ^ 154 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 3 * C_log ^ 2) *
                  (Y : ℝ) ^ (16 * η') * den_ac2 := by rw [hrpow16, halg_den]
              _ ≤ K_big * (Y : ℝ) ^ (18 * η') * den_ac2 := by
                  have hc_le : (2 ^ 154 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 3 * C_log ^ 2 ≤ K_big := by
                    dsimp [K_big]
                    have hd_le : C_div1 ^ 3 ≤ C_div1 ^ 4 := pow_le_pow_right₀ hC_div1_1 (by decide)
                    have h154 : (2 ^ 154 : ℝ) ≤ (2 ^ 180 : ℝ) := by norm_num
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul
                        (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right h154 (by positivity)) (by positivity))
                        hd_le (by positivity) (by positivity))
                      (by positivity)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hc_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
                      (by positivity) (by positivity)) hden2_pos.le
          refine le_trans (b := ((v dIdx) ^ (4 : ℕ) * den_ac2⁻¹) ^ (60 : ℕ)) (le_of_eq ?_) ?_
          · dsimp [den_ac2, M_k, B_k, M_q, M_ip]; simp only [mul_inv, inv_inv, mul_pow]; ring
          calc ((v dIdx) ^ (4 : ℕ) * den_ac2⁻¹) ^ (60 : ℕ)
              ≤ (K_big * (Y : ℝ) ^ (18 * η')) ^ (60 : ℕ) := pow_le_pow_left₀ (by positivity) hquot 60
            _ = E_big := by dsimp [E_big]; rw [mul_pow, hrpow1080]

/-! ## 3. Master Disjunction Soundness (`splitBranches60_sound`) -/

/-- Master soundness theorem for all four elementary disjunction families in `splitBranches60`. -/
theorem splitBranches60_sound {η : ℝ} (hη : 0 < η) :
    ∃ K_split : ℝ, 1 ≤ K_split ∧ ∀ (Y : ℕ), 1 ≤ Y → ∀ c ∈ cellGrid Y,
      (cellTriples Y c).Nonempty →
      ∀ (sp : SplitSpec) (brs : List LinRow),
        splitBranches60 sp = some brs →
        ∃ b ∈ brs, RowHolds Y (K_split * (Y : ℝ) ^ (1200 * η)) (cellVec Y c) b := by
  let η' : ℝ := η / 10
  have hη' : 0 < η' := by dsimp [η']; positivity
  have hη'6 : 0 < η' / 6 := by positivity
  rcases card_rad_le_bound hη' with ⟨C_rad, hC_rad1, hrad_bd⟩
  rcases pow_omega_le_rpow 12 (by decide) hη' with ⟨C_crt₀, hC_crt₀_pos, hcrt₀_bd⟩
  rcases card_divisors_le_rpow hη' with ⟨C_div1₀, hC_div1₀_pos, hdiv1₀_bd⟩
  rcases card_divisors_le_rpow hη'6 with ⟨C_div6₀, hC_div6₀_pos, hdiv6₀_bd⟩
  rcases log2_add_two_pow_le_rpow 1 hη' with ⟨C_log₀, hC_log₀_pos, hlog₀_bd⟩
  let C_crt : ℝ := max 1 C_crt₀
  let C_div1 : ℝ := max 1 C_div1₀
  let C_div6 : ℝ := max 1 C_div6₀
  let C_log : ℝ := max 1 C_log₀
  have hC_crt1 : 1 ≤ C_crt := le_max_left 1 _
  have hC_div1_1 : 1 ≤ C_div1 := le_max_left 1 _
  have hC_div6_1 : 1 ≤ C_div6 := le_max_left 1 _
  have hC_log1 : 1 ≤ C_log := le_max_left 1 _
  have hC_rad_pos : 0 < C_rad := zero_lt_one.trans_le hC_rad1
  have hC_crt_pos : 0 < C_crt := zero_lt_one.trans_le hC_crt1
  have hC_div1_pos : 0 < C_div1 := zero_lt_one.trans_le hC_div1_1
  have hC_div6_pos : 0 < C_div6 := zero_lt_one.trans_le hC_div6_1
  have hC_log_pos : 0 < C_log := zero_lt_one.trans_le hC_log1
  let K_gon : ℝ := ((2 ^ 96 : ℝ) * C_rad ^ 3) ^ 60
  let K_cl : ℝ := ((2 ^ 100 : ℝ) * C_rad ^ 3 * C_crt) ^ 60
  let K_dc : ℝ := ((2 ^ 200 : ℝ) * C_rad ^ 3 * C_crt * C_div6) ^ 60
  let K_qc : ℝ := ((2 ^ 180 : ℝ) * C_rad ^ 10 * C_crt * C_div1 ^ 4 * C_log ^ 2) ^ 60
  let K_split : ℝ := max (max K_gon K_cl) (max K_dc K_qc)
  have hK_gon1 : 1 ≤ K_gon := by
    dsimp [K_gon]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC_rad1))
  have hK_split1 : 1 ≤ K_split :=
    hK_gon1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨K_split, hK_split1, fun Y hY c hc hne sp brs hsp => ?_⟩
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hcrt_bd : ∀ Q : ℕ, 1 ≤ Q → ((12 ^ Q.primeFactors.card : ℕ) : ℝ) ≤ C_crt * (Q : ℝ) ^ η' :=
    fun Q hQ => (hcrt₀_bd Q hQ).trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
  have hdiv1_bd : ∀ D : ℕ, 1 ≤ D → D ≤ Y → (D.divisors.card : ℝ) ≤ C_div1 * (Y : ℝ) ^ η' := by
    intro D hD1 hDY
    exact (hdiv1₀_bd D hD1).trans (mul_le_mul (le_max_right 1 _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hDY) hη'.le) (by positivity) (by positivity))
  have hdiv6_bd : ∀ D : ℕ, 1 ≤ D → D ≤ Y ^ 6 → (D.divisors.card : ℝ) ≤ C_div6 * (Y : ℝ) ^ η' := by
    intro D hD1 hDY6
    have hr6 : (((Y ^ 6 : ℕ) : ℝ) ^ (η' / 6)) = (Y : ℝ) ^ η' := by
      push_cast; rw [← Real.rpow_natCast (Y : ℝ) 6, ← Real.rpow_mul hY_pos.le]; congr 1; ring
    calc (D.divisors.card : ℝ) ≤ C_div6₀ * (D : ℝ) ^ (η' / 6) := hdiv6₀_bd D hD1
      _ ≤ C_div6 * ((Y ^ 6 : ℕ) : ℝ) ^ (η' / 6) :=
          mul_le_mul (le_max_right 1 _)
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hDY6) hη'6.le)
            (by positivity) (by positivity)
      _ = C_div6 * (Y : ℝ) ^ η' := by rw [hr6]
  have hlog_bd : ((Nat.log 2 Y + 2 : ℕ) : ℝ) ≤ C_log * (Y : ℝ) ^ η' := by
    have h1 := hlog₀_bd Y hY; simp only [pow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
  cases sp with
  | gon ma mb mc =>
    obtain ⟨b, hb_in, hb_h⟩ := gon_sound hY hc hne hη' hC_rad1 hrad_bd hsp
    have hle_E : K_gon * (Y : ℝ) ^ (180 * η') ≤ K_split * (Y : ℝ) ^ (1200 * η) :=
      mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hY1 (by dsimp [η']; linarith)) (by positivity) (by positivity)
    exact ⟨b, hb_in, hb_h.mono_E hle_E hY⟩
  | cl tau k e1 e2 jMask =>
    obtain ⟨b, hb_in, hb_h⟩ := cl_sound hY hc hne hη' hC_rad1 hC_crt1 hrad_bd hcrt_bd hsp
    have hle_E : K_cl * (Y : ℝ) ^ (240 * η') ≤ K_split * (Y : ℝ) ^ (1200 * η) :=
      mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hY1 (by dsimp [η']; linarith)) (by positivity) (by positivity)
    exact ⟨b, hb_in, hb_h.mono_E hle_E hY⟩
  | diffcl tau h ell e1 e2 jMask =>
    obtain ⟨b, hb_in, hb_h⟩ := diffcl_sound hY hc hne hη' hC_rad1 hC_crt1 hC_div6_1 hrad_bd hcrt_bd hdiv6_bd hsp
    have hle_E : K_dc * (Y : ℝ) ^ (300 * η') ≤ K_split * (Y : ℝ) ^ (1200 * η) :=
      mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_le hY1 (by dsimp [η']; linarith)) (by positivity) (by positivity)
    exact ⟨b, hb_in, hb_h.mono_E hle_E hY⟩
  | qcoll isAc i j k p qMask m ek =>
    obtain ⟨b, hb_in, hb_h⟩ := qcoll_sound hY hc hne hη' hC_rad1 hC_crt1 hC_div1_1 hC_log1
      hrad_bd hcrt_bd hdiv1_bd hlog_bd hsp
    have hle_E : K_qc * (Y : ℝ) ^ (1080 * η') ≤ K_split * (Y : ℝ) ^ (1200 * η) :=
      mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_le hY1 (by dsimp [η']; linarith)) (by positivity) (by positivity)
    exact ⟨b, hb_in, hb_h.mono_E hle_E hY⟩

end AbcElem916