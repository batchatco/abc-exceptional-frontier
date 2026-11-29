module

public import AbcElem916.CertSpec
public import AbcElem916.Basic
public import AbcElem916.AdditiveEnergy
public import AbcElem916.Lattice2D
public import AbcElem916.Anatomy
public import AbcElem916.DisjunctionHelpers

/-!
# Soundness of the Three Lattice Disjunction Families (`AbcElem916.SplitLattice`)

Proves multiplicative `RowHolds` soundness on every non-empty cell `cellTriples Y c` for:
1. `gon_sound`: Proposition 3.3 (`SplitSpec.gon`);
2. `cl_sound`: Theorem 3.3 (`SplitSpec.cl`, homogeneous `stCL`);
3. `diffcl_sound`: Theorem 3.4 (`SplitSpec.diffcl`, inhomogeneous `diffCL`, both 2-way and 3-way).
-/

@[expose] public section

namespace AbcElem916

open Finset

set_option exponentiation.threshold 512

/-! ## 1. Reusable Integer Progression & Power-Literal Helpers -/

lemma zpow60_eq (x : ℝ) : x ^ (60 : Int) = x ^ (60 : ℕ) :=
  zpow_ofNat x 60

lemma zpow_neg60_eq (x : ℝ) : x ^ (-60 : Int) = (x⁻¹) ^ (60 : ℕ) := by
  change x ^ (-((60 : ℕ) : Int)) = _
  rw [zpow_neg, zpow_natCast, inv_pow]

lemma zpow30_eq (x : ℝ) : x ^ (30 : Int) = x ^ (30 : ℕ) :=
  zpow_ofNat x 30

lemma zpow_neg30_eq (x : ℝ) : x ^ (-30 : Int) = (x⁻¹) ^ (30 : ℕ) := by
  change x ^ (-((30 : ℕ) : Int)) = _
  rw [zpow_neg, zpow_natCast, inv_pow]

lemma slotVal_ne_zero {Y : ℕ} {c : CellIdx} {u : ℕ × ℕ × ℕ}
    (hu : u ∈ cellTriples Y c) {l : ℕ} (hl : l < 3) : slotVal l u ≠ 0 := by
  have h := (slot_dyadic_bounds hu hl).1
  omega

lemma int_dvd_of_coprime_mul {Q a : ℕ} {z : ℤ} (hcop : Nat.Coprime a Q)
    (hdvd : (Q : ℤ) ∣ (a : ℤ) * z) : (Q : ℤ) ∣ z := by
  have h1 : Q ∣ ((a : ℤ) * z).natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd)
  rw [Int.natAbs_mul, show ((a : ℤ)).natAbs = a from rfl] at h1
  exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left h1))

private lemma cast_le_abs_of_dvd_ne_zero {Q : ℕ} {z : ℤ} (hz : z ≠ 0) (hdvd : (Q : ℤ) ∣ z) :
    (Q : ℝ) ≤ |(z : ℝ)| := by
  rcases hdvd with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := fun hk => hz (by rw [hk, mul_zero])
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk_cases : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hk_cases with h | h
    · have hr : (k : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr h
      push_cast at hr
      rw [abs_of_neg (by linarith)]; linarith
    · have hr : ((1 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr h
      push_cast at hr
      rw [abs_of_nonneg (by linarith)]; exact hr
  rw [Int.cast_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg Q) hk1

lemma zpow120_eq (x : ℝ) : x ^ (120 : Int) = (x ^ (2 : ℕ)) ^ (60 : ℕ) := by
  rw [zpow_ofNat x 120, ← pow_mul]

lemma zpow_neg120_eq (x : ℝ) : x ^ (-120 : Int) = ((x ^ (2 : ℕ))⁻¹) ^ (60 : ℕ) := by
  change x ^ (-((120 : ℕ) : Int)) = _
  rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul]

lemma zpow180_eq (x : ℝ) : x ^ (180 : Int) = (x ^ (3 : ℕ)) ^ (60 : ℕ) := by
  rw [zpow_ofNat x 180, ← pow_mul]

lemma zpow_neg180_eq (x : ℝ) : x ^ (-180 : Int) = ((x ^ (3 : ℕ))⁻¹) ^ (60 : ℕ) := by
  change x ^ (-((180 : ℕ) : Int)) = _
  rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul]

lemma zpow240_eq (x : ℝ) : x ^ (240 : Int) = (x ^ (4 : ℕ)) ^ (60 : ℕ) := by
  rw [zpow_ofNat x 240, ← pow_mul]

/-- Number of nonzero multiples of `Q ≥ 1` in `[-W, W]` is at most `2 * W / Q` (with zero `+ 1`). -/
lemma card_nonzero_mul_le {Q : ℕ} (hQ : 1 ≤ Q) {W : ℝ} (hW : 0 ≤ W)
    (S : Finset ℤ) (hS : ∀ z ∈ S, z ≠ 0 ∧ (Q : ℤ) ∣ z ∧ |(z : ℝ)| ≤ W) :
    (S.card : ℝ) ≤ 2 * W / (Q : ℝ) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let B : ℤ := ⌊W / (Q : ℝ)⌋
  have hB_nn : 0 ≤ B := Int.le_floor.mpr (by simp; positivity)
  let T_int : Finset ℤ := (Finset.Icc (-B) B).erase 0
  have hinj : S.card ≤ T_int.card := by
    refine Finset.card_le_card_of_injOn (fun z => z / (Q : ℤ)) ?_ ?_
    · intro z hz
      obtain ⟨hne, hdvd, habs⟩ := hS z hz
      have hmul : (z / (Q : ℤ)) * (Q : ℤ) = z := Int.ediv_mul_cancel hdvd
      have hkne : z / (Q : ℤ) ≠ 0 := by
        intro hk0; rw [hk0, zero_mul] at hmul; exact hne hmul.symm
      have hk_abs : |((z / (Q : ℤ) : ℤ) : ℝ)| ≤ W / (Q : ℝ) := by
        rw [le_div_iff₀ hQ_pos, ← abs_of_pos hQ_pos, ← abs_mul]
        have hm_r : ((z / (Q : ℤ) : ℤ) : ℝ) * (Q : ℝ) = (z : ℝ) := by exact_mod_cast hmul
        rwa [hm_r]
      have hb1 := abs_le.mp hk_abs
      have hlo : -B ≤ z / (Q : ℤ) := by
        have : -(z / (Q : ℤ)) ≤ B := Int.le_floor.mpr (by push_cast; linarith)
        omega
      have hhi : z / (Q : ℤ) ≤ B := Int.le_floor.mpr hb1.2
      exact Finset.mem_erase.mpr ⟨hkne, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hm₁ := Int.ediv_mul_cancel (hS z₁ hz₁).2.1
      have hm₂ := Int.ediv_mul_cancel (hS z₂ hz₂).2.1
      rw [← hm₁, ← hm₂, heq]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-B) B := Finset.mem_Icc.mpr ⟨by omega, hB_nn⟩
  have hT_card : T_int.card = (2 * B).toNat := by
    dsimp [T_int]
    rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
    omega
  have hcast : ((2 * B).toNat : ℝ) = (2 : ℝ) * (B : ℝ) := by
    have : 0 ≤ 2 * B := by omega
    have hc : (((2 * B).toNat : ℕ) : ℤ) = 2 * B := Int.toNat_of_nonneg this
    exact_mod_cast hc
  have hB_le : (B : ℝ) ≤ W / (Q : ℝ) := Int.floor_le _
  calc (S.card : ℝ) ≤ (T_int.card : ℝ) := by exact_mod_cast hinj
    _ = 2 * (B : ℝ) := by rw [hT_card, hcast]
    _ ≤ 2 * (W / (Q : ℝ)) := by linarith
    _ = 2 * W / (Q : ℝ) := by ring

/-- An arithmetic progression mod `Q ≥ 1` inside `[c_mid - R, c_mid + R]` has `≤ 1 + 2 * R / Q` points. -/
lemma card_ap_interval_le {Q : ℕ} (hQ : 1 ≤ Q) {c_mid R : ℝ} (hR : 0 ≤ R)
    (S : Finset ℤ)
    (hmod : ∀ z₁ ∈ S, ∀ z₂ ∈ S, (Q : ℤ) ∣ (z₁ - z₂))
    (hbd : ∀ z ∈ S, |(z : ℝ) - c_mid| ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / (Q : ℝ) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  by_cases hne : S.Nonempty
  · let z₀ := S.min' hne
    have hz₀_in : z₀ ∈ S := Finset.min'_mem S hne
    let B : ℤ := ⌊2 * R / (Q : ℝ)⌋
    have hB_nn : 0 ≤ B := Int.le_floor.mpr (by simp; positivity)
    have hinj : S.card ≤ (Finset.Icc (0 : ℤ) B).card := by
      refine Finset.card_le_card_of_injOn (fun z => (z - z₀) / (Q : ℤ)) ?_ ?_
      · intro z hz
        have hge : z₀ ≤ z := Finset.min'_le S z hz
        have hdvd := hmod z hz z₀ hz₀_in
        have hmul := Int.ediv_mul_cancel hdvd
        have hk_nn : 0 ≤ (z - z₀) / (Q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hdiff_r : ((z - z₀ : ℤ) : ℝ) ≤ 2 * R := by
          have h1 := (abs_le.mp (hbd z hz)).2
          have h2 := (abs_le.mp (hbd z₀ hz₀_in)).1
          push_cast; linarith
        have hk_le : (((z - z₀) / (Q : ℤ) : ℤ) : ℝ) ≤ 2 * R / (Q : ℝ) := by
          rw [le_div_iff₀ hQ_pos]
          have hm_r : (((z - z₀) / (Q : ℤ) : ℤ) : ℝ) * (Q : ℝ) = ((z - z₀ : ℤ) : ℝ) := by
            exact_mod_cast hmul
          linarith
        exact Finset.mem_Icc.mpr ⟨hk_nn, Int.le_floor.mpr hk_le⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        dsimp only at heq
        have hm₁ := Int.ediv_mul_cancel (hmod z₁ hz₁ z₀ hz₀_in)
        have hm₂ := Int.ediv_mul_cancel (hmod z₂ hz₂ z₀ hz₀_in)
        have : z₁ - z₀ = z₂ - z₀ := by rw [← hm₁, ← hm₂, heq]
        omega
    have hIcc_card : ((Finset.Icc (0 : ℤ) B).card : ℝ) = (B : ℝ) + 1 := by
      rw [Int.card_Icc, sub_zero]
      have hc : (((B + 1).toNat : ℕ) : ℤ) = B + 1 := Int.toNat_of_nonneg (by omega)
      have hcr : (((B + 1).toNat : ℕ) : ℝ) = ((B + 1 : ℤ) : ℝ) := by exact_mod_cast hc
      rw [hcr]; push_cast; ring
    have hB_le : (B : ℝ) ≤ 2 * R / (Q : ℝ) := Int.floor_le _
    calc (S.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) B).card : ℝ) := by exact_mod_cast hinj
      _ = (B : ℝ) + 1 := hIcc_card
      _ ≤ 1 + 2 * R / (Q : ℝ) := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Natural-number progression count in `[0, H]` with fixed residue mod `Q ≥ 1`. -/
lemma card_nat_ap_le {Q : ℕ} (hQ : 1 ≤ Q) {H : ℝ} (hH : 0 ≤ H) (t : ℤ)
    (S : Finset ℕ)
    (hS : ∀ y ∈ S, (y : ℝ) ≤ H ∧ inCongLat Q t ((y : ℤ), 1)) :
    (S.card : ℝ) ≤ 1 + H / (Q : ℝ) := by
  classical
  let S_z : Finset ℤ := S.image Nat.cast
  have hcard : S_z.card = S.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hbd := card_ap_interval_le hQ (c_mid := H / 2) (R := H / 2) (by positivity) S_z
    (fun z₁ hz₁ z₂ hz₂ => by
      rcases Finset.mem_image.mp hz₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨y₂, hy₂, rfl⟩
      have d1 : (Q : ℤ) ∣ ((y₁ : ℤ) - t * 1) := (hS y₁ hy₁).2
      have d2 : (Q : ℤ) ∣ ((y₂ : ℤ) - t * 1) := (hS y₂ hy₂).2
      have hsub := dvd_sub d1 d2
      simpa [sub_sub_sub_cancel_right] using hsub)
    (fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hy_le := (hS y hy).1
      have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      rw [Int.cast_natCast, abs_le]; constructor <;> linarith)
  have hcard_r : (S_z.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard
  rw [← hcard_r]
  exact hbd.trans_eq (by ring)

/-- Sign relating `slotVal l1 u` and `slotVal l2 u` modulo `slotVal tau u` (`Q ∣ slotVal tau u`). -/
lemma other_slots_congr_sign {Y : ℕ} {c : CellIdx} (hc : c ∈ cellGrid Y)
    {tau l1 l2 : ℕ} (hother : otherLetters tau = some (l1, l2)) :
    ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ u ∈ cellTriples Y c, ∀ Q : ℕ, Q ∣ slotVal tau u →
        (Q : ℤ) ∣ ((slotVal l1 u : ℤ) - sgn * (slotVal l2 u : ℤ)) := by
  have hstr := cell_abc_structure hc
  have hoth := otherLetters_spec hother
  let la := (permSlots c.1).1
  let lb := (permSlots c.1).2.1
  let lc := (permSlots c.1).2.2
  by_cases htau_c : tau = lc
  · refine ⟨-1, Or.inr rfl, fun u hu Q hQdvd => ?_⟩
    have hab : slotVal la u + slotVal lb u = slotVal lc u := (hstr.2.2.2.2.2.2.2.2.1 u hu).1
    have hl1_ab : l1 = la ∨ l1 = lb := by
      rcases hstr.2.2.2.2.2.2.2.1 l1 hoth.2.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (htau_c.trans h.symm) hoth.2.2.2.1
    have hl2_ab : l2 = la ∨ l2 = lb := by
      rcases hstr.2.2.2.2.2.2.2.1 l2 hoth.2.2.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (htau_c.trans h.symm) hoth.2.2.2.2.1
    have hsum_eq : (slotVal l1 u : ℤ) - (-1 : ℤ) * (slotVal l2 u : ℤ) = (slotVal tau u : ℤ) := by
      rw [htau_c]
      rcases hl1_ab with hl1 | hl1 <;> rcases hl2_ab with hl2 | hl2
      · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
      · rw [hl1, hl2]; omega
      · rw [hl1, hl2]; omega
      · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
    rw [hsum_eq]
    exact Int.ofNat_dvd.mpr hQdvd
  · refine ⟨1, Or.inl rfl, fun u hu Q hQdvd => ?_⟩
    have hab : slotVal la u + slotVal lb u = slotVal lc u := (hstr.2.2.2.2.2.2.2.2.1 u hu).1
    have htau_ab : tau = la ∨ tau = lb := by
      rcases hstr.2.2.2.2.2.2.2.1 tau hoth.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h htau_c
    have hdiff_dvd : (slotVal tau u : ℤ) ∣ ((slotVal l1 u : ℤ) - 1 * (slotVal l2 u : ℤ)) := by
      rcases htau_ab with htau | htau
      · have hl1_bc : l1 = lb ∨ l1 = lc := by
          rcases hstr.2.2.2.2.2.2.2.1 l1 hoth.2.1 with h | h | h
          · exact absurd (htau.trans h.symm) hoth.2.2.2.1
          · exact Or.inl h
          · exact Or.inr h
        have hl2_bc : l2 = lb ∨ l2 = lc := by
          rcases hstr.2.2.2.2.2.2.2.1 l2 hoth.2.2.1 with h | h | h
          · exact absurd (htau.trans h.symm) hoth.2.2.2.2.1
          · exact Or.inl h
          · exact Or.inr h
        rw [htau]
        rcases hl1_bc with hl1 | hl1 <;> rcases hl2_bc with hl2 | hl2
        · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
        · rw [hl1, hl2]; refine ⟨-1, by omega⟩
        · rw [hl1, hl2]; refine ⟨1, by omega⟩
        · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
      · have hl1_ac : l1 = la ∨ l1 = lc := by
          rcases hstr.2.2.2.2.2.2.2.1 l1 hoth.2.1 with h | h | h
          · exact Or.inl h
          · exact absurd (htau.trans h.symm) hoth.2.2.2.1
          · exact Or.inr h
        have hl2_ac : l2 = la ∨ l2 = lc := by
          rcases hstr.2.2.2.2.2.2.2.1 l2 hoth.2.2.1 with h | h | h
          · exact Or.inl h
          · exact absurd (htau.trans h.symm) hoth.2.2.2.2.1
          · exact Or.inr h
        rw [htau]
        rcases hl1_ac with hl1 | hl1 <;> rcases hl2_ac with hl2 | hl2
        · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
        · rw [hl1, hl2]; refine ⟨-1, by omega⟩
        · rw [hl1, hl2]; refine ⟨1, by omega⟩
        · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
    exact dvd_trans (Int.ofNat_dvd.mpr hQdvd) hdiff_dvd

/-! ## 2. Family 1: Geometry of Numbers (`gon_sound`) -/

private lemma eval_gon_step0 (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l : ℕ} (hl : l < 3) (mask : ℕ) (hlen : vec.length = numVars) :
    let out :=
      let acc := [1, 2, 3, 4, 5, 6].foldl (fun w h =>
        if testBitNat mask (h - 1) then addTerm w (blockIdx l h) 60 else w) vec
      if testBitNat mask 6 then addTerm acc (remIdx l) 60 else acc
    out.length = numVars ∧
    evalCoeffs out v 0 = (cellMaskRad v l mask) ^ (60 : ℕ) * evalCoeffs vec v 0 := by
  have hb : ∀ h ∈ ([1, 2, 3, 4, 5, 6] : List ℕ), blockIdx l h < numVars := by
    intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [blockIdx, numVars]; omega)
  have hr : remIdx l < numVars := by dsimp [remIdx, numVars]; omega
  let step := fun (w : List Int) (h : ℕ) =>
    if testBitNat mask (h - 1) then addTerm w (blockIdx l h) 60 else w
  have hslen : ∀ (w : List Int) (h : ℕ), (step w h).length = w.length := by
    intro w h; dsimp [step]; split_ifs <;> simp [length_addTerm]
  have hseval : ∀ (w : List Int) (h : ℕ), w.length = numVars → h ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) →
      evalCoeffs (step w h) v 0 =
        ((if testBitNat mask (h - 1) then v (blockIdx l h) else 1) ^ (60 : ℕ)) * evalCoeffs w v 0 := by
    intro w h hwl hh; dsimp [step]
    cases hbit : testBitNat mask (h - 1)
    · simp
    · simp only [↓reduceIte]
      rw [evalCoeffs_addTerm w hv (blockIdx l h) 60 0 (hwl ▸ hb h hh), Nat.zero_add, zpow60_eq]
  dsimp only
  let v6 := [1, 2, 3, 4, 5, 6].foldl step vec
  have hv6_len : v6.length = numVars := by dsimp [v6]; simp [hslen, hlen]
  have hv6_eval : evalCoeffs v6 v 0 =
      ([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
        (if testBitNat mask (h - 1) then v (blockIdx l h) else 1) * acc) 1) ^ (60 : ℕ) *
      evalCoeffs vec v 0 := by
    change evalCoeffs ([1, 2, 3, 4, 5, 6].foldl step vec) v 0 = _
    simp only [List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil, mul_one]
    repeat rw [hseval _ _ (by simp [hslen, hlen]) (by simp)]
    simp only [mul_pow]; ring
  refine ⟨by change (if testBitNat mask 6 then addTerm v6 (remIdx l) 60 else v6).length = numVars;
             split_ifs <;> simp [length_addTerm, hv6_len], ?_⟩
  change evalCoeffs (if testBitNat mask 6 then addTerm v6 (remIdx l) 60 else v6) v 0 = _
  unfold cellMaskRad
  cases h6 : testBitNat mask 6
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hv6_eval
  · simp only [↓reduceIte]
    rw [evalCoeffs_addTerm v6 hv (remIdx l) 60 0 (hv6_len ▸ hr), Nat.zero_add, zpow60_eq, hv6_eval]
    simp only [mul_pow]; ring

private lemma eval_gon_step1 (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l : ℕ} (hl : l < 3) (mask : ℕ) (hlen : vec.length = numVars) :
    let out :=
      let acc := [2, 3, 4, 5, 6].foldl (fun w h =>
        if testBitNat mask (h - 1) then addTerm w (blockIdx l h) (-60 * ((h - 1 : ℕ) : Int)) else w) vec
      if testBitNat mask 6 then addTerm acc (wIdx l) (-60) else acc
    out.length = numVars ∧
    evalCoeffs out v 0 =
      (cellMaskRad v l mask * (cellMaskSize v l mask)⁻¹) ^ (60 : ℕ) * evalCoeffs vec v 0 := by
  have hb : ∀ h ∈ ([2, 3, 4, 5, 6] : List ℕ), blockIdx l h < numVars := by
    intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> (dsimp [blockIdx, numVars]; omega)
  have hw_idx : wIdx l < numVars := by dsimp [wIdx, numVars]; omega
  let step := fun (w : List Int) (h : ℕ) =>
    if testBitNat mask (h - 1) then addTerm w (blockIdx l h) (-60 * ((h - 1 : ℕ) : Int)) else w
  have hslen : ∀ (w : List Int) (h : ℕ), (step w h).length = w.length := by
    intro w h; dsimp [step]; split_ifs <;> simp [length_addTerm]
  have hseval : ∀ (w : List Int) (h : ℕ), w.length = numVars → h ∈ ([2, 3, 4, 5, 6] : List ℕ) →
      evalCoeffs (step w h) v 0 =
        ((if testBitNat mask (h - 1) then v (blockIdx l h) else 1) *
         (if testBitNat mask (h - 1) then v (blockIdx l h) ^ h else 1)⁻¹) ^ (60 : ℕ) *
        evalCoeffs w v 0 := by
    intro w h hwl hh; dsimp [step]
    have hh1 : 1 ≤ h := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl <;> omega
    cases hbit : testBitNat mask (h - 1)
    · simp
    · simp only [↓reduceIte]
      rw [evalCoeffs_addTerm w hv (blockIdx l h) _ 0 (hwl ▸ hb h hh), Nat.zero_add]
      congr 1
      have hpow_eq : v (blockIdx l h) * (v (blockIdx l h) ^ h)⁻¹ = ((v (blockIdx l h))⁻¹) ^ (h - 1) := by
        let x := v (blockIdx l h)
        change x * (x ^ h)⁻¹ = (x⁻¹) ^ (h - 1)
        conv_lhs => rw [show h = 1 + (h - 1) by omega, pow_add, pow_one, mul_inv,
          ← mul_assoc, mul_inv_cancel₀ (hv _).ne', one_mul, ← inv_pow]
      rw [hpow_eq, ← pow_mul]
      have hexp : (-60 * ((h - 1 : ℕ) : Int)) = -(((h - 1) * 60 : ℕ) : Int) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast, inv_pow]
  dsimp only
  let v6 := [2, 3, 4, 5, 6].foldl step vec
  have hv6_len : v6.length = numVars := by dsimp [v6]; simp [hslen, hlen]
  have hh1_60 : (if testBitNat mask 0 then v (blockIdx l 1) else 1) ^ (60 : ℕ) *
      ((if testBitNat mask 0 then v (blockIdx l 1) ^ 1 else 1)⁻¹) ^ (60 : ℕ) = 1 := by
    rw [← mul_pow]
    have hh1_id : (if testBitNat mask 0 then v (blockIdx l 1) else 1) *
        (if testBitNat mask 0 then v (blockIdx l 1) ^ 1 else 1)⁻¹ = 1 := by
      cases testBitNat mask 0 <;> simp [(hv (blockIdx l 1)).ne']
    rw [hh1_id, one_pow]
  have hv6_eval : evalCoeffs v6 v 0 =
      (([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
        (if testBitNat mask (h - 1) then v (blockIdx l h) else 1) * acc) 1) *
       ([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
        (if testBitNat mask (h - 1) then v (blockIdx l h) ^ h else 1) * acc) 1)⁻¹) ^ (60 : ℕ) *
      evalCoeffs vec v 0 := by
    change evalCoeffs ([2, 3, 4, 5, 6].foldl step vec) v 0 = _
    simp only [List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil, mul_one, mul_inv, mul_pow]
    repeat rw [hseval _ _ (by simp [hslen, hlen]) (by simp)]
    simp only [mul_pow]
    linear_combination -((if testBitNat mask 1 then v (blockIdx l 2) else 1) ^ (60 : ℕ) *
      (if testBitNat mask 2 then v (blockIdx l 3) else 1) ^ (60 : ℕ) *
      (if testBitNat mask 3 then v (blockIdx l 4) else 1) ^ (60 : ℕ) *
      (if testBitNat mask 4 then v (blockIdx l 5) else 1) ^ (60 : ℕ) *
      (if testBitNat mask 5 then v (blockIdx l 6) else 1) ^ (60 : ℕ) *
      ((if testBitNat mask 1 then v (blockIdx l 2) ^ 2 else 1)⁻¹) ^ (60 : ℕ) *
      ((if testBitNat mask 2 then v (blockIdx l 3) ^ 3 else 1)⁻¹) ^ (60 : ℕ) *
      ((if testBitNat mask 3 then v (blockIdx l 4) ^ 4 else 1)⁻¹) ^ (60 : ℕ) *
      ((if testBitNat mask 4 then v (blockIdx l 5) ^ 5 else 1)⁻¹) ^ (60 : ℕ) *
      ((if testBitNat mask 5 then v (blockIdx l 6) ^ 6 else 1)⁻¹) ^ (60 : ℕ) *
      evalCoeffs vec v 0) * hh1_60
  refine ⟨by change (if testBitNat mask 6 then addTerm v6 (wIdx l) (-60) else v6).length = numVars;
             split_ifs <;> simp [length_addTerm, hv6_len], ?_⟩
  change evalCoeffs (if testBitNat mask 6 then addTerm v6 (wIdx l) (-60) else v6) v 0 = _
  unfold cellMaskRad cellMaskSize
  cases h6 : testBitNat mask 6
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hv6_eval
  · simp only [↓reduceIte]
    rw [evalCoeffs_addTerm v6 hv (wIdx l) (-60) 0 (hv6_len ▸ hw_idx), Nat.zero_add,
        zpow_neg60_eq, hv6_eval]
    have hrem_w : v (remIdx l) * (v (remIdx l))⁻¹ * (v (wIdx l))⁻¹ = (v (wIdx l))⁻¹ := by
      rw [mul_inv_cancel₀ (hv _).ne', one_mul]
    simp only [mul_inv, mul_pow]
    linear_combination -(([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
        (if testBitNat mask (h - 1) then v (blockIdx l h) else 1) * acc) 1) ^ (60 : ℕ) *
      (([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
        (if testBitNat mask (h - 1) then v (blockIdx l h) ^ h else 1) * acc) 1)⁻¹) ^ (60 : ℕ) *
      evalCoeffs vec v 0) * (by rw [← mul_pow, ← mul_pow, hrem_w] :
        (v (remIdx l)) ^ (60 : ℕ) * ((v (remIdx l))⁻¹) ^ (60 : ℕ) * ((v (wIdx l))⁻¹) ^ (60 : ℕ) =
        ((v (wIdx l))⁻¹) ^ (60 : ℕ))

/-- Proposition 3.3 (`GoN`): Soundness of `SplitSpec.gon ma mb mc`. -/
theorem gon_sound {Y : ℕ} {c : CellIdx} {η' C_rad : ℝ}
    (hY : 1 ≤ Y) (hc : c ∈ cellGrid Y) (hne : (cellTriples Y c).Nonempty)
    (_hη' : 0 < η') (hC_rad1 : 1 ≤ C_rad)
    (hrad_bd : ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η')
    {ma mb mc : ℕ} {brs : List LinRow}
    (hsp : splitBranches60 (.gon ma mb mc) = some brs) :
    ∃ b ∈ brs, RowHolds Y (((2 ^ 96 : ℝ) * C_rad ^ 3) ^ 60 * (Y : ℝ) ^ (180 * η'))
      (cellVec Y c) b := by
  classical
  unfold splitBranches60 at hsp
  dsimp only at hsp
  cases hguard : ([ma, mb, mc].all fun m => 1 ≤ m && m ≤ 127 && m % 2 == 1)
  · rw [hguard] at hsp; simp at hsp
  · rw [hguard] at hsp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsp
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hguard
    have hma127 : ma ≤ 127 := hguard.1.1.2
    have hmb127 : mb ≤ 127 := hguard.2.1.1.2
    have hmc127 : mc ≤ 127 := hguard.2.2.1.2
    let v := cellVec Y c
    have hv_pos : ∀ j, 0 < v j := cellVec_pos Y c
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    have hC_rad_pos : 0 < C_rad := zero_lt_one.trans_le hC_rad1
    let maskOf (l : ℕ) : ℕ := match l with | 0 => ma | 1 => mb | _ => mc
    have hmask127 : ∀ l < 3, maskOf l ≤ 127 := by
      intro l hl; have hc_l : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases hc_l with rfl | rfl | rfl <;> assumption
    have hcompl_rad : ∀ l < 3,
        cellMaskRad v l (127 - maskOf l) = v (vIdx l) / cellMaskRad v l (maskOf l) := by
      intro l hl
      have hm_pos := cellMaskRad_pos hv_pos l (maskOf l)
      rw [eq_div_iff hm_pos.ne', mul_comm]
      dsimp only [v]
      rw [← natMaskRad_eq_cellMaskRad Y c hl (maskOf l),
          ← natMaskRad_eq_cellMaskRad Y c hl (127 - maskOf l),
          cellVec_vIdx Y c hl]
      exact_mod_cast natMaskRad_mul_compl (cellExp c l) (hmask127 l hl)
    let T := cellTriples Y c
    let cofMap (u : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
      (maskVal (127 - ma) (slotVal 0 u), maskVal (127 - mb) (slotVal 1 u), maskVal (127 - mc) (slotVal 2 u))
    let Cofs := T.image cofMap
    have hCofs_sub : Cofs ⊆
        (T.image fun u => maskVal (127 - ma) (slotVal 0 u)) ×ˢ
        (T.image fun u => maskVal (127 - mb) (slotVal 1 u)) ×ˢ
        (T.image fun u => maskVal (127 - mc) (slotVal 2 u)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩⟩
    let F_gon : ℝ :=
      (v (vIdx 0) / cellMaskRad v 0 ma) *
      (v (vIdx 1) / cellMaskRad v 1 mb) *
      (v (vIdx 2) / cellMaskRad v 2 mc)
    let S_gon : ℝ := cellMaskSize v 0 ma * cellMaskSize v 1 mb * cellMaskSize v 2 mc
    have hF_pos : 0 < F_gon := by
      dsimp [F_gon]
      exact mul_pos (mul_pos (div_pos (hv_pos _) (cellMaskRad_pos hv_pos _ _))
        (div_pos (hv_pos _) (cellMaskRad_pos hv_pos _ _)))
        (div_pos (hv_pos _) (cellMaskRad_pos hv_pos _ _))
    have hS_pos : 0 < S_gon := by
      dsimp [S_gon]
      exact mul_pos (mul_pos (cellMaskSize_pos hv_pos _ _) (cellMaskSize_pos hv_pos _ _))
        (cellMaskSize_pos hv_pos _ _)
    have hCofs_card : (Cofs.card : ℝ) ≤ (128 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_gon := by
      have hc0 := card_image_maskVal_le (c := c) hY hrad_bd (by decide : 0 < 3) (127 - ma)
      have hc1 := card_image_maskVal_le (c := c) hY hrad_bd (by decide : 1 < 3) (127 - mb)
      have hc2 := card_image_maskVal_le (c := c) hY hrad_bd (by decide : 2 < 3) (127 - mc)
      change _ ≤ 128 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v 0 (127 - maskOf 0) at hc0
      change _ ≤ 128 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v 1 (127 - maskOf 1) at hc1
      change _ ≤ 128 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v 2 (127 - maskOf 2) at hc2
      rw [hcompl_rad 0 (by decide)] at hc0
      rw [hcompl_rad 1 (by decide)] at hc1
      rw [hcompl_rad 2 (by decide)] at hc2
      have hprod_card : (Cofs.card : ℝ) ≤
          ((T.image fun u => maskVal (127 - ma) (slotVal 0 u)).card : ℝ) *
          (((T.image fun u => maskVal (127 - mb) (slotVal 1 u)).card : ℝ) *
           ((T.image fun u => maskVal (127 - mc) (slotVal 2 u)).card : ℝ)) := by
        have h := Finset.card_le_card hCofs_sub
        simp only [Finset.card_product] at h
        exact_mod_cast h
      have hrpow3 : (Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (3 * η') := by
        rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
      have hd0_nn : 0 ≤ 128 * C_rad * (Y : ℝ) ^ η' * (v (vIdx 0) / cellMaskRad v 0 ma) :=
        mul_nonneg (by positivity) (div_nonneg (hv_pos _).le (cellMaskRad_pos hv_pos _ _).le)
      have hd1_nn : 0 ≤ 128 * C_rad * (Y : ℝ) ^ η' * (v (vIdx 1) / cellMaskRad v 1 mb) :=
        mul_nonneg (by positivity) (div_nonneg (hv_pos _).le (cellMaskRad_pos hv_pos _ _).le)
      calc (Cofs.card : ℝ)
          ≤ (128 * C_rad * (Y : ℝ) ^ η' * (v (vIdx 0) / cellMaskRad v 0 ma)) *
            ((128 * C_rad * (Y : ℝ) ^ η' * (v (vIdx 1) / cellMaskRad v 1 mb)) *
             (128 * C_rad * (Y : ℝ) ^ η' * (v (vIdx 2) / cellMaskRad v 2 mc))) :=
            hprod_card.trans (mul_le_mul hc0
              (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) hd1_nn)
              (by positivity) hd0_nn)
        _ = (128 * C_rad) ^ 3 * ((Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η') * F_gon := by
            dsimp [F_gon]; ring
        _ = (128 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_gon := by rw [hrpow3]
    have hstr := cell_abc_structure hc
    let la := (permSlots c.1).1
    let lb := (permSlots c.1).2.1
    let lc := (permSlots c.1).2.2
    have hS_perm : cellMaskSize v la (maskOf la) * cellMaskSize v lb (maskOf lb) *
        cellMaskSize v lc (maskOf lc) = S_gon := by
      have hp_lt : c.1 < 6 := hstr.1
      have hc_cases : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 ∨ c.1 = 5 := by omega
      dsimp [la, lb, lc, S_gon]
      rcases hc_cases with hp0 | hp0 | hp0 | hp0 | hp0 | hp0 <;>
      (rw [hp0]; simp only [permSlots, maskOf]; try ring)
    have hfib_bd : ∀ p ∈ Cofs,
        ((T.filter fun u => cofMap u = p).card : ℝ) ≤ 1 + (2 ^ 73 : ℝ) * S_gon / (Y : ℝ) := by
      intro p hp
      let Fib := T.filter fun u => cofMap u = p
      rcases Finset.mem_image.mp hp with ⟨u₀, hu₀, hp_eq⟩
      have hu₀_fib : u₀ ∈ Fib := Finset.mem_filter.mpr ⟨hu₀, hp_eq⟩
      let cofSlot (l : ℕ) : ℕ := match l with | 0 => p.1 | 1 => p.2.1 | _ => p.2.2
      have hcof_eq : ∀ u ∈ Fib, ∀ l < 3, maskVal (127 - maskOf l) (slotVal l u) = cofSlot l := by
        intro u hu l hl
        have heq := (Finset.mem_filter.mp hu).2
        have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
        rcases hl_cases with rfl | rfl | rfl
        · exact congrArg Prod.fst heq
        · exact congrArg (fun q => q.2.1) heq
        · exact congrArg (fun q => q.2.2) heq
      let Q := cofSlot lc
      let κ₁ := cofSlot la
      let κ₂ := cofSlot lb
      have hQ_eq₀ : Q = maskVal (127 - maskOf lc) (slotVal lc u₀) :=
        (hcof_eq u₀ hu₀_fib lc hstr.2.2.2.1).symm
      have hQ1 : 1 ≤ Q := hQ_eq₀ ▸ maskVal_pos _ _
      have hu₀_abc := hstr.2.2.2.2.2.2.2.2.1 u₀ hu₀
      have hQdvd_c₀ : Q ∣ slotVal lc u₀ := by
        rw [hQ_eq₀]; exact maskVal_dvd_self _ (slotVal_ne_zero hu₀ hstr.2.2.2.1)
      have hκ₁_dvd_a₀ : κ₁ ∣ slotVal la u₀ := by
        dsimp [κ₁]; rw [← hcof_eq u₀ hu₀_fib la hstr.2.1]
        exact maskVal_dvd_self _ (slotVal_ne_zero hu₀ hstr.2.1)
      have hκ₂_dvd_b₀ : κ₂ ∣ slotVal lb u₀ := by
        dsimp [κ₂]; rw [← hcof_eq u₀ hu₀_fib lb hstr.2.2.1]
        exact maskVal_dvd_self _ (slotVal_ne_zero hu₀ hstr.2.2.1)
      have hcop_κ₁Q : Nat.Coprime κ₁ Q :=
        (hu₀_abc.2.2.2.2 la hstr.2.1 lc hstr.2.2.2.1 hstr.2.2.2.2.2.1).coprime_dvd_left hκ₁_dvd_a₀
          |>.coprime_dvd_right hQdvd_c₀
      have hcop_κ₂Q : Nat.Coprime κ₂ Q :=
        (hu₀_abc.2.2.2.2 lb hstr.2.2.1 lc hstr.2.2.2.1 hstr.2.2.2.2.2.2.1).coprime_dvd_left hκ₂_dvd_b₀
          |>.coprime_dvd_right hQdvd_c₀
      obtain ⟨t, _, _, ht_lat⟩ := exists_linear_lattice Q κ₁ κ₂ hQ1 hcop_κ₁Q hcop_κ₂Q
      have hxc_le₀ : (maskVal (maskOf lc) (slotVal lc u₀) : ℝ) ≤
          4194304 * cellMaskSize v lc (maskOf lc) := by
        dsimp only [v]
        rw [← natMaskSize_eq_cellMaskSize hu₀ hstr.2.2.2.1 (maskOf lc)]
        exact_mod_cast (slot_mask_bounds hu₀ hstr.2.2.2.1 (maskOf lc)).2.1.2
      have hY_le_Q : (Y : ℝ) ≤ 8388608 * (Q : ℝ) * cellMaskSize v lc (maskOf lc) := by
        have hmul_c₀ := maskVal_mul_compl (hmask127 lc hstr.2.2.2.1) (slotVal_ne_zero hu₀ hstr.2.2.2.1)
        rw [← hQ_eq₀] at hmul_c₀
        have hY2c : (Y : ℝ) ≤ 2 * (slotVal lc u₀ : ℝ) := by exact_mod_cast hu₀_abc.2.2.1.le
        have hmul_r : (slotVal lc u₀ : ℝ) = (maskVal (maskOf lc) (slotVal lc u₀) : ℝ) * (Q : ℝ) := by
          exact_mod_cast hmul_c₀.symm
        calc (Y : ℝ) ≤ 2 * ((maskVal (maskOf lc) (slotVal lc u₀) : ℝ) * (Q : ℝ)) := by rwa [← hmul_r]
          _ ≤ 2 * ((4194304 * cellMaskSize v lc (maskOf lc)) * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxc_le₀ (Nat.cast_nonneg Q)) (by norm_num)
          _ = 8388608 * (Q : ℝ) * cellMaskSize v lc (maskOf lc) := by ring
      let xyMap (u : ℕ × ℕ × ℕ) : ℤ × ℤ :=
        ((maskVal (maskOf la) (slotVal la u) : ℤ), (maskVal (maskOf lb) (slotVal lb u) : ℤ))
      let PrimBox := Fib.image xyMap
      have hcard_eq : Fib.card = PrimBox.card := by
        symm
        apply Finset.card_image_of_injOn
        intro u₁ hu₁ u₂ hu₂ heq
        simp only [xyMap, Prod.mk.injEq, Nat.cast_inj] at heq
        have hu₁_T := (Finset.mem_filter.mp hu₁).1
        have hu₂_T := (Finset.mem_filter.mp hu₂).1
        have ha_eq : slotVal la u₁ = slotVal la u₂ := by
          have m1 := maskVal_mul_compl (hmask127 la hstr.2.1) (slotVal_ne_zero hu₁_T hstr.2.1)
          have m2 := maskVal_mul_compl (hmask127 la hstr.2.1) (slotVal_ne_zero hu₂_T hstr.2.1)
          rw [hcof_eq u₁ hu₁ la hstr.2.1] at m1
          rw [hcof_eq u₂ hu₂ la hstr.2.1] at m2
          rw [← m1, ← m2, heq.1]
        have hb_eq : slotVal lb u₁ = slotVal lb u₂ := by
          have m1 := maskVal_mul_compl (hmask127 lb hstr.2.2.1) (slotVal_ne_zero hu₁_T hstr.2.2.1)
          have m2 := maskVal_mul_compl (hmask127 lb hstr.2.2.1) (slotVal_ne_zero hu₂_T hstr.2.2.1)
          rw [hcof_eq u₁ hu₁ lb hstr.2.2.1] at m1
          rw [hcof_eq u₂ hu₂ lb hstr.2.2.1] at m2
          rw [← m1, ← m2, heq.2]
        exact hstr.2.2.2.2.2.2.2.2.2 la hstr.2.1 lb hstr.2.2.1 hstr.2.2.2.2.1
          u₁ hu₁_T u₂ hu₂_T ha_eq hb_eq
      let H₁ : ℝ := 4194304 * cellMaskSize v la (maskOf la)
      let H₂ : ℝ := 4194304 * cellMaskSize v lb (maskOf lb)
      have hH₁ : 0 < H₁ := mul_pos (by norm_num) (cellMaskSize_pos hv_pos _ _)
      have hH₂ : 0 < H₂ := mul_pos (by norm_num) (cellMaskSize_pos hv_pos _ _)
      have hPrim : ∀ pt ∈ PrimBox, 0 < pt.2 ∧ Int.gcd pt.1 pt.2 = 1 ∧
          inCongLat Q (t : ℤ) pt ∧ |(pt.1 : ℝ) - 0 * (pt.2 : ℝ)| ≤ H₁ ∧ |(pt.2 : ℝ)| ≤ H₂ := by
        intro pt hpt
        rcases Finset.mem_image.mp hpt with ⟨u, hu, rfl⟩
        have hu_T := (Finset.mem_filter.mp hu).1
        have hu_abc := hstr.2.2.2.2.2.2.2.2.1 u hu_T
        let xa := maskVal (maskOf la) (slotVal la u)
        let xb := maskVal (maskOf lb) (slotVal lb u)
        let xc := maskVal (maskOf lc) (slotVal lc u)
        have hma_u : xa * κ₁ = slotVal la u := by
          have m := maskVal_mul_compl (hmask127 la hstr.2.1) (slotVal_ne_zero hu_T hstr.2.1)
          rwa [hcof_eq u hu la hstr.2.1] at m
        have hmb_u : xb * κ₂ = slotVal lb u := by
          have m := maskVal_mul_compl (hmask127 lb hstr.2.2.1) (slotVal_ne_zero hu_T hstr.2.2.1)
          rwa [hcof_eq u hu lb hstr.2.2.1] at m
        have hmc_u : xc * Q = slotVal lc u := by
          have m := maskVal_mul_compl (hmask127 lc hstr.2.2.2.1) (slotVal_ne_zero hu_T hstr.2.2.2.1)
          rwa [hcof_eq u hu lc hstr.2.2.2.1] at m
        have hcop_xab : Nat.Coprime xa xb :=
          (hu_abc.2.2.2.2 la hstr.2.1 lb hstr.2.2.1 hstr.2.2.2.2.1).coprime_dvd_left ⟨κ₁, hma_u.symm⟩
            |>.coprime_dvd_right ⟨κ₂, hmb_u.symm⟩
        have hcop_xaQ : Nat.Coprime xa Q :=
          (hu_abc.2.2.2.2 la hstr.2.1 lc hstr.2.2.2.1 hstr.2.2.2.2.2.1).coprime_dvd_left ⟨κ₁, hma_u.symm⟩
            |>.coprime_dvd_right ⟨xc, by rw [← hmc_u, mul_comm]⟩
        have hcop_xbQ : Nat.Coprime xb Q :=
          (hu_abc.2.2.2.2 lb hstr.2.2.1 lc hstr.2.2.2.1 hstr.2.2.2.2.2.2.1).coprime_dvd_left ⟨κ₂, hmb_u.symm⟩
            |>.coprime_dvd_right ⟨xc, by rw [← hmc_u, mul_comm]⟩
        have hdvd_sum : (Q : ℤ) ∣ ((κ₁ : ℤ) * (xa : ℤ) + (κ₂ : ℤ) * (xb : ℤ)) := by
          refine ⟨(xc : ℤ), ?_⟩
          have hab_u := hu_abc.1
          rw [← hma_u, ← hmb_u, ← hmc_u] at hab_u
          have h_int : (xa : ℤ) * (κ₁ : ℤ) + (xb : ℤ) * (κ₂ : ℤ) = (xc : ℤ) * (Q : ℤ) := by
            exact_mod_cast hab_u
          linarith
        have hxa_le : (xa : ℝ) ≤ H₁ := by
          dsimp only [H₁, v]
          rw [← natMaskSize_eq_cellMaskSize hu_T hstr.2.1 (maskOf la)]
          exact_mod_cast (slot_mask_bounds hu_T hstr.2.1 (maskOf la)).2.1.2
        have hxb_le : (xb : ℝ) ≤ H₂ := by
          dsimp only [H₂, v]
          rw [← natMaskSize_eq_cellMaskSize hu_T hstr.2.2.1 (maskOf lb)]
          exact_mod_cast (slot_mask_bounds hu_T hstr.2.2.1 (maskOf lb)).2.1.2
        refine ⟨by dsimp [xyMap]; exact_mod_cast maskVal_pos _ _, hcop_xab, ht_lat xa xb hcop_xaQ hcop_xbQ hdvd_sum, ?_, ?_⟩
        · dsimp [xyMap]; rw [zero_mul, sub_zero, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hxa_le
        · dsimp [xyMap]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hxb_le
      have hlat_bd := card_prim_sheared_lattice_le Q hQ1 (t : ℤ) 0 H₁ H₂ hH₁ hH₂ PrimBox hPrim
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
      have hinv_Q : 1 / (Q : ℝ) ≤ 8388608 * cellMaskSize v lc (maskOf lc) / (Y : ℝ) := by
        rw [div_le_div_iff₀ hQ_pos hY_pos, one_mul]
        linarith
      rw [hcard_eq]
      calc (PrimBox.card : ℝ)
          ≤ 1 + 36 * H₁ * H₂ / (Q : ℝ) := hlat_bd
        _ = 1 + (36 * H₁ * H₂) * (1 / (Q : ℝ)) := by ring
        _ ≤ 1 + (36 * H₁ * H₂) * (8388608 * cellMaskSize v lc (maskOf lc) / (Y : ℝ)) := by
            have : 0 ≤ 36 * H₁ * H₂ := by positivity
            linarith [mul_le_mul_of_nonneg_left hinv_Q this]
        _ = 1 + ((36 * 4194304 * 4194304 * 8388608 : ℝ) * (cellMaskSize v la (maskOf la) * cellMaskSize v lb (maskOf lb) *
              cellMaskSize v lc (maskOf lc))) / (Y : ℝ) := by dsimp [H₁, H₂]; ring
        _ ≤ 1 + (2 ^ 73 : ℝ) * S_gon / (Y : ℝ) := by
            rw [hS_perm]
            have : (36 * 4194304 * 4194304 * 8388608 : ℝ) ≤ (2 ^ 73 : ℝ) := by norm_num
            have hdiv_le : (36 * 4194304 * 4194304 * 8388608 : ℝ) * S_gon / (Y : ℝ) ≤ (2 ^ 73 : ℝ) * S_gon / (Y : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hS_pos.le) hY_pos.le
            linarith
    have hT_fib : T.card = ∑ p ∈ Cofs, (T.filter fun u => cofMap u = p).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hu => Finset.mem_image_of_mem cofMap hu)
    let K_gon : ℝ := (2 ^ 96 : ℝ) * C_rad ^ 3
    have hK_gon_pos : 0 < K_gon := by dsimp [K_gon]; positivity
    have hT_bd : v dIdx ≤ K_gon * (Y : ℝ) ^ (3 * η') * F_gon * max 1 (S_gon / (Y : ℝ)) := by
      have hmax_ge : 1 + (2 ^ 73 : ℝ) * S_gon / (Y : ℝ) ≤ (2 ^ 74 : ℝ) * max 1 (S_gon / (Y : ℝ)) := by
        by_cases hle1 : S_gon / (Y : ℝ) ≤ 1
        · rw [max_eq_left hle1]
          have : (2 ^ 73 : ℝ) * S_gon / (Y : ℝ) = (2 ^ 73 : ℝ) * (S_gon / (Y : ℝ)) := by ring
          rw [this]; linarith
        · have hgt1 : 1 ≤ S_gon / (Y : ℝ) := le_of_lt (not_le.mp hle1)
          rw [max_eq_right hgt1]
          have : (2 ^ 73 : ℝ) * S_gon / (Y : ℝ) = (2 ^ 73 : ℝ) * (S_gon / (Y : ℝ)) := by ring
          rw [this]; linarith
      dsimp only [v]
      rw [cellVec_dIdx hne, hT_fib, Nat.cast_sum]
      calc ∑ p ∈ Cofs, ((T.filter fun u => cofMap u = p).card : ℝ)
          ≤ ∑ _p ∈ Cofs, (1 + (2 ^ 73 : ℝ) * S_gon / (Y : ℝ)) := Finset.sum_le_sum hfib_bd
        _ = (Cofs.card : ℝ) * (1 + (2 ^ 73 : ℝ) * S_gon / (Y : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((128 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_gon) * ((2 ^ 74 : ℝ) * max 1 (S_gon / (Y : ℝ))) :=
            mul_le_mul hCofs_card hmax_ge (by positivity)
              (mul_nonneg (by positivity) hF_pos.le)
        _ = ((2 ^ 95 : ℝ) * C_rad ^ 3) * (Y : ℝ) ^ (3 * η') * F_gon * max 1 (S_gon / (Y : ℝ)) := by ring
        _ ≤ K_gon * (Y : ℝ) ^ (3 * η') * F_gon * max 1 (S_gon / (Y : ℝ)) := by
            dsimp [K_gon]
            have h95 : (2 ^ 95 : ℝ) ≤ (2 ^ 96 : ℝ) := by norm_num
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h95 (by positivity)) (by positivity))
                hF_pos.le)
              (le_max_of_le_left zero_le_one)
    -- Evaluate `init`, `t0`, and `t1`
    let init := addTerms zeroVec [(dIdx, 60), (vIdx 0, -60), (vIdx 1, -60), (vIdx 2, -60)]
    have hinit_len : init.length = numVars := by
      dsimp [init]; rw [length_addTerms]; simp [zeroVec]
    have hinit_eval : evalCoeffs init v 0 =
        (v dIdx * (v (vIdx 0))⁻¹ * (v (vIdx 1))⁻¹ * (v (vIdx 2))⁻¹) ^ (60 : ℕ) := by
      dsimp [init]
      rw [evalCoeffs_addTerms zeroVec hv_pos _ (by simp [zeroVec]; decide), evalCoeffs_zeroVec]
      simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow60_eq, zpow_neg60_eq]
      ring
    let gonStep0 (acc : List Int) (lm : ℕ × ℕ) : List Int :=
      let acc := [1, 2, 3, 4, 5, 6].foldl (fun w h =>
        if testBitNat lm.2 (h - 1) then addTerm w (blockIdx lm.1 h) 60 else w) acc
      if testBitNat lm.2 6 then addTerm acc (remIdx lm.1) 60 else acc
    let gonStep1 (acc : List Int) (lm : ℕ × ℕ) : List Int :=
      let acc := [2, 3, 4, 5, 6].foldl (fun w h =>
        if testBitNat lm.2 (h - 1) then addTerm w (blockIdx lm.1 h) (-60 * ((h - 1 : ℕ) : Int)) else w) acc
      if testBitNat lm.2 6 then addTerm acc (wIdx lm.1) (-60) else acc
    let t0 := [(0, ma), (1, mb), (2, mc)].foldl gonStep0 init
    let t1 := [(0, ma), (1, mb), (2, mc)].foldl gonStep1 init
    have hbrs_eq : brs = [(t0, 0), (t1, -60)] := hsp.symm
    rw [hbrs_eq]
    have hrpow180 : ((Y : ℝ) ^ (3 * η')) ^ (60 : ℕ) = (Y : ℝ) ^ (180 * η') := by
      rw [← Real.rpow_natCast ((Y : ℝ) ^ (3 * η')) 60, ← Real.rpow_mul hY_pos.le]
      congr 1; ring
    by_cases hbranch : S_gon / (Y : ℝ) ≤ 1
    · -- Branch 0: `(t0, 0)`
      refine ⟨(t0, 0), List.mem_cons_self, ?_⟩
      have hs0 := eval_gon_step0 init hv_pos (by decide : 0 < 3) ma hinit_len
      have hs1 := eval_gon_step0 (gonStep0 init (0, ma)) hv_pos (by decide : 1 < 3) mb hs0.1
      have hs2 := eval_gon_step0 (gonStep0 (gonStep0 init (0, ma)) (1, mb)) hv_pos (by decide : 2 < 3) mc hs1.1
      refine ⟨hs2.1, ?_⟩
      change evalCoeffs (gonStep0 (gonStep0 (gonStep0 init (0, ma)) (1, mb)) (2, mc)) v 0 ≤ _
      rw [hs2.2, hs1.2, hs0.2, hinit_eval, zpow_zero, mul_one]
      have hquot_le : v dIdx * F_gon⁻¹ ≤ K_gon * (Y : ℝ) ^ (3 * η') := by
        rw [max_eq_left hbranch, mul_one] at hT_bd
        rw [← div_eq_mul_inv, div_le_iff₀ hF_pos]
        exact hT_bd
      have hlhs_eq : (cellMaskRad v 2 mc) ^ (60 : ℕ) *
          ((cellMaskRad v 1 mb) ^ (60 : ℕ) * ((cellMaskRad v 0 ma) ^ (60 : ℕ) *
            (v dIdx * (v (vIdx 0))⁻¹ * (v (vIdx 1))⁻¹ * (v (vIdx 2))⁻¹) ^ (60 : ℕ))) =
          (v dIdx * F_gon⁻¹) ^ (60 : ℕ) := by
        dsimp [F_gon]
        simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
        ring
      rw [hlhs_eq]
      calc (v dIdx * F_gon⁻¹) ^ (60 : ℕ)
          ≤ (K_gon * (Y : ℝ) ^ (3 * η')) ^ (60 : ℕ) :=
            pow_le_pow_left₀ (mul_nonneg (hv_pos _).le (inv_nonneg.mpr hF_pos.le)) hquot_le 60
        _ = K_gon ^ 60 * (Y : ℝ) ^ (180 * η') := by rw [mul_pow, hrpow180]
    · -- Branch 1: `(t1, -60)`
      refine ⟨(t1, -60), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have hs0 := eval_gon_step1 init hv_pos (by decide : 0 < 3) ma hinit_len
      have hs1 := eval_gon_step1 (gonStep1 init (0, ma)) hv_pos (by decide : 1 < 3) mb hs0.1
      have hs2 := eval_gon_step1 (gonStep1 (gonStep1 init (0, ma)) (1, mb)) hv_pos (by decide : 2 < 3) mc hs1.1
      refine ⟨hs2.1, ?_⟩
      change evalCoeffs (gonStep1 (gonStep1 (gonStep1 init (0, ma)) (1, mb)) (2, mc)) v 0 ≤ _
      rw [hs2.2, hs1.2, hs0.2, hinit_eval, zpow_neg60_eq]
      have hgt1 : 1 ≤ S_gon / (Y : ℝ) := le_of_lt (not_le.mp hbranch)
      have hquot_le : v dIdx * F_gon⁻¹ * S_gon⁻¹ ≤ K_gon * (Y : ℝ) ^ (3 * η') * (Y : ℝ)⁻¹ := by
        rw [max_eq_right hgt1] at hT_bd
        have h1 : v dIdx ≤ (K_gon * (Y : ℝ) ^ (3 * η') * (Y : ℝ)⁻¹) * (F_gon * S_gon) := by
          calc v dIdx ≤ K_gon * (Y : ℝ) ^ (3 * η') * F_gon * (S_gon / (Y : ℝ)) := hT_bd
            _ = (K_gon * (Y : ℝ) ^ (3 * η') * (Y : ℝ)⁻¹) * (F_gon * S_gon) := by
                rw [div_eq_mul_inv]; ring
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (mul_pos hF_pos hS_pos).le)
        rw [mul_assoc _ (F_gon * S_gon), mul_inv_cancel₀ (mul_pos hF_pos hS_pos).ne', mul_one] at h2
        convert h2 using 1
        simp only [mul_inv]; ring
      have hlhs_eq : (cellMaskRad v 2 mc * (cellMaskSize v 2 mc)⁻¹) ^ (60 : ℕ) *
          ((cellMaskRad v 1 mb * (cellMaskSize v 1 mb)⁻¹) ^ (60 : ℕ) *
            ((cellMaskRad v 0 ma * (cellMaskSize v 0 ma)⁻¹) ^ (60 : ℕ) *
              (v dIdx * (v (vIdx 0))⁻¹ * (v (vIdx 1))⁻¹ * (v (vIdx 2))⁻¹) ^ (60 : ℕ))) =
          (v dIdx * F_gon⁻¹ * S_gon⁻¹) ^ (60 : ℕ) := by
        dsimp [F_gon, S_gon]
        simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
        ring
      rw [hlhs_eq]
      calc (v dIdx * F_gon⁻¹ * S_gon⁻¹) ^ (60 : ℕ)
          ≤ (K_gon * (Y : ℝ) ^ (3 * η') * (Y : ℝ)⁻¹) ^ (60 : ℕ) :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (hv_pos _).le (inv_nonneg.mpr hF_pos.le))
              (inv_nonneg.mpr hS_pos.le)) hquot_le 60
        _ = K_gon ^ 60 * (Y : ℝ) ^ (180 * η') * ((Y : ℝ)⁻¹) ^ (60 : ℕ) := by
            rw [mul_pow, mul_pow, hrpow180]

/-! ## 3. Family 2: Homogeneous Congruence Lattice (`cl_sound`) -/

lemma eval_addMultRad60 (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l : ℕ} (hl : l < 3) (el : List ℕ) (hle6 : ∀ m ∈ el, m ≤ 6) (hlen : vec.length = numVars) :
    let out := el.foldl (fun w m =>
      if m == 0 then addTerm w (remIdx l) 60 else addTerm w (blockIdx l m) 60) vec
    out.length = numVars ∧
    evalCoeffs out v 0 = (cellMultRad v l el) ^ (60 : ℕ) * evalCoeffs vec v 0 := by
  induction el generalizing vec with
  | nil => simp [cellMultRad, hlen]
  | cons m rest ih =>
    have hm6 : m ≤ 6 := hle6 m List.mem_cons_self
    have hrest6 : ∀ x ∈ rest, x ≤ 6 := fun x hx => hle6 x (List.mem_cons_of_mem _ hx)
    dsimp only [List.foldl_cons]
    let vec1 := if m == 0 then addTerm vec (remIdx l) 60 else addTerm vec (blockIdx l m) 60
    have hv1_len : vec1.length = numVars := by
      dsimp [vec1]; split_ifs <;> simp [length_addTerm, hlen]
    have hv1_eval : evalCoeffs vec1 v 0 =
        (if m == 0 then v (remIdx l) else v (blockIdx l m)) ^ (60 : ℕ) * evalCoeffs vec v 0 := by
      dsimp [vec1]
      by_cases hm0 : m = 0
      · subst hm0; simp only [beq_self_eq_true, ↓reduceIte]
        have hr : remIdx l < numVars := by dsimp [remIdx, numVars]; omega
        rw [evalCoeffs_addTerm vec hv (remIdx l) 60 0 (hlen ▸ hr), Nat.zero_add, zpow60_eq]
      · have hbeq : (m == 0) = false := beq_false_of_ne hm0
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hb : blockIdx l m < numVars := by dsimp [blockIdx, numVars]; omega
        rw [evalCoeffs_addTerm vec hv (blockIdx l m) 60 0 (hlen ▸ hb), Nat.zero_add, zpow60_eq]
    obtain ⟨hout_len, hout_eval⟩ := ih vec1 hrest6 hv1_len
    refine ⟨hout_len, ?_⟩
    rw [hout_eval, hv1_eval]
    unfold cellMultRad
    rw [List.foldr_cons, mul_pow]
    ring

private lemma eval_addCl1 (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l k : ℕ} (hl : l < 3) (hk_mul : (k : Int) * (60 / (k : Int)) = 60)
    (el : List ℕ) (hel : ∀ m ∈ el, if m = 0 then k = 1 else k ≤ m ∧ m ≤ 6 ∧ m % k = 0)
    (hlen : vec.length = numVars) :
    let qk : Int := 60 / (k : Int)
    let out := el.foldl (fun w m =>
      if m == 0 then addTerm (addTerm w (remIdx l) (60 - qk)) (wIdx l) (-qk)
      else addTerm w (blockIdx l m) (60 - (m : Int) * qk)) vec
    out.length = numVars ∧
    evalCoeffs out v 0 =
      (cellMultRad v l el * (cellMultBase v l k el)⁻¹) ^ (60 : ℕ) * evalCoeffs vec v 0 := by
  induction el generalizing vec with
  | nil => simp [cellMultRad, cellMultBase, hlen]
  | cons m rest ih =>
    have hm := hel m List.mem_cons_self
    have hrest : ∀ x ∈ rest, if x = 0 then k = 1 else k ≤ x ∧ x ≤ 6 ∧ x % k = 0 :=
      fun x hx => hel x (List.mem_cons_of_mem _ hx)
    dsimp only at ih ⊢
    rw [List.foldl_cons]
    let qk : Int := 60 / (k : Int)
    let vec1 := if m == 0 then addTerm (addTerm vec (remIdx l) (60 - qk)) (wIdx l) (-qk)
      else addTerm vec (blockIdx l m) (60 - (m : Int) * qk)
    have hv1_len : vec1.length = numVars := by
      dsimp [vec1]; split_ifs <;> simp [length_addTerm, hlen]
    have hv1_eval : evalCoeffs vec1 v 0 =
        ((if m == 0 then v (remIdx l) else v (blockIdx l m)) *
         (if m == 0 then v (remIdx l) * v (wIdx l) else v (blockIdx l m) ^ (m / k))⁻¹) ^ (60 : ℕ) *
        evalCoeffs vec v 0 := by
      dsimp [vec1]
      by_cases hm0 : m = 0
      · subst hm0
        have hk1 : k = 1 := by simpa using hm
        have hqk60 : qk = 60 := by dsimp [qk]; rw [hk1]; norm_num
        simp only [beq_self_eq_true, ↓reduceIte, hqk60, sub_self]
        have hr : remIdx l < numVars := by dsimp [remIdx, numVars]; omega
        have hw : wIdx l < numVars := by dsimp [wIdx, numVars]; omega
        rw [evalCoeffs_addTerm _ hv (wIdx l) (-60) 0 (by rw [length_addTerm, hlen]; exact hw),
            evalCoeffs_addTerm vec hv (remIdx l) 0 0 (hlen ▸ hr),
            Nat.zero_add, zpow_zero, one_mul, zpow_neg60_eq]
        congr 2
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (hv _).ne', one_mul]
      · have hbeq : (m == 0) = false := beq_false_of_ne hm0
        simp only [hm0, ↓reduceIte] at hm
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hb : blockIdx l m < numVars := by dsimp [blockIdx, numVars]; omega
        rw [evalCoeffs_addTerm vec hv (blockIdx l m) _ 0 (hlen ▸ hb), Nat.zero_add]
        congr 1
        have hdiv_mul : (m / k) * k = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm.2.2)
        have hexp : 60 - (m : Int) * qk = 60 + (-(((m / k) * 60 : ℕ) : Int)) := by
          have hm_int : (m : Int) * qk = ((m / k : ℕ) : Int) * ((k : Int) * qk) := by
            (conv_lhs => rw [← hdiv_mul]); push_cast; ring
          rw [hm_int, hk_mul]; push_cast; ring
        rw [hexp, zpow_add₀ (hv _).ne', zpow60_eq, zpow_neg, zpow_natCast,
            pow_mul, ← inv_pow, ← mul_pow]
    obtain ⟨hout_len, hout_eval⟩ := ih vec1 hrest hv1_len
    refine ⟨hout_len, ?_⟩
    rw [hout_eval, hv1_eval]
    unfold cellMultRad cellMultBase
    rw [List.foldr_cons, List.foldr_cons, mul_inv, mul_pow]
    ring

/-- Theorem 3.3 (`stCL`): Soundness of `SplitSpec.cl tau k e1 e2 jMask`. -/
theorem cl_sound {Y : ℕ} {c : CellIdx} {η' C_rad C_crt : ℝ}
    (hY : 1 ≤ Y) (hc : c ∈ cellGrid Y) (hne : (cellTriples Y c).Nonempty)
    (hη' : 0 < η') (hC_rad1 : 1 ≤ C_rad) (hC_crt1 : 1 ≤ C_crt)
    (hrad_bd : ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η')
    (hcrt_bd : ∀ Q : ℕ, 1 ≤ Q → ((12 ^ Q.primeFactors.card : ℕ) : ℝ) ≤ C_crt * (Q : ℝ) ^ η')
    {tau k : ℕ} {e1 e2 : List ℕ} {jMask : ℕ} {brs : List LinRow}
    (hsp : splitBranches60 (.cl tau k e1 e2 jMask) = some brs) :
    ∃ b ∈ brs, RowHolds Y (((2 ^ 100 : ℝ) * C_rad ^ 3 * C_crt) ^ 60 * (Y : ℝ) ^ (240 * η'))
      (cellVec Y c) b := by
  classical
  unfold splitBranches60 at hsp
  dsimp only at hsp
  cases hoth_eq : otherLetters tau with
  | none => rw [hoth_eq] at hsp; simp at hsp
  | some pair =>
    rcases pair with ⟨l1, l2⟩
    rw [hoth_eq] at hsp
    dsimp only at hsp
    cases hg1 : (1 ≤ k && k ≤ 6 && jMask ≤ 127 && !(e1.isEmpty && e2.isEmpty))
    · rw [hg1] at hsp; simp at hsp
    · rw [hg1] at hsp
      cases hg2 : (checkMultList e1 k false && checkMultList e2 k false)
      · rw [hg2] at hsp; simp at hsp
      · rw [hg2] at hsp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1 hg2
        have hk1 : 1 ≤ k := hg1.1.1.1
        have hk6 : k ≤ 6 := hg1.1.1.2
        obtain ⟨hnod1, _, hel1⟩ := checkMultList_spec hg2.1
        obtain ⟨hnod2, _, hel2⟩ := checkMultList_spec hg2.2
        have hle6_1 : ∀ m ∈ e1, m ≤ 6 := fun m hm => by
          have h := hel1 m hm; by_cases hm0 : m = 0 <;> [omega; (simp only [hm0, ↓reduceIte] at h; exact h.2.1)]
        have hle6_2 : ∀ m ∈ e2, m ≤ 6 := fun m hm => by
          have h := hel2 m hm; by_cases hm0 : m = 0 <;> [omega; (simp only [hm0, ↓reduceIte] at h; exact h.2.1)]
        have hk_mul : (k : Int) * (60 / (k : Int)) = 60 := by
          have hk_c : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
          rcases hk_c with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hoth := otherLetters_spec hoth_eq
        have hstr := cell_abc_structure hc
        obtain ⟨sgn, hsgn, hcongr_tau⟩ := other_slots_congr_sign hc hoth_eq
        let v := cellVec Y c
        have hv_pos : ∀ j, 0 < v j := cellVec_pos Y c
        have hvd_pos : 0 < v dIdx := hv_pos dIdx
        have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
        have hC_rad_pos : 0 < C_rad := zero_lt_one.trans_le hC_rad1
        have hC_crt_pos : 0 < C_crt := zero_lt_one.trans_le hC_crt1
        let T := cellTriples Y c
        let F_cl : ℝ :=
          (v (vIdx l1) / cellMultRad v l1 e1) *
          (v (vIdx l2) / cellMultRad v l2 e2) *
          cellMaskRad v tau jMask
        let B1 : ℝ := cellMultBase v l1 k e1
        let B2 : ℝ := cellMultBase v l2 k e2
        let S_j : ℝ := cellMaskSize v tau jMask
        let σ_tau : ℝ := cellSigma v tau
        have hF_pos : 0 < F_cl := mul_pos (mul_pos
          (div_pos (hv_pos _) (cellMultRad_pos hv_pos _ _))
          (div_pos (hv_pos _) (cellMultRad_pos hv_pos _ _)))
          (cellMaskRad_pos hv_pos _ _)
        have hB1_pos : 0 < B1 := cellMultBase_pos hv_pos _ _ _
        have hB2_pos : 0 < B2 := cellMultBase_pos hv_pos _ _ _
        have hSj_pos : 0 < S_j := cellMaskSize_pos hv_pos _ _
        have hσ_pos : 0 < σ_tau := cellSigma_pos hv_pos _
        -- Group `T` by `(Q, κ₁, κ₂)`
        let fibKey (u : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
          (maskVal jMask (slotVal tau u), multCofactor e1 (slotVal l1 u), multCofactor e2 (slotVal l2 u))
        let Keys := T.image fibKey
        have hKeys_card : (Keys.card : ℝ) ≤ (256 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_cl := by
          have hsub : Keys ⊆
              (T.image fun u => maskVal jMask (slotVal tau u)) ×ˢ
              (T.image fun u => multCofactor e1 (slotVal l1 u)) ×ˢ
              (T.image fun u => multCofactor e2 (slotVal l2 u)) := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu,
              Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩⟩
          have hcQ := card_image_maskVal_le (c := c) hY hrad_bd hoth.1 jMask
          have hc1 := card_image_multCofactor_le (c := c) hY (by positivity) hη'.le hrad_bd hoth.2.1 hk1 hnod1 hel1
          have hc2 := card_image_multCofactor_le (c := c) hY (by positivity) hη'.le hrad_bd hoth.2.2.1 hk1 hnod2 hel2
          have hQ256 : 128 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask ≤
              256 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask := by
            have := cellMaskRad_pos hv_pos tau jMask
            nlinarith [Real.rpow_pos_of_pos hY_pos η']
          have hprod : (Keys.card : ℝ) ≤
              ((T.image fun u => maskVal jMask (slotVal tau u)).card : ℝ) *
              (((T.image fun u => multCofactor e1 (slotVal l1 u)).card : ℝ) *
               ((T.image fun u => multCofactor e2 (slotVal l2 u)).card : ℝ)) := by
            have h := Finset.card_le_card hsub
            simp only [Finset.card_product] at h
            exact_mod_cast h
          have hrpow3 : (Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (3 * η') := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
          have hdQ_nn : 0 ≤ 256 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask :=
            mul_nonneg (by positivity) (cellMaskRad_pos hv_pos _ _).le
          have hd1_nn : 0 ≤ 256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx l1) / cellMultRad v l1 e1) :=
            mul_nonneg (by positivity) (div_nonneg (hv_pos _).le (cellMultRad_pos hv_pos _ _).le)
          calc (Keys.card : ℝ)
              ≤ (256 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask) *
                ((256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx l1) / cellMultRad v l1 e1)) *
                 (256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx l2) / cellMultRad v l2 e2))) :=
                hprod.trans (mul_le_mul (hcQ.trans hQ256)
                  (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) hd1_nn)
                  (by positivity) hdQ_nn)
            _ = (256 * C_rad) ^ 3 * ((Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η') * F_cl := by
                dsimp [F_cl]; ring
            _ = (256 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_cl := by rw [hrpow3]
        -- Bound each `(Q, κ₁, κ₂)` fiber via `exists_crt_lattice` + `card_prim_sheared_lattice_le`
        let U_cl : ℝ := B1 * B2 * σ_tau / (S_j * (Y : ℝ))
        have hU_pos : 0 < U_cl := by dsimp [U_cl]; positivity
        have hfib_bd : ∀ key ∈ Keys,
            ((T.filter fun u => fibKey u = key).card : ℝ) ≤
              C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 74 : ℝ) * U_cl) := by
          intro key hkey
          let Fib := T.filter fun u => fibKey u = key
          rcases Finset.mem_image.mp hkey with ⟨u₀, hu₀, hkey_eq⟩
          have hu₀_fib : u₀ ∈ Fib := Finset.mem_filter.mpr ⟨hu₀, hkey_eq⟩
          let Q := key.1
          let κ₁ := key.2.1
          let κ₂ := key.2.2
          have hQ_eq₀ : Q = maskVal jMask (slotVal tau u₀) := (congrArg Prod.fst hkey_eq).symm
          have hκ₁_eq₀ : κ₁ = multCofactor e1 (slotVal l1 u₀) := (congrArg (fun p => p.2.1) hkey_eq).symm
          have hκ₂_eq₀ : κ₂ = multCofactor e2 (slotVal l2 u₀) := (congrArg (fun p => p.2.2) hkey_eq).symm
          have hQ1 : 1 ≤ Q := hQ_eq₀ ▸ maskVal_pos _ _
          have hκ₁_1 : 1 ≤ κ₁ := hκ₁_eq₀ ▸ multCofactor_pos _ _
          have hκ₂_1 : 1 ≤ κ₂ := hκ₂_eq₀ ▸ multCofactor_pos _ _
          have hQ_le_Y : Q ≤ Y := hQ_eq₀ ▸
            (maskVal_le_self jMask (slot_dyadic_bounds hu₀ hoth.1).1).trans
              (slot_dyadic_bounds hu₀ hoth.1).2.1
          have hQ_ge_Sj : S_j ≤ (Q : ℝ) := by
            dsimp only [S_j, v]
            rw [← natMaskSize_eq_cellMaskSize hu₀ hoth.1 jMask, hQ_eq₀]
            exact_mod_cast (slot_mask_bounds hu₀ hoth.1 jMask).2.1.1
          have hu₀_abc := hstr.2.2.2.2.2.2.2.2.1 u₀ hu₀
          have hQdvd₀ : Q ∣ slotVal tau u₀ :=
            hQ_eq₀ ▸ maskVal_dvd_self jMask (by have := (slot_dyadic_bounds hu₀ hoth.1).1; omega)
          have hκ₁_dvd₀ : κ₁ ∣ slotVal l1 u₀ := ⟨(multBase k e1 (slotVal l1 u₀)) ^ k,
            (hκ₁_eq₀ ▸ multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu₀ hoth.2.1).1; omega) hel1).symm⟩
          have hκ₂_dvd₀ : κ₂ ∣ slotVal l2 u₀ := ⟨(multBase k e2 (slotVal l2 u₀)) ^ k,
            (hκ₂_eq₀ ▸ multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu₀ hoth.2.2.1).1; omega) hel2).symm⟩
          have hcop_κ₁Q : Nat.Coprime κ₁ Q :=
            (hu₀_abc.2.2.2.2 l1 hoth.2.1 tau hoth.1 hoth.2.2.2.1.symm).coprime_dvd_left hκ₁_dvd₀
              |>.coprime_dvd_right hQdvd₀
          have hcop_κ₂Q : Nat.Coprime κ₂ Q :=
            (hu₀_abc.2.2.2.2 l2 hoth.2.2.1 tau hoth.1 hoth.2.2.2.2.1.symm).coprime_dvd_left hκ₂_dvd₀
              |>.coprime_dvd_right hQdvd₀
          obtain ⟨Roots, hRoots_card, _, hRoots_lat⟩ :=
            exists_crt_lattice Q k κ₁ κ₂ hQ1 hk1 hcop_κ₁Q hcop_κ₂Q sgn hsgn
          -- Partition `Fib` into `Roots` sub-fibers
          let X1 (u : ℕ × ℕ × ℕ) : ℕ := multBase k e1 (slotVal l1 u)
          let X2 (u : ℕ × ℕ × ℕ) : ℕ := multBase k e2 (slotVal l2 u)
          have hFib_union : Fib ⊆ Roots.biUnion (fun t =>
              Fib.filter fun u => inCongLat Q (t : ℤ) ((X1 u : ℤ), (X2 u : ℤ))) := by
            intro u hu
            have hu_T := (Finset.mem_filter.mp hu).1
            have heq_k := (Finset.mem_filter.mp hu).2
            have hu_abc := hstr.2.2.2.2.2.2.2.2.1 u hu_T
            have hQu : maskVal jMask (slotVal tau u) = Q := congrArg Prod.fst heq_k
            have hκ₁u : multCofactor e1 (slotVal l1 u) = κ₁ := congrArg (fun p => p.2.1) heq_k
            have hκ₂u : multCofactor e2 (slotVal l2 u) = κ₂ := congrArg (fun p => p.2.2) heq_k
            have hm1 : κ₁ * (X1 u) ^ k = slotVal l1 u :=
              hκ₁u ▸ multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu_T hoth.2.1).1; omega) hel1
            have hm2 : κ₂ * (X2 u) ^ k = slotVal l2 u :=
              hκ₂u ▸ multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu_T hoth.2.2.1).1; omega) hel2
            have hQdvd_u : Q ∣ slotVal tau u :=
              hQu ▸ maskVal_dvd_self jMask (by have := (slot_dyadic_bounds hu_T hoth.1).1; omega)
            have hcop_x1Q : Nat.Coprime (X1 u) Q :=
              ((hu_abc.2.2.2.2 l1 hoth.2.1 tau hoth.1 hoth.2.2.2.1.symm).coprime_dvd_left
                ⟨κ₁ * (X1 u) ^ (k - 1), by
                  rw [← hm1]; (conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]); ring⟩).coprime_dvd_right hQdvd_u
            have hcop_x2Q : Nat.Coprime (X2 u) Q :=
              ((hu_abc.2.2.2.2 l2 hoth.2.2.1 tau hoth.1 hoth.2.2.2.2.1.symm).coprime_dvd_left
                ⟨κ₂ * (X2 u) ^ (k - 1), by
                  rw [← hm2]; (conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]); ring⟩).coprime_dvd_right hQdvd_u
            have hdvd_diff : (Q : ℤ) ∣ ((κ₁ : ℤ) * (X1 u : ℤ) ^ k - sgn * (κ₂ : ℤ) * (X2 u : ℤ) ^ k) := by
              have h := hcongr_tau u hu_T Q hQdvd_u
              have hm1_z : (slotVal l1 u : ℤ) = (κ₁ : ℤ) * (X1 u : ℤ) ^ k := by exact_mod_cast hm1.symm
              have hm2_z : (slotVal l2 u : ℤ) = (κ₂ : ℤ) * (X2 u : ℤ) ^ k := by exact_mod_cast hm2.symm
              rw [hm1_z, hm2_z, ← mul_assoc] at h
              exact h
            obtain ⟨t, ht_in, ht_lat⟩ := hRoots_lat (X1 u) (X2 u) hcop_x1Q hcop_x2Q hdvd_diff
            exact Finset.mem_biUnion.mpr ⟨t, ht_in, Finset.mem_filter.mpr ⟨hu, ht_lat⟩⟩
          -- Bound each `t`-subfiber via `sheared_width_bound` + `card_prim_sheared_lattice_le`
          let la := (permSlots c.1).1
          let θ : ℝ := if tau = la then ((κ₂ : ℝ) / (κ₁ : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) else 0
          let H₁ : ℝ := 16777216 * (4194304 * B1) * σ_tau / (Y : ℝ)
          let H₂ : ℝ := 4194304 * B2
          have hH₁ : 0 < H₁ := by dsimp [H₁]; positivity
          have hH₂ : 0 < H₂ := by dsimp [H₂]; positivity
          have hsub_t : ∀ t ∈ Roots,
              ((Fib.filter fun u => inCongLat Q (t : ℤ) ((X1 u : ℤ), (X2 u : ℤ))).card : ℝ) ≤
                1 + (2 ^ 74 : ℝ) * U_cl := by
            intro t _
            let Sub := Fib.filter fun u => inCongLat Q (t : ℤ) ((X1 u : ℤ), (X2 u : ℤ))
            let PrimBox := Sub.image (fun u => ((X1 u : ℤ), (X2 u : ℤ)))
            have hSub_eq : Sub.card = PrimBox.card := by
              symm; apply Finset.card_image_of_injOn
              intro u₁ hu₁ u₂ hu₂ heq
              simp only [Prod.mk.injEq, Nat.cast_inj] at heq
              have hf₁ := (Finset.mem_filter.mp hu₁).1
              have hf₂ := (Finset.mem_filter.mp hu₂).1
              have hu₁_T := (Finset.mem_filter.mp hf₁).1
              have hu₂_T := (Finset.mem_filter.mp hf₂).1
              have hs1_eq : slotVal l1 u₁ = slotVal l1 u₂ := by
                have hc1_1 : multCofactor e1 (slotVal l1 u₁) = κ₁ := congrArg (fun p => p.2.1) (Finset.mem_filter.mp hf₁).2
                have hc1_2 : multCofactor e1 (slotVal l1 u₂) = κ₁ := congrArg (fun p => p.2.1) (Finset.mem_filter.mp hf₂).2
                have m1 : κ₁ * (X1 u₁) ^ k = slotVal l1 u₁ := by
                  rw [← hc1_1]
                  exact multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu₁_T hoth.2.1).1; omega) hel1
                have m2 : κ₁ * (X1 u₂) ^ k = slotVal l1 u₂ := by
                  rw [← hc1_2]
                  exact multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu₂_T hoth.2.1).1; omega) hel1
                rw [← m1, ← m2, heq.1]
              have hs2_eq : slotVal l2 u₁ = slotVal l2 u₂ := by
                have hc2_1 : multCofactor e2 (slotVal l2 u₁) = κ₂ := congrArg (fun p => p.2.2) (Finset.mem_filter.mp hf₁).2
                have hc2_2 : multCofactor e2 (slotVal l2 u₂) = κ₂ := congrArg (fun p => p.2.2) (Finset.mem_filter.mp hf₂).2
                have m1 : κ₂ * (X2 u₁) ^ k = slotVal l2 u₁ := by
                  rw [← hc2_1]
                  exact multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu₁_T hoth.2.2.1).1; omega) hel2
                have m2 : κ₂ * (X2 u₂) ^ k = slotVal l2 u₂ := by
                  rw [← hc2_2]
                  exact multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu₂_T hoth.2.2.1).1; omega) hel2
                rw [← m1, ← m2, heq.2]
              exact hstr.2.2.2.2.2.2.2.2.2 l1 hoth.2.1 l2 hoth.2.2.1 hoth.2.2.2.2.2.1
                u₁ hu₁_T u₂ hu₂_T hs1_eq hs2_eq
            have hPrim : ∀ pt ∈ PrimBox, 0 < pt.2 ∧ Int.gcd pt.1 pt.2 = 1 ∧
                inCongLat Q (t : ℤ) pt ∧ |(pt.1 : ℝ) - θ * (pt.2 : ℝ)| ≤ H₁ ∧ |(pt.2 : ℝ)| ≤ H₂ := by
              intro pt hpt
              rcases Finset.mem_image.mp hpt with ⟨u, hu, rfl⟩
              have hf := (Finset.mem_filter.mp hu).1
              have hlat := (Finset.mem_filter.mp hu).2
              have hu_T := (Finset.mem_filter.mp hf).1
              have hu_abc := hstr.2.2.2.2.2.2.2.2.1 u hu_T
              have hc1_u : multCofactor e1 (slotVal l1 u) = κ₁ := congrArg (fun p => p.2.1) (Finset.mem_filter.mp hf).2
              have hc2_u : multCofactor e2 (slotVal l2 u) = κ₂ := congrArg (fun p => p.2.2) (Finset.mem_filter.mp hf).2
              have hm1 : κ₁ * (X1 u) ^ k = slotVal l1 u := by
                rw [← hc1_u]
                exact multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu_T hoth.2.1).1; omega) hel1
              have hm2 : κ₂ * (X2 u) ^ k = slotVal l2 u := by
                rw [← hc2_u]
                exact multCofactor_mul_pow_eq hk1 (by have := (slot_dyadic_bounds hu_T hoth.2.2.1).1; omega) hel2
              have hcop12 : Nat.Coprime (X1 u) (X2 u) :=
                ((hu_abc.2.2.2.2 l1 hoth.2.1 l2 hoth.2.2.1 hoth.2.2.2.2.2.1).coprime_dvd_left
                  ⟨κ₁ * (X1 u) ^ (k - 1), by
                    rw [← hm1]; (conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]); ring⟩).coprime_dvd_right
                  ⟨κ₂ * (X2 u) ^ (k - 1), by
                    rw [← hm2]; (conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]); ring⟩
              have hx1_le : (X1 u : ℝ) ≤ 4194304 * B1 := (slot_mult_bounds hu_T hoth.2.1 hnod1 hel1).1.2
              have hx2_le : (X2 u : ℝ) ≤ 4194304 * B2 := (slot_mult_bounds hu_T hoth.2.2.1 hnod2 hel2).1.2
              have hsw := sheared_width_bound hY hc hoth_eq hk1 hκ₁_1 hκ₂_1 hu_T hx1_le hm1 hm2
              refine ⟨by dsimp; exact_mod_cast multBase_pos k e2 _, hcop12, hlat, hsw, ?_⟩
              dsimp; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
              exact hx2_le
            have hlat_bd := card_prim_sheared_lattice_le Q hQ1 (t : ℤ) θ H₁ H₂ hH₁ hH₂ PrimBox hPrim
            rw [hSub_eq]
            have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
            have hdiv_Q : 36 * H₁ * H₂ / (Q : ℝ) ≤ (2 ^ 74 : ℝ) * U_cl := by
              have h1 : 36 * H₁ * H₂ / (Q : ℝ) ≤ 36 * H₁ * H₂ / S_j :=
                div_le_div_of_nonneg_left (by positivity) hSj_pos hQ_ge_Sj
              have h2 : 36 * H₁ * H₂ / S_j = (36 * 16777216 * 4194304 * 4194304 : ℝ) * U_cl := by
                dsimp [H₁, H₂, U_cl]; ring
              have h3 : (36 * 16777216 * 4194304 * 4194304 : ℝ) ≤ (2 ^ 74 : ℝ) := by norm_num
              exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 hU_pos.le))
            linarith
          have hRoots_r : (Roots.card : ℝ) ≤ C_crt * (Y : ℝ) ^ η' := by
            have h2k_12 : (2 * k) ^ Q.primeFactors.card ≤ 12 ^ Q.primeFactors.card :=
              Nat.pow_le_pow_left (by omega) _
            have h1 : (Roots.card : ℝ) ≤ ((12 ^ Q.primeFactors.card : ℕ) : ℝ) := by
              exact_mod_cast hRoots_card.trans h2k_12
            exact h1.trans ((hcrt_bd Q hQ1).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ_le_Y) hη'.le) (by positivity)))
          calc (Fib.card : ℝ)
              ≤ ((Roots.biUnion fun t => Fib.filter fun u => inCongLat Q (t : ℤ) ((X1 u : ℤ), (X2 u : ℤ))).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hFib_union
            _ ≤ ∑ t ∈ Roots, ((Fib.filter fun u => inCongLat Q (t : ℤ) ((X1 u : ℤ), (X2 u : ℤ))).card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ Roots, (1 + (2 ^ 74 : ℝ) * U_cl) := Finset.sum_le_sum hsub_t
            _ = (Roots.card : ℝ) * (1 + (2 ^ 74 : ℝ) * U_cl) := by simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C_crt * (Y : ℝ) ^ η') * (1 + (2 ^ 74 : ℝ) * U_cl) :=
                mul_le_mul_of_nonneg_right hRoots_r (by positivity)
            _ = C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 74 : ℝ) * U_cl) := by ring
        -- Sum over `Keys`
        let K_cl : ℝ := (2 ^ 100 : ℝ) * C_rad ^ 3 * C_crt
        have hT_fib : T.card = ∑ key ∈ Keys, (T.filter fun u => fibKey u = key).card :=
          Finset.card_eq_sum_card_fiberwise (fun _ hu => Finset.mem_image_of_mem fibKey hu)
        have hT_bd : v dIdx ≤ K_cl * (Y : ℝ) ^ (4 * η') * F_cl * max 1 U_cl := by
          have hmax_u : 1 + (2 ^ 74 : ℝ) * U_cl ≤ (2 ^ 75 : ℝ) * max 1 U_cl := by
            by_cases h1 : U_cl ≤ 1
            · rw [max_eq_left h1]; linarith
            · rw [max_eq_right (le_of_lt (not_le.mp h1))]; linarith
          have hrpow4 : (Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η' = (Y : ℝ) ^ (4 * η') := by
            rw [← Real.rpow_add hY_pos]; congr 1; ring
          dsimp only [v]
          rw [cellVec_dIdx hne, hT_fib, Nat.cast_sum]
          calc ∑ key ∈ Keys, ((T.filter fun u => fibKey u = key).card : ℝ)
              ≤ ∑ _key ∈ Keys, (C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 74 : ℝ) * U_cl)) :=
                Finset.sum_le_sum hfib_bd
            _ = (Keys.card : ℝ) * (C_crt * (Y : ℝ) ^ η' * (1 + (2 ^ 74 : ℝ) * U_cl)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((256 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_cl) *
                (C_crt * (Y : ℝ) ^ η' * ((2 ^ 75 : ℝ) * max 1 U_cl)) :=
                mul_le_mul hKeys_card
                  (mul_le_mul_of_nonneg_left hmax_u (by positivity))
                  (by positivity) (mul_nonneg (by positivity) hF_pos.le)
            _ = ((2 ^ 99 : ℝ) * C_rad ^ 3 * C_crt) * ((Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η') *
                  F_cl * max 1 U_cl := by ring
            _ ≤ K_cl * (Y : ℝ) ^ (4 * η') * F_cl * max 1 U_cl := by
                rw [hrpow4]; dsimp [K_cl]
                have h99 : (2 ^ 99 : ℝ) ≤ (2 ^ 100 : ℝ) := by norm_num
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h99 (by positivity)) (by positivity))
                      (by positivity)) hF_pos.le) (le_max_of_le_left zero_le_one)
        -- Evaluate `t0` and `t1`
        let qk : Int := 60 / (k : Int)
        let init := addTerms zeroVec [(dIdx, 60), (vIdx l1, -60), (vIdx l2, -60)]
        have hinit_len : init.length = numVars := by
          dsimp [init]; rw [length_addTerms]; simp [zeroVec]
        have hinit_eval : evalCoeffs init v 0 =
            (v dIdx * (v (vIdx l1))⁻¹ * (v (vIdx l2))⁻¹) ^ (60 : ℕ) := by
          dsimp [init]
          rw [evalCoeffs_addTerms zeroVec hv_pos _
            (by intro q hq; simp only [zeroVec, List.length_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                rcases hq with rfl | rfl | rfl <;> (dsimp [dIdx, vIdx, numVars]; omega)),
            evalCoeffs_zeroVec]
          simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow60_eq, zpow_neg60_eq]
          ring
        let addCl0 (vec : List Int) (l : ℕ) (el : List ℕ) : List Int :=
          el.foldl (fun w m => if m == 0 then addTerm w (remIdx l) 60 else addTerm w (blockIdx l m) 60) vec
        let addCl1 (vec : List Int) (l : ℕ) (el : List ℕ) : List Int :=
          el.foldl (fun w m =>
            if m == 0 then addTerm (addTerm w (remIdx l) (60 - qk)) (wIdx l) (-qk)
            else addTerm w (blockIdx l m) (60 - (m : Int) * qk)) vec
        let t0 := addMaskTerms (addCl0 (addCl0 init l1 e1) l2 e2) tau jMask (-60) 0
        let t1 := addSigmaTerms (addMaskTerms (addCl1 (addCl1 init l1 e1) l2 e2) tau jMask (-60) 60) tau (-60)
        rw [← hsp]
        have hrpow240 : ((Y : ℝ) ^ (4 * η')) ^ (60 : ℕ) = (Y : ℝ) ^ (240 * η') := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ (4 * η')) 60, ← Real.rpow_mul hY_pos.le]
          congr 1; ring
        by_cases hbranch : U_cl ≤ 1
        · -- Branch 0: `(t0, 0)`
          refine ⟨(t0, 0), List.mem_cons_self, ?_⟩
          have hc0_1 := eval_addMultRad60 init hv_pos hoth.2.1 e1 hle6_1 hinit_len
          have hc0_2 := eval_addMultRad60 _ hv_pos hoth.2.2.1 e2 hle6_2 hc0_1.1
          refine ⟨by dsimp [t0]; rw [length_addMaskTerms]; exact hc0_2.1, ?_⟩
          change evalCoeffs t0 v 0 ≤ K_cl ^ 60 * (Y : ℝ) ^ (240 * η') * (Y : ℝ) ^ (0 : Int)
          dsimp only [t0]
          rw [evalCoeffs_addMaskTerms _ hv_pos hoth.1 jMask (-60) 0 hc0_2.1,
              hc0_2.2, hc0_1.2, hinit_eval]
          simp only [zpow_neg60_eq, zpow_zero, mul_one]
          have hquot : v dIdx * F_cl⁻¹ ≤ K_cl * (Y : ℝ) ^ (4 * η') := by
            rw [max_eq_left hbranch, mul_one] at hT_bd
            rw [← div_eq_mul_inv, div_le_iff₀ hF_pos]; exact hT_bd
          refine le_trans (b := (v dIdx * F_cl⁻¹) ^ (60 : ℕ)) (le_of_eq ?_) ?_
          · dsimp [F_cl]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
          calc (v dIdx * F_cl⁻¹) ^ (60 : ℕ)
              ≤ (K_cl * (Y : ℝ) ^ (4 * η')) ^ (60 : ℕ) :=
                pow_le_pow_left₀ (mul_nonneg (hv_pos _).le (inv_nonneg.mpr hF_pos.le)) hquot 60
            _ = K_cl ^ 60 * (Y : ℝ) ^ (240 * η') := by rw [mul_pow, hrpow240]
        · -- Branch 1: `(t1, -60)`
          refine ⟨(t1, -60), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have hc1_1 := eval_addCl1 init hv_pos hoth.2.1 hk_mul e1 hel1 hinit_len
          have hc1_2 := eval_addCl1 _ hv_pos hoth.2.2.1 hk_mul e2 hel2 hc1_1.1
          have hm_len : (addMaskTerms (addCl1 (addCl1 init l1 e1) l2 e2) tau jMask (-60) 60).length = numVars := by
            rw [length_addMaskTerms]; exact hc1_2.1
          refine ⟨by dsimp [t1]; rw [length_addSigmaTerms]; exact hm_len, ?_⟩
          change evalCoeffs t1 v 0 ≤ K_cl ^ 60 * (Y : ℝ) ^ (240 * η') * (Y : ℝ) ^ (-60 : Int)
          dsimp only [t1]
          rw [evalCoeffs_addSigmaTerms _ hv_pos hoth.1 (-60) hm_len,
              evalCoeffs_addMaskTerms _ hv_pos hoth.1 jMask (-60) 60 hc1_2.1,
              hc1_2.2, hc1_1.2, hinit_eval]
          change (σ_tau ^ (-60 : Int)) * _ ≤ _
          simp only [zpow_neg60_eq, zpow60_eq]
          have hgt1 : 1 ≤ U_cl := le_of_lt (not_le.mp hbranch)
          have hquot : v dIdx * F_cl⁻¹ * B1⁻¹ * B2⁻¹ * S_j * σ_tau⁻¹ ≤
              K_cl * (Y : ℝ) ^ (4 * η') * (Y : ℝ)⁻¹ := by
            rw [max_eq_right hgt1] at hT_bd
            have h1 : v dIdx ≤ (K_cl * (Y : ℝ) ^ (4 * η') * (Y : ℝ)⁻¹) * (F_cl * B1 * B2 * S_j⁻¹ * σ_tau) := by
              calc v dIdx ≤ K_cl * (Y : ℝ) ^ (4 * η') * F_cl * U_cl := hT_bd
                _ = (K_cl * (Y : ℝ) ^ (4 * η') * (Y : ℝ)⁻¹) * (F_cl * B1 * B2 * S_j⁻¹ * σ_tau) := by
                    dsimp [U_cl]; simp only [div_eq_mul_inv, mul_inv]; ring
            have hpos_den : 0 < F_cl * B1 * B2 * S_j⁻¹ * σ_tau := by positivity
            have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos_den.le)
            rw [mul_assoc _ (F_cl * B1 * B2 * S_j⁻¹ * σ_tau), mul_inv_cancel₀ hpos_den.ne', mul_one] at h2
            convert h2 using 1
            simp only [mul_inv, inv_inv]; ring
          refine le_trans (b := (v dIdx * F_cl⁻¹ * B1⁻¹ * B2⁻¹ * S_j * σ_tau⁻¹) ^ (60 : ℕ)) (le_of_eq ?_) ?_
          · dsimp [F_cl, S_j, B1, B2, σ_tau]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
          have hvd_pos : 0 < v dIdx := hv_pos dIdx
          have hnn : 0 ≤ v dIdx * F_cl⁻¹ * B1⁻¹ * B2⁻¹ * S_j * σ_tau⁻¹ := by positivity
          calc (v dIdx * F_cl⁻¹ * B1⁻¹ * B2⁻¹ * S_j * σ_tau⁻¹) ^ (60 : ℕ)
              ≤ (K_cl * (Y : ℝ) ^ (4 * η') * (Y : ℝ)⁻¹) ^ (60 : ℕ) := pow_le_pow_left₀ hnn hquot 60
            _ = K_cl ^ 60 * (Y : ℝ) ^ (240 * η') * ((Y : ℝ)⁻¹) ^ (60 : ℕ) := by
                rw [mul_pow, mul_pow, hrpow240]

/-! ## 4. Family 3: Inhomogeneous Congruence Lattice (`diffcl_sound`) -/

private lemma eval_addM60 (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l : ℕ} (hl : l < 3) (el : List ℕ) (hle6 : ∀ m ∈ el, m ≤ 6) (hlen : vec.length = numVars) :
    let out := el.foldl (fun w m => addTerm w (if m == 0 then remIdx l else blockIdx l m) 60) vec
    out.length = numVars ∧
    evalCoeffs out v 0 = (cellMultRad v l el) ^ (60 : ℕ) * evalCoeffs vec v 0 := by
  have heq : el.foldl (fun w m => addTerm w (if m == 0 then remIdx l else blockIdx l m) 60) vec =
      el.foldl (fun w m => if m == 0 then addTerm w (remIdx l) 60 else addTerm w (blockIdx l m) 60) vec := by
    congr 1; ext w m; cases m == 0 <;> rfl
  rw [heq]
  exact eval_addMultRad60 vec hv hl el hle6 hlen

private lemma eval_addSz_neg (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l div g r N_exp : ℕ} (hl : l < 3) (hdiv_eq : g * r = div)
    {q_int : Int} (hg_mul : (g : Int) * q_int = (N_exp : Int))
    (el : List ℕ) (hel : ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0)
    (hlen : vec.length = numVars) :
    let out := el.foldl (fun w m =>
      if m == 0 then addTerm (addTerm w (remIdx l) (-q_int)) (wIdx l) (-q_int)
      else addTerm w (blockIdx l m) ((-q_int) * (m : Int))) vec
    out.length = numVars ∧
    evalCoeffs out v 0 =
      (((cellMultBase v l div el) ^ r)⁻¹) ^ N_exp * evalCoeffs vec v 0 := by
  induction el generalizing vec with
  | nil => simp [cellMultBase, hlen]
  | cons m rest ih =>
    have hm := hel m List.mem_cons_self
    have hrest : ∀ x ∈ rest, if x = 0 then div = 1 else div ≤ x ∧ x ≤ 6 ∧ x % div = 0 :=
      fun x hx => hel x (List.mem_cons_of_mem _ hx)
    dsimp only at ih ⊢
    rw [List.foldl_cons]
    let vec1 := if m == 0 then addTerm (addTerm vec (remIdx l) (-q_int)) (wIdx l) (-q_int)
      else addTerm vec (blockIdx l m) ((-q_int) * (m : Int))
    have hv1_len : vec1.length = numVars := by
      dsimp [vec1]; split_ifs <;> simp [length_addTerm, hlen]
    have hv1_eval : evalCoeffs vec1 v 0 =
        (((if m == 0 then v (remIdx l) * v (wIdx l) else v (blockIdx l m) ^ (m / div)) ^ r)⁻¹) ^ N_exp *
        evalCoeffs vec v 0 := by
      dsimp [vec1]
      by_cases hm0 : m = 0
      · subst hm0
        have hd1 : div = 1 := by simpa using hm
        have hgr1 : g * r = 1 := hdiv_eq.trans hd1
        have hg1 : g = 1 := Nat.eq_one_of_mul_eq_one_right hgr1
        have hr1 : r = 1 := Nat.eq_one_of_mul_eq_one_left hgr1
        have hq_eq : q_int = (N_exp : Int) := by simpa [hg1] using hg_mul
        simp only [beq_self_eq_true, ↓reduceIte, hq_eq, hr1, pow_one]
        have hr_idx : remIdx l < numVars := by dsimp [remIdx, numVars]; omega
        have hw_idx : wIdx l < numVars := by dsimp [wIdx, numVars]; omega
        rw [evalCoeffs_addTerm _ hv (wIdx l) _ 0 (by rw [length_addTerm, hlen]; exact hw_idx),
            evalCoeffs_addTerm vec hv (remIdx l) _ 0 (hlen ▸ hr_idx)]
        simp only [Nat.zero_add, zpow_neg, zpow_natCast, mul_inv, ← inv_pow, mul_pow]
        ring
      · have hbeq : (m == 0) = false := beq_false_of_ne hm0
        simp only [hm0, ↓reduceIte] at hm
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hb : blockIdx l m < numVars := by dsimp [blockIdx, numVars]; omega
        rw [evalCoeffs_addTerm vec hv (blockIdx l m) _ 0 (hlen ▸ hb), Nat.zero_add]
        congr 1
        have hdiv_mul : (m / div) * (g * r) = m := by
          rw [hdiv_eq]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm.2.2)
        have hexp : (-q_int) * (m : Int) = -((((m / div) * r * N_exp : ℕ)) : Int) := by
          have hm_i : (m : Int) = (((m / div) * r : ℕ) : Int) * (g : Int) := by
            (conv_lhs => rw [← hdiv_mul]); push_cast; ring
          rw [hm_i]
          calc (-q_int) * ((((m / div) * r : ℕ) : Int) * (g : Int))
              = -((((m / div) * r : ℕ) : Int) * ((g : Int) * q_int)) := by ring
            _ = -((((m / div) * r : ℕ) : Int) * (N_exp : Int)) := by rw [hg_mul]
            _ = -((((m / div) * r * N_exp : ℕ)) : Int) := by push_cast; ring
        rw [hexp, zpow_neg, zpow_natCast, pow_mul, pow_mul, inv_pow]
    obtain ⟨hout_len, hout_eval⟩ := ih vec1 hrest hv1_len
    refine ⟨hout_len, ?_⟩
    rw [hout_eval, hv1_eval]
    unfold cellMultBase
    rw [List.foldr_cons, mul_pow, mul_inv, mul_pow]
    ring

set_option maxHeartbeats 1600000 in
/-- Theorem 3.4 (`diffCL`): Soundness of `SplitSpec.diffcl tau h ell e1 e2 jMask`. -/
theorem diffcl_sound {Y : ℕ} {c : CellIdx} {η' C_rad C_crt C_div6 : ℝ}
    (hY : 1 ≤ Y) (hc : c ∈ cellGrid Y) (hne : (cellTriples Y c).Nonempty)
    (hη' : 0 < η') (hC_rad1 : 1 ≤ C_rad) (hC_crt1 : 1 ≤ C_crt) (hC_div6_1 : 1 ≤ C_div6)
    (hrad_bd : ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η')
    (hcrt_bd : ∀ Q : ℕ, 1 ≤ Q → ((12 ^ Q.primeFactors.card : ℕ) : ℝ) ≤ C_crt * (Q : ℝ) ^ η')
    (hdiv6_bd : ∀ D : ℕ, 1 ≤ D → D ≤ Y ^ 6 → (D.divisors.card : ℝ) ≤ C_div6 * (Y : ℝ) ^ η')
    {tau h ell : ℕ} {e1 e2 : List ℕ} {jMask : ℕ} {brs : List LinRow}
    (hsp : splitBranches60 (.diffcl tau h ell e1 e2 jMask) = some brs) :
    ∃ b ∈ brs,
      RowHolds Y (((2 ^ 200 : ℝ) * C_rad ^ 3 * C_crt * C_div6) ^ 60 * (Y : ℝ) ^ (300 * η'))
        (cellVec Y c) b := by
  classical
  unfold splitBranches60 at hsp
  dsimp only at hsp
  cases hoth_eq : otherLetters tau with
  | none => rw [hoth_eq] at hsp; simp at hsp
  | some pair =>
    rcases pair with ⟨l1, l2⟩
    rw [hoth_eq] at hsp
    dsimp only at hsp
    cases hg1 : (1 ≤ h && h ≤ 6 && 1 ≤ ell && ell ≤ 6 && h != ell && jMask ≤ 127)
    · rw [hg1] at hsp; simp at hsp
    · rw [hg1] at hsp
      cases hg2 : (checkMultList e1 h true && checkMultList e2 ell true)
      · rw [hg2] at hsp; simp at hsp
      · rw [hg2] at hsp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsp
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg1 hg2
        have hh1 : 1 ≤ h := hg1.1.1.1.1.1
        have hh6 : h ≤ 6 := hg1.1.1.1.1.2
        have hell1 : 1 ≤ ell := hg1.1.1.1.2
        have hell6 : ell ≤ 6 := hg1.1.1.2
        have h_ne_ell : h ≠ ell := hg1.1.2
        obtain ⟨hnod1, _, hel1⟩ := checkMultList_spec hg2.1
        obtain ⟨hnod2, _, hel2⟩ := checkMultList_spec hg2.2
        have hle6_1 : ∀ m ∈ e1, m ≤ 6 := fun m hm => by
          have p := hel1 m hm; by_cases hm0 : m = 0 <;> [omega; (simp only [hm0, ↓reduceIte] at p; exact p.2.1)]
        have hle6_2 : ∀ m ∈ e2, m ≤ 6 := fun m hm => by
          have p := hel2 m hm; by_cases hm0 : m = 0 <;> [omega; (simp only [hm0, ↓reduceIte] at p; exact p.2.1)]
        let g := Nat.gcd h ell
        let s := h / g
        let d := ell / g
        let q2g : Int := 30 / (g : Int)
        let qg : Int := 60 / (g : Int)
        have harith : 1 ≤ g ∧ g ≤ 3 ∧ 1 ≤ s ∧ s ≤ 6 ∧ 1 ≤ d ∧ d ≤ 6 ∧
            ¬(s = 1 ∧ d = 1) ∧ g * s = h ∧ g * d = ell ∧
            (g : Int) * q2g = 30 ∧ (g : Int) * qg = 60 := by
          dsimp [g, s, d, q2g, qg]
          have hh_c : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
          have hl_c : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 := by omega
          rcases hh_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hl_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try contradiction) <;> decide
        have hoth := otherLetters_spec hoth_eq
        have hstr := cell_abc_structure hc
        obtain ⟨sgn, hsgn, hcongr_tau⟩ := other_slots_congr_sign hc hoth_eq
        let v := cellVec Y c
        have hv_pos : ∀ j, 0 < v j := cellVec_pos Y c
        have hvd_pos : 0 < v dIdx := hv_pos dIdx
        have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
        have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
        have hC_rad_pos : 0 < C_rad := zero_lt_one.trans_le hC_rad1
        have hC_crt_pos : 0 < C_crt := zero_lt_one.trans_le hC_crt1
        have hC_div6_pos : 0 < C_div6 := zero_lt_one.trans_le hC_div6_1
        let T := cellTriples Y c
        let F_dc : ℝ :=
          (v (vIdx l1) / cellMultRad v l1 e1) *
          (v (vIdx l2) / cellMultRad v l2 e2) *
          cellMaskRad v tau jMask
        let B1 : ℝ := cellMultBase v l1 h e1
        let B2 : ℝ := cellMultBase v l2 ell e2
        let A1 : ℝ := B1 ^ s
        let A2 : ℝ := B2 ^ d
        let S_j : ℝ := cellMaskSize v tau jMask
        let σ_tau : ℝ := cellSigma v tau
        have hF_pos : 0 < F_dc := mul_pos (mul_pos
          (div_pos (hv_pos _) (cellMultRad_pos hv_pos _ _))
          (div_pos (hv_pos _) (cellMultRad_pos hv_pos _ _)))
          (cellMaskRad_pos hv_pos _ _)
        have hA1_pos : 0 < A1 := pow_pos (cellMultBase_pos hv_pos _ _ _) s
        have hA2_pos : 0 < A2 := pow_pos (cellMultBase_pos hv_pos _ _ _) d
        have hSj_pos : 0 < S_j := cellMaskSize_pos hv_pos _ _
        have hσ_pos : 0 < σ_tau := cellSigma_pos hv_pos _
        -- `B1 ≥ 1` and `B2 ≥ 1` (`e` coordinates in `cellVec` are `≥ 1`)
        have hB1_ge1 : 1 ≤ B1 := by
          dsimp [B1, cellMultBase]
          have h1 : ∀ sub : List ℕ, 1 ≤ sub.foldr (fun m acc =>
              (if m == 0 then v (remIdx l1) * v (wIdx l1) else v (blockIdx l1 m) ^ (m / h)) * acc) 1 := by
            intro sub; induction sub with
            | nil => simp
            | cons m rest ih =>
              rw [List.foldr_cons]; apply one_le_mul_of_one_le_of_one_le _ ih
              split_ifs
              · exact one_le_mul_of_one_le_of_one_le (cellVec_ge_one Y c _) (cellVec_ge_one Y c _)
              · exact one_le_pow₀ (cellVec_ge_one Y c _)
          exact h1 e1
        have hB2_ge1 : 1 ≤ B2 := by
          dsimp [B2, cellMultBase]
          have h1 : ∀ sub : List ℕ, 1 ≤ sub.foldr (fun m acc =>
              (if m == 0 then v (remIdx l2) * v (wIdx l2) else v (blockIdx l2 m) ^ (m / ell)) * acc) 1 := by
            intro sub; induction sub with
            | nil => simp
            | cons m rest ih =>
              rw [List.foldr_cons]; apply one_le_mul_of_one_le_of_one_le _ ih
              split_ifs
              · exact one_le_mul_of_one_le_of_one_le (cellVec_ge_one Y c _) (cellVec_ge_one Y c _)
              · exact one_le_pow₀ (cellVec_ge_one Y c _)
          exact h1 e2
        -- Group `T` by `(Q, κ₁, κ₂)`
        let fibKey (u : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
          (maskVal jMask (slotVal tau u), multCofactor e1 (slotVal l1 u), multCofactor e2 (slotVal l2 u))
        let Keys := T.image fibKey
        have hKeys_card : (Keys.card : ℝ) ≤ (256 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_dc := by
          have hsub : Keys ⊆
              (T.image fun u => maskVal jMask (slotVal tau u)) ×ˢ
              (T.image fun u => multCofactor e1 (slotVal l1 u)) ×ˢ
              (T.image fun u => multCofactor e2 (slotVal l2 u)) := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu,
              Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩⟩
          have hcQ := card_image_maskVal_le (c := c) hY hrad_bd hoth.1 jMask
          have hc1 := card_image_multCofactor_le (c := c) hY (by positivity) hη'.le hrad_bd hoth.2.1 hh1 hnod1 hel1
          have hc2 := card_image_multCofactor_le (c := c) hY (by positivity) hη'.le hrad_bd hoth.2.2.1 hell1 hnod2 hel2
          have hQ256 : 128 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask ≤
              256 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask := by
            have := cellMaskRad_pos hv_pos tau jMask
            nlinarith [Real.rpow_pos_of_pos hY_pos η']
          have hprod : (Keys.card : ℝ) ≤
              ((T.image fun u => maskVal jMask (slotVal tau u)).card : ℝ) *
              (((T.image fun u => multCofactor e1 (slotVal l1 u)).card : ℝ) *
               ((T.image fun u => multCofactor e2 (slotVal l2 u)).card : ℝ)) := by
            have h := Finset.card_le_card hsub
            simp only [Finset.card_product] at h; exact_mod_cast h
          have hrpow3 : (Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (3 * η') := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
          have hdQ_nn : 0 ≤ 256 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask :=
            mul_nonneg (by positivity) (cellMaskRad_pos hv_pos _ _).le
          have hd1_nn : 0 ≤ 256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx l1) / cellMultRad v l1 e1) :=
            mul_nonneg (by positivity) (div_nonneg (hv_pos _).le (cellMultRad_pos hv_pos _ _).le)
          calc (Keys.card : ℝ)
              ≤ (256 * C_rad * (Y : ℝ) ^ η' * cellMaskRad v tau jMask) *
                ((256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx l1) / cellMultRad v l1 e1)) *
                 (256 * C_rad * (Y : ℝ) ^ η' * (v (vIdx l2) / cellMultRad v l2 e2))) :=
                hprod.trans (mul_le_mul (hcQ.trans hQ256)
                  (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) hd1_nn)
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hdQ_nn)
            _ = (256 * C_rad) ^ 3 * ((Y : ℝ) ^ η' * (Y : ℝ) ^ η' * (Y : ℝ) ^ η') * F_dc := by
                dsimp [F_dc]; ring
            _ = (256 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_dc := by rw [hrpow3]
        -- Target ratios `U1`, `U2_s1`, `U2_d1`
        let U1 : ℝ := A1 * A2 * σ_tau / (S_j * (Y : ℝ))
        let U2_s1 : ℝ := A2 * (A1 * σ_tau / (S_j * (Y : ℝ))) ^ (2 : ℕ)
        let U2_d1 : ℝ := A1 * (A2 * σ_tau / (S_j * (Y : ℝ))) ^ (2 : ℕ)
        let U_target : ℝ :=
          if s = 1 then max U1 U2_s1
          else if d = 1 then max U1 U2_d1
          else U1
        have hU_target_pos : 0 < U_target := by
          dsimp [U_target]; split_ifs
          · exact lt_max_of_lt_left (by dsimp [U1]; positivity)
          · exact lt_max_of_lt_left (by dsimp [U1]; positivity)
          · dsimp [U1]; positivity
        let M6 : ℝ := C_div6 * (Y : ℝ) ^ η'
        have hM6_ge1 : 1 ≤ M6 := one_le_mul_of_one_le_of_one_le hC_div6_1 (Real.one_le_rpow hY1 hη'.le)
        -- Helper: for `2 ≤ r ≤ 6`, any fixed `w ≠ 0` has `≤ M6` pairs `(z₁, z₂) ∈ Icc 1 Y ×ˢ Icc 1 Y` with `z₁^r - z₂^r = w`
        have hpow_diff_M6 : ∀ {r : ℕ}, 2 ≤ r → r ≤ 6 → ∀ w : ℤ, w ≠ 0 →
            (((Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun xy => (xy.1 : ℤ) ^ r - (xy.2 : ℤ) ^ r = w).card : ℝ) ≤ M6 := by
          intro r hr2 hr6 w hw
          let P_sol := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun xy => (xy.1 : ℤ) ^ r - (xy.2 : ℤ) ^ r = w
          change (P_sol.card : ℝ) ≤ M6
          by_cases hP_ne : P_sol.Nonempty
          · obtain ⟨⟨z₁, z₂⟩, hz⟩ := hP_ne
            have hf := Finset.mem_filter.mp hz
            have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hf.1).1
            have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hf.1).2
            have hw_abs : w.natAbs ≤ Y ^ 6 := by
              have hz1_le : z₁ ^ r ≤ Y ^ 6 :=
                (Nat.pow_le_pow_left hp1.2 r).trans (Nat.pow_le_pow_right hY hr6)
              have hz2_le : z₂ ^ r ≤ Y ^ 6 :=
                (Nat.pow_le_pow_left hp2.2 r).trans (Nat.pow_le_pow_right hY hr6)
              have hw_eq := hf.2
              dsimp only at hw_eq
              rw [← Nat.cast_pow, ← Nat.cast_pow] at hw_eq
              have : w.natAbs ≤ max (z₁ ^ r) (z₂ ^ r) := by omega
              exact this.trans (max_le hz1_le hz2_le)
            have hw_pos : 1 ≤ w.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hw)
            exact (Nat.cast_le.mpr (card_pow_diff_eq_le_divisors Y hr2 hw)).trans
              (hdiv6_bd w.natAbs hw_pos hw_abs)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.card_empty, Nat.cast_zero]
            exact zero_le_one.trans hM6_ge1
        -- Bound each `(Q, κ₁, κ₂)` fiber by `C_crt * Y^η' * 2^170 * M6 * sqrt (max 1 U_target)`
        have hfib_bd : ∀ key ∈ Keys,
            ((T.filter fun u => fibKey u = key).card : ℝ) ≤
              C_crt * (Y : ℝ) ^ η' * ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target)) := by
          intro key hkey
          let Fib := T.filter fun u => fibKey u = key
          rcases Finset.mem_image.mp hkey with ⟨u₀, hu₀, hkey_eq⟩
          have hu₀_fib : u₀ ∈ Fib := Finset.mem_filter.mpr ⟨hu₀, hkey_eq⟩
          let Q := key.1
          let κ₁ := key.2.1
          let κ₂ := key.2.2
          have hQ_eq₀ : Q = maskVal jMask (slotVal tau u₀) := (congrArg Prod.fst hkey_eq).symm
          have hκ₁_eq₀ : κ₁ = multCofactor e1 (slotVal l1 u₀) := (congrArg (fun p => p.2.1) hkey_eq).symm
          have hκ₂_eq₀ : κ₂ = multCofactor e2 (slotVal l2 u₀) := (congrArg (fun p => p.2.2) hkey_eq).symm
          have hQ1 : 1 ≤ Q := hQ_eq₀ ▸ maskVal_pos _ _
          have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
          have hκ₁_1 : 1 ≤ κ₁ := hκ₁_eq₀ ▸ multCofactor_pos _ _
          have hκ₂_1 : 1 ≤ κ₂ := hκ₂_eq₀ ▸ multCofactor_pos _ _
          have hQ_le_Y : Q ≤ Y := hQ_eq₀ ▸
            (maskVal_le_self jMask (slot_dyadic_bounds hu₀ hoth.1).1).trans
              (slot_dyadic_bounds hu₀ hoth.1).2.1
          have hQ_ge_Sj : S_j ≤ (Q : ℝ) := by
            dsimp only [S_j, v]
            rw [← natMaskSize_eq_cellMaskSize hu₀ hoth.1 jMask, hQ_eq₀]
            exact_mod_cast (slot_mask_bounds hu₀ hoth.1 jMask).2.1.1
          have hu₀_abc := hstr.2.2.2.2.2.2.2.2.1 u₀ hu₀
          have hQdvd₀ : Q ∣ slotVal tau u₀ :=
            hQ_eq₀ ▸ maskVal_dvd_self jMask (by have := (slot_dyadic_bounds hu₀ hoth.1).1; omega)
          have hκ₁_dvd₀ : κ₁ ∣ slotVal l1 u₀ := ⟨(multBase h e1 (slotVal l1 u₀)) ^ h,
            (hκ₁_eq₀ ▸ multCofactor_mul_pow_eq hh1 (by have := (slot_dyadic_bounds hu₀ hoth.2.1).1; omega) hel1).symm⟩
          have hκ₂_dvd₀ : κ₂ ∣ slotVal l2 u₀ := ⟨(multBase ell e2 (slotVal l2 u₀)) ^ ell,
            (hκ₂_eq₀ ▸ multCofactor_mul_pow_eq hell1 (by have := (slot_dyadic_bounds hu₀ hoth.2.2.1).1; omega) hel2).symm⟩
          have hcop_κ₁Q : Nat.Coprime κ₁ Q :=
            (hu₀_abc.2.2.2.2 l1 hoth.2.1 tau hoth.1 hoth.2.2.2.1.symm).coprime_dvd_left hκ₁_dvd₀
              |>.coprime_dvd_right hQdvd₀
          have hcop_κ₂Q : Nat.Coprime κ₂ Q :=
            (hu₀_abc.2.2.2.2 l2 hoth.2.2.1 tau hoth.1 hoth.2.2.2.2.1.symm).coprime_dvd_left hκ₂_dvd₀
              |>.coprime_dvd_right hQdvd₀
          obtain ⟨Roots, hRoots_card, hRoots_cop, hRoots_lat⟩ :=
            exists_crt_lattice Q g κ₁ κ₂ hQ1 harith.1 hcop_κ₁Q hcop_κ₂Q sgn hsgn
          let xBase (u : ℕ × ℕ × ℕ) : ℕ := multBase h e1 (slotVal l1 u)
          let yBase (u : ℕ × ℕ × ℕ) : ℕ := multBase ell e2 (slotVal l2 u)
          let Z1 (u : ℕ × ℕ × ℕ) : ℕ := (xBase u) ^ s
          let Z2 (u : ℕ × ℕ × ℕ) : ℕ := (yBase u) ^ d
          have hx_props : ∀ u ∈ Fib,
              1 ≤ xBase u ∧ xBase u ≤ Y ∧ (xBase u : ℝ) ≤ 4194304 * B1 ∧
              κ₁ * (Z1 u) ^ g = slotVal l1 u := by
            intro u hu
            have hu_T := (Finset.mem_filter.mp hu).1
            have hκ₁u : multCofactor e1 (slotVal l1 u) = κ₁ := congrArg (fun p => p.2.1) (Finset.mem_filter.mp hu).2
            have hm1 : κ₁ * (xBase u) ^ h = slotVal l1 u :=
              hκ₁u ▸ multCofactor_mul_pow_eq hh1 (by have := (slot_dyadic_bounds hu_T hoth.2.1).1; omega) hel1
            have hx_le_Y : xBase u ≤ Y :=
              ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_left _ hκ₁_1).trans_eq hm1)).trans
                (slot_dyadic_bounds hu_T hoth.2.1).2.1
            have hzg : (Z1 u) ^ g = (xBase u) ^ h := by
              dsimp [Z1]; rw [← pow_mul, mul_comm, harith.2.2.2.2.2.2.2.1]
            exact ⟨multBase_pos h e1 _, hx_le_Y, (slot_mult_bounds hu_T hoth.2.1 hnod1 hel1).1.2, hzg ▸ hm1⟩
          have hy_props : ∀ u ∈ Fib,
              1 ≤ yBase u ∧ yBase u ≤ Y ∧ (yBase u : ℝ) ≤ 4194304 * B2 ∧
              κ₂ * (Z2 u) ^ g = slotVal l2 u := by
            intro u hu
            have hu_T := (Finset.mem_filter.mp hu).1
            have hκ₂u : multCofactor e2 (slotVal l2 u) = κ₂ := congrArg (fun p => p.2.2) (Finset.mem_filter.mp hu).2
            have hm2 : κ₂ * (yBase u) ^ ell = slotVal l2 u :=
              hκ₂u ▸ multCofactor_mul_pow_eq hell1 (by have := (slot_dyadic_bounds hu_T hoth.2.2.1).1; omega) hel2
            have hy_le_Y : yBase u ≤ Y :=
              ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_left _ hκ₂_1).trans_eq hm2)).trans
                (slot_dyadic_bounds hu_T hoth.2.2.1).2.1
            have hzg : (Z2 u) ^ g = (yBase u) ^ ell := by
              dsimp [Z2]; rw [← pow_mul, mul_comm, harith.2.2.2.2.2.2.2.2.1]
            exact ⟨multBase_pos ell e2 _, hy_le_Y, (slot_mult_bounds hu_T hoth.2.2.1 hnod2 hel2).1.2, hzg ▸ hm2⟩
          have hFib_union : Fib ⊆ Roots.biUnion (fun t =>
              Fib.filter fun u => inCongLat Q (t : ℤ) ((Z1 u : ℤ), (Z2 u : ℤ))) := by
            intro u hu
            have hu_T := (Finset.mem_filter.mp hu).1
            have hu_abc := hstr.2.2.2.2.2.2.2.2.1 u hu_T
            have hQu : maskVal jMask (slotVal tau u) = Q := congrArg Prod.fst (Finset.mem_filter.mp hu).2
            have hQdvd_u : Q ∣ slotVal tau u :=
              hQu ▸ maskVal_dvd_self jMask (by have := (slot_dyadic_bounds hu_T hoth.1).1; omega)
            have hxp := hx_props u hu
            have hyp := hy_props u hu
            have hcop_z1Q : Nat.Coprime (Z1 u) Q :=
              ((hu_abc.2.2.2.2 l1 hoth.2.1 tau hoth.1 hoth.2.2.2.1.symm).coprime_dvd_left
                ⟨κ₁ * (Z1 u) ^ (g - 1), by
                  rw [← hxp.2.2.2]; (conv_lhs => rw [show g = 1 + (g - 1) by have := harith.1; omega, pow_add, pow_one]); ring⟩).coprime_dvd_right hQdvd_u
            have hcop_z2Q : Nat.Coprime (Z2 u) Q :=
              ((hu_abc.2.2.2.2 l2 hoth.2.2.1 tau hoth.1 hoth.2.2.2.2.1.symm).coprime_dvd_left
                ⟨κ₂ * (Z2 u) ^ (g - 1), by
                  rw [← hyp.2.2.2]; (conv_lhs => rw [show g = 1 + (g - 1) by have := harith.1; omega, pow_add, pow_one]); ring⟩).coprime_dvd_right hQdvd_u
            have hdvd_diff : (Q : ℤ) ∣ ((κ₁ : ℤ) * (Z1 u : ℤ) ^ g - sgn * (κ₂ : ℤ) * (Z2 u : ℤ) ^ g) := by
              have h := hcongr_tau u hu_T Q hQdvd_u
              have hm1_z : (slotVal l1 u : ℤ) = (κ₁ : ℤ) * (Z1 u : ℤ) ^ g := by exact_mod_cast hxp.2.2.2.symm
              have hm2_z : (slotVal l2 u : ℤ) = (κ₂ : ℤ) * (Z2 u : ℤ) ^ g := by exact_mod_cast hyp.2.2.2.symm
              rw [hm1_z, hm2_z, ← mul_assoc] at h; exact h
            obtain ⟨t, ht_in, ht_lat⟩ := hRoots_lat (Z1 u) (Z2 u) hcop_z1Q hcop_z2Q hdvd_diff
            exact Finset.mem_biUnion.mpr ⟨t, ht_in, Finset.mem_filter.mpr ⟨hu, ht_lat⟩⟩
          -- Bound each `t`-subfiber `Sub`
          let la := (permSlots c.1).1
          let θ : ℝ := if tau = la then ((κ₂ : ℝ) / (κ₁ : ℝ)) ^ ((1 : ℝ) / (g : ℝ)) else 0
          let X_max : ℝ := 4194304 * B1
          let Y_max : ℝ := 4194304 * B2
          let H₁ : ℝ := 16777216 * X_max ^ s * σ_tau / (Y : ℝ)
          let H₂ : ℝ := Y_max ^ d
          let W₂ : ℝ := 33554432 * Y_max ^ d * σ_tau / (Y : ℝ)
          have hH₁ : 0 < H₁ := by dsimp [H₁, X_max]; have := cellMultBase_pos hv_pos l1 h e1; positivity
          have hH₂ : 0 < H₂ := by dsimp [H₂, Y_max]; have := cellMultBase_pos hv_pos l2 ell e2; positivity
          have hXs_le : X_max ^ s ≤ (2 ^ 132 : ℝ) * A1 := by
            dsimp [X_max, A1]; rw [mul_pow]
            have : (4194304 : ℝ) ^ s ≤ (2 ^ 132 : ℝ) := by
              have hs_c : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by have := harith.2.2.1; have := harith.2.2.2.1; omega
              rcases hs_c with hs | hs | hs | hs | hs | hs <;> (rw [hs]; norm_num)
            exact mul_le_mul_of_nonneg_right this hA1_pos.le
          have hYd_le : Y_max ^ d ≤ (2 ^ 132 : ℝ) * A2 := by
            dsimp [Y_max, A2]; rw [mul_pow]
            have : (4194304 : ℝ) ^ d ≤ (2 ^ 132 : ℝ) := by
              have hd_c : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by have := harith.2.2.2.2.1; have := harith.2.2.2.2.2.1; omega
              rcases hd_c with hd | hd | hd | hd | hd | hd <;> (rw [hd]; norm_num)
            exact mul_le_mul_of_nonneg_right this hA2_pos.le
          have hH1_U : H₁ ≤ (2 ^ 156 : ℝ) * A1 * σ_tau / (Y : ℝ) := by
            dsimp [H₁]
            have : 16777216 * X_max ^ s ≤ (2 ^ 156 : ℝ) * A1 := by linarith
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hσ_pos.le) hY_pos.le
          have hW2_U : W₂ ≤ (2 ^ 157 : ℝ) * A2 * σ_tau / (Y : ℝ) := by
            dsimp [W₂]
            have : 33554432 * Y_max ^ d ≤ (2 ^ 157 : ℝ) * A2 := by linarith
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hσ_pos.le) hY_pos.le
          have hHHQ_le : H₁ * H₂ / (Q : ℝ) ≤ (2 ^ 288 : ℝ) * U1 := by
            have h1 : H₁ * H₂ / (Q : ℝ) ≤ H₁ * H₂ / S_j :=
              div_le_div_of_nonneg_left (by positivity) hSj_pos hQ_ge_Sj
            have h2 : H₁ * H₂ ≤ ((2 ^ 156 : ℝ) * A1 * σ_tau / (Y : ℝ)) * ((2 ^ 132 : ℝ) * A2) :=
              mul_le_mul hH1_U hYd_le hH₂.le (by positivity)
            calc H₁ * H₂ / (Q : ℝ) ≤ H₁ * H₂ / S_j := h1
              _ ≤ (((2 ^ 156 : ℝ) * A1 * σ_tau / (Y : ℝ)) * ((2 ^ 132 : ℝ) * A2)) / S_j :=
                  div_le_div_of_nonneg_right h2 hSj_pos.le
              _ = (2 ^ 288 : ℝ) * U1 := by dsimp [U1]; ring
          have hsub_t : ∀ t ∈ Roots,
              ((Fib.filter fun u => inCongLat Q (t : ℤ) ((Z1 u : ℤ), (Z2 u : ℤ))).card : ℝ) ≤
                (2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target) := by
            intro t ht_in
            have ht_cop : Nat.Coprime t Q := (hRoots_cop t ht_in).2
            let Sub := Fib.filter fun u => inCongLat Q (t : ℤ) ((Z1 u : ℤ), (Z2 u : ℤ))
            let ptMap (u : ℕ × ℕ × ℕ) : ℤ × ℤ := ((Z1 u : ℤ), (Z2 u : ℤ))
            let PrimBox := Sub.image ptMap
            have hxy_inj : ∀ u₁ ∈ Sub, ∀ u₂ ∈ Sub, (xBase u₁, yBase u₁) = (xBase u₂, yBase u₂) → u₁ = u₂ := by
              intro u₁ hu₁ u₂ hu₂ heq
              simp only [Prod.mk.injEq] at heq
              have hf₁ := (Finset.mem_filter.mp hu₁).1
              have hf₂ := (Finset.mem_filter.mp hu₂).1
              have hu₁_T := (Finset.mem_filter.mp hf₁).1
              have hu₂_T := (Finset.mem_filter.mp hf₂).1
              have hs1 : slotVal l1 u₁ = slotVal l1 u₂ := by
                rw [← (hx_props u₁ hf₁).2.2.2, ← (hx_props u₂ hf₂).2.2.2]; dsimp [Z1]; rw [heq.1]
              have hs2 : slotVal l2 u₁ = slotVal l2 u₂ := by
                rw [← (hy_props u₁ hf₁).2.2.2, ← (hy_props u₂ hf₂).2.2.2]; dsimp [Z2]; rw [heq.2]
              exact hstr.2.2.2.2.2.2.2.2.2 l1 hoth.2.1 l2 hoth.2.2.1 hoth.2.2.2.2.2.1
                u₁ hu₁_T u₂ hu₂_T hs1 hs2
            have hSub_eq : Sub.card = PrimBox.card := by
              symm; apply Finset.card_image_of_injOn
              intro u₁ hu₁ u₂ hu₂ heq
              simp only [ptMap, Prod.mk.injEq, Nat.cast_inj] at heq
              have hx_eq : xBase u₁ = xBase u₂ :=
                Nat.pow_left_injective (by have := harith.2.2.1; omega : s ≠ 0) heq.1
              have hy_eq : yBase u₁ = yBase u₂ :=
                Nat.pow_left_injective (by have := harith.2.2.2.2.1; omega : d ≠ 0) heq.2
              exact hxy_inj u₁ hu₁ u₂ hu₂ (Prod.ext hx_eq hy_eq)
            let DiffBox : Finset (ℤ × ℤ) :=
              (PrimBox ×ˢ PrimBox).image (fun pq => (pq.1.1 - pq.2.1, pq.1.2 - pq.2.2))
            have hPrim : ∀ pt ∈ PrimBox, 0 < pt.2 ∧ Int.gcd pt.1 pt.2 = 1 ∧
                inCongLat Q (t : ℤ) pt ∧ |(pt.1 : ℝ) - θ * (pt.2 : ℝ)| ≤ H₁ ∧ |(pt.2 : ℝ)| ≤ H₂ := by
              intro pt hpt
              rcases Finset.mem_image.mp hpt with ⟨u, hu, rfl⟩
              have hf := (Finset.mem_filter.mp hu).1
              have hlat := (Finset.mem_filter.mp hu).2
              have hu_T := (Finset.mem_filter.mp hf).1
              have hu_abc := hstr.2.2.2.2.2.2.2.2.1 u hu_T
              have hxp := hx_props u hf
              have hyp := hy_props u hf
              have hcop12 : Nat.Coprime (Z1 u) (Z2 u) :=
                ((hu_abc.2.2.2.2 l1 hoth.2.1 l2 hoth.2.2.1 hoth.2.2.2.2.2.1).coprime_dvd_left
                  ⟨κ₁ * (Z1 u) ^ (g - 1), by
                    rw [← hxp.2.2.2]; (conv_lhs => rw [show g = 1 + (g - 1) by have := harith.1; omega, pow_add, pow_one]); ring⟩).coprime_dvd_right
                  ⟨κ₂ * (Z2 u) ^ (g - 1), by
                    rw [← hyp.2.2.2]; (conv_lhs => rw [show g = 1 + (g - 1) by have := harith.1; omega, pow_add, pow_one]); ring⟩
              have hz1_le : (Z1 u : ℝ) ≤ X_max ^ s := by
                dsimp [Z1]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hxp.2.2.1 s
              have hz2_le : (Z2 u : ℝ) ≤ Y_max ^ d := by
                dsimp [Z2]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hyp.2.2.1 d
              have hsw := sheared_width_bound hY hc hoth_eq harith.1 hκ₁_1 hκ₂_1 hu_T hz1_le hxp.2.2.2 hyp.2.2.2
              refine ⟨by dsimp [ptMap, Z2]; exact_mod_cast pow_pos (multBase_pos ell e2 _) d, hcop12, hlat, hsw, ?_⟩
              dsimp [ptMap]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hz2_le
            have hDiff : ∀ dv ∈ DiffBox, inCongLat Q (t : ℤ) dv ∧
                |(dv.1 : ℝ) - θ * (dv.2 : ℝ)| ≤ 2 * H₁ ∧ |(dv.2 : ℝ)| ≤ 2 * H₂ := by
              intro dv hdv
              rcases Finset.mem_image.mp hdv with ⟨⟨p₁, p₂⟩, hp, rfl⟩
              have hp₁ := hPrim p₁ (Finset.mem_product.mp hp).1
              have hp₂ := hPrim p₂ (Finset.mem_product.mp hp).2
              refine ⟨?_, ?_, ?_⟩
              · unfold inCongLat at *
                dsimp only
                have : (p₁.1 - p₂.1) - (t : ℤ) * (p₁.2 - p₂.2) =
                    (p₁.1 - (t : ℤ) * p₁.2) - (p₂.1 - (t : ℤ) * p₂.2) := by ring
                rw [this]; exact dvd_sub hp₁.2.2.1 hp₂.2.2.1
              · push_cast
                have htri := abs_sub_le ((p₁.1 : ℝ) - θ * (p₁.2 : ℝ)) 0 ((p₂.1 : ℝ) - θ * (p₂.2 : ℝ))
                rw [sub_zero, zero_sub, abs_neg] at htri
                have heq : (p₁.1 : ℝ) - (p₂.1 : ℝ) - θ * ((p₁.2 : ℝ) - (p₂.2 : ℝ)) =
                    ((p₁.1 : ℝ) - θ * (p₁.2 : ℝ)) - ((p₂.1 : ℝ) - θ * (p₂.2 : ℝ)) := by ring
                rw [heq]; linarith [hp₁.2.2.2.1, hp₂.2.2.2.1]
              · push_cast
                have htri := abs_sub_le (p₁.2 : ℝ) 0 (p₂.2 : ℝ)
                rw [sub_zero, zero_sub, abs_neg] at htri
                linarith [hp₁.2.2.2.2, hp₂.2.2.2.2]
            rcases sheared_lattice_dichotomy Q hQ1 (t : ℤ) θ H₁ H₂ hH₁ hH₂ PrimBox hPrim DiffBox hDiff with
              hle1 | ⟨_, hDiff_bd⟩
            · -- `PrimBox.card ≤ 1`
              rw [hSub_eq]
              have h1r : (PrimBox.card : ℝ) ≤ 1 := by exact_mod_cast hle1
              have hsq1 : (1 : ℝ) ≤ Real.sqrt (max 1 U_target) :=
                Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_max_left (1 : ℝ) U_target))
              have hge1 : (1 : ℝ) ≤ (2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target) :=
                one_le_mul_of_one_le_of_one_le
                  (one_le_mul_of_one_le_of_one_le (by norm_num) hM6_ge1) hsq1
              exact h1r.trans hge1
            · -- `DiffBox.card ≤ 100 * H₁ * H₂ / Q`; bound `(Sub.card : ℝ) ^ 2` via off-diagonal pairs!
              by_cases hSub_le1 : Sub.card ≤ 1
              · have h1r : (Sub.card : ℝ) ≤ 1 := by exact_mod_cast hSub_le1
                have hsq1 : (1 : ℝ) ≤ Real.sqrt (max 1 U_target) :=
                  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_max_left (1 : ℝ) U_target))
                have hge1 : (1 : ℝ) ≤ (2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target) :=
                  one_le_mul_of_one_le_of_one_le
                    (one_le_mul_of_one_le_of_one_le (by norm_num) hM6_ge1) hsq1
                exact h1r.trans hge1
              · have hSub_ge2 : 2 ≤ Sub.card := by omega
                let Off := (Sub ×ˢ Sub).filter (fun p => p.1 ≠ p.2)
                have hSub_sq_le : (Sub.card : ℝ) ^ (2 : ℕ) ≤ 2 * (Off.card : ℝ) := by
                  have hcard_off : Off.card = Sub.card * Sub.card - Sub.card := by
                    have hoff_eq : Off = (Sub ×ˢ Sub).filter (fun p => !(p.1 = p.2)) := rfl
                    have hunion : (Sub ×ˢ Sub).filter (fun p => p.1 = p.2) ∪ Off = Sub ×ˢ Sub := by
                      ext p; simp only [Off, Finset.mem_union, Finset.mem_filter]; tauto
                    have hdisj : Disjoint ((Sub ×ˢ Sub).filter (fun p => p.1 = p.2)) Off := by
                      rw [Finset.disjoint_left]; intro p hp1 hp2
                      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
                    have hdiag : ((Sub ×ˢ Sub).filter (fun p => p.1 = p.2)).card = Sub.card := by
                      refine Finset.card_bij (fun p _ => p.1)
                        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
                        (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext heq
                          (((Finset.mem_filter.mp hp₁).2).symm.trans (heq.trans (Finset.mem_filter.mp hp₂).2)))
                        (fun u hu => ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
                    have htot := Finset.card_union_of_disjoint hdisj
                    rw [hunion, Finset.card_product, hdiag] at htot
                    omega
                  have hnat_ineq : Sub.card ^ 2 ≤ 2 * Off.card := by
                    have h2s : Sub.card + Sub.card ≤ Sub.card * Sub.card := by
                      calc Sub.card + Sub.card = 2 * Sub.card := (two_mul _).symm
                        _ ≤ Sub.card * Sub.card := Nat.mul_le_mul_right _ hSub_ge2
                    rw [sq, hcard_off]; omega
                  exact_mod_cast hnat_ineq
                -- Partition `Off` into `Off_both` (`x₁ ≠ x₂ ∧ y₁ ≠ y₂`), `Off_x0` (`x₁ = x₂`), `Off_y0` (`y₁ = y₂`)
                let Off_both := Off.filter fun p => xBase p.1 ≠ xBase p.2 ∧ yBase p.1 ≠ yBase p.2
                let Off_x0 := Off.filter fun p => xBase p.1 = xBase p.2
                let Off_y0 := Off.filter fun p => yBase p.1 = yBase p.2
                have hOff_cover : Off ⊆ Off_both ∪ Off_x0 ∪ Off_y0 := by
                  intro p hp
                  simp only [Off_both, Off_x0, Off_y0, Finset.mem_union, Finset.mem_filter]
                  by_cases hx : xBase p.1 = xBase p.2
                  · exact Or.inl (Or.inr ⟨hp, hx⟩)
                  · by_cases hy : yBase p.1 = yBase p.2
                    · exact Or.inr ⟨hp, hy⟩
                    · exact Or.inl (Or.inl ⟨hp, hx, hy⟩)
                have hOff_sum : (Off.card : ℝ) ≤ (Off_both.card : ℝ) + (Off_x0.card : ℝ) + (Off_y0.card : ℝ) := by
                  have h1 := (Finset.card_le_card hOff_cover).trans (Finset.card_union_le _ _)
                  have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
                  exact_mod_cast h2
                -- Bound `(Off.card : ℝ) ≤ (2 ^ 338 : ℝ) * M6 ^ 2 * max 1 U_target` across the 3 cases `(s=1, d=1, s,d≥2)`!
                have hOff_bd : (Off.card : ℝ) ≤ (2 ^ 338 : ℝ) * M6 ^ (2 : ℕ) * max 1 U_target := by
                  -- Helper: for any `p ∈ Off_x0`, `yBase p.1 ≠ yBase p.2`, `Q ∣ (Z2 p.1 - Z2 p.2)`, and `|Z2 p.1 - Z2 p.2| ≤ W₂`
                  have hx0_prop : ∀ p ∈ Off_x0,
                      yBase p.1 ≠ yBase p.2 ∧ (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ) ≠ 0 ∧
                      (Q : ℤ) ∣ ((Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) ∧
                      |(((Z2 p.1 : ℤ) - (Z2 p.2 : ℤ) : ℤ) : ℝ)| ≤ W₂ := by
                    intro p hp
                    have hp_off := (Finset.mem_filter.mp hp).1
                    have hx_eq := (Finset.mem_filter.mp hp).2
                    have hp1_sub := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                    have hp2_sub := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                    have hne_u := (Finset.mem_filter.mp hp_off).2
                    have hy_ne : yBase p.1 ≠ yBase p.2 := fun hy => hne_u (hxy_inj p.1 hp1_sub p.2 hp2_sub (Prod.ext hx_eq hy))
                    have hz2_ne : (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ) ≠ 0 := by
                      intro hz0
                      have hz_eq : Z2 p.1 = Z2 p.2 := by omega
                      exact hy_ne (Nat.pow_left_injective (by have := harith.2.2.2.2.1; omega) hz_eq)
                    have hlat1 := (Finset.mem_filter.mp hp1_sub).2
                    have hlat2 := (Finset.mem_filter.mp hp2_sub).2
                    have hdvd_tv : (Q : ℤ) ∣ (t : ℤ) * ((Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) := by
                      have hz1_eq : (Z1 p.1 : ℤ) = (Z1 p.2 : ℤ) := by dsimp [Z1]; rw [hx_eq]
                      have hd_sub := dvd_sub hlat2 hlat1
                      dsimp only at hd_sub
                      rw [hz1_eq] at hd_sub
                      have : (Z1 p.2 : ℤ) - (t : ℤ) * (Z2 p.2 : ℤ) - ((Z1 p.2 : ℤ) - (t : ℤ) * (Z2 p.1 : ℤ)) =
                          (t : ℤ) * ((Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) := by ring
                      rwa [this] at hd_sub
                    have hdvd_v : (Q : ℤ) ∣ ((Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) :=
                      int_dvd_of_coprime_mul ht_cop hdvd_tv
                    have hf1 := (Finset.mem_filter.mp hp1_sub).1
                    have hf2 := (Finset.mem_filter.mp hp2_sub).1
                    have hu1_T := (Finset.mem_filter.mp hf1).1
                    have hu2_T := (Finset.mem_filter.mp hf2).1
                    have hsame1 : slotVal l1 p.1 = slotVal l1 p.2 := by
                      rw [← (hx_props p.1 hf1).2.2.2, ← (hx_props p.2 hf2).2.2.2]; dsimp [Z1]; rw [hx_eq]
                    have hz2_1_le : (Z2 p.1 : ℝ) ≤ Y_max ^ d := by
                      dsimp [Z2]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hy_props p.1 hf1).2.2.1 d
                    have hz2_2_le : (Z2 p.2 : ℝ) ≤ Y_max ^ d := by
                      dsimp [Z2]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hy_props p.2 hf2).2.2.1 d
                    have hffd := fixed_first_diff_bound hY hc hoth_eq harith.1 hκ₂_1 hu1_T hu2_T hsame1
                      hz2_1_le hz2_2_le (hy_props p.1 hf1).2.2.2 (hy_props p.2 hf2).2.2.2
                    exact ⟨hy_ne, hz2_ne, hdvd_v, by push_cast; exact hffd⟩
                  -- Helper: for any `p ∈ Off_y0`, `xBase p.1 ≠ xBase p.2`, `Q ∣ (Z1 p.1 - Z1 p.2)`, and `|Z1 p.1 - Z1 p.2| ≤ 2 * H₁`
                  have hy0_prop : ∀ p ∈ Off_y0,
                      xBase p.1 ≠ xBase p.2 ∧ (Z1 p.1 : ℤ) - (Z1 p.2 : ℤ) ≠ 0 ∧
                      (Q : ℤ) ∣ ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ)) ∧
                      |(((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ) : ℤ) : ℝ)| ≤ 2 * H₁ := by
                    intro p hp
                    have hp_off := (Finset.mem_filter.mp hp).1
                    have hy_eq := (Finset.mem_filter.mp hp).2
                    have hp1_sub := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                    have hp2_sub := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                    have hne_u := (Finset.mem_filter.mp hp_off).2
                    have hx_ne : xBase p.1 ≠ xBase p.2 := fun hx => hne_u (hxy_inj p.1 hp1_sub p.2 hp2_sub (Prod.ext hx hy_eq))
                    have hz1_ne : (Z1 p.1 : ℤ) - (Z1 p.2 : ℤ) ≠ 0 := by
                      intro hz0
                      have hz_eq : Z1 p.1 = Z1 p.2 := by omega
                      exact hx_ne (Nat.pow_left_injective (by have := harith.2.2.1; omega) hz_eq)
                    have hlat1 := (Finset.mem_filter.mp hp1_sub).2
                    have hlat2 := (Finset.mem_filter.mp hp2_sub).2
                    have hz2_eq : (Z2 p.1 : ℤ) = (Z2 p.2 : ℤ) := by dsimp [Z2]; rw [hy_eq]
                    have hdvd_u : (Q : ℤ) ∣ ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ)) := by
                      have hd_sub := dvd_sub hlat1 hlat2
                      dsimp only at hd_sub
                      rw [hz2_eq] at hd_sub
                      simpa [sub_sub_sub_cancel_right] using hd_sub
                    have hpt1 := hPrim (ptMap p.1) (Finset.mem_image_of_mem _ hp1_sub)
                    have hpt2 := hPrim (ptMap p.2) (Finset.mem_image_of_mem _ hp2_sub)
                    have hdiff_mem : ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (0 : ℤ)) ∈ DiffBox := by
                      rw [show (0 : ℤ) = (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ) by omega]
                      exact Finset.mem_image.mpr ⟨(ptMap p.1, ptMap p.2),
                        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp1_sub, Finset.mem_image_of_mem _ hp2_sub⟩, rfl⟩
                    have hd_mem := (hDiff _ hdiff_mem).2.1
                    dsimp only at hd_mem
                    rw [Int.cast_zero, mul_zero, sub_zero] at hd_mem
                    exact ⟨hx_ne, hz1_ne, hdvd_u, hd_mem⟩
                  -- Reusable bound on `Off_x0` when `2 ≤ d`
                  have hx0_d2 : 2 ≤ d → (Off_x0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 * U1 := by
                    intro hd2
                    let vDiff (q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℤ := (Z2 q.1 : ℤ) - (Z2 q.2 : ℤ)
                    let VSet : Finset ℤ := Off_x0.image vDiff
                    have hV_card : (VSet.card : ℝ) ≤ 2 * W₂ / (Q : ℝ) :=
                      card_nonzero_mul_le hQ1 (by dsimp [W₂]; positivity) VSet fun w hw => by
                        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
                        have hp' := hx0_prop p hp
                        exact ⟨hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩
                    let XSet : Finset ℕ := Sub.image xBase
                    have hX_card : (XSet.card : ℝ) ≤ X_max ^ s := by
                      have hsub_x : XSet ⊆ Finset.Icc 1 (Nat.floor X_max) := by
                        intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
                        have hp_x := hx_props u (Finset.mem_filter.mp hu).1
                        exact Finset.mem_Icc.mpr ⟨hp_x.1, Nat.le_floor hp_x.2.2.1⟩
                      have hc1 : (XSet.card : ℝ) ≤ X_max := by
                        have h : XSet.card ≤ Nat.floor X_max :=
                          (Finset.card_le_card hsub_x).trans_eq (by simp [Nat.card_Icc])
                        have hr : (XSet.card : ℝ) ≤ (Nat.floor X_max : ℝ) := by exact_mod_cast h
                        exact hr.trans (Nat.floor_le (by dsimp [X_max]; positivity))
                      have hX1 : 1 ≤ X_max := by dsimp [X_max]; linarith [hB1_ge1]
                      exact hc1.trans (le_self_pow₀ hX1 (by have := harith.2.2.1; omega))
                    -- Fiber `Off_x0` over `XVSet`, each fiber has `≤ M6` pairs `(y₁, y₂)`!
                    let XVSet : Finset (ℕ × ℤ) := XSet ×ˢ VSet
                    have hmaps : (Off_x0 : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                        (fun p => (xBase p.1, vDiff p)) XVSet := by
                      intro p hp
                      rw [Finset.mem_coe] at hp ⊢
                      have hp1_sub := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
                      exact Finset.mem_product.mpr
                        ⟨Finset.mem_image_of_mem xBase hp1_sub,
                         Finset.mem_image_of_mem vDiff hp⟩
                    have hfib_xv : ∀ xv ∈ XVSet,
                        ((Off_x0.filter fun p => (xBase p.1, vDiff p) = xv).card : ℝ) ≤ M6 := by
                      intro xv hxv
                      have hw_in : xv.2 ∈ VSet := (Finset.mem_product.mp hxv).2
                      rcases Finset.mem_image.mp hw_in with ⟨p₀, hp₀, hw_eq⟩
                      have hw_ne : xv.2 ≠ 0 := hw_eq ▸ (hx0_prop p₀ hp₀).2.1
                      have hinj_y : (Off_x0.filter fun p => (xBase p.1, (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = xv).card ≤
                          ((Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun yy => (yy.1 : ℤ) ^ d - (yy.2 : ℤ) ^ d = xv.2).card := by
                        refine Finset.card_le_card_of_injOn (fun p => (yBase p.1, yBase p.2)) ?_ ?_
                        · intro p hp
                          have hf := Finset.mem_filter.mp hp
                          have hp_off := (Finset.mem_filter.mp hf.1).1
                          have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                          have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                          have hy1 := hy_props p.1 (Finset.mem_filter.mp hp1_s).1
                          have hy2 := hy_props p.2 (Finset.mem_filter.mp hp2_s).1
                          have hw2 := congrArg Prod.snd hf.2
                          dsimp [vDiff, Z2] at hw2
                          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                            ⟨Finset.mem_Icc.mpr ⟨hy1.1, hy1.2.1⟩, Finset.mem_Icc.mpr ⟨hy2.1, hy2.2.1⟩⟩,
                            by exact_mod_cast hw2⟩)
                        · intro p₁ hp₁ p₂ hp₂ heq
                          simp only [Prod.mk.injEq] at heq
                          have hf₁ := Finset.mem_filter.mp hp₁
                          have hf₂ := Finset.mem_filter.mp hp₂
                          have hx1_eq : xBase p₁.1 = xBase p₂.1 :=
                            (congrArg Prod.fst hf₁.2).trans (congrArg Prod.fst hf₂.2).symm
                          have hx2_eq : xBase p₁.2 = xBase p₂.2 :=
                            (Finset.mem_filter.mp hf₁.1).2.symm.trans (hx1_eq.trans (Finset.mem_filter.mp hf₂.1).2)
                          have hp1_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1
                          have hp1_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).2
                          have hp2_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1
                          have hp2_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).2
                          exact Prod.ext (hxy_inj _ hp1_1 _ hp2_1 (Prod.ext hx1_eq heq.1))
                            (hxy_inj _ hp1_2 _ hp2_2 (Prod.ext hx2_eq heq.2))
                      exact (Nat.cast_le.mpr hinj_y).trans (hpow_diff_M6 hd2 harith.2.2.2.2.2.1 xv.2 hw_ne)
                    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
                    calc _ ≤ ∑ _xv ∈ XVSet, M6 := Finset.sum_le_sum hfib_xv
                      _ = ((XSet.card : ℝ) * (VSet.card : ℝ)) * M6 := by
                          dsimp [XVSet]
                          simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
                      _ ≤ (X_max ^ s * (2 * W₂ / (Q : ℝ))) * M6 :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul hX_card hV_card (Nat.cast_nonneg _) (by dsimp [X_max]; positivity))
                            (zero_le_one.trans hM6_ge1)
                      _ ≤ (((2 ^ 132 : ℝ) * A1) * (2 * ((2 ^ 157 : ℝ) * A2 * σ_tau / (Y : ℝ)) / S_j)) * M6 := by
                          apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hM6_ge1)
                          apply mul_le_mul hXs_le _ (by dsimp [W₂]; positivity) (by positivity)
                          exact (div_le_div_of_nonneg_left (by dsimp [W₂]; positivity) hSj_pos hQ_ge_Sj).trans
                            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW2_U (by norm_num)) hSj_pos.le)
                      _ = (2 ^ 290 : ℝ) * M6 * U1 := by dsimp [U1]; ring
                  -- Reusable bound on `Off_y0` when `2 ≤ s`
                  have hy0_s2 : 2 ≤ s → (Off_y0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 * U1 := by
                    intro hs2
                    let uDiff (q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℤ := (Z1 q.1 : ℤ) - (Z1 q.2 : ℤ)
                    let USet : Finset ℤ := Off_y0.image uDiff
                    have hU_card : (USet.card : ℝ) ≤ 4 * H₁ / (Q : ℝ) := by
                      have := card_nonzero_mul_le hQ1 (by positivity : 0 ≤ 2 * H₁) USet fun u_val hu => by
                        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
                        have hp' := hy0_prop p hp
                        exact ⟨hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩
                      exact this.trans_eq (by ring)
                    let YSet : Finset ℕ := Sub.image yBase
                    have hY_card : (YSet.card : ℝ) ≤ H₂ := by
                      have hsub_y : YSet ⊆ Finset.Icc 1 (Nat.floor Y_max) := by
                        intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
                        have hp_y := hy_props u (Finset.mem_filter.mp hu).1
                        exact Finset.mem_Icc.mpr ⟨hp_y.1, Nat.le_floor hp_y.2.2.1⟩
                      have hc1 : (YSet.card : ℝ) ≤ Y_max := by
                        have h : YSet.card ≤ Nat.floor Y_max :=
                          (Finset.card_le_card hsub_y).trans_eq (by simp [Nat.card_Icc])
                        have hr : (YSet.card : ℝ) ≤ (Nat.floor Y_max : ℝ) := by exact_mod_cast h
                        exact hr.trans (Nat.floor_le (by dsimp [Y_max]; positivity))
                      have hY1_max : 1 ≤ Y_max := by dsimp [Y_max]; linarith [hB2_ge1]
                      exact hc1.trans (le_self_pow₀ hY1_max (by have := harith.2.2.2.2.1; omega))
                    let YUSet : Finset (ℕ × ℤ) := YSet ×ˢ USet
                    have hmaps : (Off_y0 : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                        (fun p => (yBase p.1, uDiff p)) YUSet := by
                      intro p hp
                      rw [Finset.mem_coe] at hp ⊢
                      have hp1_sub := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
                      exact Finset.mem_product.mpr
                        ⟨Finset.mem_image_of_mem yBase hp1_sub,
                         Finset.mem_image_of_mem uDiff hp⟩
                    have hfib_yu : ∀ yu ∈ YUSet,
                        ((Off_y0.filter fun p => (yBase p.1, uDiff p) = yu).card : ℝ) ≤ M6 := by
                      intro yu hyu
                      have hu_in : yu.2 ∈ USet := (Finset.mem_product.mp hyu).2
                      rcases Finset.mem_image.mp hu_in with ⟨p₀, hp₀, hu_eq⟩
                      have hu_ne : yu.2 ≠ 0 := hu_eq ▸ (hy0_prop p₀ hp₀).2.1
                      have hinj_x : (Off_y0.filter fun p => (yBase p.1, (Z1 p.1 : ℤ) - (Z1 p.2 : ℤ)) = yu).card ≤
                          ((Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun xx => (xx.1 : ℤ) ^ s - (xx.2 : ℤ) ^ s = yu.2).card := by
                        refine Finset.card_le_card_of_injOn (fun p => (xBase p.1, xBase p.2)) ?_ ?_
                        · intro p hp
                          have hf := Finset.mem_filter.mp hp
                          have hp_off := (Finset.mem_filter.mp hf.1).1
                          have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                          have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                          have hx1 := hx_props p.1 (Finset.mem_filter.mp hp1_s).1
                          have hx2 := hx_props p.2 (Finset.mem_filter.mp hp2_s).1
                          have hu2 := congrArg Prod.snd hf.2
                          dsimp [uDiff, Z1] at hu2
                          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                            ⟨Finset.mem_Icc.mpr ⟨hx1.1, hx1.2.1⟩, Finset.mem_Icc.mpr ⟨hx2.1, hx2.2.1⟩⟩,
                            by exact_mod_cast hu2⟩)
                        · intro p₁ hp₁ p₂ hp₂ heq
                          simp only [Prod.mk.injEq] at heq
                          have hf₁ := Finset.mem_filter.mp hp₁
                          have hf₂ := Finset.mem_filter.mp hp₂
                          have hy1_eq : yBase p₁.1 = yBase p₂.1 :=
                            (congrArg Prod.fst hf₁.2).trans (congrArg Prod.fst hf₂.2).symm
                          have hy2_eq : yBase p₁.2 = yBase p₂.2 :=
                            (Finset.mem_filter.mp hf₁.1).2.symm.trans (hy1_eq.trans (Finset.mem_filter.mp hf₂.1).2)
                          have hp1_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1
                          have hp1_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).2
                          have hp2_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1
                          have hp2_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).2
                          exact Prod.ext (hxy_inj _ hp1_1 _ hp2_1 (Prod.ext heq.1 hy1_eq))
                            (hxy_inj _ hp1_2 _ hp2_2 (Prod.ext heq.2 hy2_eq))
                      exact (Nat.cast_le.mpr hinj_x).trans (hpow_diff_M6 hs2 harith.2.2.2.1 yu.2 hu_ne)
                    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
                    calc _ ≤ ∑ _yu ∈ YUSet, M6 := Finset.sum_le_sum hfib_yu
                      _ = ((YSet.card : ℝ) * (USet.card : ℝ)) * M6 := by
                          dsimp [YUSet]
                          simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
                      _ ≤ (H₂ * (4 * H₁ / (Q : ℝ))) * M6 :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul hY_card hU_card (Nat.cast_nonneg _) hH₂.le)
                            (zero_le_one.trans hM6_ge1)
                      _ = 4 * M6 * (H₁ * H₂ / (Q : ℝ)) := by ring
                      _ ≤ 4 * M6 * ((2 ^ 288 : ℝ) * U1) :=
                          mul_le_mul_of_nonneg_left hHHQ_le (by positivity)
                      _ = (2 ^ 290 : ℝ) * M6 * U1 := by ring
                  -- Now split on `s = 1`, `d = 1`, vs `s ≥ 2 ∧ d ≥ 2`!
                  by_cases hs1_eq : s = 1
                  · -- Case A: `s = 1`, hence `d ≥ 2` and `U_target = max U1 U2_s1`
                    have hd2 : 2 ≤ d := by have := harith.2.2.2.2.1; have := harith.2.2.2.2.2.2.1; omega
                    have hUt : U_target = max U1 U2_s1 := by dsimp [U_target]; simp [hs1_eq]
                    rw [hUt]
                    have hU1_le_max : U1 ≤ max 1 (max U1 U2_s1) := (le_max_left _ _).trans (le_max_right 1 _)
                    have hU2_le_max : U2_s1 ≤ max 1 (max U1 U2_s1) := (le_max_right _ _).trans (le_max_right 1 _)
                    -- 1. `Off_both` for `s = 1, d ≥ 2`
                    have hboth_s1 : (Off_both.card : ℝ) ≤ (2 ^ 336 : ℝ) * M6 * max 1 (max U1 U2_s1) := by
                      have hmaps_b : (Off_both : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                          (fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ))) DiffBox := by
                        intro p hp
                        have hp_off := (Finset.mem_filter.mp hp).1
                        have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                        have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                        exact Finset.mem_image.mpr ⟨(ptMap p.1, ptMap p.2),
                          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp1_s, Finset.mem_image_of_mem _ hp2_s⟩, rfl⟩
                      have hfib_dv : ∀ dv ∈ DiffBox,
                          ((Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv).card : ℝ) ≤
                            M6 * (1 + 2 * H₁ / (Q : ℝ)) := by
                        intro dv _
                        let F_dv := Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv
                        change (F_dv.card : ℝ) ≤ M6 * (1 + 2 * H₁ / (Q : ℝ))
                        by_cases hF_ne : F_dv.Nonempty
                        · obtain ⟨p₀, hp₀⟩ := hF_ne
                          have hdv2_ne : dv.2 ≠ 0 := by
                            have hf₀ := Finset.mem_filter.mp hp₀
                            have hy_ne := (Finset.mem_filter.mp hf₀.1).2.2
                            rw [← congrArg Prod.snd hf₀.2]
                            intro hz0
                            have hzeq : Z2 p₀.1 = Z2 p₀.2 := by omega
                            exact hy_ne (Nat.pow_left_injective (by omega) hzeq)
                          let YPairs := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun yy => (yy.1 : ℤ) ^ d - (yy.2 : ℤ) ^ d = dv.2
                          have hmaps_y : (F_dv : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                              (fun p => (yBase p.1, yBase p.2)) YPairs := by
                            intro p hp
                            have hf := Finset.mem_filter.mp hp
                            have hp_off := (Finset.mem_filter.mp hf.1).1
                            have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                            have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                            have hy1 := hy_props p.1 (Finset.mem_filter.mp hp1_s).1
                            have hy2 := hy_props p.2 (Finset.mem_filter.mp hp2_s).1
                            have hw2 := congrArg Prod.snd hf.2; dsimp [Z2] at hw2
                            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                              ⟨Finset.mem_Icc.mpr ⟨hy1.1, hy1.2.1⟩, Finset.mem_Icc.mpr ⟨hy2.1, hy2.2.1⟩⟩,
                              by exact_mod_cast hw2⟩
                          -- For fixed `(y₁, y₂)`, `xBase p.1` lies in an AP mod `Q` inside `[θ y₁^d - H₁, θ y₁^d + H₁]`, determining `p`!
                          have hfib_yy : ∀ yy ∈ YPairs,
                              ((F_dv.filter fun p => (yBase p.1, yBase p.2) = yy).card : ℝ) ≤ 1 + 2 * H₁ / (Q : ℝ) := by
                            intro yy _
                            let F_yy := F_dv.filter fun p => (yBase p.1, yBase p.2) = yy
                            let X1_z : Finset ℤ := F_yy.image (fun p => (xBase p.1 : ℤ))
                            have hinj_x1 : F_yy.card ≤ X1_z.card := by
                              apply Finset.card_le_card_of_injOn (fun p => (xBase p.1 : ℤ))
                              · intro p hp; exact Finset.mem_image_of_mem _ hp
                              · intro p₁ hp₁ p₂ hp₂ heq_x1
                                have hx1 : xBase p₁.1 = xBase p₂.1 := Int.ofNat.inj heq_x1
                                have hf₁ := Finset.mem_filter.mp hp₁
                                have hf₂ := Finset.mem_filter.mp hp₂
                                have hyy₁ := hf₁.2
                                have hyy₂ := hf₂.2
                                have hy1 : yBase p₁.1 = yBase p₂.1 :=
                                  (congrArg Prod.fst hyy₁).trans (congrArg Prod.fst hyy₂).symm
                                have hy2 : yBase p₁.2 = yBase p₂.2 :=
                                  (congrArg Prod.snd hyy₁).trans (congrArg Prod.snd hyy₂).symm
                                have hdv₁ := congrArg Prod.fst (Finset.mem_filter.mp hf₁.1).2
                                have hdv₂ := congrArg Prod.fst (Finset.mem_filter.mp hf₂.1).2
                                dsimp [Z1] at hdv₁ hdv₂
                                rw [hs1_eq, pow_one, pow_one] at hdv₁ hdv₂
                                have hx2 : xBase p₁.2 = xBase p₂.2 := by omega
                                have hp1_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1).1
                                have hp1_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1).2
                                have hp2_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1).1
                                have hp2_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1).2
                                exact Prod.ext (hxy_inj _ hp1_1 _ hp2_1 (Prod.ext hx1 hy1))
                                  (hxy_inj _ hp1_2 _ hp2_2 (Prod.ext hx2 hy2))
                            have hap := card_ap_interval_le hQ1 (c_mid := θ * ((yy.1 ^ d : ℕ) : ℝ)) (R := H₁) hH₁.le X1_z
                              (fun z₁ hz₁ z₂ hz₂ => by
                                rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
                                rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, rfl⟩
                                have hf₁ := Finset.mem_filter.mp hp₁
                                have hf₂ := Finset.mem_filter.mp hp₂
                                have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1).1
                                have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1).1
                                have hl1 := (Finset.mem_filter.mp hp1_s).2
                                have hl2 := (Finset.mem_filter.mp hp2_s).2
                                unfold inCongLat at hl1 hl2; dsimp [Z1, Z2] at hl1 hl2
                                have hy1_p1 : yBase p₁.1 = yy.1 := congrArg Prod.fst hf₁.2
                                have hy1_p2 : yBase p₂.1 = yy.1 := congrArg Prod.fst hf₂.2
                                rw [hs1_eq, pow_one] at hl1 hl2
                                rw [hy1_p1] at hl1
                                rw [hy1_p2] at hl2
                                simpa [sub_sub_sub_cancel_right] using dvd_sub hl1 hl2)
                              (fun z hz => by
                                rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
                                have hf := Finset.mem_filter.mp hp
                                have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).1).1
                                have hpt := hPrim (ptMap p.1) (Finset.mem_image_of_mem _ hp1_s)
                                have hy1_p : yBase p.1 = yy.1 := congrArg Prod.fst hf.2
                                dsimp [ptMap, Z1, Z2] at hpt
                                rw [hs1_eq, pow_one, hy1_p] at hpt
                                simpa using hpt.2.2.2.1)
                            exact (Nat.cast_le.mpr hinj_x1).trans hap
                          rw [Finset.card_eq_sum_card_fiberwise hmaps_y, Nat.cast_sum]
                          calc _ ≤ ∑ _yy ∈ YPairs, (1 + 2 * H₁ / (Q : ℝ)) := Finset.sum_le_sum hfib_yy
                            _ = (YPairs.card : ℝ) * (1 + 2 * H₁ / (Q : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]
                            _ ≤ M6 * (1 + 2 * H₁ / (Q : ℝ)) :=
                                mul_le_mul_of_nonneg_right (hpow_diff_M6 hd2 harith.2.2.2.2.2.1 dv.2 hdv2_ne) (by positivity)
                        · rw [Finset.not_nonempty_iff_eq_empty.mp hF_ne, Finset.card_empty, Nat.cast_zero]
                          positivity
                      rw [Finset.card_eq_sum_card_fiberwise hmaps_b, Nat.cast_sum]
                      have hH1Q_le : H₁ / (Q : ℝ) ≤ (2 ^ 46 : ℝ) * (A1 * σ_tau / (S_j * (Y : ℝ))) := by
                        have h1 : H₁ / (Q : ℝ) ≤ H₁ / S_j := div_le_div_of_nonneg_left hH₁.le hSj_pos hQ_ge_Sj
                        have h2 : H₁ ≤ (2 ^ 46 : ℝ) * A1 * σ_tau / (Y : ℝ) := by
                          dsimp [H₁, X_max, A1]; rw [hs1_eq, pow_one, pow_one]; exact le_of_eq (by ring)
                        calc H₁ / (Q : ℝ) ≤ H₁ / S_j := h1
                          _ ≤ ((2 ^ 46 : ℝ) * A1 * σ_tau / (Y : ℝ)) / S_j := div_le_div_of_nonneg_right h2 hSj_pos.le
                          _ = (2 ^ 46 : ℝ) * (A1 * σ_tau / (S_j * (Y : ℝ))) := by ring
                      have hprod_U : (100 * H₁ * H₂ / (Q : ℝ)) * (1 + 2 * H₁ / (Q : ℝ)) ≤
                          (2 ^ 235 : ℝ) * max 1 (max U1 U2_s1) := by
                        have hA : 100 * H₁ * H₂ / (Q : ℝ) ≤ (100 * (2 ^ 178 : ℝ)) * U1 := by
                          have hx1 : H₁ ≤ (2 ^ 46 : ℝ) * A1 * σ_tau / (Y : ℝ) := by
                            dsimp [H₁, X_max, A1]; rw [hs1_eq, pow_one, pow_one]; exact le_of_eq (by ring)
                          have h1 : H₁ * H₂ / (Q : ℝ) ≤ ((2 ^ 46 : ℝ) * A1 * σ_tau / (Y : ℝ)) * ((2 ^ 132 : ℝ) * A2) / S_j :=
                            (div_le_div_of_nonneg_left (by positivity) hSj_pos hQ_ge_Sj).trans
                              (div_le_div_of_nonneg_right (mul_le_mul hx1 hYd_le hH₂.le (by positivity)) hSj_pos.le)
                          have h2 : ((2 ^ 46 : ℝ) * A1 * σ_tau / (Y : ℝ)) * ((2 ^ 132 : ℝ) * A2) / S_j = (2 ^ 178 : ℝ) * U1 := by
                            dsimp [U1]; ring
                          calc 100 * H₁ * H₂ / (Q : ℝ) = 100 * (H₁ * H₂ / (Q : ℝ)) := by ring
                            _ ≤ 100 * ((2 ^ 178 : ℝ) * U1) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by norm_num)
                            _ = (100 * (2 ^ 178 : ℝ)) * U1 := by ring
                        have hU1_mul : U1 * (A1 * σ_tau / (S_j * (Y : ℝ))) = U2_s1 := by
                          dsimp [U1, U2_s1]; ring
                        have hU1_nn : 0 ≤ U1 := by dsimp [U1]; positivity
                        have hU2_nn : 0 ≤ U2_s1 := by dsimp [U2_s1]; positivity
                        calc (100 * H₁ * H₂ / (Q : ℝ)) * (1 + 2 * H₁ / (Q : ℝ))
                            ≤ ((100 * (2 ^ 178 : ℝ)) * U1) * (1 + 2 * ((2 ^ 46 : ℝ) * (A1 * σ_tau / (S_j * (Y : ℝ))))) :=
                              mul_le_mul hA (by rw [mul_div_assoc]; linarith [hH1Q_le]) (by positivity) (by positivity)
                          _ = (100 * (2 ^ 178 : ℝ)) * U1 + (200 * (2 ^ 224 : ℝ)) * (U1 * (A1 * σ_tau / (S_j * (Y : ℝ)))) := by ring
                          _ = (100 * (2 ^ 178 : ℝ)) * U1 + (200 * (2 ^ 224 : ℝ)) * U2_s1 := by rw [hU1_mul]
                          _ ≤ (2 ^ 234 : ℝ) * max 1 (max U1 U2_s1) + (2 ^ 234 : ℝ) * max 1 (max U1 U2_s1) := by
                              apply add_le_add
                              · exact mul_le_mul (by norm_num) hU1_le_max hU1_nn (by norm_num)
                              · exact mul_le_mul (by norm_num) hU2_le_max hU2_nn (by norm_num)
                          _ = (2 ^ 235 : ℝ) * max 1 (max U1 U2_s1) := by ring
                      calc ∑ dv ∈ DiffBox, ((Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv).card : ℝ)
                          ≤ ∑ _dv ∈ DiffBox, (M6 * (1 + 2 * H₁ / (Q : ℝ))) := Finset.sum_le_sum hfib_dv
                        _ = (DiffBox.card : ℝ) * (M6 * (1 + 2 * H₁ / (Q : ℝ))) := by simp only [Finset.sum_const, nsmul_eq_mul]
                        _ ≤ (100 * H₁ * H₂ / (Q : ℝ)) * (M6 * (1 + 2 * H₁ / (Q : ℝ))) :=
                            mul_le_mul_of_nonneg_right hDiff_bd (by positivity)
                        _ = M6 * ((100 * H₁ * H₂ / (Q : ℝ)) * (1 + 2 * H₁ / (Q : ℝ))) := by ring
                        _ ≤ M6 * ((2 ^ 235 : ℝ) * max 1 (max U1 U2_s1)) :=
                            mul_le_mul_of_nonneg_left hprod_U (zero_le_one.trans hM6_ge1)
                        _ = (2 ^ 235 : ℝ) * (M6 * max 1 (max U1 U2_s1)) := by ring
                        _ ≤ (2 ^ 336 : ℝ) * (M6 * max 1 (max U1 U2_s1)) :=
                            mul_le_mul_of_nonneg_right (by norm_num)
                              (mul_nonneg (zero_le_one.trans hM6_ge1) (le_max_of_le_left zero_le_one))
                        _ = (2 ^ 336 : ℝ) * M6 * max 1 (max U1 U2_s1) := by ring
                    -- 2. `Off_y0` for `s = 1`
                    have hy0_s1 : (Off_y0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_s1) := by
                      by_cases hQ_gt : 2 * H₁ < (Q : ℝ)
                      · have hemp : Off_y0 = ∅ := by
                          rw [Finset.eq_empty_iff_forall_notMem]
                          intro p hp
                          obtain ⟨_, hz1_ne, hdvd_u, habs_u⟩ := hy0_prop p hp
                          have hge_Q := cast_le_abs_of_dvd_ne_zero hz1_ne hdvd_u
                          linarith
                        rw [hemp, Finset.card_empty, Nat.cast_zero]
                        have : 0 ≤ max 1 (max U1 U2_s1) := le_max_of_le_left zero_le_one
                        positivity
                      · have hQ_le_2H1 : (Q : ℝ) ≤ 2 * H₁ := not_lt.mp hQ_gt
                        have h1_le_2HQ : 1 ≤ 2 * H₁ / (Q : ℝ) := (one_le_div hQ_pos).mpr hQ_le_2H1
                        let YSet : Finset ℕ := Sub.image yBase
                        have hY_card : (YSet.card : ℝ) ≤ (2 ^ 132 : ℝ) * A2 := by
                          have hsub_y : YSet ⊆ Finset.Icc 1 (Nat.floor Y_max) := by
                            intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
                            have hp_y := hy_props u (Finset.mem_filter.mp hu).1
                            exact Finset.mem_Icc.mpr ⟨hp_y.1, Nat.le_floor hp_y.2.2.1⟩
                          have hc1 : (YSet.card : ℝ) ≤ Y_max := by
                            have h : YSet.card ≤ Nat.floor Y_max :=
                              (Finset.card_le_card hsub_y).trans_eq (by simp [Nat.card_Icc])
                            exact (Nat.cast_le.mpr h).trans
                              (Nat.floor_le (by dsimp [Y_max]; positivity))
                          have hY1_max : 1 ≤ Y_max := by dsimp [Y_max]; linarith [hB2_ge1]
                          exact (hc1.trans (le_self_pow₀ hY1_max (by omega : d ≠ 0))).trans hYd_le
                        have hmaps_y0 : (Off_y0 : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                            (fun p => yBase p.1) YSet := by
                          intro p hp
                          have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
                          exact Finset.mem_image_of_mem _ hp1_s
                        have hfib_y0 : ∀ y₀ ∈ YSet,
                            ((Off_y0.filter fun p => yBase p.1 = y₀).card : ℝ) ≤ (4 * H₁ / (Q : ℝ)) ^ (2 : ℕ) := by
                          intro y₀ _
                          let X_y₀ : Finset ℤ := (Sub.filter fun u => yBase u = y₀).image (fun u => (xBase u : ℤ))
                          have hinj_xx : (Off_y0.filter fun p => yBase p.1 = y₀).card ≤ (X_y₀ ×ˢ X_y₀).card := by
                            refine Finset.card_le_card_of_injOn (fun p => ((xBase p.1 : ℤ), (xBase p.2 : ℤ))) ?_ ?_
                            · intro p hp
                              have hf := Finset.mem_filter.mp hp
                              have hy_eq := (Finset.mem_filter.mp hf.1).2
                              have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).1
                              have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).2
                              exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                                ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp1_s, hf.2⟩),
                                 Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp2_s, hy_eq.symm.trans hf.2⟩)⟩)
                            · intro p₁ hp₁ p₂ hp₂ heq
                              simp only [Prod.mk.injEq, Int.ofNat_inj] at heq
                              have hf₁ := Finset.mem_filter.mp hp₁
                              have hf₂ := Finset.mem_filter.mp hp₂
                              have hy1 : yBase p₁.1 = yBase p₂.1 := hf₁.2.trans hf₂.2.symm
                              have hy2 : yBase p₁.2 = yBase p₂.2 :=
                                (Finset.mem_filter.mp hf₁.1).2.symm.trans (hy1.trans (Finset.mem_filter.mp hf₂.1).2)
                              have hp1_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1
                              have hp1_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).2
                              have hp2_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1
                              have hp2_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).2
                              exact Prod.ext (hxy_inj _ hp1_1 _ hp2_1 (Prod.ext heq.1 hy1))
                                (hxy_inj _ hp1_2 _ hp2_2 (Prod.ext heq.2 hy2))
                          have hap := card_ap_interval_le hQ1 (c_mid := θ * ((y₀ ^ d : ℕ) : ℝ)) (R := H₁) hH₁.le X_y₀
                            (fun z₁ hz₁ z₂ hz₂ => by
                              rcases Finset.mem_image.mp hz₁ with ⟨u₁, hu₁, rfl⟩
                              rcases Finset.mem_image.mp hz₂ with ⟨u₂, hu₂, rfl⟩
                              have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
                              have hl2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
                              unfold inCongLat at hl1 hl2; dsimp [Z1, Z2] at hl1 hl2
                              rw [hs1_eq, pow_one, (Finset.mem_filter.mp hu₁).2] at hl1
                              rw [hs1_eq, pow_one, (Finset.mem_filter.mp hu₂).2] at hl2
                              simpa [sub_sub_sub_cancel_right] using dvd_sub hl1 hl2)
                            (fun z hz => by
                              rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
                              have hpt := hPrim (ptMap u) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hu).1)
                              dsimp [ptMap, Z1, Z2] at hpt
                              rw [hs1_eq, pow_one, (Finset.mem_filter.mp hu).2] at hpt
                              simpa using hpt.2.2.2.1)
                          have hX_le4 : (X_y₀.card : ℝ) ≤ 4 * H₁ / (Q : ℝ) := by
                            rw [show 4 * H₁ / (Q : ℝ) = 2 * (2 * H₁ / (Q : ℝ)) by ring]
                            linarith
                          calc ((Off_y0.filter fun p => yBase p.1 = y₀).card : ℝ)
                              ≤ ((X_y₀ ×ˢ X_y₀).card : ℝ) := Nat.cast_le.mpr hinj_xx
                            _ = (X_y₀.card : ℝ) ^ (2 : ℕ) := by rw [Finset.card_product, Nat.cast_mul, sq]
                            _ ≤ (4 * H₁ / (Q : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le4 2
                        rw [Finset.card_eq_sum_card_fiberwise hmaps_y0, Nat.cast_sum]
                        have hH1Q_le : 4 * H₁ / (Q : ℝ) ≤ (2 ^ 48 : ℝ) * (A1 * σ_tau / (S_j * (Y : ℝ))) := by
                          have h1 : H₁ / (Q : ℝ) ≤ H₁ / S_j := div_le_div_of_nonneg_left hH₁.le hSj_pos hQ_ge_Sj
                          have h2 : H₁ ≤ (2 ^ 46 : ℝ) * A1 * σ_tau / (Y : ℝ) := by
                            dsimp [H₁, X_max, A1]; rw [hs1_eq, pow_one, pow_one]; exact le_of_eq (by ring)
                          calc 4 * H₁ / (Q : ℝ) = 4 * (H₁ / (Q : ℝ)) := by ring
                            _ ≤ 4 * (((2 ^ 46 : ℝ) * A1 * σ_tau / (Y : ℝ)) / S_j) :=
                                mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 hSj_pos.le)) (by norm_num)
                            _ = (2 ^ 48 : ℝ) * (A1 * σ_tau / (S_j * (Y : ℝ))) := by ring
                        calc ∑ y₀ ∈ YSet, ((Off_y0.filter fun p => yBase p.1 = y₀).card : ℝ)
                            ≤ ∑ _y₀ ∈ YSet, ((4 * H₁ / (Q : ℝ)) ^ (2 : ℕ)) := Finset.sum_le_sum hfib_y0
                          _ = (YSet.card : ℝ) * ((4 * H₁ / (Q : ℝ)) ^ (2 : ℕ)) := by simp only [Finset.sum_const, nsmul_eq_mul]
                          _ ≤ ((2 ^ 132 : ℝ) * A2) * (((2 ^ 48 : ℝ) * (A1 * σ_tau / (S_j * (Y : ℝ)))) ^ (2 : ℕ)) :=
                              mul_le_mul hY_card (pow_le_pow_left₀ (by positivity) hH1Q_le 2) (by positivity) (by positivity)
                          _ = (2 ^ 228 : ℝ) * U2_s1 := by dsimp [U2_s1]; ring
                          _ ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_s1) := by
                              have c1 : (2 ^ 228 : ℝ) ≤ (2 ^ 290 : ℝ) := by norm_num
                              have hU2_nn : 0 ≤ U2_s1 := by dsimp [U2_s1]; positivity
                              have hm_nn : 0 ≤ max 1 (max U1 U2_s1) := le_max_of_le_left zero_le_one
                              calc (2 ^ 228 : ℝ) * U2_s1
                                  ≤ (2 ^ 290 : ℝ) * max 1 (max U1 U2_s1) := mul_le_mul c1 hU2_le_max hU2_nn (by norm_num)
                                _ = (2 ^ 290 : ℝ) * 1 * max 1 (max U1 U2_s1) := by ring
                                _ ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_s1) :=
                                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM6_ge1 (by norm_num)) hm_nn
                    -- 3. Combine `Off_both + Off_x0 + Off_y0` for `s = 1`
                    have hx0_s1 : (Off_x0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_s1) :=
                      (hx0_d2 hd2).trans (mul_le_mul_of_nonneg_left hU1_le_max (by positivity))
                    have hm_nn : 0 ≤ max 1 (max U1 U2_s1) := le_max_of_le_left zero_le_one
                    calc (Off.card : ℝ)
                        ≤ (2 ^ 336 : ℝ) * M6 * max 1 (max U1 U2_s1) +
                          (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_s1) +
                          (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_s1) := by linarith [hOff_sum, hboth_s1, hx0_s1, hy0_s1]
                      _ = ((2 ^ 336 : ℝ) + (2 ^ 290 : ℝ) + (2 ^ 290 : ℝ)) * (M6 * max 1 (max U1 U2_s1)) := by ring
                      _ ≤ (2 ^ 338 : ℝ) * (M6 * max 1 (max U1 U2_s1)) :=
                          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (zero_le_one.trans hM6_ge1) hm_nn)
                      _ = (2 ^ 338 : ℝ) * M6 * max 1 (max U1 U2_s1) := by ring
                      _ ≤ (2 ^ 338 : ℝ) * M6 ^ (2 : ℕ) * max 1 (max U1 U2_s1) :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (le_self_pow₀ hM6_ge1 (by decide)) (by norm_num)) hm_nn
                  · -- `s ≠ 1`, so `2 ≤ s`; check `d = 1` vs `2 ≤ d`
                    have hs2 : 2 ≤ s := by have := harith.2.2.1; omega
                    by_cases hd1_eq : d = 1
                    · -- Case B: `s ≥ 2, d = 1`, `U_target = max U1 U2_d1`
                      have hUt : U_target = max U1 U2_d1 := by dsimp [U_target]; simp [hs1_eq, hd1_eq]
                      rw [hUt]
                      have hU1_le_max : U1 ≤ max 1 (max U1 U2_d1) := (le_max_left _ _).trans (le_max_right 1 _)
                      have hU2_le_max : U2_d1 ≤ max 1 (max U1 U2_d1) := (le_max_right _ _).trans (le_max_right 1 _)
                      -- Helper: any two `u₁, u₂ ∈ Sub` with `xBase u₁ = xBase u₂` satisfy `Q ∣ (yBase u₁ - yBase u₂)` and `|yBase u₁ - yBase u₂| ≤ W₂`
                      have hsame_x_y : ∀ u₁ ∈ Sub, ∀ u₂ ∈ Sub, xBase u₁ = xBase u₂ →
                          (Q : ℤ) ∣ ((yBase u₁ : ℤ) - (yBase u₂ : ℤ)) ∧
                          |((yBase u₁ : ℤ) : ℝ) - ((yBase u₂ : ℤ) : ℝ)| ≤ W₂ := by
                        intro u₁ hu₁ u₂ hu₂ hx_eq
                        have hlat1 := (Finset.mem_filter.mp hu₁).2
                        have hlat2 := (Finset.mem_filter.mp hu₂).2
                        have hz1_eq : (Z1 u₁ : ℤ) = (Z1 u₂ : ℤ) := by dsimp [Z1]; rw [hx_eq]
                        have hdvd_tv : (Q : ℤ) ∣ (t : ℤ) * ((yBase u₁ : ℤ) - (yBase u₂ : ℤ)) := by
                          have hd_sub := dvd_sub hlat2 hlat1
                          dsimp [Z2] at hd_sub
                          rw [hz1_eq, hd1_eq, pow_one, pow_one] at hd_sub
                          have : (Z1 u₂ : ℤ) - (t : ℤ) * (yBase u₂ : ℤ) - ((Z1 u₂ : ℤ) - (t : ℤ) * (yBase u₁ : ℤ)) =
                              (t : ℤ) * ((yBase u₁ : ℤ) - (yBase u₂ : ℤ)) := by ring
                          rwa [this] at hd_sub
                        have hdvd_y : (Q : ℤ) ∣ ((yBase u₁ : ℤ) - (yBase u₂ : ℤ)) :=
                          int_dvd_of_coprime_mul ht_cop hdvd_tv
                        have hf1 := (Finset.mem_filter.mp hu₁).1
                        have hf2 := (Finset.mem_filter.mp hu₂).1
                        have hsame1 : slotVal l1 u₁ = slotVal l1 u₂ := by
                          rw [← (hx_props u₁ hf1).2.2.2, ← (hx_props u₂ hf2).2.2.2]; dsimp [Z1]; rw [hx_eq]
                        have hz2_1_le : (Z2 u₁ : ℝ) ≤ Y_max ^ d := by
                          dsimp [Z2]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hy_props u₁ hf1).2.2.1 d
                        have hz2_2_le : (Z2 u₂ : ℝ) ≤ Y_max ^ d := by
                          dsimp [Z2]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hy_props u₂ hf2).2.2.1 d
                        have hffd := fixed_first_diff_bound hY hc hoth_eq harith.1 hκ₂_1
                          (Finset.mem_filter.mp hf1).1 (Finset.mem_filter.mp hf2).1 hsame1
                          hz2_1_le hz2_2_le (hy_props u₁ hf1).2.2.2 (hy_props u₂ hf2).2.2.2
                        dsimp [Z2] at hffd; rw [hd1_eq, pow_one, pow_one] at hffd
                        refine ⟨hdvd_y, ?_⟩
                        dsimp [W₂, σ_tau, v]; rw [hd1_eq, pow_one]
                        simpa using hffd
                      -- 1. `Off_both` for `s ≥ 2, d = 1`
                      have hboth_d1 : (Off_both.card : ℝ) ≤ (2 ^ 336 : ℝ) * M6 * max 1 (max U1 U2_d1) := by
                        have hmaps_b : (Off_both : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                            (fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ))) DiffBox := by
                          intro p hp
                          have hp_off := (Finset.mem_filter.mp hp).1
                          have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                          have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                          exact Finset.mem_image.mpr ⟨(ptMap p.1, ptMap p.2),
                            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp1_s, Finset.mem_image_of_mem _ hp2_s⟩, rfl⟩
                        have hfib_dv : ∀ dv ∈ DiffBox,
                            ((Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv).card : ℝ) ≤
                              M6 * (1 + 2 * W₂ / (Q : ℝ)) := by
                          intro dv _
                          let F_dv := Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv
                          change (F_dv.card : ℝ) ≤ M6 * (1 + 2 * W₂ / (Q : ℝ))
                          by_cases hF_ne : F_dv.Nonempty
                          · obtain ⟨p₀, hp₀⟩ := hF_ne
                            have hdv1_ne : dv.1 ≠ 0 := by
                              have hf₀ := Finset.mem_filter.mp hp₀
                              have hx_ne := (Finset.mem_filter.mp hf₀.1).2.1
                              rw [← congrArg Prod.fst hf₀.2]
                              intro hz0
                              exact hx_ne (Nat.pow_left_injective (by omega) (by omega : Z1 p₀.1 = Z1 p₀.2))
                            let XPairs := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun xx => (xx.1 : ℤ) ^ s - (xx.2 : ℤ) ^ s = dv.1
                            have hmaps_x : (F_dv : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                                (fun p => (xBase p.1, xBase p.2)) XPairs := by
                              intro p hp
                              have hf := Finset.mem_filter.mp hp
                              have hp_off := (Finset.mem_filter.mp hf.1).1
                              have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                              have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                              have hx1 := hx_props p.1 (Finset.mem_filter.mp hp1_s).1
                              have hx2 := hx_props p.2 (Finset.mem_filter.mp hp2_s).1
                              have hu1 := congrArg Prod.fst hf.2; dsimp [Z1] at hu1
                              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                                ⟨Finset.mem_Icc.mpr ⟨hx1.1, hx1.2.1⟩, Finset.mem_Icc.mpr ⟨hx2.1, hx2.2.1⟩⟩,
                                by exact_mod_cast hu1⟩
                            have hfib_xx : ∀ xx ∈ XPairs,
                                ((F_dv.filter fun p => (xBase p.1, xBase p.2) = xx).card : ℝ) ≤ 1 + 2 * W₂ / (Q : ℝ) := by
                              intro xx _
                              let F_xx := F_dv.filter fun p => (xBase p.1, xBase p.2) = xx
                              change (F_xx.card : ℝ) ≤ 1 + 2 * W₂ / (Q : ℝ)
                              by_cases hxx_ne : F_xx.Nonempty
                              · obtain ⟨q₀, hq₀⟩ := hxx_ne
                                have hq₀_f := Finset.mem_filter.mp hq₀
                                have hq₀_s1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₀_f.1).1).1).1).1
                                have hq₀_x1 : xBase q₀.1 = xx.1 := congrArg Prod.fst hq₀_f.2
                                let Y1_z : Finset ℤ := F_xx.image (fun p => (yBase p.1 : ℤ))
                                have hinj_y1 : F_xx.card ≤ Y1_z.card := by
                                  apply Finset.card_le_card_of_injOn (fun p => (yBase p.1 : ℤ))
                                  · intro p hp; exact Finset.mem_image_of_mem _ hp
                                  · intro p₁ hp₁ p₂ hp₂ heq_y1
                                    have hy1 : yBase p₁.1 = yBase p₂.1 := Int.ofNat.inj heq_y1
                                    have hf₁ := Finset.mem_filter.mp hp₁
                                    have hf₂ := Finset.mem_filter.mp hp₂
                                    have hx1 : xBase p₁.1 = xBase p₂.1 :=
                                      (congrArg Prod.fst hf₁.2).trans (congrArg Prod.fst hf₂.2).symm
                                    have hx2 : xBase p₁.2 = xBase p₂.2 :=
                                      (congrArg Prod.snd hf₁.2).trans (congrArg Prod.snd hf₂.2).symm
                                    have hdv₁ := congrArg Prod.snd (Finset.mem_filter.mp hf₁.1).2
                                    have hdv₂ := congrArg Prod.snd (Finset.mem_filter.mp hf₂.1).2
                                    dsimp [Z2] at hdv₁ hdv₂
                                    rw [hd1_eq, pow_one, pow_one] at hdv₁ hdv₂
                                    have hy2 : yBase p₁.2 = yBase p₂.2 := by omega
                                    have hp1_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1).1
                                    have hp1_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1).2
                                    have hp2_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1).1
                                    have hp2_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1).2
                                    exact Prod.ext (hxy_inj _ hp1_1 _ hp2_1 (Prod.ext hx1 hy1))
                                      (hxy_inj _ hp1_2 _ hp2_2 (Prod.ext hx2 hy2))
                                have hap := card_ap_interval_le hQ1 (c_mid := (yBase q₀.1 : ℝ)) (R := W₂)
                                  (by dsimp [W₂]; positivity) Y1_z
                                  (fun z₁ hz₁ z₂ hz₂ => by
                                    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
                                    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, rfl⟩
                                    have hf₁ := Finset.mem_filter.mp hp₁
                                    have hf₂ := Finset.mem_filter.mp hp₂
                                    have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1).1
                                    have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1).1
                                    exact (hsame_x_y p₁.1 hp1_s p₂.1 hp2_s
                                      ((congrArg Prod.fst hf₁.2).trans (congrArg Prod.fst hf₂.2).symm)).1)
                                  (fun z hz => by
                                    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
                                    have hf := Finset.mem_filter.mp hp
                                    have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).1).1
                                    have hbd := (hsame_x_y p.1 hp1_s q₀.1 hq₀_s1
                                      ((congrArg Prod.fst hf.2).trans hq₀_x1.symm)).2
                                    simpa using hbd)
                                exact (Nat.cast_le.mpr hinj_y1).trans hap
                              · rw [Finset.not_nonempty_iff_eq_empty.mp hxx_ne, Finset.card_empty, Nat.cast_zero]
                                dsimp [W₂]; positivity
                            rw [Finset.card_eq_sum_card_fiberwise hmaps_x, Nat.cast_sum]
                            calc _ ≤ ∑ _xx ∈ XPairs, (1 + 2 * W₂ / (Q : ℝ)) := Finset.sum_le_sum hfib_xx
                              _ = (XPairs.card : ℝ) * (1 + 2 * W₂ / (Q : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]
                              _ ≤ M6 * (1 + 2 * W₂ / (Q : ℝ)) :=
                                  mul_le_mul_of_nonneg_right (hpow_diff_M6 hs2 harith.2.2.2.1 dv.1 hdv1_ne)
                                    (by dsimp [W₂]; positivity)
                          · rw [Finset.not_nonempty_iff_eq_empty.mp hF_ne, Finset.card_empty, Nat.cast_zero]
                            dsimp [W₂]; positivity
                        rw [Finset.card_eq_sum_card_fiberwise hmaps_b, Nat.cast_sum]
                        have hW2_d1 : W₂ ≤ (2 ^ 47 : ℝ) * A2 * σ_tau / (Y : ℝ) := by
                          dsimp [W₂, Y_max, A2]; rw [hd1_eq, pow_one, pow_one]; exact le_of_eq (by ring)
                        have hW2Q_le : W₂ / (Q : ℝ) ≤ (2 ^ 47 : ℝ) * (A2 * σ_tau / (S_j * (Y : ℝ))) := by
                          have h1 : W₂ / (Q : ℝ) ≤ W₂ / S_j := div_le_div_of_nonneg_left (by dsimp [W₂]; positivity) hSj_pos hQ_ge_Sj
                          calc W₂ / (Q : ℝ) ≤ ((2 ^ 47 : ℝ) * A2 * σ_tau / (Y : ℝ)) / S_j :=
                                h1.trans (div_le_div_of_nonneg_right hW2_d1 hSj_pos.le)
                            _ = (2 ^ 47 : ℝ) * (A2 * σ_tau / (S_j * (Y : ℝ))) := by ring
                        have hprod_U : (100 * H₁ * H₂ / (Q : ℝ)) * (1 + 2 * W₂ / (Q : ℝ)) ≤
                            (2 ^ 236 : ℝ) * max 1 (max U1 U2_d1) := by
                          have hy1 : H₂ = (2 ^ 22 : ℝ) * A2 := by
                            dsimp [H₂, Y_max, A2]; rw [hd1_eq, pow_one, pow_one]; ring
                          have hA : 100 * H₁ * H₂ / (Q : ℝ) ≤ (100 * (2 ^ 178 : ℝ)) * U1 := by
                            have h1 : H₁ * H₂ / (Q : ℝ) ≤ ((2 ^ 156 : ℝ) * A1 * σ_tau / (Y : ℝ)) * ((2 ^ 22 : ℝ) * A2) / S_j :=
                              (div_le_div_of_nonneg_left (by positivity) hSj_pos hQ_ge_Sj).trans
                                (div_le_div_of_nonneg_right (mul_le_mul hH1_U hy1.le hH₂.le (by positivity)) hSj_pos.le)
                            have h2 : ((2 ^ 156 : ℝ) * A1 * σ_tau / (Y : ℝ)) * ((2 ^ 22 : ℝ) * A2) / S_j = (2 ^ 178 : ℝ) * U1 := by
                              dsimp [U1]; ring
                            calc 100 * H₁ * H₂ / (Q : ℝ) = 100 * (H₁ * H₂ / (Q : ℝ)) := by ring
                              _ ≤ 100 * ((2 ^ 178 : ℝ) * U1) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by norm_num)
                              _ = (100 * (2 ^ 178 : ℝ)) * U1 := by ring
                          have hU1_mul : U1 * (A2 * σ_tau / (S_j * (Y : ℝ))) = U2_d1 := by
                            dsimp [U1, U2_d1]; ring
                          have hU1_nn : 0 ≤ U1 := by dsimp [U1]; positivity
                          have hU2_nn : 0 ≤ U2_d1 := by dsimp [U2_d1]; positivity
                          calc (100 * H₁ * H₂ / (Q : ℝ)) * (1 + 2 * W₂ / (Q : ℝ))
                              ≤ ((100 * (2 ^ 178 : ℝ)) * U1) * (1 + 2 * ((2 ^ 47 : ℝ) * (A2 * σ_tau / (S_j * (Y : ℝ))))) :=
                                mul_le_mul hA (by rw [mul_div_assoc]; linarith [hW2Q_le])
                                  (by dsimp [W₂]; positivity) (by positivity)
                            _ = (100 * (2 ^ 178 : ℝ)) * U1 + (200 * (2 ^ 225 : ℝ)) * (U1 * (A2 * σ_tau / (S_j * (Y : ℝ)))) := by ring
                            _ = (100 * (2 ^ 178 : ℝ)) * U1 + (200 * (2 ^ 225 : ℝ)) * U2_d1 := by rw [hU1_mul]
                            _ ≤ (2 ^ 235 : ℝ) * max 1 (max U1 U2_d1) + (2 ^ 235 : ℝ) * max 1 (max U1 U2_d1) := by
                                apply add_le_add
                                · exact mul_le_mul (by norm_num) hU1_le_max hU1_nn (by norm_num)
                                · exact mul_le_mul (by norm_num) hU2_le_max hU2_nn (by norm_num)
                            _ = (2 ^ 236 : ℝ) * max 1 (max U1 U2_d1) := by ring
                        calc ∑ dv ∈ DiffBox, ((Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv).card : ℝ)
                            ≤ ∑ _dv ∈ DiffBox, (M6 * (1 + 2 * W₂ / (Q : ℝ))) := Finset.sum_le_sum hfib_dv
                          _ = (DiffBox.card : ℝ) * (M6 * (1 + 2 * W₂ / (Q : ℝ))) := by simp only [Finset.sum_const, nsmul_eq_mul]
                          _ ≤ (100 * H₁ * H₂ / (Q : ℝ)) * (M6 * (1 + 2 * W₂ / (Q : ℝ))) :=
                              mul_le_mul_of_nonneg_right hDiff_bd
                                (by dsimp [W₂]; positivity)
                          _ = M6 * ((100 * H₁ * H₂ / (Q : ℝ)) * (1 + 2 * W₂ / (Q : ℝ))) := by ring
                          _ ≤ M6 * ((2 ^ 236 : ℝ) * max 1 (max U1 U2_d1)) :=
                              mul_le_mul_of_nonneg_left hprod_U (zero_le_one.trans hM6_ge1)
                          _ = (2 ^ 236 : ℝ) * (M6 * max 1 (max U1 U2_d1)) := by ring
                          _ ≤ (2 ^ 336 : ℝ) * (M6 * max 1 (max U1 U2_d1)) :=
                              mul_le_mul_of_nonneg_right (by norm_num)
                                (mul_nonneg (zero_le_one.trans hM6_ge1) (le_max_of_le_left zero_le_one))
                          _ = (2 ^ 336 : ℝ) * M6 * max 1 (max U1 U2_d1) := by ring
                      -- 2. `Off_x0` for `d = 1`
                      have hx0_d1 : (Off_x0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_d1) := by
                        by_cases hQ_gt : W₂ < (Q : ℝ)
                        · have hemp : Off_x0 = ∅ := by
                            rw [Finset.eq_empty_iff_forall_notMem]
                            intro p hp
                            obtain ⟨_, hz2_ne, hdvd_v, habs_v⟩ := hx0_prop p hp
                            have hge_Q := cast_le_abs_of_dvd_ne_zero hz2_ne hdvd_v
                            linarith
                          rw [hemp, Finset.card_empty, Nat.cast_zero]
                          have : 0 ≤ max 1 (max U1 U2_d1) := le_max_of_le_left zero_le_one
                          positivity
                        · have hQ_le_W2 : (Q : ℝ) ≤ W₂ := not_lt.mp hQ_gt
                          have h1_le_WQ : 1 ≤ W₂ / (Q : ℝ) := (one_le_div hQ_pos).mpr hQ_le_W2
                          let XSet : Finset ℕ := Sub.image xBase
                          have hX_card : (XSet.card : ℝ) ≤ (2 ^ 132 : ℝ) * A1 := by
                            have hsub_x : XSet ⊆ Finset.Icc 1 (Nat.floor X_max) := by
                              intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
                              have hp_x := hx_props u (Finset.mem_filter.mp hu).1
                              exact Finset.mem_Icc.mpr ⟨hp_x.1, Nat.le_floor hp_x.2.2.1⟩
                            have hc1 : (XSet.card : ℝ) ≤ X_max := by
                              have h : XSet.card ≤ Nat.floor X_max :=
                                (Finset.card_le_card hsub_x).trans_eq (by simp [Nat.card_Icc])
                              exact (Nat.cast_le.mpr h).trans
                                (Nat.floor_le (by dsimp [X_max]; positivity))
                            have hX1_max : 1 ≤ X_max := by dsimp [X_max]; linarith [hB1_ge1]
                            exact (hc1.trans (le_self_pow₀ hX1_max (by omega : s ≠ 0))).trans hXs_le
                          have hmaps_x0 : (Off_x0 : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                              (fun p => xBase p.1) XSet := by
                            intro p hp
                            have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
                            exact Finset.mem_image_of_mem _ hp1_s
                          have hfib_x0 : ∀ x₀ ∈ XSet,
                              ((Off_x0.filter fun p => xBase p.1 = x₀).card : ℝ) ≤ (3 * W₂ / (Q : ℝ)) ^ (2 : ℕ) := by
                            intro x₀ hx₀
                            rcases Finset.mem_image.mp hx₀ with ⟨u_ref, hu_ref, hx_ref⟩
                            let Y_x₀ : Finset ℤ := (Sub.filter fun u => xBase u = x₀).image (fun u => (yBase u : ℤ))
                            have hinj_yy : (Off_x0.filter fun p => xBase p.1 = x₀).card ≤ (Y_x₀ ×ˢ Y_x₀).card := by
                              refine Finset.card_le_card_of_injOn (fun p => ((yBase p.1 : ℤ), (yBase p.2 : ℤ))) ?_ ?_
                              · intro p hp
                                have hf := Finset.mem_filter.mp hp
                                have hx_eq := (Finset.mem_filter.mp hf.1).2
                                have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).1
                                have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf.1).1).1).2
                                exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                                  ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp1_s, hf.2⟩),
                                   Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp2_s, hx_eq.symm.trans hf.2⟩)⟩)
                              · intro p₁ hp₁ p₂ hp₂ heq
                                simp only [Prod.mk.injEq, Int.ofNat_inj] at heq
                                have hf₁ := Finset.mem_filter.mp hp₁
                                have hf₂ := Finset.mem_filter.mp hp₂
                                have hx1 : xBase p₁.1 = xBase p₂.1 := hf₁.2.trans hf₂.2.symm
                                have hx2 : xBase p₁.2 = xBase p₂.2 :=
                                  (Finset.mem_filter.mp hf₁.1).2.symm.trans (hx1.trans (Finset.mem_filter.mp hf₂.1).2)
                                have hp1_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).1
                                have hp1_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁.1).1).1).2
                                have hp2_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).1
                                have hp2_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂.1).1).1).2
                                exact Prod.ext (hxy_inj _ hp1_1 _ hp2_1 (Prod.ext hx1 heq.1))
                                  (hxy_inj _ hp1_2 _ hp2_2 (Prod.ext hx2 heq.2))
                            have hap := card_ap_interval_le hQ1 (c_mid := (yBase u_ref : ℝ)) (R := W₂)
                              (by dsimp [W₂]; positivity) Y_x₀
                              (fun z₁ hz₁ z₂ hz₂ => by
                                rcases Finset.mem_image.mp hz₁ with ⟨u₁, hu₁, rfl⟩
                                rcases Finset.mem_image.mp hz₂ with ⟨u₂, hu₂, rfl⟩
                                exact (hsame_x_y u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1
                                  ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)).1)
                              (fun z hz => by
                                rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
                                have hbd := (hsame_x_y u (Finset.mem_filter.mp hu).1 u_ref hu_ref
                                  ((Finset.mem_filter.mp hu).2.trans hx_ref.symm)).2
                                simpa using hbd)
                            have hY_le3 : (Y_x₀.card : ℝ) ≤ 3 * W₂ / (Q : ℝ) := by
                              rw [show 2 * W₂ / (Q : ℝ) = 2 * (W₂ / (Q : ℝ)) by ring] at hap
                              rw [show 3 * W₂ / (Q : ℝ) = 3 * (W₂ / (Q : ℝ)) by ring]
                              linarith
                            calc ((Off_x0.filter fun p => xBase p.1 = x₀).card : ℝ)
                                ≤ ((Y_x₀ ×ˢ Y_x₀).card : ℝ) := Nat.cast_le.mpr hinj_yy
                              _ = (Y_x₀.card : ℝ) ^ (2 : ℕ) := by rw [Finset.card_product, Nat.cast_mul, sq]
                              _ ≤ (3 * W₂ / (Q : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hY_le3 2
                          rw [Finset.card_eq_sum_card_fiberwise hmaps_x0, Nat.cast_sum]
                          have hW2Q_le : 3 * W₂ / (Q : ℝ) ≤ (2 ^ 49 : ℝ) * (A2 * σ_tau / (S_j * (Y : ℝ))) := by
                            have hW2_d1 : W₂ ≤ (2 ^ 47 : ℝ) * A2 * σ_tau / (Y : ℝ) := by
                              dsimp [W₂, Y_max, A2]; rw [hd1_eq, pow_one, pow_one]; exact le_of_eq (by ring)
                            have h1 : W₂ / (Q : ℝ) ≤ W₂ / S_j := div_le_div_of_nonneg_left (by dsimp [W₂]; positivity) hSj_pos hQ_ge_Sj
                            calc 3 * W₂ / (Q : ℝ) = 3 * (W₂ / (Q : ℝ)) := by ring
                              _ ≤ 4 * (W₂ / (Q : ℝ)) := by
                                  have : 0 ≤ W₂ / (Q : ℝ) := by dsimp [W₂]; positivity
                                  linarith
                              _ ≤ 4 * (((2 ^ 47 : ℝ) * A2 * σ_tau / (Y : ℝ)) / S_j) :=
                                  mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right hW2_d1 hSj_pos.le)) (by norm_num)
                              _ = (2 ^ 49 : ℝ) * (A2 * σ_tau / (S_j * (Y : ℝ))) := by ring
                          calc ∑ x₀ ∈ XSet, ((Off_x0.filter fun p => xBase p.1 = x₀).card : ℝ)
                              ≤ ∑ _x₀ ∈ XSet, ((3 * W₂ / (Q : ℝ)) ^ (2 : ℕ)) := Finset.sum_le_sum hfib_x0
                            _ = (XSet.card : ℝ) * ((3 * W₂ / (Q : ℝ)) ^ (2 : ℕ)) := by simp only [Finset.sum_const, nsmul_eq_mul]
                            _ ≤ ((2 ^ 132 : ℝ) * A1) * (((2 ^ 49 : ℝ) * (A2 * σ_tau / (S_j * (Y : ℝ)))) ^ (2 : ℕ)) :=
                                mul_le_mul hX_card (pow_le_pow_left₀ (by dsimp [W₂]; positivity) hW2Q_le 2)
                                  (by dsimp [W₂]; positivity) (by positivity)
                            _ = (2 ^ 230 : ℝ) * U2_d1 := by dsimp [U2_d1]; ring
                            _ ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_d1) := by
                                have c1 : (2 ^ 230 : ℝ) ≤ (2 ^ 290 : ℝ) := by norm_num
                                have hU2_nn : 0 ≤ U2_d1 := by dsimp [U2_d1]; positivity
                                have hm_nn : 0 ≤ max 1 (max U1 U2_d1) := le_max_of_le_left zero_le_one
                                calc (2 ^ 230 : ℝ) * U2_d1
                                    ≤ (2 ^ 290 : ℝ) * max 1 (max U1 U2_d1) := mul_le_mul c1 hU2_le_max hU2_nn (by norm_num)
                                  _ = (2 ^ 290 : ℝ) * 1 * max 1 (max U1 U2_d1) := by ring
                                  _ ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_d1) :=
                                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM6_ge1 (by norm_num)) hm_nn
                      -- 3. Combine `Off_both + Off_x0 + Off_y0` for `d = 1`
                      have hy0_d1 : (Off_y0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_d1) :=
                        (hy0_s2 hs2).trans (mul_le_mul_of_nonneg_left hU1_le_max (by positivity))
                      have hm_nn : 0 ≤ max 1 (max U1 U2_d1) := le_max_of_le_left zero_le_one
                      calc (Off.card : ℝ)
                          ≤ (2 ^ 336 : ℝ) * M6 * max 1 (max U1 U2_d1) +
                            (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_d1) +
                            (2 ^ 290 : ℝ) * M6 * max 1 (max U1 U2_d1) := by linarith [hOff_sum, hboth_d1, hx0_d1, hy0_d1]
                        _ = ((2 ^ 336 : ℝ) + (2 ^ 290 : ℝ) + (2 ^ 290 : ℝ)) * (M6 * max 1 (max U1 U2_d1)) := by ring
                        _ ≤ (2 ^ 338 : ℝ) * (M6 * max 1 (max U1 U2_d1)) :=
                            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (zero_le_one.trans hM6_ge1) hm_nn)
                        _ = (2 ^ 338 : ℝ) * M6 * max 1 (max U1 U2_d1) := by ring
                        _ ≤ (2 ^ 338 : ℝ) * M6 ^ (2 : ℕ) * max 1 (max U1 U2_d1) :=
                            mul_le_mul_of_nonneg_right
                              (mul_le_mul_of_nonneg_left (le_self_pow₀ hM6_ge1 (by decide)) (by norm_num)) hm_nn
                    · -- Case C: `2 ≤ s ∧ 2 ≤ d`, `U_target = U1`
                      have hd2 : 2 ≤ d := by have := harith.2.2.2.2.1; omega
                      have hUt : U_target = U1 := by dsimp [U_target]; simp [hs1_eq, hd1_eq]
                      rw [hUt]
                      have hU1_le_max : U1 ≤ max 1 U1 := le_max_right 1 U1
                      -- `Off_both` for `s ≥ 2, d ≥ 2`: each `dv ∈ DiffBox` has `≤ M6 * M6` preimages!
                      have hboth_sd2 : (Off_both.card : ℝ) ≤ (2 ^ 296 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 := by
                        have hmaps_b : (Off_both : Set ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).MapsTo
                            (fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ))) DiffBox := by
                          intro p hp
                          have hp_off := (Finset.mem_filter.mp hp).1
                          have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                          have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                          exact Finset.mem_image.mpr ⟨(ptMap p.1, ptMap p.2),
                            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp1_s, Finset.mem_image_of_mem _ hp2_s⟩, rfl⟩
                        have hfib_dv : ∀ dv ∈ DiffBox,
                            ((Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv).card : ℝ) ≤
                              M6 ^ (2 : ℕ) := by
                          intro dv _
                          let F_dv := Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv
                          change (F_dv.card : ℝ) ≤ M6 ^ (2 : ℕ)
                          by_cases hF_ne : F_dv.Nonempty
                          · obtain ⟨p₀, hp₀⟩ := hF_ne
                            have hf₀ := Finset.mem_filter.mp hp₀
                            have hdv1_ne : dv.1 ≠ 0 := by
                              rw [← congrArg Prod.fst hf₀.2]
                              intro hz0
                              exact (Finset.mem_filter.mp hf₀.1).2.1
                                (Nat.pow_left_injective (by omega) (by omega : Z1 p₀.1 = Z1 p₀.2))
                            have hdv2_ne : dv.2 ≠ 0 := by
                              rw [← congrArg Prod.snd hf₀.2]
                              intro hz0
                              exact (Finset.mem_filter.mp hf₀.1).2.2
                                (Nat.pow_left_injective (by omega) (by omega : Z2 p₀.1 = Z2 p₀.2))
                            let XPairs := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun xx => (xx.1 : ℤ) ^ s - (xx.2 : ℤ) ^ s = dv.1
                            let YPairs := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun yy => (yy.1 : ℤ) ^ d - (yy.2 : ℤ) ^ d = dv.2
                            have hinj_xy : F_dv.card ≤ (XPairs ×ˢ YPairs).card := by
                              refine Finset.card_le_card_of_injOn
                                (fun p => ((xBase p.1, xBase p.2), (yBase p.1, yBase p.2))) ?_ ?_
                              · intro p hp
                                have hf := Finset.mem_filter.mp hp
                                have hp_off := (Finset.mem_filter.mp hf.1).1
                                have hp1_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).1
                                have hp2_s := (Finset.mem_product.mp (Finset.mem_filter.mp hp_off).1).2
                                have hx1 := hx_props p.1 (Finset.mem_filter.mp hp1_s).1
                                have hx2 := hx_props p.2 (Finset.mem_filter.mp hp2_s).1
                                have hy1 := hy_props p.1 (Finset.mem_filter.mp hp1_s).1
                                have hy2 := hy_props p.2 (Finset.mem_filter.mp hp2_s).1
                                have hu1 := congrArg Prod.fst hf.2; dsimp [Z1] at hu1
                                have hv2 := congrArg Prod.snd hf.2; dsimp [Z2] at hv2
                                exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                                    ⟨Finset.mem_Icc.mpr ⟨hx1.1, hx1.2.1⟩, Finset.mem_Icc.mpr ⟨hx2.1, hx2.2.1⟩⟩,
                                    by exact_mod_cast hu1⟩,
                                   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                                    ⟨Finset.mem_Icc.mpr ⟨hy1.1, hy1.2.1⟩, Finset.mem_Icc.mpr ⟨hy2.1, hy2.2.1⟩⟩,
                                    by exact_mod_cast hv2⟩⟩)
                              · intro p₁ hp₁ p₂ hp₂ heq
                                simp only [Prod.mk.injEq] at heq
                                have hp1_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
                                have hp1_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).2
                                have hp2_1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).1).1
                                have hp2_2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).1).2
                                exact Prod.ext (hxy_inj _ hp1_1 _ hp2_1 (Prod.ext heq.1.1 heq.2.1))
                                  (hxy_inj _ hp1_2 _ hp2_2 (Prod.ext heq.1.2 heq.2.2))
                            calc (F_dv.card : ℝ) ≤ ((XPairs ×ˢ YPairs).card : ℝ) := by exact_mod_cast hinj_xy
                              _ = (XPairs.card : ℝ) * (YPairs.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
                              _ ≤ M6 * M6 := mul_le_mul
                                  (hpow_diff_M6 hs2 harith.2.2.2.1 dv.1 hdv1_ne)
                                  (hpow_diff_M6 hd2 harith.2.2.2.2.2.1 dv.2 hdv2_ne)
                                  (Nat.cast_nonneg _) (zero_le_one.trans hM6_ge1)
                              _ = M6 ^ (2 : ℕ) := (sq M6).symm
                          · rw [Finset.not_nonempty_iff_eq_empty.mp hF_ne, Finset.card_empty, Nat.cast_zero]
                            positivity
                        rw [Finset.card_eq_sum_card_fiberwise hmaps_b, Nat.cast_sum]
                        calc ∑ dv ∈ DiffBox, ((Off_both.filter fun p => ((Z1 p.1 : ℤ) - (Z1 p.2 : ℤ), (Z2 p.1 : ℤ) - (Z2 p.2 : ℤ)) = dv).card : ℝ)
                            ≤ ∑ _dv ∈ DiffBox, (M6 ^ (2 : ℕ)) := Finset.sum_le_sum hfib_dv
                          _ = (DiffBox.card : ℝ) * M6 ^ (2 : ℕ) := by simp only [Finset.sum_const, nsmul_eq_mul]
                          _ ≤ (100 * H₁ * H₂ / (Q : ℝ)) * M6 ^ (2 : ℕ) :=
                              mul_le_mul_of_nonneg_right hDiff_bd (by positivity)
                          _ = 100 * (H₁ * H₂ / (Q : ℝ)) * M6 ^ (2 : ℕ) := by ring
                          _ ≤ 100 * ((2 ^ 288 : ℝ) * U1) * M6 ^ (2 : ℕ) :=
                              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHHQ_le (by norm_num)) (by positivity)
                          _ ≤ (2 ^ 296 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 := by
                              have c1 : (100 * (2 ^ 288 : ℝ)) ≤ (2 ^ 296 : ℝ) := by norm_num
                              have hU1_nn : 0 ≤ U1 := by dsimp [U1]; positivity
                              calc 100 * ((2 ^ 288 : ℝ) * U1) * M6 ^ (2 : ℕ)
                                  = M6 ^ (2 : ℕ) * ((100 * (2 ^ 288 : ℝ)) * U1) := by ring
                                _ ≤ M6 ^ (2 : ℕ) * ((2 ^ 296 : ℝ) * max 1 U1) :=
                                    mul_le_mul_of_nonneg_left (mul_le_mul c1 hU1_le_max hU1_nn (by norm_num)) (by positivity)
                                _ = (2 ^ 296 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 := by ring
                      have hm_nn : 0 ≤ max 1 U1 := le_max_of_le_left zero_le_one
                      have hx0_c : (Off_x0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 :=
                        ((hx0_d2 hd2).trans (mul_le_mul_of_nonneg_left hU1_le_max (by positivity))).trans
                          (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (le_self_pow₀ hM6_ge1 (by decide)) (by norm_num)) hm_nn)
                      have hy0_c : (Off_y0.card : ℝ) ≤ (2 ^ 290 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 :=
                        ((hy0_s2 hs2).trans (mul_le_mul_of_nonneg_left hU1_le_max (by positivity))).trans
                          (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (le_self_pow₀ hM6_ge1 (by decide)) (by norm_num)) hm_nn)
                      calc (Off.card : ℝ)
                          ≤ (2 ^ 296 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 +
                            (2 ^ 290 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 +
                            (2 ^ 290 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 := by linarith [hOff_sum, hboth_sd2, hx0_c, hy0_c]
                        _ = ((2 ^ 296 : ℝ) + (2 ^ 290 : ℝ) + (2 ^ 290 : ℝ)) * (M6 ^ (2 : ℕ) * max 1 U1) := by ring
                        _ ≤ (2 ^ 338 : ℝ) * (M6 ^ (2 : ℕ) * max 1 U1) :=
                            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg M6) hm_nn)
                        _ = (2 ^ 338 : ℝ) * M6 ^ (2 : ℕ) * max 1 U1 := by ring
                -- Take square root of `(Sub.card : ℝ)^2 ≤ 2 * Off.card ≤ (2^170 * M6 * sqrt(max 1 U_target))^2`
                have hsq_final : (Sub.card : ℝ) ^ (2 : ℕ) ≤
                    ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target)) ^ (2 : ℕ) := by
                  have hmax_nn : (0 : ℝ) ≤ max 1 U_target := le_max_of_le_left zero_le_one
                  calc (Sub.card : ℝ) ^ (2 : ℕ) ≤ 2 * (Off.card : ℝ) := hSub_sq_le
                    _ ≤ 2 * ((2 ^ 338 : ℝ) * M6 ^ (2 : ℕ) * max 1 U_target) :=
                        mul_le_mul_of_nonneg_left hOff_bd (by norm_num)
                    _ = (2 ^ 339 : ℝ) * M6 ^ (2 : ℕ) * (Real.sqrt (max 1 U_target)) ^ (2 : ℕ) := by
                        rw [Real.sq_sqrt hmax_nn]; ring
                    _ ≤ (2 ^ 340 : ℝ) * M6 ^ (2 : ℕ) * (Real.sqrt (max 1 U_target)) ^ (2 : ℕ) := by
                        have : (2 ^ 339 : ℝ) ≤ (2 ^ 340 : ℝ) := by norm_num
                        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (sq_nonneg M6)) (sq_nonneg _)
                    _ = ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target)) ^ (2 : ℕ) := by ring
                have hrhs_nn : 0 ≤ (2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target) :=
                  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hM6_ge1)) (Real.sqrt_nonneg _)
                have hsqrt := Real.sqrt_le_sqrt hsq_final
                rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq hrhs_nn] at hsqrt
          have hRoots_r : (Roots.card : ℝ) ≤ C_crt * (Y : ℝ) ^ η' := by
            have h2g_12 : (2 * g) ^ Q.primeFactors.card ≤ 12 ^ Q.primeFactors.card :=
              Nat.pow_le_pow_left (by have := harith.2.1; omega) _
            have h1 : (Roots.card : ℝ) ≤ ((12 ^ Q.primeFactors.card : ℕ) : ℝ) := by
              exact_mod_cast hRoots_card.trans h2g_12
            exact h1.trans ((hcrt_bd Q hQ1).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ_le_Y) hη'.le) (by positivity)))
          calc (Fib.card : ℝ)
              ≤ ((Roots.biUnion fun t => Fib.filter fun u => inCongLat Q (t : ℤ) ((Z1 u : ℤ), (Z2 u : ℤ))).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hFib_union
            _ ≤ ∑ t ∈ Roots, ((Fib.filter fun u => inCongLat Q (t : ℤ) ((Z1 u : ℤ), (Z2 u : ℤ))).card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ Roots, ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target)) := Finset.sum_le_sum hsub_t
            _ = (Roots.card : ℝ) * ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C_crt * (Y : ℝ) ^ η') * ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target)) :=
                mul_le_mul_of_nonneg_right hRoots_r
                  (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hM6_ge1)) (Real.sqrt_nonneg _))
        -- Sum over `Keys` to get `v dIdx ≤ K_dc * Y^(5*η') * F_dc * sqrt(max 1 U_target)`
        let K_dc : ℝ := (2 ^ 200 : ℝ) * C_rad ^ 3 * C_crt * C_div6
        have hK_dc_pos : 0 < K_dc := by dsimp [K_dc]; positivity
        have hT_fib : T.card = ∑ key ∈ Keys, (T.filter fun u => fibKey u = key).card :=
          Finset.card_eq_sum_card_fiberwise (fun _ hu => Finset.mem_image_of_mem fibKey hu)
        have hT_bd : v dIdx ≤ K_dc * (Y : ℝ) ^ (5 * η') * F_dc * Real.sqrt (max 1 U_target) := by
          have hrpow5 : (Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η' * (Y : ℝ) ^ η' = (Y : ℝ) ^ (5 * η') := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 1; ring
          dsimp only [v]
          rw [cellVec_dIdx hne, hT_fib, Nat.cast_sum]
          calc ∑ key ∈ Keys, ((T.filter fun u => fibKey u = key).card : ℝ)
              ≤ ∑ _key ∈ Keys, (C_crt * (Y : ℝ) ^ η' * ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target))) :=
                Finset.sum_le_sum hfib_bd
            _ = (Keys.card : ℝ) * (C_crt * (Y : ℝ) ^ η' * ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target))) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((256 * C_rad) ^ 3 * (Y : ℝ) ^ (3 * η') * F_dc) *
                (C_crt * (Y : ℝ) ^ η' * ((2 ^ 170 : ℝ) * M6 * Real.sqrt (max 1 U_target))) :=
                mul_le_mul_of_nonneg_right hKeys_card
                  (mul_nonneg (by positivity)
                    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hM6_ge1)) (Real.sqrt_nonneg _)))
            _ = ((2 ^ 194 : ℝ) * C_rad ^ 3 * C_crt * C_div6) *
                  ((Y : ℝ) ^ (3 * η') * (Y : ℝ) ^ η' * (Y : ℝ) ^ η') *
                  F_dc * Real.sqrt (max 1 U_target) := by dsimp [M6]; ring
            _ ≤ K_dc * (Y : ℝ) ^ (5 * η') * F_dc * Real.sqrt (max 1 U_target) := by
                rw [hrpow5]; dsimp [K_dc]
                have h194 : (2 ^ 194 : ℝ) ≤ (2 ^ 200 : ℝ) := by norm_num
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h194 (by positivity)) (by positivity))
                        (by positivity)) (by positivity)) hF_pos.le) (Real.sqrt_nonneg _)
        -- Evaluate `baseF`, `b1`, and (when `s == 1 || d == 1`) `b2`
        let addM (vec : List Int) (l : ℕ) (el : List ℕ) : List Int :=
          el.foldl (fun w m => addTerm w (if m == 0 then remIdx l else blockIdx l m) 60) vec
        let init0 := addTerms zeroVec [(dIdx, 60), (vIdx l1, -60), (vIdx l2, -60)]
        have hinit0_len : init0.length = numVars := by
          dsimp [init0]; rw [length_addTerms]; simp [zeroVec]
        have hinit0_eval : evalCoeffs init0 v 0 =
            (v dIdx * (v (vIdx l1))⁻¹ * (v (vIdx l2))⁻¹) ^ (60 : ℕ) := by
          dsimp [init0]
          rw [evalCoeffs_addTerms zeroVec hv_pos _
            (by intro q hq; simp only [zeroVec, List.length_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                rcases hq with rfl | rfl | rfl <;> (dsimp [dIdx, vIdx, numVars]; omega)),
            evalCoeffs_zeroVec]
          simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow60_eq, zpow_neg60_eq]
          ring
        let baseF := addMaskTerms (addM (addM init0 l1 e1) l2 e2) tau jMask (-60) 0
        have hbaseF : baseF.length = numVars ∧ evalCoeffs baseF v 0 = (v dIdx * F_dc⁻¹) ^ (60 : ℕ) := by
          have hm1 := eval_addM60 init0 hv_pos hoth.2.1 e1 hle6_1 hinit0_len
          have hm2 := eval_addM60 _ hv_pos hoth.2.2.1 e2 hle6_2 hm1.1
          refine ⟨by dsimp [baseF]; rw [length_addMaskTerms]; exact hm2.1, ?_⟩
          dsimp only [baseF]
          rw [evalCoeffs_addMaskTerms _ hv_pos hoth.1 jMask (-60) 0 hm2.1,
              hm2.2, hm1.2, hinit0_eval]
          simp only [zpow_neg60_eq, zpow_zero, mul_one]
          dsimp [F_dc]; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]; ring
        let addSz (vec : List Int) (l : ℕ) (el : List ℕ) (cf : Int) : List Int :=
          el.foldl (fun w m =>
            if m == 0 then addTerm (addTerm w (remIdx l) cf) (wIdx l) cf
            else addTerm w (blockIdx l m) (cf * (m : Int))) vec
        let b1 := addSigmaTerms (addMaskTerms (addSz (addSz baseF l1 e1 (-q2g)) l2 e2 (-q2g)) tau jMask 0 30) tau (-30)
        have hb1 : b1.length = numVars ∧
            evalCoeffs b1 v 0 = ((v dIdx * F_dc⁻¹) ^ (2 : ℕ) * A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹) ^ (30 : ℕ) := by
          have hs1 := eval_addSz_neg baseF hv_pos hoth.2.1 harith.2.2.2.2.2.2.2.1 harith.2.2.2.2.2.2.2.2.2.1 e1 hel1 hbaseF.1
          have hs2 := eval_addSz_neg _ hv_pos hoth.2.2.1 harith.2.2.2.2.2.2.2.2.1 harith.2.2.2.2.2.2.2.2.2.1 e2 hel2 hs1.1
          have hm_len : (addMaskTerms (addSz (addSz baseF l1 e1 (-q2g)) l2 e2 (-q2g)) tau jMask 0 30).length = numVars := by
            rw [length_addMaskTerms]; exact hs2.1
          refine ⟨by dsimp [b1]; rw [length_addSigmaTerms]; exact hm_len, ?_⟩
          dsimp only [b1]
          rw [evalCoeffs_addSigmaTerms _ hv_pos hoth.1 (-30) hm_len,
              evalCoeffs_addMaskTerms _ hv_pos hoth.1 jMask 0 30 hs2.1,
              hs2.2, hs1.2, hbaseF.2]
          change (σ_tau ^ (-30 : Int)) * _ = _
          rw [zpow_neg30_eq, zpow_zero, one_mul, zpow30_eq]
          change (σ_tau⁻¹) ^ (30 : ℕ) * (S_j ^ (30 : ℕ) *
            ((A2⁻¹) ^ (30 : ℕ) * ((A1⁻¹) ^ (30 : ℕ) * (v dIdx * F_dc⁻¹) ^ (60 : ℕ)))) = _
          rw [show (v dIdx * F_dc⁻¹) ^ (60 : ℕ) = ((v dIdx * F_dc⁻¹) ^ (2 : ℕ)) ^ (30 : ℕ) by rw [← pow_mul]]
          simp only [mul_pow]; ring
        have hrpow300 : ((Y : ℝ) ^ (5 * η')) ^ (60 : ℕ) = (Y : ℝ) ^ (300 * η') := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ (5 * η')) 60, ← Real.rpow_mul hY_pos.le]
          congr 1; ring
        let E_dc : ℝ := K_dc ^ 60 * (Y : ℝ) ^ (300 * η')
        -- Helper: when `U_target ≤ 1`, `(baseF, 0)` holds
        have hhold_baseF : U_target ≤ 1 → RowHolds Y E_dc v (baseF, 0) := by
          intro hle1
          refine ⟨hbaseF.1, ?_⟩
          rw [hbaseF.2, zpow_zero, mul_one]
          rw [max_eq_left hle1, Real.sqrt_one, mul_one] at hT_bd
          have hq : v dIdx * F_dc⁻¹ ≤ K_dc * (Y : ℝ) ^ (5 * η') := by
            rw [← div_eq_mul_inv, div_le_iff₀ hF_pos]; exact hT_bd
          calc (v dIdx * F_dc⁻¹) ^ (60 : ℕ)
              ≤ (K_dc * (Y : ℝ) ^ (5 * η')) ^ (60 : ℕ) :=
                pow_le_pow_left₀ (mul_nonneg (hv_pos _).le (inv_nonneg.mpr hF_pos.le)) hq 60
            _ = E_dc := by rw [mul_pow, hrpow300]
        -- Helper: when `1 ≤ U1` and `U_target = U1`, `(b1, -30)` holds
        have hhold_b1 : 1 ≤ U1 → U_target ≤ U1 → RowHolds Y E_dc v (b1, -30) := by
          intro hU1_ge1 hUt_le
          refine ⟨hb1.1, ?_⟩
          change evalCoeffs b1 v 0 ≤ E_dc * (Y : ℝ) ^ (-30 : Int)
          rw [hb1.2, zpow_neg30_eq]
          have hmax_le : max 1 U_target ≤ U1 := max_le hU1_ge1 hUt_le
          have hvd_le : v dIdx * F_dc⁻¹ ≤ K_dc * (Y : ℝ) ^ (5 * η') * Real.sqrt U1 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hF_pos]
            calc v dIdx ≤ K_dc * (Y : ℝ) ^ (5 * η') * F_dc * Real.sqrt (max 1 U_target) := hT_bd
              _ ≤ K_dc * (Y : ℝ) ^ (5 * η') * F_dc * Real.sqrt U1 :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmax_le) (by positivity)
              _ = K_dc * (Y : ℝ) ^ (5 * η') * Real.sqrt U1 * F_dc := by ring
          have hsq : (v dIdx * F_dc⁻¹) ^ (2 : ℕ) ≤ (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U1 := by
            calc (v dIdx * F_dc⁻¹) ^ (2 : ℕ)
                ≤ (K_dc * (Y : ℝ) ^ (5 * η') * Real.sqrt U1) ^ (2 : ℕ) :=
                  pow_le_pow_left₀ (by positivity) hvd_le 2
              _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * (Real.sqrt U1) ^ (2 : ℕ) := mul_pow _ _ 2
              _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U1 := by
                  rw [Real.sq_sqrt (zero_le_one.trans hU1_ge1)]
          have hmul_inv : (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹ ≤
              (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * (Y : ℝ)⁻¹ := by
            have h1 := mul_le_mul_of_nonneg_right hsq (show 0 ≤ A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹ by positivity)
            have hU_cancel : U1 * (A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹) = (Y : ℝ)⁻¹ := by
              dsimp [U1]; field_simp [hA1_pos.ne', hA2_pos.ne', hSj_pos.ne', hσ_pos.ne', hY_pos.ne']
            calc (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹
                = (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * (A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹) := by ring
              _ ≤ ((K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U1) * (A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹) := h1
              _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * (U1 * (A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹)) := by ring
              _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * (Y : ℝ)⁻¹ := by rw [hU_cancel]
          calc ((v dIdx * F_dc⁻¹) ^ (2 : ℕ) * A1⁻¹ * A2⁻¹ * S_j * σ_tau⁻¹) ^ (30 : ℕ)
              ≤ ((K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * (Y : ℝ)⁻¹) ^ (30 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hmul_inv 30
            _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (60 : ℕ) * ((Y : ℝ)⁻¹) ^ (30 : ℕ) := by
                rw [mul_pow, ← pow_mul]
            _ = E_dc * ((Y : ℝ)⁻¹) ^ (30 : ℕ) := by rw [mul_pow, hrpow300]
        -- Dispatch `s == 1 || d == 1` vs `else` in `splitBranches60`
        cases hsd1 : (s == 1 || d == 1)
        · -- 2-way split (`s ≥ 2 ∧ d ≥ 2`)
          rw [hsd1] at hsp
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsp
          rw [← hsp]
          have hs_ne1 : s ≠ 1 := by intro hs; rw [hs] at hsd1; simp at hsd1
          have hd_ne1 : d ≠ 1 := by intro hd; rw [hd] at hsd1; simp at hsd1
          have hUt_eq : U_target = U1 := by dsimp [U_target]; simp [hs_ne1, hd_ne1]
          by_cases hU1 : U1 ≤ 1
          · exact ⟨(baseF, 0), List.mem_cons_self, hhold_baseF (hUt_eq ▸ hU1)⟩
          · exact ⟨(b1, -30), List.mem_cons_of_mem _ List.mem_cons_self,
              hhold_b1 (le_of_lt (not_le.mp hU1)) hUt_eq.le⟩
        · -- 3-way split (`s = 1 ∨ d = 1`)
          rw [hsd1] at hsp
          simp only [↓reduceIte, Option.some.injEq] at hsp
          let b2Sz := if s == 1 then addSz (addSz baseF l1 e1 (-qg)) l2 e2 (-q2g)
            else addSz (addSz baseF l1 e1 (-q2g)) l2 e2 (-qg)
          let b2 := addSigmaTerms (addMaskTerms b2Sz tau jMask 0 60) tau (-60)
          have hbrs_eq : brs = [(baseF, 0), (b1, -30), (b2, -60)] := hsp.symm
          rw [hbrs_eq]
          by_cases hUt1 : U_target ≤ 1
          · exact ⟨(baseF, 0), List.mem_cons_self, hhold_baseF hUt1⟩
          · have hUt_gt1 : 1 < U_target := not_le.mp hUt1
            by_cases hUt_le_U1 : U_target ≤ U1
            · exact ⟨(b1, -30), List.mem_cons_of_mem _ List.mem_cons_self,
                hhold_b1 (hUt_gt1.le.trans hUt_le_U1) hUt_le_U1⟩
            · -- `U1 < U_target` and `1 < U_target`, so `(b2, -60)` holds!
              refine ⟨(b2, -60), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
              cases hs_beq : (s == 1)
              · -- `s ≠ 1`, so `d = 1` and `U_target = max U1 U2_d1 = U2_d1`
                have hs_ne1 : s ≠ 1 := by simpa using hs_beq
                have hd1_eq : d = 1 := by
                  rw [hs_beq, Bool.false_or, beq_iff_eq] at hsd1; exact hsd1
                have hUt_d1 : U_target = U2_d1 := by
                  have h1 : U_target = max U1 U2_d1 := by dsimp [U_target]; simp [hs_ne1, hd1_eq]
                  rw [h1] at hUt_le_U1 ⊢
                  exact max_eq_right (le_of_lt (not_le.mp fun hle => hUt_le_U1 (max_le le_rfl hle)))
                have hb2_sz : b2Sz = addSz (addSz baseF l1 e1 (-q2g)) l2 e2 (-qg) := by
                  dsimp [b2Sz]; rw [hs_beq]; rfl
                have hs1 := eval_addSz_neg baseF hv_pos hoth.2.1 harith.2.2.2.2.2.2.2.1 harith.2.2.2.2.2.2.2.2.2.1 e1 hel1 hbaseF.1
                have hs2 := eval_addSz_neg _ hv_pos hoth.2.2.1 harith.2.2.2.2.2.2.2.2.1 harith.2.2.2.2.2.2.2.2.2.2 e2 hel2 hs1.1
                have hm_len : (addMaskTerms b2Sz tau jMask 0 60).length = numVars := by
                  rw [length_addMaskTerms, hb2_sz]; exact hs2.1
                refine ⟨by dsimp [b2]; rw [length_addSigmaTerms]; exact hm_len, ?_⟩
                change evalCoeffs b2 v 0 ≤ E_dc * (Y : ℝ) ^ (-60 : Int)
                dsimp only [b2]
                rw [evalCoeffs_addSigmaTerms _ hv_pos hoth.1 (-60) hm_len,
                    evalCoeffs_addMaskTerms _ hv_pos hoth.1 jMask 0 60 (by rw [hb2_sz]; exact hs2.1),
                    hb2_sz, hs2.2, hs1.2, hbaseF.2]
                change (σ_tau ^ (-60 : Int)) * _ ≤ _
                rw [zpow_neg60_eq, zpow_zero, one_mul, zpow60_eq, zpow_neg60_eq]
                have hmax_eq : max 1 U_target = U2_d1 := by rw [hUt_d1, max_eq_right (hUt_d1 ▸ hUt_gt1.le)]
                have hvd_le : v dIdx * F_dc⁻¹ ≤ K_dc * (Y : ℝ) ^ (5 * η') * Real.sqrt U2_d1 := by
                  rw [hmax_eq] at hT_bd
                  rw [← div_eq_mul_inv, div_le_iff₀ hF_pos]
                  exact hT_bd.trans_eq (by ring)
                have hsq : (v dIdx * F_dc⁻¹) ^ (2 : ℕ) ≤ (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U2_d1 := by
                  have hU2_nn : 0 ≤ U2_d1 := by dsimp [U2_d1]; positivity
                  calc (v dIdx * F_dc⁻¹) ^ (2 : ℕ)
                      ≤ (K_dc * (Y : ℝ) ^ (5 * η') * Real.sqrt U2_d1) ^ (2 : ℕ) :=
                        pow_le_pow_left₀ (by positivity) hvd_le 2
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * (Real.sqrt U2_d1) ^ (2 : ℕ) := mul_pow _ _ 2
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U2_d1 := by rw [Real.sq_sqrt hU2_nn]
                have hmul_inv : (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ) ≤
                    (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * ((Y : ℝ)⁻¹) ^ (2 : ℕ) := by
                  have h1 := mul_le_mul_of_nonneg_right hsq
                    (show 0 ≤ A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ) by positivity)
                  have hcancel : U2_d1 * (A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) = ((Y : ℝ)⁻¹) ^ (2 : ℕ) := by
                    dsimp [U2_d1]; field_simp [hA1_pos.ne', hA2_pos.ne', hSj_pos.ne', hσ_pos.ne', hY_pos.ne']
                  calc (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)
                      = (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * (A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) := by ring
                    _ ≤ ((K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U2_d1) *
                          (A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) := h1
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) *
                          (U2_d1 * (A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ))) := by ring
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * ((Y : ℝ)⁻¹) ^ (2 : ℕ) := by rw [hcancel]
                have hlhs30 : (σ_tau⁻¹) ^ (60 : ℕ) * (S_j ^ (60 : ℕ) *
                    ((A2⁻¹) ^ (60 : ℕ) * ((A1⁻¹) ^ (30 : ℕ) * (v dIdx * F_dc⁻¹) ^ (60 : ℕ)))) =
                    ((v dIdx * F_dc⁻¹) ^ (2 : ℕ) * A1⁻¹ * (A2⁻¹) ^ (2 : ℕ) * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) ^ (30 : ℕ) := by
                  simp only [mul_pow, ← pow_mul]; ring
                change (σ_tau⁻¹) ^ (60 : ℕ) * (S_j ^ (60 : ℕ) *
                    ((A2⁻¹) ^ (60 : ℕ) * ((A1⁻¹) ^ (30 : ℕ) * (v dIdx * F_dc⁻¹) ^ (60 : ℕ)))) ≤ _
                rw [hlhs30]
                calc _ ≤ ((K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * ((Y : ℝ)⁻¹) ^ (2 : ℕ)) ^ (30 : ℕ) :=
                      pow_le_pow_left₀ (by positivity) hmul_inv 30
                  _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (60 : ℕ) * ((Y : ℝ)⁻¹) ^ (60 : ℕ) := by
                      rw [mul_pow, ← pow_mul, ← pow_mul]
                  _ = E_dc * ((Y : ℝ)⁻¹) ^ (60 : ℕ) := by rw [mul_pow, hrpow300]
              · -- `s = 1`, so `U_target = max U1 U2_s1 = U2_s1`
                have hs1_eq : s = 1 := by simpa using hs_beq
                have hUt_s1 : U_target = U2_s1 := by
                  have h1 : U_target = max U1 U2_s1 := by dsimp [U_target]; simp [hs1_eq]
                  rw [h1] at hUt_le_U1 ⊢
                  exact max_eq_right (le_of_lt (not_le.mp fun hle => hUt_le_U1 (max_le le_rfl hle)))
                have hb2_sz : b2Sz = addSz (addSz baseF l1 e1 (-qg)) l2 e2 (-q2g) := by
                  dsimp [b2Sz]; rw [hs_beq]; rfl
                have hs1 := eval_addSz_neg baseF hv_pos hoth.2.1 harith.2.2.2.2.2.2.2.1 harith.2.2.2.2.2.2.2.2.2.2 e1 hel1 hbaseF.1
                have hs2 := eval_addSz_neg _ hv_pos hoth.2.2.1 harith.2.2.2.2.2.2.2.2.1 harith.2.2.2.2.2.2.2.2.2.1 e2 hel2 hs1.1
                have hm_len : (addMaskTerms b2Sz tau jMask 0 60).length = numVars := by
                  rw [length_addMaskTerms, hb2_sz]; exact hs2.1
                refine ⟨by dsimp [b2]; rw [length_addSigmaTerms]; exact hm_len, ?_⟩
                change evalCoeffs b2 v 0 ≤ E_dc * (Y : ℝ) ^ (-60 : Int)
                dsimp only [b2]
                rw [evalCoeffs_addSigmaTerms _ hv_pos hoth.1 (-60) hm_len,
                    evalCoeffs_addMaskTerms _ hv_pos hoth.1 jMask 0 60 (by rw [hb2_sz]; exact hs2.1),
                    hb2_sz, hs2.2, hs1.2, hbaseF.2]
                change (σ_tau ^ (-60 : Int)) * _ ≤ _
                rw [zpow_neg60_eq, zpow_zero, one_mul, zpow60_eq, zpow_neg60_eq]
                have hmax_eq : max 1 U_target = U2_s1 := by rw [hUt_s1, max_eq_right (hUt_s1 ▸ hUt_gt1.le)]
                have hvd_le : v dIdx * F_dc⁻¹ ≤ K_dc * (Y : ℝ) ^ (5 * η') * Real.sqrt U2_s1 := by
                  rw [hmax_eq] at hT_bd
                  rw [← div_eq_mul_inv, div_le_iff₀ hF_pos]
                  exact hT_bd.trans_eq (by ring)
                have hsq : (v dIdx * F_dc⁻¹) ^ (2 : ℕ) ≤ (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U2_s1 := by
                  have hU2_nn : 0 ≤ U2_s1 := by dsimp [U2_s1]; positivity
                  calc (v dIdx * F_dc⁻¹) ^ (2 : ℕ)
                      ≤ (K_dc * (Y : ℝ) ^ (5 * η') * Real.sqrt U2_s1) ^ (2 : ℕ) :=
                        pow_le_pow_left₀ (by positivity) hvd_le 2
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * (Real.sqrt U2_s1) ^ (2 : ℕ) := mul_pow _ _ 2
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U2_s1 := by rw [Real.sq_sqrt hU2_nn]
                have hmul_inv : (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * (A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ) ≤
                    (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * ((Y : ℝ)⁻¹) ^ (2 : ℕ) := by
                  have h1 := mul_le_mul_of_nonneg_right hsq
                    (show 0 ≤ (A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ) by positivity)
                  have hcancel : U2_s1 * ((A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) = ((Y : ℝ)⁻¹) ^ (2 : ℕ) := by
                    dsimp [U2_s1]; field_simp [hA1_pos.ne', hA2_pos.ne', hSj_pos.ne', hσ_pos.ne', hY_pos.ne']
                  calc (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * (A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)
                      = (v dIdx * F_dc⁻¹) ^ (2 : ℕ) * ((A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) := by ring
                    _ ≤ ((K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * U2_s1) *
                          ((A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) := h1
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) *
                          (U2_s1 * ((A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ))) := by ring
                    _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * ((Y : ℝ)⁻¹) ^ (2 : ℕ) := by rw [hcancel]
                have hlhs30 : (σ_tau⁻¹) ^ (60 : ℕ) * (S_j ^ (60 : ℕ) *
                    ((A2⁻¹) ^ (30 : ℕ) * ((A1⁻¹) ^ (60 : ℕ) * (v dIdx * F_dc⁻¹) ^ (60 : ℕ)))) =
                    ((v dIdx * F_dc⁻¹) ^ (2 : ℕ) * (A1⁻¹) ^ (2 : ℕ) * A2⁻¹ * S_j ^ (2 : ℕ) * (σ_tau⁻¹) ^ (2 : ℕ)) ^ (30 : ℕ) := by
                  simp only [mul_pow, ← pow_mul]; ring
                change (σ_tau⁻¹) ^ (60 : ℕ) * (S_j ^ (60 : ℕ) *
                    ((A2⁻¹) ^ (30 : ℕ) * ((A1⁻¹) ^ (60 : ℕ) * (v dIdx * F_dc⁻¹) ^ (60 : ℕ)))) ≤ _
                rw [hlhs30]
                calc _ ≤ ((K_dc * (Y : ℝ) ^ (5 * η')) ^ (2 : ℕ) * ((Y : ℝ)⁻¹) ^ (2 : ℕ)) ^ (30 : ℕ) :=
                      pow_le_pow_left₀ (by positivity) hmul_inv 30
                  _ = (K_dc * (Y : ℝ) ^ (5 * η')) ^ (60 : ℕ) * ((Y : ℝ)⁻¹) ^ (60 : ℕ) := by
                      rw [mul_pow, ← pow_mul, ← pow_mul]
                  _ = E_dc * ((Y : ℝ)⁻¹) ^ (60 : ℕ) := by rw [mul_pow, hrpow300]

end AbcElem916

