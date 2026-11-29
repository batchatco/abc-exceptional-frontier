module

public import AbcElem916.CertSpec
public import AbcElem916.Basic
public import AbcElem916.AdditiveEnergy
public import AbcElem916.Lattice2D
public import AbcElem916.Anatomy

/-!
# Shared Row Evaluators, Dyadic Scale Bounds & Lattice/CRT Bridges (`AbcElem916.DisjunctionHelpers`)

Provides the clean algebraic and arithmetic infrastructure shared across all four elementary
disjunction families (`GoN`, `stCL`, `diffCL`, `qcoll`) in `AbcElem916.Disjunctions`:
1. `permSlots` & `cell_abc_structure`: uniform slot roles `(la, lb, lc)` on `cellTriples Y c`.
2. `cellSigma`, `cellMaskRad`, `cellMaskSize`, `cellMultRad`, `cellMultBase`, `cellMultSize` and
   their exact `evalCoeffs` identities and two-sided dyadic integer bounds.
3. `card_maskVal_le`, `card_multCofactor_le`, and `card_multBase_rad_le` via `card_rad_le_bound`.
4. `exists_linear_lattice` & `exists_crt_lattice` bridging `card_coprime_pow_congr_le` to `inCongLat`.
5. `pow_pred_mul_abs_sub_le_abs_pow_sub`, `sheared_width_bound`, `fixed_first_diff_bound`, and
   `card_pow_diff_eq_le_divisors` (`z₁^r - z₂^r = w` uniqueness up to divisors of `|w|`).
-/

@[expose] public section

namespace AbcElem916

open Finset

/-! ## 1.Permuted `(a, b, c)` Slot Structure on `cellTriples Y c` -/

/-- Slot indices `(la, lb, lc)` holding `(a, b, c)` under `applyPerm perm`. -/
def permSlots (perm : ℕ) : ℕ × ℕ × ℕ :=
  match perm with
  | 0 => (0, 1, 2)
  | 1 => (0, 2, 1)
  | 2 => (1, 0, 2)
  | 3 => (2, 0, 1)
  | 4 => (1, 2, 0)
  | _ => (2, 1, 0)

lemma permSlots_props {perm : ℕ} (hp : perm < 6) :
    let s := permSlots perm
    s.1 < 3 ∧ s.2.1 < 3 ∧ s.2.2 < 3 ∧
    s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2 ∧
    (∀ l < 3, l = s.1 ∨ l = s.2.1 ∨ l = s.2.2) := by
  have hc : perm = 0 ∨ perm = 1 ∨ perm = 2 ∨ perm = 3 ∨ perm = 4 ∨ perm = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [permSlots]; refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩;
   intro l hl; omega)

lemma slotVal_applyPerm_permSlots {perm : ℕ} (hp : perm < 6) (r : ℕ × ℕ × ℕ) :
    let s := permSlots perm
    slotVal s.1 (applyPerm perm r) = r.1 ∧
    slotVal s.2.1 (applyPerm perm r) = r.2.1 ∧
    slotVal s.2.2 (applyPerm perm r) = r.2.2 := by
  have hc : perm = 0 ∨ perm = 1 ∨ perm = 2 ∨ perm = 3 ∨ perm = 4 ∨ perm = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- Uniform `abc` properties on any fixed cell `c ∈ cellGrid Y`. -/
lemma cell_abc_structure {Y : ℕ} {c : CellIdx} (hc : c ∈ cellGrid Y) :
    let s := permSlots c.1
    c.1 < 6 ∧
    s.1 < 3 ∧ s.2.1 < 3 ∧ s.2.2 < 3 ∧
    s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2 ∧
    (∀ l < 3, l = s.1 ∨ l = s.2.1 ∨ l = s.2.2) ∧
    (∀ u ∈ cellTriples Y c,
      slotVal s.1 u + slotVal s.2.1 u = slotVal s.2.2 u ∧
      slotVal s.1 u < slotVal s.2.1 u ∧
      Y < 2 * slotVal s.2.2 u ∧
      Y < 4 * slotVal s.2.1 u ∧
      (∀ i < 3, ∀ j < 3, i ≠ j → Nat.Coprime (slotVal i u) (slotVal j u))) ∧
    (∀ i < 3, ∀ j < 3, i ≠ j →
      ∀ u₁ ∈ cellTriples Y c, ∀ u₂ ∈ cellTriples Y c,
        slotVal i u₁ = slotVal i u₂ → slotVal j u₁ = slotVal j u₂ → u₁ = u₂) := by
  have hp : c.1 < 6 := Finset.mem_range.mp (Finset.mem_product.mp hc).1
  have hps := permSlots_props hp
  refine ⟨hp, hps.1, hps.2.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2.1, hps.2.2.2.2.2.1,
    hps.2.2.2.2.2.2, ?_, ?_⟩
  · intro u hu
    obtain ⟨_, hu_eq, hraw_shell, _, _, _⟩ := mem_cellTriples_props hu
    simp only [dyadicShell, Finset.mem_filter] at hraw_shell
    rcases hraw_shell with ⟨_, habc, halt, hY2c, _, _⟩
    have hsl := slotVal_applyPerm_permSlots hp (unapplyPerm c.1 u)
    rw [← hu_eq] at hsl
    have hab_eq : slotVal (permSlots c.1).1 u + slotVal (permSlots c.1).2.1 u =
        slotVal (permSlots c.1).2.2 u := by
      rw [hsl.1, hsl.2.1, hsl.2.2]; exact habc.2.2.1
    have hab_lt : slotVal (permSlots c.1).1 u < slotVal (permSlots c.1).2.1 u := by
      rw [hsl.1, hsl.2.1]; exact halt
    have h2c : Y < 2 * slotVal (permSlots c.1).2.2 u := by
      rw [hsl.2.2]; exact hY2c
    have h4b : Y < 4 * slotVal (permSlots c.1).2.1 u := by omega
    refine ⟨hab_eq, hab_lt, h2c, h4b, ?_⟩
    intro i hi j hj hij
    have hab := habc.coprime_ab
    have hba := hab.symm
    have hac := habc.coprime_ac
    have hca := hac.symm
    have hbc := habc.coprime_bc
    have hcb := hbc.symm
    rw [hu_eq]
    generalize unapplyPerm c.1 u = r₀ at hab hba hac hca hbc hcb ⊢
    have hc_cases : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 ∨ c.1 = 5 := by omega
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc_cases with hp0 | hp0 | hp0 | hp0 | hp0 | hp0 <;>
    rcases hi_cases with rfl | rfl | rfl <;>
    rcases hj_cases with rfl | rfl | rfl <;>
    (try omega) <;>
    (rw [hp0]; dsimp [applyPerm, slotVal];
     first | exact hab | exact hba | exact hac | exact hca | exact hbc | exact hcb)
  · intro i hi j hj hij u₁ hu₁ u₂ hu₂ heqi heqj
    obtain ⟨_, hu1_eq, hraw1, _, _, _⟩ := mem_cellTriples_props hu₁
    obtain ⟨_, hu2_eq, hraw2, _, _, _⟩ := mem_cellTriples_props hu₂
    simp only [dyadicShell, Finset.mem_filter] at hraw1 hraw2
    have habc1 : (unapplyPerm c.1 u₁).1 + (unapplyPerm c.1 u₁).2.1 = (unapplyPerm c.1 u₁).2.2 := hraw1.2.1.2.2.1
    have habc2 : (unapplyPerm c.1 u₂).1 + (unapplyPerm c.1 u₂).2.1 = (unapplyPerm c.1 u₂).2.2 := hraw2.2.1.2.2.1
    rw [hu1_eq, hu2_eq] at heqi heqj ⊢
    generalize unapplyPerm c.1 u₁ = r1 at habc1 heqi heqj ⊢
    generalize unapplyPerm c.1 u₂ = r2 at habc2 heqi heqj ⊢
    rcases r1 with ⟨a1, b1, c1⟩
    rcases r2 with ⟨a2, b2, c2⟩
    dsimp only at habc1 habc2
    have hc_cases : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 ∨ c.1 = 5 := by omega
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc_cases with hp0 | hp0 | hp0 | hp0 | hp0 | hp0 <;>
    rcases hi_cases with rfl | rfl | rfl <;>
    rcases hj_cases with rfl | rfl | rfl <;>
    (try omega) <;>
    (rw [hp0] at heqi heqj ⊢;
     simp only [applyPerm, slotVal, Prod.mk.injEq] at heqi heqj ⊢;
     exact ⟨by omega, by omega, by omega⟩)

lemma otherLetters_spec {tau l1 l2 : ℕ} (h : otherLetters tau = some (l1, l2)) :
    tau < 3 ∧ l1 < 3 ∧ l2 < 3 ∧ tau ≠ l1 ∧ tau ≠ l2 ∧ l1 ≠ l2 ∧
    (∀ l < 3, l = tau ∨ l = l1 ∨ l = l2) := by
  unfold otherLetters at h
  match tau with
  | 0 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun l hl => by omega⟩
  | 1 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun l hl => by omega⟩
  | 2 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun l hl => by omega⟩
  | _ + 3 => cases h

/-! ## 2. Cell Scale Functions, `evalCoeffs` Evaluators, and Two-Sided Dyadic Bounds -/

/-- Cell size scale `σ_l` (`∏_{h=1}^6 u_h^h * u_r * W_l`). -/
noncomputable def cellSigma (v : ℕ → ℝ) (l : ℕ) : ℝ :=
  v (blockIdx l 1) ^ 1 * v (blockIdx l 2) ^ 2 * v (blockIdx l 3) ^ 3 *
  v (blockIdx l 4) ^ 4 * v (blockIdx l 5) ^ 5 * v (blockIdx l 6) ^ 6 *
  v (remIdx l) * v (wIdx l)

lemma cellSigma_pos {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) (l : ℕ) : 0 < cellSigma v l := by
  unfold cellSigma
  have := hv (blockIdx l 1); have := hv (blockIdx l 2); have := hv (blockIdx l 3)
  have := hv (blockIdx l 4); have := hv (blockIdx l 5); have := hv (blockIdx l 6)
  have := hv (remIdx l); have := hv (wIdx l)
  positivity

/-- Radical scale extracted by `mask` on letter `l`. -/
noncomputable def cellMaskRad (v : ℕ → ℝ) (l mask : ℕ) : ℝ :=
  (if testBitNat mask 6 then v (remIdx l) else 1) *
    ([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
      (if testBitNat mask (h - 1) then v (blockIdx l h) else 1) * acc) 1)

/-- Size scale extracted by `mask` on letter `l`. -/
noncomputable def cellMaskSize (v : ℕ → ℝ) (l mask : ℕ) : ℝ :=
  (if testBitNat mask 6 then v (remIdx l) * v (wIdx l) else 1) *
    ([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
      (if testBitNat mask (h - 1) then v (blockIdx l h) ^ h else 1) * acc) 1)

lemma cellMaskRad_pos {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) (l mask : ℕ) :
    0 < cellMaskRad v l mask := by
  unfold cellMaskRad
  simp only [List.foldr_cons, List.foldr_nil, mul_one]
  apply mul_pos
  · split_ifs <;> [exact hv _; exact zero_lt_one]
  · repeat (apply mul_pos; · (split_ifs <;> [exact hv _; exact zero_lt_one]))
    split_ifs <;> [exact hv _; exact zero_lt_one]

lemma cellMaskSize_pos {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) (l mask : ℕ) :
    0 < cellMaskSize v l mask := by
  unfold cellMaskSize
  simp only [List.foldr_cons, List.foldr_nil, mul_one]
  apply mul_pos
  · split_ifs <;> [exact mul_pos (hv _) (hv _); exact zero_lt_one]
  · repeat (apply mul_pos; · (split_ifs <;> [exact pow_pos (hv _) _; exact zero_lt_one]))
    split_ifs <;> [exact pow_pos (hv _) _; exact zero_lt_one]

lemma length_addMaskTerms (vec : List Int) (l mask : ℕ) (cm cq : Int) :
    (addMaskTerms vec l mask cm cq).length = vec.length := by
  unfold addMaskTerms
  simp only [List.foldl_cons, List.foldl_nil]
  split_ifs <;> simp [length_addTerm]

lemma evalCoeffs_addMaskTerms (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l : ℕ} (hl : l < 3) (mask : ℕ) (cm cq : Int) (hlen : vec.length = numVars) :
    evalCoeffs (addMaskTerms vec l mask cm cq) v 0 =
      (cellMaskRad v l mask) ^ cm * (cellMaskSize v l mask) ^ cq * evalCoeffs vec v 0 := by
  have hb : ∀ h ∈ ([1, 2, 3, 4, 5, 6] : List ℕ), blockIdx l h < numVars := by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [blockIdx, numVars]; omega)
  have hr : remIdx l < numVars := by dsimp [remIdx, numVars]; omega
  have hw : wIdx l < numVars := by dsimp [wIdx, numVars]; omega
  let stepB := fun (acc : List Int) (h : ℕ) =>
    if testBitNat mask (h - 1) then addTerm acc (blockIdx l h) (cm + cq * (h : Int)) else acc
  have hstep_len : ∀ (acc : List Int) (h : ℕ), (stepB acc h).length = acc.length := by
    intro acc h; dsimp [stepB]; split_ifs <;> simp [length_addTerm]
  have hstep_eval : ∀ (acc : List Int) (h : ℕ), acc.length = numVars → h ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) →
      evalCoeffs (stepB acc h) v 0 =
        (if testBitNat mask (h - 1) then v (blockIdx l h) else 1) ^ cm *
        (if testBitNat mask (h - 1) then v (blockIdx l h) ^ h else 1) ^ cq *
        evalCoeffs acc v 0 := by
    intro acc h hal hh
    dsimp [stepB]
    cases hbit : testBitNat mask (h - 1)
    · simp
    · simp only [↓reduceIte]
      rw [evalCoeffs_addTerm acc hv (blockIdx l h) _ 0 (hal ▸ hb h hh), Nat.zero_add,
          zpow_add₀ (hv _).ne', ← zpow_natCast (v (blockIdx l h)) h, ← zpow_mul, mul_comm (h : Int) cq]
  unfold addMaskTerms cellMaskRad cellMaskSize
  change evalCoeffs (if testBitNat mask 6 then
      addTerm (addTerm ([1, 2, 3, 4, 5, 6].foldl stepB vec) (remIdx l) (cm + cq)) (wIdx l) cq
    else [1, 2, 3, 4, 5, 6].foldl stepB vec) v 0 = _
  let v6 := [1, 2, 3, 4, 5, 6].foldl stepB vec
  have hv6_len : v6.length = numVars := by
    dsimp [v6]; simp [hstep_len, hlen]
  have hv6_eval : evalCoeffs v6 v 0 =
      ([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
        (if testBitNat mask (h - 1) then v (blockIdx l h) else 1) * acc) 1) ^ cm *
      ([1, 2, 3, 4, 5, 6].foldr (fun h acc =>
        (if testBitNat mask (h - 1) then v (blockIdx l h) ^ h else 1) * acc) 1) ^ cq *
      evalCoeffs vec v 0 := by
    change evalCoeffs ([1, 2, 3, 4, 5, 6].foldl stepB vec) v 0 = _
    simp only [List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil, mul_one]
    repeat rw [hstep_eval _ _ (by simp [hstep_len, hlen]) (by simp)]
    simp only [mul_zpow]
    ring_nf
  cases h6 : testBitNat mask 6
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact hv6_eval
  · simp only [↓reduceIte]
    rw [evalCoeffs_addTerm _ hv (wIdx l) cq 0 (by rw [length_addTerm, hv6_len]; exact hw),
        evalCoeffs_addTerm _ hv (remIdx l) (cm + cq) 0 (hv6_len ▸ hr),
        Nat.zero_add, zpow_add₀ (hv _).ne', hv6_eval]
    simp only [mul_zpow]
    ring_nf

/-- Multiplicity-list radical scale on letter `l`. -/
noncomputable def cellMultRad (v : ℕ → ℝ) (l : ℕ) (el : List ℕ) : ℝ :=
  el.foldr (fun m acc => (if m == 0 then v (remIdx l) else v (blockIdx l m)) * acc) 1

/-- Multiplicity-list root scale `B` (`n = κ * X^div`) on letter `l`. -/
noncomputable def cellMultBase (v : ℕ → ℝ) (l div : ℕ) (el : List ℕ) : ℝ :=
  el.foldr (fun m acc =>
    (if m == 0 then v (remIdx l) * v (wIdx l) else v (blockIdx l m) ^ (m / div)) * acc) 1

/-- Multiplicity-list full size scale (`B^div`) on letter `l`. -/
noncomputable def cellMultSize (v : ℕ → ℝ) (l : ℕ) (el : List ℕ) : ℝ :=
  el.foldr (fun m acc =>
    (if m == 0 then v (remIdx l) * v (wIdx l) else v (blockIdx l m) ^ m) * acc) 1

lemma cellMultRad_pos {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) (l : ℕ) (el : List ℕ) :
    0 < cellMultRad v l el := by
  induction el with
  | nil => simp [cellMultRad]
  | cons m rest ih =>
    unfold cellMultRad
    rw [List.foldr_cons]
    refine mul_pos ?_ ih
    split_ifs <;> exact hv _

lemma cellMultBase_pos {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) (l div : ℕ) (el : List ℕ) :
    0 < cellMultBase v l div el := by
  induction el with
  | nil => simp [cellMultBase]
  | cons m rest ih =>
    unfold cellMultBase
    rw [List.foldr_cons]
    refine mul_pos ?_ ih
    split_ifs
    · exact mul_pos (hv _) (hv _)
    · exact pow_pos (hv _) _

lemma cellMultBase_pow_eq_size {v : ℕ → ℝ} (l div : ℕ) {el : List ℕ}
    (hel : ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0) :
    (cellMultBase v l div el) ^ div = cellMultSize v l el := by
  induction el with
  | nil => simp [cellMultBase, cellMultSize]
  | cons m rest ih =>
    have hm := hel m List.mem_cons_self
    have hrest : ∀ x ∈ rest, if x = 0 then div = 1 else div ≤ x ∧ x ≤ 6 ∧ x % div = 0 :=
      fun x hx => hel x (List.mem_cons_of_mem _ hx)
    dsimp only [cellMultBase, cellMultSize] at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, mul_pow, ih hrest]
    congr 1
    by_cases hm0 : m = 0
    · subst hm0
      have hd1 : div = 1 := by simpa using hm
      simp [hd1]
    · have hbeq : (m == 0) = false := beq_false_of_ne hm0
      simp only [hm0, ↓reduceIte] at hm
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ← pow_mul]
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm.2.2)]

/-- `ℕ`-valued cell scales matching `cellSigma`, `cellMaskRad`, `cellMaskSize` on `cellVec Y c`. -/
def natSigma (e : LetterExp) : ℕ :=
  (2 ^ expBlock e 1) ^ 1 * (2 ^ expBlock e 2) ^ 2 * (2 ^ expBlock e 3) ^ 3 *
  (2 ^ expBlock e 4) ^ 4 * (2 ^ expBlock e 5) ^ 5 * (2 ^ expBlock e 6) ^ 6 *
  2 ^ expTail e

def natMaskRad (e : LetterExp) (mask : ℕ) : ℕ :=
  (if testBitNat mask 6 then 2 ^ expRem e else 1) *
    ∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1

def natMaskSize (e : LetterExp) (mask : ℕ) : ℕ :=
  (if testBitNat mask 6 then 2 ^ expTail e else 1) *
    ∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then (2 ^ expBlock e h) ^ h else 1

lemma natMaskRad_pos (e : LetterExp) (mask : ℕ) : 0 < natMaskRad e mask := by
  unfold natMaskRad
  apply mul_pos
  · split_ifs <;> positivity
  · apply Finset.prod_pos; intro _ _; split_ifs <;> positivity

lemma natMaskSize_pos (e : LetterExp) (mask : ℕ) : 0 < natMaskSize e mask := by
  unfold natMaskSize
  apply mul_pos
  · split_ifs <;> positivity
  · apply Finset.prod_pos; intro _ _; split_ifs <;> positivity

lemma natSigma_eq_cellSigma {Y : ℕ} {c : CellIdx} {u : ℕ × ℕ × ℕ}
    (hu : u ∈ cellTriples Y c) {l : ℕ} (hl : l < 3) :
    ((natSigma (cellExp c l) : ℕ) : ℝ) = cellSigma (cellVec Y c) l := by
  have h7 := (slot_dyadic_bounds hu hl).2.2.2.2.2.1
  unfold natSigma cellSigma
  rw [cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide),
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide),
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide),
      cellVec_remIdx Y c hl, cellVec_wIdx Y c hl]
  have htail : expRem (cellExp c l) + (expTail (cellExp c l) - expRem (cellExp c l)) =
      expTail (cellExp c l) := by omega
  push_cast
  rw [mul_assoc _ ((2 : ℝ) ^ expRem (cellExp c l)), ← pow_add, htail]

lemma natMaskRad_eq_cellMaskRad (Y : ℕ) (c : CellIdx) {l : ℕ} (hl : l < 3) (mask : ℕ) :
    ((natMaskRad (cellExp c l) mask : ℕ) : ℝ) = cellMaskRad (cellVec Y c) l mask := by
  have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  unfold natMaskRad cellMaskRad
  rw [hset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    List.foldr_cons, List.foldr_nil, mul_one]
  rw [cellVec_remIdx Y c hl,
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide),
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide),
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide)]
  push_cast
  rfl

lemma natMaskSize_eq_cellMaskSize {Y : ℕ} {c : CellIdx} {u : ℕ × ℕ × ℕ}
    (hu : u ∈ cellTriples Y c) {l : ℕ} (hl : l < 3) (mask : ℕ) :
    ((natMaskSize (cellExp c l) mask : ℕ) : ℝ) = cellMaskSize (cellVec Y c) l mask := by
  have h7 := (slot_dyadic_bounds hu hl).2.2.2.2.2.1
  have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  unfold natMaskSize cellMaskSize
  rw [hset]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    List.foldr_cons, List.foldr_nil, mul_one]
  rw [cellVec_remIdx Y c hl, cellVec_wIdx Y c hl,
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide),
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide),
      cellVec_blockIdx Y c hl (by decide), cellVec_blockIdx Y c hl (by decide)]
  have htail : expRem (cellExp c l) + (expTail (cellExp c l) - expRem (cellExp c l)) =
      expTail (cellExp c l) := by omega
  push_cast
  congr 1
  split_ifs
  · rw [← pow_add, htail]
  · simp

/-- Two-sided dyadic bounds on `maskVal mask (slotVal l u)` and `maskRad mask (slotVal l u)`. -/
lemma slot_mask_bounds {Y : ℕ} {c : CellIdx} {u : ℕ × ℕ × ℕ}
    (hu : u ∈ cellTriples Y c) {l : ℕ} (hl : l < 3) (mask : ℕ) :
    let n := slotVal l u
    let e := cellExp c l
    (natMaskRad e mask ≤ maskRad mask n ∧ maskRad mask n ≤ 128 * natMaskRad e mask) ∧
    (natMaskSize e mask ≤ maskVal mask n ∧ maskVal mask n ≤ 4194304 * natMaskSize e mask) ∧
    (natSigma e ≤ n ∧ n ≤ 4194304 * natSigma e) := by
  have hdb := slot_dyadic_bounds hu hl
  let n := slotVal l u
  let e := cellExp c l
  have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  have hb1 := hdb.2.2.1 1 (by decide)
  have hb2 := hdb.2.2.1 2 (by decide)
  have hb3 := hdb.2.2.1 3 (by decide)
  have hb4 := hdb.2.2.1 4 (by decide)
  have hb5 := hdb.2.2.1 5 (by decide)
  have hb6 := hdb.2.2.1 6 (by decide)
  have hrem := hdb.2.2.2.1
  have htail := hdb.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · unfold natMaskRad maskRad
    constructor
    · apply Nat.mul_le_mul
      · split_ifs <;> [exact hrem.1; exact le_rfl]
      · refine Finset.prod_le_prod fun h hh => ?_
        split_ifs <;> [exact (hdb.2.2.1 h hh).1; exact le_rfl]
    · have ht_up : (if testBitNat mask 6 then rad (tailPart n) else 1) ≤
          2 * (if testBitNat mask 6 then 2 ^ expRem e else 1) := by
        split_ifs <;> [exact hrem.2.le; omega]
      have hb_up : ∀ h ∈ Finset.Icc 1 6,
          (if testBitNat mask (h - 1) then block h n else 1) ≤
          2 * (if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1) := by
        intro h hh; split_ifs <;> [exact (hdb.2.2.1 h hh).2.le; omega]
      have hprod_up : (∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then block h n else 1) ≤
          64 * (∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1) := by
        calc _ ≤ ∏ h ∈ Finset.Icc 1 6, (2 * if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1) :=
              Finset.prod_le_prod hb_up
          _ = (∏ _h ∈ Finset.Icc 1 6, 2) *
              ∏ h ∈ Finset.Icc 1 6, (if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1) :=
              Finset.prod_mul_distrib
          _ = 64 * _ := by congr 1
      calc _ ≤ (2 * if testBitNat mask 6 then 2 ^ expRem e else 1) *
              (64 * ∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1) :=
              Nat.mul_le_mul ht_up hprod_up
        _ = 128 * _ := by ring
  · unfold natMaskSize maskVal
    constructor
    · apply Nat.mul_le_mul
      · split_ifs <;> [exact htail.1; exact le_rfl]
      · refine Finset.prod_le_prod fun h hh => ?_
        split_ifs <;> [exact Nat.pow_le_pow_left (hdb.2.2.1 h hh).1 h; exact le_rfl]
    · have ht_up : (if testBitNat mask 6 then tailPart n else 1) ≤
          2 * (if testBitNat mask 6 then 2 ^ expTail e else 1) := by
        split_ifs <;> [exact htail.2.le; omega]
      have hb_up : ∀ h ∈ Finset.Icc 1 6,
          (if testBitNat mask (h - 1) then (block h n) ^ h else 1) ≤
          (2 ^ h) * (if testBitNat mask (h - 1) then (2 ^ expBlock e h) ^ h else 1) := by
        intro h hh
        split_ifs
        · calc (block h n) ^ h ≤ (2 * 2 ^ expBlock e h) ^ h := Nat.pow_le_pow_left (hdb.2.2.1 h hh).2.le h
            _ = (2 ^ h) * (2 ^ expBlock e h) ^ h := mul_pow 2 _ h
        · have : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
          omega
      have hprod_up : (∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then (block h n) ^ h else 1) ≤
          2097152 * (∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then (2 ^ expBlock e h) ^ h else 1) := by
        calc _ ≤ ∏ h ∈ Finset.Icc 1 6, ((2 ^ h) * if testBitNat mask (h - 1) then (2 ^ expBlock e h) ^ h else 1) :=
              Finset.prod_le_prod hb_up
          _ = (∏ h ∈ Finset.Icc 1 6, 2 ^ h) *
              ∏ h ∈ Finset.Icc 1 6, (if testBitNat mask (h - 1) then (2 ^ expBlock e h) ^ h else 1) :=
              Finset.prod_mul_distrib
          _ = 2097152 * _ := by congr 1
      calc _ ≤ (2 * if testBitNat mask 6 then 2 ^ expTail e else 1) *
              (2097152 * ∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then (2 ^ expBlock e h) ^ h else 1) :=
              Nat.mul_le_mul ht_up hprod_up
        _ = 4194304 * _ := by ring
  · have hmul_n := anatomy_mul_eq (by have := hdb.1; omega : n ≠ 0)
    have hprod_eq : ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h =
        (block 1 n) ^ 1 * (block 2 n) ^ 2 * (block 3 n) ^ 3 *
        (block 4 n) ^ 4 * (block 5 n) ^ 5 * (block 6 n) ^ 6 := by
      rw [hset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
        not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      ring
    unfold natSigma
    constructor
    · calc (2 ^ expBlock e 1) ^ 1 * (2 ^ expBlock e 2) ^ 2 * (2 ^ expBlock e 3) ^ 3 *
            (2 ^ expBlock e 4) ^ 4 * (2 ^ expBlock e 5) ^ 5 * (2 ^ expBlock e 6) ^ 6 * 2 ^ expTail e
          ≤ (block 1 n) ^ 1 * (block 2 n) ^ 2 * (block 3 n) ^ 3 *
            (block 4 n) ^ 4 * (block 5 n) ^ 5 * (block 6 n) ^ 6 * tailPart n :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb1.1 1)
                (Nat.pow_le_pow_left hb2.1 2)) (Nat.pow_le_pow_left hb3.1 3))
              (Nat.pow_le_pow_left hb4.1 4)) (Nat.pow_le_pow_left hb5.1 5))
              (Nat.pow_le_pow_left hb6.1 6)) htail.1
        _ = tailPart n * ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h := by rw [hprod_eq]; ring
        _ = n := hmul_n
    · calc n = tailPart n * ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h := hmul_n.symm
        _ = (block 1 n) ^ 1 * (block 2 n) ^ 2 * (block 3 n) ^ 3 *
            (block 4 n) ^ 4 * (block 5 n) ^ 5 * (block 6 n) ^ 6 * tailPart n := by rw [hprod_eq]; ring
        _ ≤ (2 * 2 ^ expBlock e 1) ^ 1 * (2 * 2 ^ expBlock e 2) ^ 2 * (2 * 2 ^ expBlock e 3) ^ 3 *
            (2 * 2 ^ expBlock e 4) ^ 4 * (2 * 2 ^ expBlock e 5) ^ 5 * (2 * 2 ^ expBlock e 6) ^ 6 *
            (2 * 2 ^ expTail e) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb1.2.le 1)
                (Nat.pow_le_pow_left hb2.2.le 2)) (Nat.pow_le_pow_left hb3.2.le 3))
              (Nat.pow_le_pow_left hb4.2.le 4)) (Nat.pow_le_pow_left hb5.2.le 5))
              (Nat.pow_le_pow_left hb6.2.le 6)) htail.2.le
        _ = 4194304 * ((2 ^ expBlock e 1) ^ 1 * (2 ^ expBlock e 2) ^ 2 * (2 ^ expBlock e 3) ^ 3 *
            (2 ^ expBlock e 4) ^ 4 * (2 ^ expBlock e 5) ^ 5 * (2 ^ expBlock e 6) ^ 6 * 2 ^ expTail e) := by ring

lemma natMaskRad_mul_compl (e : LetterExp) {mask : ℕ} (hmask : mask ≤ 127) :
    natMaskRad e mask * natMaskRad e (127 - mask) = 2 ^ expRad e := by
  have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  unfold natMaskRad
  rw [testBitNat_sub_127 hmask (by omega : 6 < 7)]
  have ht : (if testBitNat mask 6 then 2 ^ expRem e else 1) *
      (if !testBitNat mask 6 then 2 ^ expRem e else 1) = 2 ^ expRem e := by
    cases testBitNat mask 6 <;> simp
  have hb : (∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1) *
      (∏ h ∈ Finset.Icc 1 6, if testBitNat (127 - mask) (h - 1) then 2 ^ expBlock e h else 1) =
      ∏ h ∈ Finset.Icc 1 6, 2 ^ expBlock e h := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h hh => ?_
    have hlt : h - 1 < 7 := by have := Finset.mem_Icc.mp hh; omega
    rw [testBitNat_sub_127 hmask hlt]
    cases testBitNat mask (h - 1) <;> simp
  have hprod6 : ∏ h ∈ Finset.Icc 1 6, 2 ^ expBlock e h =
      2 ^ expBlock e 1 * 2 ^ expBlock e 2 * 2 ^ expBlock e 3 *
      2 ^ expBlock e 4 * 2 ^ expBlock e 5 * 2 ^ expBlock e 6 := by
    rw [hset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    ring
  calc _ = ((if testBitNat mask 6 then 2 ^ expRem e else 1) *
            (if !testBitNat mask 6 then 2 ^ expRem e else 1)) *
           ((∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then 2 ^ expBlock e h else 1) *
            (∏ h ∈ Finset.Icc 1 6, if testBitNat (127 - mask) (h - 1) then 2 ^ expBlock e h else 1)) := by ring
    _ = 2 ^ expRem e * ∏ h ∈ Finset.Icc 1 6, 2 ^ expBlock e h := by rw [ht, hb]
    _ = 2 ^ expRad e := by rw [hprod6]; unfold expRad; simp only [pow_add]; ring

/-! ## 3. Nodup Multiplicity-List Product Equivalence & Dyadic Bounds -/

private lemma foldr_nodup_eq_ite_prod {el : List ℕ} (hnodup : el.Nodup) (hle6 : ∀ m ∈ el, m ≤ 6)
    (f : ℕ → ℕ) :
    el.foldr (fun m acc => f m * acc) 1 =
      (if el.contains 0 then f 0 else 1) *
        ∏ h ∈ Finset.Icc 1 6, if el.contains h then f h else 1 := by
  classical
  have hfin : el.foldr (fun m acc => f m * acc) 1 = ∏ m ∈ el.toFinset, f m := by
    induction el with
    | nil => simp
    | cons m rest ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.foldr_cons, ih hnodup.2 (fun x hx => hle6 x (List.mem_cons_of_mem _ hx)),
          List.toFinset_cons, Finset.prod_insert (by simpa using hnodup.1)]
  rw [hfin]
  have hsub : el.toFinset ⊆ insert 0 (Finset.Icc 1 6) := by
    intro m hm
    have hm_in : m ∈ el := List.mem_toFinset.mp hm
    have hm6 := hle6 m hm_in
    by_cases hm0 : m = 0
    · exact Finset.mem_insert.mpr (Or.inl hm0)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hm6⟩))
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 6 := by decide
  have hrhs : (if el.contains 0 then f 0 else 1) *
      (∏ h ∈ Finset.Icc 1 6, if el.contains h then f h else 1) =
      ∏ m ∈ insert 0 (Finset.Icc 1 6), (if m ∈ el.toFinset then f m else 1) := by
    rw [Finset.prod_insert h0_not]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun h _ => ?_
      simp
  rw [hrhs, ← Finset.prod_filter]
  have hfilt : (insert 0 (Finset.Icc 1 6)).filter (· ∈ el.toFinset) = el.toFinset := by
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [hfilt]

/-- Two-sided dyadic bounds on `multBase div el n` and `rad (multCofactor el n)` for valid `el`. -/
lemma slot_mult_bounds {Y : ℕ} {c : CellIdx} {u : ℕ × ℕ × ℕ}
    (hu : u ∈ cellTriples Y c) {l div : ℕ} (hl : l < 3) {el : List ℕ}
    (hnodup : el.Nodup)
    (hel : ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0) :
    let n := slotVal l u
    let v := cellVec Y c
    (cellMultBase v l div el ≤ (multBase div el n : ℝ) ∧
     (multBase div el n : ℝ) ≤ 4194304 * cellMultBase v l div el) ∧
    (rad (multCofactor el n) : ℝ) ≤ 128 * (v (vIdx l) / cellMultRad v l el) ∧
    (el.contains 0 = false → (rad (multBase div el n) : ℝ) ≤ 128 * cellMultRad v l el) := by
  dsimp only
  have hle6 : ∀ m ∈ el, m ≤ 6 := by
    intro m hm
    have h := hel m hm
    by_cases hm0 : m = 0
    · omega
    · simp only [hm0, ↓reduceIte] at h; exact h.2.1
  have hdb := slot_dyadic_bounds hu hl
  dsimp only at hdb
  have h7 := hdb.2.2.2.2.2.1
  have htail_add : expRem (cellExp c l) + (expTail (cellExp c l) - expRem (cellExp c l)) =
      expTail (cellExp c l) := by omega
  -- Relate `cellMultBase` to `ℕ` product
  let natMB : ℕ := el.foldr (fun m acc =>
    (if m == 0 then 2 ^ expTail (cellExp c l) else (2 ^ expBlock (cellExp c l) m) ^ (m / div)) * acc) 1
  have hnatMB_cast : (natMB : ℝ) = cellMultBase (cellVec Y c) l div el := by
    dsimp [natMB, cellMultBase]
    have hcongr : ∀ sub : List ℕ, (∀ m ∈ sub, m ≤ 6) →
        ((sub.foldr (fun m acc =>
          (if m == 0 then 2 ^ expTail (cellExp c l) else (2 ^ expBlock (cellExp c l) m) ^ (m / div)) * acc) 1 : ℕ) : ℝ) =
        sub.foldr (fun m acc =>
          (if m == 0 then cellVec Y c (remIdx l) * cellVec Y c (wIdx l) else cellVec Y c (blockIdx l m) ^ (m / div)) * acc) 1 := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons m rest ih =>
        rw [List.foldr_cons, List.foldr_cons, Nat.cast_mul,
            ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]
        congr 1
        by_cases hm0 : m = 0
        · subst hm0
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [cellVec_remIdx Y c hl, cellVec_wIdx Y c hl]
          push_cast
          rw [← pow_add, htail_add]
        · have hbeq : (m == 0) = false := beq_false_of_ne hm0
          have hm6 : m ∈ Finset.Icc 1 6 :=
            Finset.mem_Icc.mpr ⟨by omega, hsub m List.mem_cons_self⟩
          rw [hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [cellVec_blockIdx Y c hl hm6]
          push_cast; rfl
    exact hcongr el hle6
  have hnatMB_prod : natMB = (if el.contains 0 then 2 ^ expTail (cellExp c l) else 1) *
      ∏ h ∈ Finset.Icc 1 6, if el.contains h then (2 ^ expBlock (cellExp c l) h) ^ (h / div) else 1 := by
    dsimp [natMB]
    rw [foldr_nodup_eq_ite_prod hnodup hle6]
    congr 1
  -- Relate `cellMultRad` to `ℕ` product
  let natMR : ℕ := el.foldr (fun m acc =>
    (if m == 0 then 2 ^ expRem (cellExp c l) else 2 ^ expBlock (cellExp c l) m) * acc) 1
  have hnatMR_cast : (natMR : ℝ) = cellMultRad (cellVec Y c) l el := by
    dsimp [natMR, cellMultRad]
    have hcongr : ∀ sub : List ℕ, (∀ m ∈ sub, m ≤ 6) →
        ((sub.foldr (fun m acc =>
          (if m == 0 then 2 ^ expRem (cellExp c l) else 2 ^ expBlock (cellExp c l) m) * acc) 1 : ℕ) : ℝ) =
        sub.foldr (fun m acc =>
          (if m == 0 then cellVec Y c (remIdx l) else cellVec Y c (blockIdx l m)) * acc) 1 := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons m rest ih =>
        rw [List.foldr_cons, List.foldr_cons, Nat.cast_mul,
            ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]
        congr 1
        by_cases hm0 : m = 0
        · subst hm0; simp [cellVec_remIdx Y c hl]
        · have hbeq : (m == 0) = false := beq_false_of_ne hm0
          have hm6 : m ∈ Finset.Icc 1 6 :=
            Finset.mem_Icc.mpr ⟨by omega, hsub m List.mem_cons_self⟩
          rw [hbeq]; simp [cellVec_blockIdx Y c hl hm6]
    exact hcongr el hle6
  have hnatMR_prod : natMR = (if el.contains 0 then 2 ^ expRem (cellExp c l) else 1) *
      ∏ h ∈ Finset.Icc 1 6, if el.contains h then 2 ^ expBlock (cellExp c l) h else 1 := by
    dsimp [natMR]
    rw [foldr_nodup_eq_ite_prod hnodup hle6]
    congr 1
  let n := slotVal l u
  let e := cellExp c l
  let v := cellVec Y c
  refine ⟨?_, ?_, ?_⟩
  · -- Bounds on `multBase div el n`
    rw [← hnatMB_cast]
    have hlo : natMB ≤ multBase div el n := by
      rw [hnatMB_prod]; unfold multBase
      apply Nat.mul_le_mul
      · split_ifs <;> [exact hdb.2.2.2.2.1.1; exact le_rfl]
      · refine Finset.prod_le_prod fun h hh => ?_
        split_ifs <;> [exact Nat.pow_le_pow_left (hdb.2.2.1 h hh).1 _; exact le_rfl]
    have hhi : multBase div el n ≤ 4194304 * natMB := by
      rw [hnatMB_prod]; unfold multBase
      have ht_up : (if el.contains 0 then tailPart n else 1) ≤
          2 * (if el.contains 0 then 2 ^ expTail e else 1) := by
        split_ifs <;> [exact hdb.2.2.2.2.1.2.le; omega]
      have hb_up : ∀ h ∈ Finset.Icc 1 6,
          (if el.contains h then (block h n) ^ (h / div) else 1) ≤
          (2 ^ h) * (if el.contains h then (2 ^ expBlock e h) ^ (h / div) else 1) := by
        intro h hh
        split_ifs
        · calc (block h n) ^ (h / div)
              ≤ (2 * 2 ^ expBlock e h) ^ (h / div) := Nat.pow_le_pow_left (hdb.2.2.1 h hh).2.le _
            _ = (2 ^ (h / div)) * (2 ^ expBlock e h) ^ (h / div) := mul_pow 2 _ _
            _ ≤ (2 ^ h) * (2 ^ expBlock e h) ^ (h / div) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.div_le_self h div))
        · have : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
          omega
      have hprod_up : (∏ h ∈ Finset.Icc 1 6, if el.contains h then (block h n) ^ (h / div) else 1) ≤
          2097152 * (∏ h ∈ Finset.Icc 1 6, if el.contains h then (2 ^ expBlock e h) ^ (h / div) else 1) := by
        calc _ ≤ ∏ h ∈ Finset.Icc 1 6, ((2 ^ h) * if el.contains h then (2 ^ expBlock e h) ^ (h / div) else 1) :=
              Finset.prod_le_prod hb_up
          _ = (∏ h ∈ Finset.Icc 1 6, 2 ^ h) *
              ∏ h ∈ Finset.Icc 1 6, (if el.contains h then (2 ^ expBlock e h) ^ (h / div) else 1) :=
              Finset.prod_mul_distrib
          _ = 2097152 * _ := by congr 1
      calc _ ≤ (2 * if el.contains 0 then 2 ^ expTail e else 1) *
              (2097152 * ∏ h ∈ Finset.Icc 1 6, if el.contains h then (2 ^ expBlock e h) ^ (h / div) else 1) :=
              Nat.mul_le_mul ht_up hprod_up
        _ = 4194304 * _ := by ring
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · -- Bound on `rad (multCofactor el n)`
    have hMR_pos : 0 < cellMultRad (cellVec Y c) l el := cellMultRad_pos (cellVec_pos Y c) l el
    rw [mul_div_assoc', le_div_iff₀ hMR_pos, ← hnatMR_cast, cellVec_vIdx Y c hl]
    have hnat_mul : rad (multCofactor el n) * natMR ≤ 128 * 2 ^ expRad e := by
      have h1 : natMR ≤ (if el.contains 0 then rad (tailPart n) else 1) *
          ∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1 := by
        rw [hnatMR_prod]
        apply Nat.mul_le_mul
        · split_ifs <;> [exact hdb.2.2.2.1.1; exact le_rfl]
        · refine Finset.prod_le_prod fun h hh => ?_
          split_ifs <;> [exact (hdb.2.2.1 h hh).1; exact le_rfl]
      have h2 : rad (multCofactor el n) *
          ((if el.contains 0 then rad (tailPart n) else 1) *
            ∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1) = rad n := by
        rw [rad_multCofactor]
        have ht_mul : (if el.contains 0 then 1 else rad (tailPart n)) *
            (if el.contains 0 then rad (tailPart n) else 1) = rad (tailPart n) := by
          cases el.contains 0 <;> simp
        have hb_mul : (∏ h ∈ Finset.Icc 1 6, if el.contains h then 1 else block h n) *
            (∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1) =
            ∏ h ∈ Finset.Icc 1 6, block h n := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun h _ => ?_
          cases el.contains h <;> simp
        calc _ = ((if el.contains 0 then 1 else rad (tailPart n)) *
                  (if el.contains 0 then rad (tailPart n) else 1)) *
                 ((∏ h ∈ Finset.Icc 1 6, if el.contains h then 1 else block h n) *
                  (∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1)) := by ring
          _ = rad (tailPart n) * ∏ h ∈ Finset.Icc 1 6, block h n := by rw [ht_mul, hb_mul]
          _ = rad n := anatomy_rad_eq (by have := hdb.1; omega)
      calc rad (multCofactor el n) * natMR
          ≤ rad (multCofactor el n) *
              ((if el.contains 0 then rad (tailPart n) else 1) *
                ∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1) :=
            Nat.mul_le_mul_left _ h1
        _ = rad n := h2
        _ ≤ 128 * 2 ^ expRad e := hdb.2.2.2.2.2.2.2
    exact_mod_cast hnat_mul
  · -- Bound on `rad (multBase div el n)` when `0 ∉ el`
    intro h0_false
    rw [← hnatMR_cast]
    have hrad_mb_le : rad (multBase div el n) ≤
        ∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1 := by
      unfold multBase
      rw [h0_false]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have hblocks : ∀ s ⊆ Finset.Icc 1 6,
          rad (∏ h ∈ s, if el.contains h then (block h n) ^ (h / div) else 1) ≤
            ∏ h ∈ s, if el.contains h then block h n else 1 := by
        intro s hs
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert h₀ s' hh₀ ih =>
          have hs' : s' ⊆ Finset.Icc 1 6 := fun x hx => hs (Finset.mem_insert_of_mem hx)
          have hcop : Nat.Coprime (if el.contains h₀ then (block h₀ n) ^ (h₀ / div) else 1)
              (∏ h ∈ s', if el.contains h then (block h n) ^ (h / div) else 1) := by
            rw [Nat.coprime_prod_right_iff]
            intro h hh
            split_ifs
            · exact ((coprime_block_block (fun heq : h₀ = h => hh₀ (heq.symm ▸ hh)) n).pow_left _).pow_right _
            · exact Nat.coprime_one_right _
            · exact Nat.coprime_one_left _
            · exact Nat.coprime_one_left _
          rw [Finset.prod_insert hh₀, Finset.prod_insert hh₀,
            rad_mul_of_coprime (by split_ifs <;> [exact pow_ne_zero _ (block_ne_zero _ _); exact one_ne_zero])
              (Finset.prod_ne_zero_iff.mpr fun _ _ => by split_ifs <;> [exact pow_ne_zero _ (block_ne_zero _ _); exact one_ne_zero])
              hcop]
          apply Nat.mul_le_mul _ (ih hs')
          split_ifs
          · by_cases hq0 : h₀ / div = 0
            · rw [hq0, pow_zero, rad_one]; exact block_pos h₀ n
            · rw [rad_pow (block_ne_zero _ _) hq0, rad_block]
          · simp
      exact hblocks _ Subset.rfl
    have hprod_le_mr : (∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1) ≤ 128 * natMR := by
      rw [hnatMR_prod, h0_false]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have hb_up : ∀ h ∈ Finset.Icc 1 6,
          (if el.contains h then block h n else 1) ≤
          2 * (if el.contains h then 2 ^ expBlock e h else 1) := by
        intro h hh; split_ifs <;> [exact (hdb.2.2.1 h hh).2.le; omega]
      calc (∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1)
          ≤ ∏ h ∈ Finset.Icc 1 6, (2 * if el.contains h then 2 ^ expBlock e h else 1) :=
            Finset.prod_le_prod hb_up
        _ = (∏ _h ∈ Finset.Icc 1 6, 2) *
            ∏ h ∈ Finset.Icc 1 6, (if el.contains h then 2 ^ expBlock e h else 1) :=
            Finset.prod_mul_distrib
        _ = 64 * ∏ h ∈ Finset.Icc 1 6, (if el.contains h then 2 ^ expBlock e h else 1) := by
            congr 1
        _ ≤ 128 * ∏ h ∈ Finset.Icc 1 6, (if el.contains h then 2 ^ expBlock e h else 1) :=
            Nat.mul_le_mul_right _ (by decide)
    exact_mod_cast hrad_mb_le.trans hprod_le_mr

/-! ## 4. Divisibility & Radical-Sublevel Image Bounds on `cellTriples Y c` -/

lemma maskVal_dvd_self (mask : ℕ) {n : ℕ} (hn : n ≠ 0) : maskVal mask n ∣ n := by
  conv_rhs => rw [← anatomy_mul_eq hn]
  unfold maskVal
  apply mul_dvd_mul
  · split_ifs <;> [exact dvd_rfl; exact one_dvd _]
  · apply Finset.prod_dvd_prod_of_dvd
    intro h _; split_ifs <;> [exact dvd_rfl; exact one_dvd _]

lemma maskVal_le_self (mask : ℕ) {n : ℕ} (hn : 1 ≤ n) : maskVal mask n ≤ n :=
  Nat.le_of_dvd hn (maskVal_dvd_self mask (by omega))

lemma card_image_maskVal_le {Y : ℕ} {c : CellIdx} {η C_rad : ℝ}
    (hY : 1 ≤ Y)
    (hrad_bd : ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η)
    {l : ℕ} (hl : l < 3) (mask : ℕ) :
    (((cellTriples Y c).image (fun u => maskVal mask (slotVal l u))).card : ℝ) ≤
      128 * C_rad * (Y : ℝ) ^ η * cellMaskRad (cellVec Y c) l mask := by
  classical
  let R₀ := natMaskRad (cellExp c l) mask
  have hR1 : 1 ≤ 128 * R₀ := by have := natMaskRad_pos (cellExp c l) mask; omega
  rw [← natMaskRad_eq_cellMaskRad Y c hl mask]
  have hbd := hrad_bd Y (128 * R₀) hY hR1
    ((cellTriples Y c).image (fun u => maskVal mask (slotVal l u))) fun m hm => by
      rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
      have hdb := slot_dyadic_bounds hu hl
      have hmb := slot_mask_bounds hu hl mask
      refine ⟨maskVal_pos mask _, (maskVal_le_self mask hdb.1).trans hdb.2.1, ?_⟩
      rw [rad_maskVal]
      exact hmb.1.2
  calc _ ≤ C_rad * ((128 * R₀ : ℕ) : ℝ) * (Y : ℝ) ^ η := hbd
    _ = 128 * C_rad * (Y : ℝ) ^ η * (R₀ : ℝ) := by push_cast; ring

lemma card_image_multCofactor_le {Y : ℕ} {c : CellIdx} {η C_rad : ℝ}
    (hY : 1 ≤ Y) (hC_rad : 0 ≤ C_rad) (_hη : 0 ≤ η)
    (hrad_bd : ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η)
    {l div : ℕ} (hl : l < 3) (hdiv : 1 ≤ div) {el : List ℕ}
    (hnodup : el.Nodup)
    (hel : ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0) :
    (((cellTriples Y c).image (fun u => multCofactor el (slotVal l u))).card : ℝ) ≤
      256 * C_rad * (Y : ℝ) ^ η *
        (cellVec Y c (vIdx l) / cellMultRad (cellVec Y c) l el) := by
  classical
  let v := cellVec Y c
  by_cases hne : (cellTriples Y c).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hmb₀ := slot_mult_bounds hu₀ hl hnodup hel
    have hquot_ge1 : (1 : ℝ) ≤ 128 * (v (vIdx l) / cellMultRad v l el) := by
      have hr1 : (1 : ℝ) ≤ (rad (multCofactor el (slotVal l u₀)) : ℝ) := by
        exact_mod_cast rad_pos _
      exact hr1.trans hmb₀.2.1
    let R_max : ℕ := Nat.ceil (128 * (v (vIdx l) / cellMultRad v l el))
    have hR1 : 1 ≤ R_max := Nat.one_le_iff_ne_zero.mpr (by
      have : (0 : ℝ) < (R_max : ℝ) := lt_of_lt_of_le zero_lt_one (hquot_ge1.trans (Nat.le_ceil _))
      exact_mod_cast this.ne')
    have hR_le : (R_max : ℝ) ≤ 256 * (v (vIdx l) / cellMultRad v l el) := by
      have hc := (Nat.ceil_lt_add_one (zero_le_one.trans hquot_ge1)).le
      linarith
    have hbd := hrad_bd Y R_max hY hR1
      ((cellTriples Y c).image (fun u => multCofactor el (slotVal l u))) fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
        have hdb := slot_dyadic_bounds hu hl
        have hmb := slot_mult_bounds hu hl hnodup hel
        have heq_mul := multCofactor_mul_pow_eq hdiv (by have := hdb.1; omega) hel (n := slotVal l u)
        have hpow_pos : 1 ≤ (multBase div el (slotVal l u)) ^ div :=
          Nat.one_le_pow _ _ (multBase_pos div el _)
        have hm_le : multCofactor el (slotVal l u) ≤ Y :=
          ((Nat.le_mul_of_pos_right _ hpow_pos).trans_eq heq_mul).trans hdb.2.1
        have hrad_le : rad (multCofactor el (slotVal l u)) ≤ R_max := by
          exact_mod_cast hmb.2.1.trans (Nat.le_ceil _)
        exact ⟨multCofactor_pos el _, hm_le, hrad_le⟩
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    calc _ ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η := hbd
      _ ≤ C_rad * (256 * (v (vIdx l) / cellMultRad v l el)) * (Y : ℝ) ^ η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le hC_rad) (by positivity)
      _ = 256 * C_rad * (Y : ℝ) ^ η * (v (vIdx l) / cellMultRad v l el) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    have hmr_pos := cellMultRad_pos (cellVec_pos Y c) l el
    have hv_pos := cellVec_pos Y c (vIdx l)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    positivity

lemma card_image_multBase_rad_le {Y : ℕ} {c : CellIdx} {η C_rad : ℝ}
    (hY : 1 ≤ Y) (hC_rad : 0 ≤ C_rad)
    (hrad_bd : ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η)
    {l div : ℕ} (hl : l < 3) (hdiv : 1 ≤ div) {el : List ℕ}
    (hnodup : el.Nodup) (h0_false : el.contains 0 = false)
    (hel : ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0) :
    (((cellTriples Y c).image (fun u => multBase div el (slotVal l u))).card : ℝ) ≤
      256 * C_rad * (Y : ℝ) ^ η * cellMultRad (cellVec Y c) l el := by
  classical
  let v := cellVec Y c
  by_cases hne : (cellTriples Y c).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hmb₀ := slot_mult_bounds hu₀ hl hnodup hel
    have hmr_ge1 : (1 : ℝ) ≤ 128 * cellMultRad v l el := by
      have hr1 : (1 : ℝ) ≤ (rad (multBase div el (slotVal l u₀)) : ℝ) := by
        exact_mod_cast rad_pos _
      exact hr1.trans (hmb₀.2.2 h0_false)
    let R_max : ℕ := Nat.ceil (128 * cellMultRad v l el)
    have hR1 : 1 ≤ R_max := Nat.one_le_iff_ne_zero.mpr (by
      have : (0 : ℝ) < (R_max : ℝ) := lt_of_lt_of_le zero_lt_one (hmr_ge1.trans (Nat.le_ceil _))
      exact_mod_cast this.ne')
    have hR_le : (R_max : ℝ) ≤ 256 * cellMultRad v l el := by
      have hc := (Nat.ceil_lt_add_one (zero_le_one.trans hmr_ge1)).le
      linarith
    have hbd := hrad_bd Y R_max hY hR1
      ((cellTriples Y c).image (fun u => multBase div el (slotVal l u))) fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
        have hdb := slot_dyadic_bounds hu hl
        have hmb := slot_mult_bounds hu hl hnodup hel
        have heq_mul := multCofactor_mul_pow_eq hdiv (by have := hdb.1; omega) hel (n := slotVal l u)
        have hle_pow : multBase div el (slotVal l u) ≤ (multBase div el (slotVal l u)) ^ div :=
          Nat.le_self_pow (by omega) _
        have hm_le : multBase div el (slotVal l u) ≤ Y :=
          (hle_pow.trans ((Nat.le_mul_of_pos_left _ (multCofactor_pos el _)).trans_eq heq_mul)).trans hdb.2.1
        have hrad_le : rad (multBase div el (slotVal l u)) ≤ R_max := by
          exact_mod_cast (hmb.2.2 h0_false).trans (Nat.le_ceil _)
        exact ⟨multBase_pos div el _, hm_le, hrad_le⟩
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    calc _ ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η := hbd
      _ ≤ C_rad * (256 * cellMultRad v l el) * (Y : ℝ) ^ η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le hC_rad) (by positivity)
      _ = 256 * C_rad * (Y : ℝ) ^ η * cellMultRad v l el := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    have hmr_pos := cellMultRad_pos (cellVec_pos Y c) l el
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    positivity

/-! ## 5. CRT Lattice Bridge, Sheared Width Bounds, and `z₁^r - z₂^r = w` Uniqueness -/

private lemma coprime_mod_left {k Q : ℕ} (hk : Nat.Coprime k Q) : Nat.Coprime (k % Q) Q := by
  rw [Nat.Coprime] at hk ⊢
  apply Nat.eq_one_of_dvd_one
  rw [← hk]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
  have hdiv := Nat.div_add_mod k Q
  have hd1 : Nat.gcd (k % Q) Q ∣ Q * (k / Q) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hd2 : Nat.gcd (k % Q) Q ∣ k % Q := Nat.gcd_dvd_left _ _
  conv_rhs => rw [← hdiv]
  exact dvd_add hd1 hd2

/-- Construct `(ZMod Q)ˣ` from `k : ℕ` with `Nat.Coprime k Q` (`Q ≥ 2`). -/
private def unitOfCoprimeNat {Q : ℕ} (hQ2 : 2 ≤ Q) (k : ℕ) (hk : Nat.Coprime k Q) : (ZMod Q)ˣ :=
  have : NeZero Q := ⟨by omega⟩
  ZMod.unitsEquivCoprime.symm ⟨((k % Q : ℕ) : ZMod Q), by
    have hlt : k % Q < Q := Nat.mod_lt k (by omega)
    rw [ZMod.val_natCast_of_lt hlt]
    exact coprime_mod_left hk⟩

private lemma val_unitOfCoprimeNat {Q : ℕ} (hQ2 : 2 ≤ Q) (k : ℕ) (hk : Nat.Coprime k Q) :
    (unitOfCoprimeNat hQ2 k hk : ZMod Q) = (k : ZMod Q) := by
  have : NeZero Q := ⟨by omega⟩
  dsimp [unitOfCoprimeNat]
  simp only [ZMod.unitsEquivCoprime]
  conv_rhs => rw [← Nat.div_add_mod k Q]
  push_cast
  simp

/-- General CRT-to-Congruence-Lattice Bridge:
    Given `Q ≥ 1`, `g ≥ 1`, `κ₁, κ₂` coprime to `Q`, and `sgn ∈ {1, -1}`, there is a set
    `Roots ⊆ Finset.range Q` of cardinality `≤ (2*g)^{ω(Q)}` (and `∀ t ∈ Roots, Nat.Coprime t Q`)
    such that every `(X₁, X₂)` coprime to `Q` satisfying `Q ∣ (κ₁ * X₁^g - sgn * κ₂ * X₂^g)`
    belongs to `inCongLat Q (t : ℤ)` for some `t ∈ Roots`. -/
theorem exists_crt_lattice (Q g κ₁ κ₂ : ℕ) (hQ : 1 ≤ Q) (hg : 1 ≤ g)
    (hκ₁ : Nat.Coprime κ₁ Q) (hκ₂ : Nat.Coprime κ₂ Q)
    (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ Roots : Finset ℕ,
      Roots.card ≤ (2 * g) ^ Q.primeFactors.card ∧
      (∀ t ∈ Roots, t < Q ∧ Nat.Coprime t Q) ∧
      (∀ X₁ X₂ : ℕ, Nat.Coprime X₁ Q → Nat.Coprime X₂ Q →
        (Q : ℤ) ∣ ((κ₁ : ℤ) * (X₁ : ℤ) ^ g - sgn * (κ₂ : ℤ) * (X₂ : ℤ) ^ g) →
        ∃ t ∈ Roots, inCongLat Q (t : ℤ) ((X₁ : ℤ), (X₂ : ℤ))) := by
  classical
  by_cases hQ1 : Q = 1
  · subst hQ1
    refine ⟨{0}, ?_, ?_, ?_⟩
    · simp
    · intro t ht; rw [Finset.mem_singleton.mp ht]; exact ⟨by decide, by decide⟩
    · intro X₁ X₂ _ _ _
      exact ⟨0, Finset.mem_singleton_self 0, one_dvd _⟩
  · have hQ2 : 2 ≤ Q := by omega
    have : NeZero Q := ⟨by omega⟩
    let u₁ := unitOfCoprimeNat hQ2 κ₁ hκ₁
    let u₂ := unitOfCoprimeNat hQ2 κ₂ hκ₂
    let us : (ZMod Q)ˣ := if sgn = 1 then 1 else -1
    let r : (ZMod Q)ˣ := us * u₂ * u₁⁻¹
    let Roots := (Finset.range Q).filter fun t => Nat.Coprime t Q ∧ ((t : ZMod Q) ^ g = (r : ZMod Q))
    refine ⟨Roots, card_coprime_pow_congr_le Q g hQ hg r, ?_, ?_⟩
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      exact ⟨Finset.mem_range.mp ht'.1, ht'.2.1⟩
    · intro X₁ X₂ hX₁ hX₂ hdvd
      let ux₁ := unitOfCoprimeNat hQ2 X₁ hX₁
      let ux₂ := unitOfCoprimeNat hQ2 X₂ hX₂
      let ut : (ZMod Q)ˣ := ux₁ * ux₂⁻¹
      let t : ℕ := ZMod.val (ut : ZMod Q)
      have ht_lt : t < Q := ZMod.val_lt _
      have ht_cop : Nat.Coprime t Q := (ZMod.unitsEquivCoprime ut).2
      have ht_cast : (t : ZMod Q) = (ut : ZMod Q) := ZMod.natCast_zmod_val (ut : ZMod Q)
      have hus_cast : (us : ZMod Q) = (sgn : ZMod Q) := by
        dsimp [us]
        rcases hsgn with rfl | rfl <;> simp
      have hzero : (((κ₁ : ℤ) * (X₁ : ℤ) ^ g - sgn * (κ₂ : ℤ) * (X₂ : ℤ) ^ g : ℤ) : ZMod Q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr hdvd
      push_cast at hzero
      have hrel_zmod : (u₁ : ZMod Q) * (ux₁ : ZMod Q) ^ g =
          (us : ZMod Q) * (u₂ : ZMod Q) * (ux₂ : ZMod Q) ^ g := by
        rw [val_unitOfCoprimeNat hQ2 κ₁ hκ₁, val_unitOfCoprimeNat hQ2 κ₂ hκ₂,
            val_unitOfCoprimeNat hQ2 X₁ hX₁, val_unitOfCoprimeNat hQ2 X₂ hX₂, hus_cast]
        exact sub_eq_zero.mp hzero
      have hut_pow : ut ^ g = r := by
        have hrel_u : u₁ * ux₁ ^ g = us * u₂ * ux₂ ^ g := by
          apply Units.ext
          simpa [Units.val_pow_eq_pow_val, mul_assoc] using hrel_zmod
        have hcalc : ut ^ g = (u₁⁻¹ * (u₁ * ux₁ ^ g)) * (ux₂ ^ g)⁻¹ := by
          dsimp [ut]; rw [mul_pow, inv_pow]; group
        rw [hcalc, hrel_u]
        dsimp [r]; simp only [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel, one_mul]
      have ht_pow : (t : ZMod Q) ^ g = (r : ZMod Q) := by
        rw [ht_cast]
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hut_pow
      have ht_mem : t ∈ Roots :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ht_cop, ht_pow⟩
      refine ⟨t, ht_mem, ?_⟩
      unfold inCongLat
      dsimp only
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp
      push_cast
      rw [ht_cast]
      have hmul_u : ut * ux₂ = ux₁ := by dsimp [ut]; group
      have hmul_val : (ut : ZMod Q) * (X₂ : ZMod Q) = (X₁ : ZMod Q) := by
        rw [← val_unitOfCoprimeNat hQ2 X₁ hX₁, ← val_unitOfCoprimeNat hQ2 X₂ hX₂]
        exact_mod_cast congrArg Units.val hmul_u
      rw [hmul_val, sub_self]

/-- Degree-`1` single-lattice specialization (`κ₁ * X₁ + κ₂ * X₂ ≡ 0 (mod Q)`). -/
lemma exists_linear_lattice (Q κ₁ κ₂ : ℕ) (hQ : 1 ≤ Q)
    (hκ₁ : Nat.Coprime κ₁ Q) (hκ₂ : Nat.Coprime κ₂ Q) :
    ∃ t : ℕ, t < Q ∧ Nat.Coprime t Q ∧
      ∀ X₁ X₂ : ℕ, Nat.Coprime X₁ Q → Nat.Coprime X₂ Q →
        (Q : ℤ) ∣ ((κ₁ : ℤ) * (X₁ : ℤ) + (κ₂ : ℤ) * (X₂ : ℤ)) →
        inCongLat Q (t : ℤ) ((X₁ : ℤ), (X₂ : ℤ)) := by
  by_cases hQ1 : Q = 1
  · subst hQ1
    exact ⟨0, by decide, by decide, fun _ _ _ _ _ => one_dvd _⟩
  · have hQ2 : 2 ≤ Q := by omega
    have : NeZero Q := ⟨by omega⟩
    let u₁ := unitOfCoprimeNat hQ2 κ₁ hκ₁
    let u₂ := unitOfCoprimeNat hQ2 κ₂ hκ₂
    let ut : (ZMod Q)ˣ := (-1) * u₂ * u₁⁻¹
    let t : ℕ := ZMod.val (ut : ZMod Q)
    refine ⟨t, ZMod.val_lt _, (ZMod.unitsEquivCoprime ut).2, ?_⟩
    intro X₁ X₂ _ _ hdvd
    unfold inCongLat
    dsimp only
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp
    push_cast
    rw [ZMod.natCast_zmod_val (ut : ZMod Q)]
    have hz : (((κ₁ : ℤ) * (X₁ : ℤ) + (κ₂ : ℤ) * (X₂ : ℤ) : ℤ) : ZMod Q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr hdvd
    push_cast at hz
    have hu1_inv : (u₁ : ZMod Q) * (u₁⁻¹ : (ZMod Q)ˣ) = 1 := by
      exact_mod_cast Units.mul_inv u₁
    have hu1_val : (u₁ : ZMod Q) = (κ₁ : ZMod Q) := val_unitOfCoprimeNat hQ2 κ₁ hκ₁
    have hu2_val : (u₂ : ZMod Q) = (κ₂ : ZMod Q) := val_unitOfCoprimeNat hQ2 κ₂ hκ₂
    have hut_val : (ut : ZMod Q) = -((κ₂ : ZMod Q) * ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q)) := by
      change (((-1) * u₂ * u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q) = _
      push_cast
      rw [hu2_val]
      ring
    rw [hut_val]
    have hmul0 : ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q) * ((κ₁ : ZMod Q) * (X₁ : ZMod Q) + (κ₂ : ZMod Q) * (X₂ : ZMod Q)) = 0 := by
      rw [hz, mul_zero]
    rw [← hu1_val] at hmul0
    have hcancel : ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q) * ((u₁ : ZMod Q) * (X₁ : ZMod Q) + (κ₂ : ZMod Q) * (X₂ : ZMod Q)) =
        (X₁ : ZMod Q) + ((κ₂ : ZMod Q) * ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (X₂ : ZMod Q) := by
      calc ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q) * ((u₁ : ZMod Q) * (X₁ : ZMod Q) + (κ₂ : ZMod Q) * (X₂ : ZMod Q))
          = ((u₁ : ZMod Q) * ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (X₁ : ZMod Q) +
            ((κ₂ : ZMod Q) * ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (X₂ : ZMod Q) := by ring
        _ = 1 * (X₁ : ZMod Q) + ((κ₂ : ZMod Q) * ((u₁⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (X₂ : ZMod Q) := by
            rw [hu1_inv]
        _ = _ := by ring
    rw [hcancel] at hmul0
    linear_combination hmul0

/-- Elementary mean-value inequality `A^(g - 1) * |A - B| ≤ |A^g - B^g|` for all `A, B ≥ 0, g ≥ 1`
    (no order assumption between `A` and `B` needed!). -/
lemma pow_pred_mul_abs_sub_le_abs_pow_sub {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g : ℕ} (hg : 1 ≤ g) :
    A ^ (g - 1) * |A - B| ≤ |A ^ g - B ^ g| := by
  have hgs := geom_sum₂_mul A B g
  have hmem : g - 1 ∈ Finset.range g := Finset.mem_range.mpr (by omega)
  have hterm_le : A ^ (g - 1) ≤ ∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i) := by
    have heq : A ^ (g - 1) = A ^ (g - 1) * B ^ (g - 1 - (g - 1)) := by simp
    rw [heq]
    exact Finset.single_le_sum (f := fun i => A ^ i * B ^ (g - 1 - i))
      (fun i _ => mul_nonneg (pow_nonneg hA i) (pow_nonneg hB (g - 1 - i))) hmem
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i) :=
    (pow_nonneg hA _).trans hterm_le
  calc A ^ (g - 1) * |A - B|
      ≤ (∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i)) * |A - B| :=
        mul_le_mul_of_nonneg_right hterm_le (abs_nonneg _)
    _ = |(∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i)) * (A - B)| := by
        rw [abs_mul, abs_of_nonneg hsum_nn]
    _ = |A ^ g - B ^ g| := by rw [hgs]

/-- Unified `S₃`-invariant sheared width bound for `stCL` and `diffCL`:
    setting `θ := ((κ₂ / κ₁) ^ (1 / g))` when `tau = la` and `θ := 0` when `tau ≠ la` yields
    `|Z₁ - θ * Z₂| ≤ 16777216 * Z₁_max * cellSigma v tau / Y` uniformly in ALL cases! -/
lemma sheared_width_bound {Y : ℕ} (hY : 1 ≤ Y) {c : CellIdx} (hc : c ∈ cellGrid Y)
    {tau l1 l2 g κ₁ κ₂ : ℕ} (hother : otherLetters tau = some (l1, l2))
    (hg : 1 ≤ g) (hκ₁ : 1 ≤ κ₁) (hκ₂ : 1 ≤ κ₂)
    {Z₁_max : ℝ}
    {u : ℕ × ℕ × ℕ} (hu : u ∈ cellTriples Y c)
    {Z₁ Z₂ : ℕ} (hZ₁_le : (Z₁ : ℝ) ≤ Z₁_max)
    (hn1 : κ₁ * Z₁ ^ g = slotVal l1 u) (hn2 : κ₂ * Z₂ ^ g = slotVal l2 u) :
    let la := (permSlots c.1).1
    let θ : ℝ := if tau = la then ((κ₂ : ℝ) / (κ₁ : ℝ)) ^ ((1 : ℝ) / (g : ℝ)) else 0
    |(Z₁ : ℝ) - θ * (Z₂ : ℝ)| ≤
      16777216 * Z₁_max * cellSigma (cellVec Y c) tau / (Y : ℝ) := by
  have hstr := cell_abc_structure hc
  have hoth := otherLetters_spec hother
  have hu_abc := hstr.2.2.2.2.2.2.2.2.1 u hu
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hmb_tau := slot_mask_bounds hu hoth.1 0
  have hntau_le : (slotVal tau u : ℝ) ≤ 4194304 * cellSigma (cellVec Y c) tau := by
    rw [← natSigma_eq_cellSigma hu hoth.1]
    exact_mod_cast hmb_tau.2.2.2
  let la := (permSlots c.1).1
  let lb := (permSlots c.1).2.1
  let lc := (permSlots c.1).2.2
  dsimp only
  split_ifs with htau_a
  · -- `tau = la`: `{l1, l2} = {lb, lc}`, so `Y < 4 * slotVal l1 u` and `|n1 - n2| = n_tau`
    have hl1_bc : l1 = lb ∨ l1 = lc := by
      rcases hstr.2.2.2.2.2.2.2.1 l1 hoth.2.1 with h1 | h1 | h1
      · exact absurd (htau_a.trans h1.symm) hoth.2.2.2.1
      · exact Or.inl h1
      · exact Or.inr h1
    have hl2_bc : l2 = lb ∨ l2 = lc := by
      rcases hstr.2.2.2.2.2.2.2.1 l2 hoth.2.2.1 with h2 | h2 | h2
      · exact absurd (htau_a.trans h2.symm) hoth.2.2.2.2.1
      · exact Or.inl h2
      · exact Or.inr h2
    have hY_lt_4n1 : (Y : ℝ) ≤ 4 * (slotVal l1 u : ℝ) := by
      rcases hl1_bc with hl1 | hl1
      · rw [hl1]; exact_mod_cast hu_abc.2.2.2.1.le
      · rw [hl1]; have := hu_abc.2.2.1; exact_mod_cast (by dsimp only [lc]; omega : Y ≤ 4 * slotVal lc u)
    have habs_diff : |(slotVal l1 u : ℝ) - (slotVal l2 u : ℝ)| = (slotVal tau u : ℝ) := by
      have hab_r : (slotVal la u : ℝ) + (slotVal lb u : ℝ) = (slotVal lc u : ℝ) := by
        exact_mod_cast hu_abc.1
      rw [htau_a]
      rcases hl1_bc with hl1 | hl1 <;> rcases hl2_bc with hl2 | hl2
      · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
      · rw [hl1, hl2, ← hab_r]
        have : (slotVal lb u : ℝ) - ((slotVal la u : ℝ) + (slotVal lb u : ℝ)) = -(slotVal la u : ℝ) := by ring
        rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      · rw [hl1, hl2, ← hab_r]
        have : (slotVal la u : ℝ) + (slotVal lb u : ℝ) - (slotVal lb u : ℝ) = (slotVal la u : ℝ) := by ring
        rw [this, abs_of_nonneg (Nat.cast_nonneg _)]
      · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
    by_cases hZ1_0 : Z₁ = 0
    · exfalso
      rw [hZ1_0, zero_pow (by omega), mul_zero] at hn1
      have := (slot_dyadic_bounds hu hoth.2.1).1
      omega
    · have hZ1_pos : (0 : ℝ) < (Z₁ : ℝ) := by positivity
      have hκ₁_pos : (0 : ℝ) < (κ₁ : ℝ) := by exact_mod_cast hκ₁
      have hκ₂_pos : (0 : ℝ) < (κ₂ : ℝ) := by exact_mod_cast hκ₂
      let B : ℝ := (((κ₂ : ℝ) / (κ₁ : ℝ)) ^ ((1 : ℝ) / (g : ℝ))) * (Z₂ : ℝ)
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have hBg : (κ₁ : ℝ) * B ^ g = (slotVal l2 u : ℝ) := by
        dsimp [B]
        rw [mul_pow, ← Real.rpow_natCast (((κ₂ : ℝ) / (κ₁ : ℝ)) ^ ((1 : ℝ) / (g : ℝ))) g,
            ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : (g : ℝ) ≠ 0),
            Real.rpow_one, ← mul_assoc, mul_div_cancel₀ _ hκ₁_pos.ne']
        exact_mod_cast hn2
      have hAg : (κ₁ : ℝ) * (Z₁ : ℝ) ^ g = (slotVal l1 u : ℝ) := by exact_mod_cast hn1
      have hmv := pow_pred_mul_abs_sub_le_abs_pow_sub hZ1_pos.le hB_nn hg
      have hpow_split : (Z₁ : ℝ) * (Z₁ : ℝ) ^ (g - 1) = (Z₁ : ℝ) ^ g := by
        conv_rhs => rw [show g = 1 + (g - 1) by omega, pow_add, pow_one]
      have hprod_ineq : (Y : ℝ) * |(Z₁ : ℝ) - B| ≤ 4 * (Z₁ : ℝ) * (slotVal tau u : ℝ) := by
        calc (Y : ℝ) * |(Z₁ : ℝ) - B|
            ≤ (4 * (slotVal l1 u : ℝ)) * |(Z₁ : ℝ) - B| :=
              mul_le_mul_of_nonneg_right hY_lt_4n1 (abs_nonneg _)
          _ = 4 * (Z₁ : ℝ) * (κ₁ : ℝ) * ((Z₁ : ℝ) ^ (g - 1) * |(Z₁ : ℝ) - B|) := by
              rw [← hAg, ← hpow_split]; ring
          _ ≤ 4 * (Z₁ : ℝ) * (κ₁ : ℝ) * |(Z₁ : ℝ) ^ g - B ^ g| :=
              mul_le_mul_of_nonneg_left hmv (by positivity)
          _ = 4 * (Z₁ : ℝ) * |(κ₁ : ℝ) * (Z₁ : ℝ) ^ g - (κ₁ : ℝ) * B ^ g| := by
              have : (κ₁ : ℝ) * |(Z₁ : ℝ) ^ g - B ^ g| = |(κ₁ : ℝ) * ((Z₁ : ℝ) ^ g - B ^ g)| := by
                rw [abs_mul, abs_of_pos hκ₁_pos]
              rw [mul_assoc (4 * (Z₁ : ℝ)), this]; congr 2; ring
          _ = 4 * (Z₁ : ℝ) * (slotVal tau u : ℝ) := by rw [hAg, hBg, habs_diff]
      rw [le_div_iff₀ hY_pos, mul_comm _ (Y : ℝ)]
      have hZ₁_nn : 0 ≤ Z₁_max := (Nat.cast_nonneg Z₁).trans hZ₁_le
      calc (Y : ℝ) * |(Z₁ : ℝ) - B|
          ≤ 4 * (Z₁ : ℝ) * (slotVal tau u : ℝ) := hprod_ineq
        _ ≤ 4 * Z₁_max * (4194304 * cellSigma (cellVec Y c) tau) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ₁_le (by norm_num)) hntau_le
              (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hZ₁_nn)
        _ = 16777216 * Z₁_max * cellSigma (cellVec Y c) tau := by ring
  · -- `tau ≠ la`: `tau ∈ {lb, lc}`, so `Y ≤ 4 * slotVal tau u` and `θ = 0`
    rw [zero_mul, sub_zero, abs_of_nonneg (Nat.cast_nonneg Z₁), le_div_iff₀ hY_pos]
    have htau_bc : tau = lb ∨ tau = lc := by
      rcases hstr.2.2.2.2.2.2.2.1 tau hoth.1 with ht | ht | ht
      · exact absurd ht htau_a
      · exact Or.inl ht
      · exact Or.inr ht
    have hY_le_4tau : (Y : ℝ) ≤ 4 * (slotVal tau u : ℝ) := by
      rcases htau_bc with ht | ht
      · rw [ht]; exact_mod_cast hu_abc.2.2.2.1.le
      · rw [ht]; have := hu_abc.2.2.1; exact_mod_cast (by dsimp only [lc]; omega : Y ≤ 4 * slotVal lc u)
    have hZ₁_nn : 0 ≤ Z₁_max := (Nat.cast_nonneg Z₁).trans hZ₁_le
    calc (Z₁ : ℝ) * (Y : ℝ)
        ≤ Z₁_max * (4 * (slotVal tau u : ℝ)) :=
          mul_le_mul hZ₁_le hY_le_4tau hY_pos.le hZ₁_nn
      _ ≤ Z₁_max * (4 * (4194304 * cellSigma (cellVec Y c) tau)) :=
          mul_le_mul_of_nonneg_left (by linarith) hZ₁_nn
      _ = 16777216 * Z₁_max * cellSigma (cellVec Y c) tau := by ring

/-- When two triples `u₁, u₂` in the same `κ₂` fiber share `slotVal l1 u₁ = slotVal l1 u₂`,
    their `Z₂` roots satisfy `|Z₂₁ - Z₂₂| ≤ 33554432 * Z₂_max * cellSigma v tau / Y`. -/
lemma fixed_first_diff_bound {Y : ℕ} (hY : 1 ≤ Y) {c : CellIdx} (hc : c ∈ cellGrid Y)
    {tau l1 l2 g κ₂ : ℕ} (hother : otherLetters tau = some (l1, l2))
    (hg : 1 ≤ g) (hκ₂ : 1 ≤ κ₂)
    {Z₂_max : ℝ}
    {u₁ u₂ : ℕ × ℕ × ℕ} (hu₁ : u₁ ∈ cellTriples Y c) (hu₂ : u₂ ∈ cellTriples Y c)
    (hsame1 : slotVal l1 u₁ = slotVal l1 u₂)
    {Z₂₁ Z₂₂ : ℕ} (hZ₂₁_le : (Z₂₁ : ℝ) ≤ Z₂_max) (hZ₂₂_le : (Z₂₂ : ℝ) ≤ Z₂_max)
    (hn2₁ : κ₂ * Z₂₁ ^ g = slotVal l2 u₁) (hn2₂ : κ₂ * Z₂₂ ^ g = slotVal l2 u₂) :
    |(Z₂₁ : ℝ) - (Z₂₂ : ℝ)| ≤
      33554432 * Z₂_max * cellSigma (cellVec Y c) tau / (Y : ℝ) := by
  have hstr := cell_abc_structure hc
  have hoth := otherLetters_spec hother
  have hu1_abc := hstr.2.2.2.2.2.2.2.2.1 u₁ hu₁
  have hu2_abc := hstr.2.2.2.2.2.2.2.2.1 u₂ hu₂
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hZ₂_nn : 0 ≤ Z₂_max := (Nat.cast_nonneg Z₂₁).trans hZ₂₁_le
  have htau1_le : (slotVal tau u₁ : ℝ) ≤ 4194304 * cellSigma (cellVec Y c) tau := by
    rw [← natSigma_eq_cellSigma hu₁ hoth.1]
    exact_mod_cast (slot_mask_bounds hu₁ hoth.1 0).2.2.2
  have htau2_le : (slotVal tau u₂ : ℝ) ≤ 4194304 * cellSigma (cellVec Y c) tau := by
    rw [← natSigma_eq_cellSigma hu₂ hoth.1]
    exact_mod_cast (slot_mask_bounds hu₂ hoth.1 0).2.2.2
  let la := (permSlots c.1).1
  let lb := (permSlots c.1).2.1
  let lc := (permSlots c.1).2.2
  by_cases htau_a : tau = la
  · -- `tau = la`: `l2 ∈ {lb, lc}`, so `Y ≤ 4 * slotVal l2 u₁` and `|n2₁ - n2₂| ≤ n_tau₁ + n_tau₂`
    have hl2_bc : l2 = lb ∨ l2 = lc := by
      rcases hstr.2.2.2.2.2.2.2.1 l2 hoth.2.2.1 with h2 | h2 | h2
      · exact absurd (htau_a.trans h2.symm) hoth.2.2.2.2.1
      · exact Or.inl h2
      · exact Or.inr h2
    have hl1_bc : l1 = lb ∨ l1 = lc := by
      rcases hstr.2.2.2.2.2.2.2.1 l1 hoth.2.1 with h1 | h1 | h1
      · exact absurd (htau_a.trans h1.symm) hoth.2.2.2.1
      · exact Or.inl h1
      · exact Or.inr h1
    have hY_le_4n2 : (Y : ℝ) ≤ 4 * (slotVal l2 u₁ : ℝ) := by
      rcases hl2_bc with hl2 | hl2
      · rw [hl2]; exact_mod_cast hu1_abc.2.2.2.1.le
      · rw [hl2]; have := hu1_abc.2.2.1; exact_mod_cast (by dsimp only [lc]; omega : Y ≤ 4 * slotVal lc u₁)
    have hdiff_l2 : |(slotVal l2 u₁ : ℝ) - (slotVal l2 u₂ : ℝ)| ≤
        (slotVal tau u₁ : ℝ) + (slotVal tau u₂ : ℝ) := by
      have hab1 : (slotVal la u₁ : ℝ) + (slotVal lb u₁ : ℝ) = (slotVal lc u₁ : ℝ) := by exact_mod_cast hu1_abc.1
      have hab2 : (slotVal la u₂ : ℝ) + (slotVal lb u₂ : ℝ) = (slotVal lc u₂ : ℝ) := by exact_mod_cast hu2_abc.1
      have hs1 : (slotVal l1 u₁ : ℝ) = (slotVal l1 u₂ : ℝ) := by exact_mod_cast hsame1
      rw [htau_a]
      rcases hl1_bc with hl1 | hl1 <;> rcases hl2_bc with hl2 | hl2
      · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
      · rw [hl1] at hs1; rw [hl2]
        have : (slotVal lc u₁ : ℝ) - (slotVal lc u₂ : ℝ) = (slotVal la u₁ : ℝ) - (slotVal la u₂ : ℝ) := by linarith
        rw [this, abs_le]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (slotVal la u₁)],
               by linarith [Nat.cast_nonneg (α := ℝ) (slotVal la u₂)]⟩
      · rw [hl1] at hs1; rw [hl2]
        have : (slotVal lb u₁ : ℝ) - (slotVal lb u₂ : ℝ) = (slotVal la u₂ : ℝ) - (slotVal la u₁ : ℝ) := by linarith
        rw [this, abs_le]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (slotVal la u₂)],
               by linarith [Nat.cast_nonneg (α := ℝ) (slotVal la u₁)]⟩
      · exact absurd (hl1.trans hl2.symm) hoth.2.2.2.2.2.1
    have hmv := pow_pred_mul_abs_sub_le_abs_pow_sub (Nat.cast_nonneg Z₂₁) (Nat.cast_nonneg Z₂₂) hg
    have hpow_split : (Z₂₁ : ℝ) * (Z₂₁ : ℝ) ^ (g - 1) = (Z₂₁ : ℝ) ^ g := by
      conv_rhs => rw [show g = 1 + (g - 1) by omega, pow_add, pow_one]
    have hκ₂_pos : (0 : ℝ) < (κ₂ : ℝ) := by exact_mod_cast hκ₂
    have hn2₁_r : (κ₂ : ℝ) * (Z₂₁ : ℝ) ^ g = (slotVal l2 u₁ : ℝ) := by exact_mod_cast hn2₁
    have hn2₂_r : (κ₂ : ℝ) * (Z₂₂ : ℝ) ^ g = (slotVal l2 u₂ : ℝ) := by exact_mod_cast hn2₂
    rw [le_div_iff₀ hY_pos, mul_comm _ (Y : ℝ)]
    calc (Y : ℝ) * |(Z₂₁ : ℝ) - (Z₂₂ : ℝ)|
        ≤ (4 * (slotVal l2 u₁ : ℝ)) * |(Z₂₁ : ℝ) - (Z₂₂ : ℝ)| :=
          mul_le_mul_of_nonneg_right hY_le_4n2 (abs_nonneg _)
      _ = 4 * (Z₂₁ : ℝ) * (κ₂ : ℝ) * ((Z₂₁ : ℝ) ^ (g - 1) * |(Z₂₁ : ℝ) - (Z₂₂ : ℝ)|) := by
          rw [← hn2₁_r, ← hpow_split]; ring
      _ ≤ 4 * (Z₂₁ : ℝ) * (κ₂ : ℝ) * |(Z₂₁ : ℝ) ^ g - (Z₂₂ : ℝ) ^ g| :=
          mul_le_mul_of_nonneg_left hmv (by positivity)
      _ = 4 * (Z₂₁ : ℝ) * |(slotVal l2 u₁ : ℝ) - (slotVal l2 u₂ : ℝ)| := by
          have : (κ₂ : ℝ) * |(Z₂₁ : ℝ) ^ g - (Z₂₂ : ℝ) ^ g| = |(κ₂ : ℝ) * ((Z₂₁ : ℝ) ^ g - (Z₂₂ : ℝ) ^ g)| := by
            rw [abs_mul, abs_of_pos hκ₂_pos]
          rw [mul_assoc (4 * (Z₂₁ : ℝ)), this, mul_sub, hn2₁_r, hn2₂_r]
      _ ≤ 4 * Z₂_max * ((slotVal tau u₁ : ℝ) + (slotVal tau u₂ : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hZ₂₁_le (by norm_num)) hdiff_l2 (abs_nonneg _) (by positivity)
      _ ≤ 4 * Z₂_max * (8388608 * cellSigma (cellVec Y c) tau) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 33554432 * Z₂_max * cellSigma (cellVec Y c) tau := by ring
  · -- `tau ≠ la`: `Y ≤ 4 * slotVal tau u₁` and `|Z₂₁ - Z₂₂| ≤ Z₂_max`
    have htau_bc : tau = lb ∨ tau = lc := by
      rcases hstr.2.2.2.2.2.2.2.1 tau hoth.1 with ht | ht | ht
      · exact absurd ht htau_a
      · exact Or.inl ht
      · exact Or.inr ht
    have hY_le_4tau : (Y : ℝ) ≤ 4 * (slotVal tau u₁ : ℝ) := by
      rcases htau_bc with ht | ht
      · rw [ht]; exact_mod_cast hu1_abc.2.2.2.1.le
      · rw [ht]; have := hu1_abc.2.2.1; exact_mod_cast (by dsimp only [lc]; omega : Y ≤ 4 * slotVal lc u₁)
    have habs_Z : |(Z₂₁ : ℝ) - (Z₂₂ : ℝ)| ≤ Z₂_max := by
      rw [abs_le]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) Z₂₁], by linarith [Nat.cast_nonneg (α := ℝ) Z₂₂]⟩
    rw [le_div_iff₀ hY_pos]
    calc |(Z₂₁ : ℝ) - (Z₂₂ : ℝ)| * (Y : ℝ)
        ≤ Z₂_max * (4 * (slotVal tau u₁ : ℝ)) :=
          mul_le_mul habs_Z hY_le_4tau hY_pos.le hZ₂_nn
      _ ≤ Z₂_max * (4 * (4194304 * cellSigma (cellVec Y c) tau)) :=
          mul_le_mul_of_nonneg_left (by linarith) hZ₂_nn
      _ ≤ 33554432 * Z₂_max * cellSigma (cellVec Y c) tau := by
          have := cellSigma_pos (cellVec_pos Y c) tau
          nlinarith

/-- For `r ≥ 2` and `w ≠ 0`, `z₁^r - z₂^r = w` on `Icc 1 B ×ˢ Icc 1 B` has at most
    `w.natAbs.divisors.card` solutions (via `eq_of_pow_sub_pow_eq`). -/
lemma card_pow_diff_eq_le_divisors (B : ℕ) {r : ℕ} (hr : 2 ≤ r) {w : ℤ} (hw : w ≠ 0) :
    (((Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun xy =>
      (xy.1 : ℤ) ^ r - (xy.2 : ℤ) ^ r = w).card) ≤ w.natAbs.divisors.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun xy => ((xy.1 : ℤ) - (xy.2 : ℤ)).natAbs) ?_ ?_
  · intro xy hxy
    have hpow : (xy.1 : ℤ) ^ r - (xy.2 : ℤ) ^ r = w := (Finset.mem_filter.mp hxy).2
    have hdvd_z : (xy.1 : ℤ) - (xy.2 : ℤ) ∣ w := by
      rw [← hpow, ← geom_sum₂_mul (xy.1 : ℤ) (xy.2 : ℤ) r]
      exact dvd_mul_left _ _
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdvd_z, Int.natAbs_ne_zero.mpr hw⟩
  · intro xy₁ h₁ xy₂ h₂ heq
    have hf₁ := Finset.mem_filter.mp h₁
    have hf₂ := Finset.mem_filter.mp h₂
    have hp₁ := Finset.mem_product.mp hf₁.1
    have hp₂ := Finset.mem_product.mp hf₂.1
    have hne₁ : xy₁.1 ≠ xy₁.2 := by
      intro he; rw [he, sub_self] at hf₁; exact hw hf₁.2.symm
    have hne₂ : xy₂.1 ≠ xy₂.2 := by
      intro he; rw [he, sub_self] at hf₂; exact hw hf₂.2.symm
    have hpair := eq_of_pow_sub_pow_eq hr
      (Finset.mem_Icc.mp hp₁.1).1 (Finset.mem_Icc.mp hp₁.2).1
      (Finset.mem_Icc.mp hp₂.1).1 (Finset.mem_Icc.mp hp₂.2).1
      hne₁ hne₂ (fun _ => trivial) heq (hf₁.2.trans hf₂.2.symm)
    exact Prod.ext hpair.1 hpair.2

end AbcElem916
