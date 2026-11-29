module

public import AbcElem916.CertSpec
public import AbcElem916.Anatomy

/-!
# Soundness of Dual Leaves & Finite-Tree Sensitivity Reduction (`AbcElem916.CertSoundness`)

Formalizes Theorem 4.1 (`thm:reduction`) in multiplicative form, completely free of logarithms:
* `checkDualCoords_sound`: coordinatewise dominance `total[j] ≥ (if j == 27 then 60 * d else 0)`
  implies `(v 27)^{60 * d} ≤ evalCoeffs total v 0` whenever `∀ j, 1 ≤ v j`.
* `accumSortedWeights_sound`: single-pass accumulation along sorted row weights multiplies
  `RowHolds Y E v r` into `evalCoeffs total v 0 ≤ E ^ l1Sum * Y ^ rhsSum`.
* `checkDualLeaf_sound` & `checkCertNode_sound`: structural induction over `CertNode` proving
  `v 27 ≤ E ^ (1 / 10) * Y ^ (9 / 16)`.
-/

@[expose] public section

namespace AbcElem916

/-- Coordinatewise dominance implies `(v dIdx)^{60 * dInt} ≤ evalCoeffs ts v idx` when `dIdx` is in range. -/
lemma checkDualCoords_sound (ts : List Int) (idx : ℕ) (dInt : Int)
    {v : ℕ → ℝ} (hv1 : ∀ j, 1 ≤ v j)
    (hchk : checkDualCoords ts idx dInt = true) :
    idx + ts.length = numVars ∧
    (if idx ≤ dIdx ∧ dIdx < idx + ts.length then (v dIdx) ^ (60 * dInt) else 1) ≤
      evalCoeffs ts v idx := by
  induction ts generalizing idx with
  | nil =>
    unfold checkDualCoords at hchk
    simp only [beq_iff_eq] at hchk
    refine ⟨by omega, ?_⟩
    simp only [List.length_nil, add_zero, evalCoeffs]
    split_ifs with h
    · omega
    · exact le_rfl
  | cons t rest ih =>
    unfold checkDualCoords at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨ht_req, hrest⟩
    obtain ⟨hlen, hrest_le⟩ := ih (idx + 1) hrest
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    unfold evalCoeffs
    have hv_idx1 : 1 ≤ v idx := hv1 idx
    have hrest_pos : 0 ≤ evalCoeffs rest v (idx + 1) :=
      (evalCoeffs_pos rest (fun j => zero_lt_one.trans_le (hv1 j)) (idx + 1)).le
    by_cases heq : idx = dIdx
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at ht_req
      have hcond1 : dIdx ≤ dIdx ∧ dIdx < dIdx + (t :: rest).length := by simp
      have hcond2 : ¬(dIdx + 1 ≤ dIdx ∧ dIdx < dIdx + 1 + rest.length) := by omega
      simp only [hcond1, and_self, ↓reduceIte]
      simp only [hcond2, ↓reduceIte] at hrest_le
      have hpow_le : (v dIdx) ^ (60 * dInt) ≤ (v dIdx) ^ t := zpow_le_zpow_right₀ hv_idx1 ht_req
      calc (v dIdx) ^ (60 * dInt)
          = (v dIdx) ^ (60 * dInt) * 1 := (mul_one _).symm
        _ ≤ (v dIdx) ^ t * evalCoeffs rest v (dIdx + 1) :=
            mul_le_mul hpow_le hrest_le zero_le_one (zpow_pos (zero_lt_one.trans_le hv_idx1) t).le
    · have hbeq : (idx == dIdx) = false := beq_false_of_ne heq
      rw [hbeq] at ht_req
      simp only [Bool.false_eq_true, ↓reduceIte] at ht_req
      have hpow1 : (1 : ℝ) ≤ (v idx) ^ t := one_le_zpow₀ hv_idx1 ht_req
      have hiff : (idx ≤ dIdx ∧ dIdx < idx + (t :: rest).length) ↔
          (idx + 1 ≤ dIdx ∧ dIdx < idx + 1 + rest.length) := by
        simp only [List.length_cons]
        omega
      have hite_eq : (if idx ≤ dIdx ∧ dIdx < idx + (t :: rest).length then (v dIdx) ^ (60 * dInt) else 1) =
          (if idx + 1 ≤ dIdx ∧ dIdx < idx + 1 + rest.length then (v dIdx) ^ (60 * dInt) else 1) :=
        if_congr hiff rfl rfl
      rw [hite_eq]
      have hnonneg : (0 : ℝ) ≤
          if idx + 1 ≤ dIdx ∧ dIdx < idx + 1 + rest.length then (v dIdx) ^ (60 * dInt) else 1 := by
        split_ifs
        · exact (zpow_pos (zero_lt_one.trans_le (hv1 dIdx)) _).le
        · exact zero_le_one
      calc (if idx + 1 ≤ dIdx ∧ dIdx < idx + 1 + rest.length then (v dIdx) ^ (60 * dInt) else 1)
          = 1 * (if idx + 1 ≤ dIdx ∧ dIdx < idx + 1 + rest.length then (v dIdx) ^ (60 * dInt) else 1) :=
            (one_mul _).symm
        _ ≤ (v idx) ^ t * evalCoeffs rest v (idx + 1) :=
            mul_le_mul hpow1 hrest_le hnonneg (zpow_pos (zero_lt_one.trans_le hv_idx1) t).le

/-- Single-pass accumulation soundness along sorted weights. -/
lemma accumSortedWeights_sound (rows : List LinRow) (curIdx : ℕ)
    (weights : List (ℕ × ℕ)) (acc : List Int) (rhsAcc : Int) (l1Acc : ℕ)
    {total : List Int} {rhsSum : Int} {l1Sum : ℕ}
    {Y : ℕ} {E : ℝ} {v : ℕ → ℝ}
    (hY : 1 ≤ Y) (hE : 0 < E) (hv : ∀ j, 0 < v j)
    (hrows : ∀ r ∈ rows, RowHolds Y E v r)
    (hacc_len : acc.length = numVars)
    (hacc_bd : evalCoeffs acc v 0 ≤ E ^ l1Acc * (Y : ℝ) ^ rhsAcc)
    (haccum : accumSortedWeights rows curIdx weights acc rhsAcc l1Acc = some (total, rhsSum, l1Sum)) :
    total.length = numVars ∧ evalCoeffs total v 0 ≤ E ^ l1Sum * (Y : ℝ) ^ rhsSum := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  induction rows generalizing curIdx weights acc rhsAcc l1Acc with
  | nil =>
    cases weights with
    | nil =>
      unfold accumSortedWeights at haccum
      simp only [Option.some.injEq, Prod.mk.injEq] at haccum
      rcases haccum with ⟨rfl, rfl, rfl⟩
      exact ⟨hacc_len, hacc_bd⟩
    | cons _ _ =>
      unfold accumSortedWeights at haccum
      cases haccum
  | cons r restRows ih =>
    rcases r with ⟨coeffs, rRhs⟩
    have hr_holds : RowHolds Y E v (coeffs, rRhs) := hrows _ List.mem_cons_self
    have hrest_holds : ∀ r' ∈ restRows, RowHolds Y E v r' :=
      fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr')
    cases weights with
    | nil =>
      unfold accumSortedWeights at haccum
      simp only [Option.some.injEq, Prod.mk.injEq] at haccum
      rcases haccum with ⟨rfl, rfl, rfl⟩
      exact ⟨hacc_len, hacc_bd⟩
    | cons rw restW =>
      rcases rw with ⟨rIdx, wNat⟩
      unfold accumSortedWeights at haccum
      by_cases hlt : rIdx < curIdx
      · simp only [hlt, ↓reduceIte] at haccum; cases haccum
      · simp only [hlt, ↓reduceIte] at haccum
        by_cases heq : rIdx = curIdx
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte] at haccum
          have hlen_ok : (coeffs.length != numVars) = false := by
            simp [hr_holds.1]
          rw [hlen_ok] at haccum
          simp only [Bool.false_eq_true, ↓reduceIte] at haccum
          -- Step inequality for `acc' := addScaledVec acc (wNat : Int) coeffs`
          let acc' := addScaledVec acc (wNat : Int) coeffs
          have hacc'_len : acc'.length = numVars := by
            dsimp [acc']
            rw [length_addScaledVec acc coeffs (wNat : Int) (hacc_len.trans hr_holds.1.symm)]
            exact hacc_len
          have hacc'_bd : evalCoeffs acc' v 0 ≤ E ^ (l1Acc + wNat) * (Y : ℝ) ^ (rhsAcc + (wNat : Int) * rRhs) := by
            dsimp [acc']
            rw [evalCoeffs_addScaledVec acc coeffs hv (wNat : Int) 0 (hacc_len.trans hr_holds.1.symm),
                zpow_natCast]
            have hstep_pow : (evalCoeffs coeffs v 0) ^ wNat ≤ (E * (Y : ℝ) ^ rRhs) ^ wNat :=
              pow_le_pow_left₀ (evalCoeffs_pos coeffs hv 0).le hr_holds.2 wNat
            calc evalCoeffs acc v 0 * (evalCoeffs coeffs v 0) ^ wNat
                ≤ (E ^ l1Acc * (Y : ℝ) ^ rhsAcc) * (E * (Y : ℝ) ^ rRhs) ^ wNat :=
                  mul_le_mul hacc_bd hstep_pow (pow_nonneg (evalCoeffs_pos coeffs hv 0).le wNat)
                    (mul_nonneg (pow_nonneg hE.le _) (zpow_pos hY_pos _).le)
              _ = (E ^ l1Acc * E ^ wNat) * ((Y : ℝ) ^ rhsAcc * ((Y : ℝ) ^ rRhs) ^ wNat) := by
                  rw [mul_pow]; ring
              _ = E ^ (l1Acc + wNat) * (Y : ℝ) ^ (rhsAcc + (wNat : Int) * rRhs) := by
                  rw [← pow_add, ← zpow_natCast ((Y : ℝ) ^ rRhs) wNat, ← zpow_mul, mul_comm rRhs (wNat : Int),
                      ← zpow_add₀ hY_pos.ne']
          cases restW with
          | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at haccum
            rcases haccum with ⟨rfl, rfl, rfl⟩
            exact ⟨hacc'_len, hacc'_bd⟩
          | cons nextW tailW =>
            rcases nextW with ⟨nextIdx, nextWeight⟩
            by_cases hord : rIdx < nextIdx
            · simp only [hord, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at haccum
              exact ih (rIdx + 1) ((nextIdx, nextWeight) :: tailW) acc'
                (rhsAcc + (wNat : Int) * rRhs) (l1Acc + wNat)
                hrest_holds hacc'_len hacc'_bd haccum
            · simp only [hord, decide_false, Bool.not_false, ↓reduceIte] at haccum
              cases haccum
        · have hbeq : (rIdx == curIdx) = false := beq_false_of_ne heq
          rw [hbeq] at haccum
          simp only [Bool.false_eq_true, ↓reduceIte] at haccum
          exact ih (curIdx + 1) ((rIdx, wNat) :: restW) acc rhsAcc l1Acc hrest_holds hacc_len hacc_bd haccum

/-- Soundness of a verified dual leaf: `v 27 ≤ E ^ (1 / 10) * Y ^ (9 / 16)`. -/
theorem checkDualLeaf_sound {rows : List LinRow} {denom : ℕ} {weights : List (ℕ × ℕ)}
    {Y : ℕ} {E : ℝ} {v : ℕ → ℝ}
    (hY : 1 ≤ Y) (hE1 : 1 ≤ E) (hv1 : ∀ j, 1 ≤ v j)
    (hrows : ∀ r ∈ rows, RowHolds Y E v r)
    (hleaf : checkDualLeaf rows denom weights = true) :
    v dIdx ≤ E ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16) := by
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hE_pos : (0 : ℝ) < E := zero_lt_one.trans_le hE1
  have hv_pos : ∀ j, 0 < v j := fun j => zero_lt_one.trans_le (hv1 j)
  unfold checkDualLeaf at hleaf
  by_cases hdenom_ne : denom = 0
  · subst hdenom_ne
    simp at hleaf
  · have hd0 : (denom == 0) = false := beq_false_of_ne hdenom_ne
    rw [hd0] at hleaf
    simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
    have hdenom_pos : 1 ≤ denom := Nat.one_le_iff_ne_zero.mpr hdenom_ne
    cases hacc_eq : accumSortedWeights rows 0 weights zeroVec 0 0 with
    | none => rw [hacc_eq] at hleaf; cases hleaf
    | some res =>
      rcases res with ⟨total, rhsSum, l1Sum⟩
      rw [hacc_eq] at hleaf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
      rcases hleaf with ⟨⟨hcoords, hrhs_le⟩, hl1_le⟩
      have hzlen : zeroVec.length = numVars := by simp [zeroVec]
      have hzbd : evalCoeffs zeroVec v 0 ≤ E ^ 0 * (Y : ℝ) ^ (0 : Int) := by
        rw [evalCoeffs_zeroVec]; simp
      obtain ⟨htot_len, htot_bd⟩ := accumSortedWeights_sound rows 0 weights zeroVec 0 0
        hY hE_pos hv_pos hrows hzlen hzbd hacc_eq
      obtain ⟨_, hdom⟩ := checkDualCoords_sound total 0 (denom : Int) hv1 hcoords
      have hd_in : 0 ≤ dIdx ∧ dIdx < 0 + total.length := by
        rw [htot_len]; unfold dIdx numVars; omega
      simp only [hd_in, and_self, ↓reduceIte] at hdom
      -- `(v dIdx)^(60 * denom) ≤ E^(6 * denom) * Y^rhsSum`
      have h60d : (v dIdx) ^ (60 * denom) ≤ E ^ (6 * denom) * (Y : ℝ) ^ rhsSum := by
        have hdom_nat : (v dIdx) ^ (60 * denom) = (v dIdx) ^ (60 * (denom : Int)) := by
          rw [← zpow_natCast]; push_cast; rfl
        have hl1_pow : E ^ l1Sum ≤ E ^ (6 * denom) := pow_le_pow_right₀ hE1 hl1_le
        calc (v dIdx) ^ (60 * denom)
            = (v dIdx) ^ (60 * (denom : Int)) := hdom_nat
          _ ≤ evalCoeffs total v 0 := hdom
          _ ≤ E ^ l1Sum * (Y : ℝ) ^ rhsSum := htot_bd
          _ ≤ E ^ (6 * denom) * (Y : ℝ) ^ rhsSum :=
              mul_le_mul_of_nonneg_right hl1_pow (zpow_pos hY_pos rhsSum).le
      -- Raise to the 16th power: `(v dIdx)^(960 * denom) ≤ (E^96 * Y^540)^denom`
      have h960d : ((v dIdx) ^ 960) ^ denom ≤ (E ^ 96 * (Y : ℝ) ^ 540) ^ denom := by
        have h16 := pow_le_pow_left₀ (pow_nonneg (hv_pos dIdx).le _) h60d 16
        have hy16 : ((Y : ℝ) ^ rhsSum) ^ (16 : ℕ) ≤ ((Y : ℝ) ^ 540) ^ denom := by
          rw [← zpow_natCast ((Y : ℝ) ^ rhsSum) 16, ← zpow_mul]
          have hmul16 : rhsSum * ((16 : ℕ) : Int) = 16 * rhsSum := by push_cast; ring
          rw [hmul16]
          have h1 : (Y : ℝ) ^ (16 * rhsSum) ≤ (Y : ℝ) ^ (540 * (denom : Int)) :=
            zpow_le_zpow_right₀ hY1 hrhs_le
          have h2 : (Y : ℝ) ^ (540 * (denom : Int)) = ((Y : ℝ) ^ 540) ^ denom := by
            rw [← zpow_natCast ((Y : ℝ) ^ 540) denom, ← zpow_natCast (Y : ℝ) 540, ← zpow_mul]
            push_cast; rfl
          exact h1.trans_eq h2
        calc ((v dIdx) ^ 960) ^ denom
            = ((v dIdx) ^ (60 * denom)) ^ 16 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
          _ ≤ (E ^ (6 * denom) * (Y : ℝ) ^ rhsSum) ^ 16 := h16
          _ = (E ^ (6 * denom)) ^ 16 * ((Y : ℝ) ^ rhsSum) ^ 16 := mul_pow _ _ 16
          _ ≤ (E ^ (6 * denom)) ^ 16 * ((Y : ℝ) ^ 540) ^ denom :=
              mul_le_mul_of_nonneg_left hy16 (by positivity)
          _ = (E ^ 96) ^ denom * ((Y : ℝ) ^ 540) ^ denom := by
              congr 1; rw [← pow_mul, ← pow_mul]; congr 1; omega
          _ = (E ^ 96 * (Y : ℝ) ^ 540) ^ denom := (mul_pow _ _ denom).symm
      -- Cancel `denom ≥ 1` and raise to `1 / 960`
      have h960 : (v dIdx) ^ 960 ≤ E ^ 96 * (Y : ℝ) ^ 540 :=
        le_of_pow_le_pow_left₀ hdenom_ne (by positivity) h960d
      have hrpow := Real.rpow_le_rpow (by positivity) h960 (by positivity : (0 : ℝ) ≤ 1 / 960)
      have hlhs : ((v dIdx) ^ 960) ^ ((1 : ℝ) / 960) = v dIdx := by
        rw [← Real.rpow_natCast (v dIdx) 960, ← Real.rpow_mul (hv_pos dIdx).le]
        norm_num
      have hrhs : (E ^ 96 * (Y : ℝ) ^ 540) ^ ((1 : ℝ) / 960) =
          E ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast E 96, ← Real.rpow_mul hE_pos.le,
            ← Real.rpow_natCast (Y : ℝ) 540, ← Real.rpow_mul hY_pos.le]
        congr 2 <;> norm_num
      rwa [hlhs, hrhs] at hrpow

/-- Helper tracking `checkPairs` in `CertNode.branch` along the realized child branch `b ∈ brs`. -/
private lemma checkPairs_mem {rows : List LinRow} {cs : List CertNode} {bs : List LinRow}
    {b : LinRow} (hb : b ∈ bs)
    (hpairs : checkCertNode.checkPairs rows cs bs = true) :
    ∃ c ∈ cs, checkCertNode (rows ++ [b]) c = true := by
  induction cs generalizing bs with
  | nil =>
    cases bs with
    | nil => simp at hb
    | cons _ _ => simp [checkCertNode.checkPairs] at hpairs
  | cons c cs' ih =>
    cases bs with
    | nil => simp at hb
    | cons b₀ bs' =>
      simp only [checkCertNode.checkPairs, Bool.and_eq_true] at hpairs
      rcases List.mem_cons.mp hb with rfl | hb_rest
      · exact ⟨c, List.mem_cons_self, hpairs.1⟩
      · obtain ⟨c', hc', hvalid⟩ := ih hb_rest hpairs.2
        exact ⟨c', List.mem_cons_of_mem _ hc', hvalid⟩

/-- Structural induction soundness of `checkCertNode`: if all initial `rows` hold and every split
    has at least one satisfied child branch, then `v 27 ≤ E ^ (1 / 10) * Y ^ (9 / 16)`. -/
theorem checkCertNode_sound (node : CertNode) :
    ∀ {rows : List LinRow} {Y : ℕ} {E : ℝ} {v : ℕ → ℝ},
      1 ≤ Y → 1 ≤ E → (∀ j, 1 ≤ v j) →
      (∀ sp brs, splitBranches60 sp = some brs → ∃ b ∈ brs, RowHolds Y E v b) →
      (∀ r ∈ rows, RowHolds Y E v r) →
      checkCertNode rows node = true →
      v dIdx ≤ E ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16) := by
  refine CertNode.rec
    (motive_1 := fun n => ∀ {rows : List LinRow} {Y : ℕ} {E : ℝ} {v : ℕ → ℝ},
      1 ≤ Y → 1 ≤ E → (∀ j, 1 ≤ v j) →
      (∀ sp brs, splitBranches60 sp = some brs → ∃ b ∈ brs, RowHolds Y E v b) →
      (∀ r ∈ rows, RowHolds Y E v r) →
      checkCertNode rows n = true →
      v dIdx ≤ E ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16))
    (motive_2 := fun cs => ∀ (n : CertNode), n ∈ cs →
      ∀ {rows : List LinRow} {Y : ℕ} {E : ℝ} {v : ℕ → ℝ},
        1 ≤ Y → 1 ≤ E → (∀ j, 1 ≤ v j) →
        (∀ sp brs, splitBranches60 sp = some brs → ∃ b ∈ brs, RowHolds Y E v b) →
        (∀ r ∈ rows, RowHolds Y E v r) →
        checkCertNode rows n = true →
        v dIdx ≤ E ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16))
    ?_ ?_ ?_ ?_ node
  · -- `.branch sp children`
    intro sp children ih_list rows Y E v hY hE hv1 hsplits hrows hnode
    unfold checkCertNode at hnode
    cases hsp : splitBranches60 sp with
    | none => rw [hsp] at hnode; cases hnode
    | some brs =>
      rw [hsp] at hnode
      obtain ⟨b, hb_in, hb_holds⟩ := hsplits sp brs hsp
      obtain ⟨child, hchild_in, hchild_valid⟩ := checkPairs_mem hb_in hnode
      have hrows' : ∀ r ∈ rows ++ [b], RowHolds Y E v r := by
        intro r hr
        rcases List.mem_append.mp hr with hr_old | hr_b
        · exact hrows r hr_old
        · rcases List.mem_singleton.mp hr_b with rfl
          exact hb_holds
      exact ih_list child hchild_in hY hE hv1 hsplits hrows' hchild_valid
  · -- `.dual denom weights`
    intro denom weights rows Y E v hY hE hv1 _ hrows hleaf
    exact checkDualLeaf_sound hY hE hv1 hrows hleaf
  · -- `[]`
    intro n hn; simp at hn
  · -- `c :: cs`
    intro c cs ih_c ih_cs n hn
    rcases List.mem_cons.mp hn with rfl | hn_cs
    · exact ih_c
    · exact ih_cs n hn_cs

end AbcElem916
