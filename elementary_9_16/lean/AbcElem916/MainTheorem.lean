module

public import AbcElem916.CertSpec
public import AbcElem916.Basic
public import AbcElem916.Anatomy
public import AbcElem916.Disjunctions
public import AbcElem916.CertSoundness
public import AbcElem916.Tree.Root

/-!
# End-to-End Unconditional `9/16 + ε` Theorem for `abc` Exceptional Sets (`AbcElem916.MainTheorem`)

Combines:
1. `AbcElem916.Tree.rootTree_valid`: kernel-checked validity of all 8,463 dual leaves and 7,349
   internal disjunction nodes of `elem_9_16_pruned.json` (`checkCertNode baseRows60 rootTree = true`);
2. `baseRows60_sound` (`AbcElem916.Anatomy`) and `splitBranches60_sound` (`AbcElem916.Disjunctions`);
3. `checkCertNode_sound` (`AbcElem916.CertSoundness`), bounding every non-empty anatomy cell by
   `#(cellTriples Y c) ≪_ε Y^{9/16 + ε/2}`;
4. `N_star_eq_sum_cellTriples`, `card_cellGrid`, `log2_add_two_pow_le_rpow`,
   `bound_N_one_of_bound_N_star`, and `N_lam_le_N_one` (`AbcElem916.Basic`),
proving Theorem 1.1 (`abc_N_one_bound_9_16` and `abc_exceptional_set_9_16`) unconditionally.
-/

@[expose] public section

namespace AbcElem916

/-- Dyadic-shell theorem: `N*(Y) ≪_ε Y^{9/16 + ε}` for all `ε > 0` and `Y ≥ 1`. -/
theorem abc_N_star_bound_9_16 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 1 ≤ Y →
      (N_star Y : ℝ) ≤ C * (Y : ℝ) ^ ((9 : ℝ) / 16 + ε) := by
  intro ε hε
  let η : ℝ := ε / 240
  have hη : 0 < η := by dsimp [η]; positivity
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases baseRows60_sound hη with ⟨K_base, hK_base1, hbase_bd⟩
  rcases splitBranches60_sound hη with ⟨K_split, hK_split1, hsplit_bd⟩
  rcases log2_add_two_pow_le_rpow 24 hε2 with ⟨C_log, hC_log_pos, hlog_bd⟩
  let K_max : ℝ := max K_base K_split
  have hK_max1 : 1 ≤ K_max := hK_base1.trans (le_max_left _ _)
  let C : ℝ := (6 * C_log) * K_max ^ ((1 : ℝ) / 10)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Y hY => ?_⟩
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  let E : ℝ := K_max * (Y : ℝ) ^ (1200 * η)
  have hE1 : 1 ≤ E :=
    one_le_mul_of_one_le_of_one_le hK_max1 (Real.one_le_rpow hY1 (by positivity))
  -- Every cell in `cellGrid Y` has `#(cellTriples Y c) ≤ K_max^(1/10) * Y^(9/16 + ε/2)`
  have hcell_bd : ∀ c ∈ cellGrid Y,
      ((cellTriples Y c).card : ℝ) ≤
        K_max ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16 + ε / 2) := by
    intro c hc
    by_cases hne : (cellTriples Y c).Nonempty
    · have hbase_E : ∀ r ∈ baseRows60, RowHolds Y E (cellVec Y c) r := by
        intro r hr
        have hle_E : K_base * (Y : ℝ) ^ (480 * η) ≤ E := by
          dsimp [E]
          exact mul_le_mul (le_max_left K_base K_split)
            (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)) (by positivity) (by positivity)
        exact (hbase_bd Y hY c hc hne r hr).mono_E hle_E hY
      have hsplit_E : ∀ sp brs, splitBranches60 sp = some brs →
          ∃ b ∈ brs, RowHolds Y E (cellVec Y c) b := by
        intro sp brs hsp
        obtain ⟨b, hb_in, hb_holds⟩ := hsplit_bd Y hY c hc hne sp brs hsp
        have hle_E : K_split * (Y : ℝ) ^ (1200 * η) ≤ E := by
          dsimp [E]
          exact mul_le_mul_of_nonneg_right (le_max_right K_base K_split) (by positivity)
        exact ⟨b, hb_in, hb_holds.mono_E hle_E hY⟩
      have htree := checkCertNode_sound Tree.rootTree hY hE1 (cellVec_ge_one Y c)
        hsplit_E hbase_E Tree.rootTree_valid
      rw [cellVec_dIdx hne] at htree
      have hE_rpow : E ^ ((1 : ℝ) / 10) = K_max ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ (ε / 2) := by
        dsimp [E]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hY_pos.le]
        congr 2
        dsimp [η]; ring
      calc ((cellTriples Y c).card : ℝ)
          ≤ E ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16) := htree
        _ = K_max ^ ((1 : ℝ) / 10) * ((Y : ℝ) ^ ((9 : ℝ) / 16) * (Y : ℝ) ^ (ε / 2)) := by
            rw [hE_rpow]; ring
        _ = K_max ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16 + ε / 2) := by
            rw [← Real.rpow_add hY_pos]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Sum over all `6 * (Nat.log 2 Y + 2)^24` cells in `cellGrid Y`
  have hgrid_card : ((cellGrid Y).card : ℝ) ≤ 6 * C_log * (Y : ℝ) ^ (ε / 2) := by
    rw [card_cellGrid]
    push_cast
    calc 6 * ((Nat.log 2 Y + 2 : ℝ) ^ 24)
        ≤ 6 * (C_log * (Y : ℝ) ^ (ε / 2)) := by
          have := hlog_bd Y hY
          push_cast at this
          linarith
      _ = 6 * C_log * (Y : ℝ) ^ (ε / 2) := by ring
  rw [N_star_eq_sum_cellTriples Y]
  push_cast
  calc ∑ c ∈ cellGrid Y, ((cellTriples Y c).card : ℝ)
      ≤ ∑ _c ∈ cellGrid Y, (K_max ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16 + ε / 2)) :=
        Finset.sum_le_sum hcell_bd
    _ = ((cellGrid Y).card : ℝ) * (K_max ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16 + ε / 2)) := by
        simp [Finset.sum_const]
    _ ≤ (6 * C_log * (Y : ℝ) ^ (ε / 2)) *
          (K_max ^ ((1 : ℝ) / 10) * (Y : ℝ) ^ ((9 : ℝ) / 16 + ε / 2)) :=
        mul_le_mul_of_nonneg_right hgrid_card (by positivity)
    _ = C * ((Y : ℝ) ^ ((9 : ℝ) / 16 + ε / 2) * (Y : ℝ) ^ (ε / 2)) := by
        dsimp [C]; ring
    _ = C * (Y : ℝ) ^ ((9 : ℝ) / 16 + ε) := by
        rw [← Real.rpow_add hY_pos]
        congr 2; ring

/-- Theorem 1.1 (Endpoint `λ = 1`): `N₁(X) ≪_ε X^{9/16 + ε}` unconditionally for all `ε > 0`, `X ≥ 1`. -/
theorem abc_N_one_bound_9_16 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (N_one X : ℝ) ≤ C * (X : ℝ) ^ ((9 : ℝ) / 16 + ε) :=
  bound_N_one_of_bound_N_star (by positivity) abc_N_star_bound_9_16

/-- Theorem 1.1 (Uniform `0 < λ ≤ 1`):
    `N_λ(X) ≤ N₁(X) ≪_ε X^{9/16 + ε}` unconditionally for all `ε > 0`, `0 < λ ≤ 1`, and `X ≥ 1`. -/
theorem abc_exceptional_set_9_16 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ X : ℕ, 1 ≤ X →
        (N_lam lam X : ℝ) ≤ C * (X : ℝ) ^ ((9 : ℝ) / 16 + ε) := by
  intro ε hε
  obtain ⟨C, hC_pos, hN1⟩ := abc_N_one_bound_9_16 ε hε
  refine ⟨C, hC_pos, fun lam _ hlam1 X hX => ?_⟩
  have hmono : (N_lam lam X : ℝ) ≤ (N_one X : ℝ) := by
    exact_mod_cast N_lam_le_N_one hlam1 X
  exact hmono.trans (hN1 X hX)

end AbcElem916
