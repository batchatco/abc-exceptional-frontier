module

public import AbcElem916.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Purely Combinatorial Additive-Energy Bounds (`AbcElem916.AdditiveEnergy`)

Formalizes Proposition 2.3 (`L442`) directly on finite sets of integers with **zero** exponential
sums or circle integrals:
* `addEnergy_sq_le_mul`: `E[S, T]^2 ≤ E[S, S] * E[T, T]` via difference-representation Cauchy–Schwarz;
* `card_abc_pow_four_le`: all three permutations of `N_cell^4 ≤ |N_k|^2 * E[N_i, N_i] * E[N_j, N_j]`
  via Mathlib's `Finset.card_sq_le_card_mul_addEnergy` and negation invariance of `addEnergy`;
* `pow_add_sub_pow_strictMono`: strict monotonicity of `t ↦ (t + h)^p - t^p` on `t ≥ 1` (`p ≥ 2`);
* `prime_saving_addEnergy`: `E[S, S] ≤ |R| * |S|^2 * (1 + M_div^2)` for any `m = r * x^p` factoring.
-/

@[expose] public section

namespace AbcElem916

open Finset
open scoped Pointwise

/-! ## 1. Cross Additive Energy Cauchy–Schwarz & Asymmetric `(4, 4, 2)` Bound -/

/-- Difference representation count `r_{S - S}(d) = #{(x, y) ∈ S × S : x - y = d}`. -/
def diffRep (S : Finset ℤ) (d : ℤ) : ℕ :=
  ((S ×ˢ S).filter fun xy => xy.1 - xy.2 = d).card

lemma sum_diffRep_mul_eq_addEnergy (S T D : Finset ℤ)
    (hS : S - S ⊆ D) :
    ∑ d ∈ D, diffRep S d * diffRep T d = Finset.addEnergy S T := by
  rw [Finset.addEnergy_eq_card_filter]
  let W := ((S ×ˢ T) ×ˢ (S ×ˢ T)).filter fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2
  have hmaps : (W : Set ((ℤ × ℤ) × (ℤ × ℤ))).MapsTo (fun x => x.1.1 - x.2.1) D := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hx_prod := Finset.mem_product.mp hx'.1
    have hs1 := (Finset.mem_product.mp hx_prod.1).1
    have hs2 := (Finset.mem_product.mp hx_prod.2).1
    exact hS (Finset.sub_mem_sub hs1 hs2)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold diffRep
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p _ => ((p.1.1, p.2.2), (p.1.2, p.2.1))) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨⟨s1, s2⟩, ⟨t2, t1⟩⟩
    simp only [Finset.mem_product, Finset.mem_filter] at hp
    rcases hp with ⟨⟨⟨hs1, hs2⟩, hd1⟩, ⟨⟨ht2, ht1⟩, hd2⟩⟩
    simp only [W, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩, by omega⟩, hd1⟩
  · intro p₁ _ p₂ _ heq
    rcases p₁ with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases p₂ with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    simp only [Prod.mk.injEq] at heq
    ext <;> simp [heq]
  · intro x hx
    rcases x with ⟨⟨s1, t1⟩, ⟨s2, t2⟩⟩
    simp only [W, Finset.mem_filter, Finset.mem_product] at hx
    rcases hx with ⟨⟨⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩, hsum⟩, hd⟩
    refine ⟨((s1, s2), (t2, t1)), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨⟨hs1, hs2⟩, hd⟩, ⟨⟨ht2, ht1⟩, by omega⟩⟩

/-- Cauchy–Schwarz between cross additive energy and self additive energies on `ℤ`. -/
theorem addEnergy_sq_le_mul (S T : Finset ℤ) :
    Finset.addEnergy S T ^ 2 ≤ Finset.addEnergy S S * Finset.addEnergy T T := by
  let D : Finset ℤ := (S - S) ∪ (T - T)
  have hS : S - S ⊆ D := Finset.subset_union_left
  have hT : T - T ⊆ D := Finset.subset_union_right
  have hST := (sum_diffRep_mul_eq_addEnergy S T D hS).symm
  have hSS : ∑ d ∈ D, diffRep S d ^ 2 = Finset.addEnergy S S := by
    simpa [sq] using sum_diffRep_mul_eq_addEnergy S S D hS
  have hTT : ∑ d ∈ D, diffRep T d ^ 2 = Finset.addEnergy T T := by
    simpa [sq] using sum_diffRep_mul_eq_addEnergy T T D hT
  rw [hST, ← hSS, ← hTT]
  exact Finset.sum_mul_sq_le_sq_mul_sq D (diffRep S) (diffRep T)

/-- Negation preserves additive energy: `E[-S, -S] = E[S, S]`. -/
theorem addEnergy_neg (S : Finset ℤ) :
    Finset.addEnergy (-S) (-S) = Finset.addEnergy S S := by
  rw [Finset.addEnergy_eq_card_filter, Finset.addEnergy_eq_card_filter]
  refine Finset.card_bij
    (fun x _ => ((-x.1.1, -x.1.2), (-x.2.1, -x.2.2))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_neg] at hx ⊢
    rcases hx with ⟨⟨⟨⟨y1, hy1, h1⟩, ⟨y2, hy2, h2⟩⟩, ⟨⟨y3, hy3, h3⟩, ⟨y4, hy4, h4⟩⟩⟩, hsum⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by omega⟩
    · exact (by omega : -x.1.1 = y1) ▸ hy1
    · exact (by omega : -x.1.2 = y2) ▸ hy2
    · exact (by omega : -x.2.1 = y3) ▸ hy3
    · exact (by omega : -x.2.2 = y4) ▸ hy4
  · intro x₁ _ x₂ _ heq
    rcases x₁ with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    rcases x₂ with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
    simp only [Prod.mk.injEq, neg_inj] at heq
    ext <;> simp [heq]
  · intro y hy
    rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hy
    rcases hy with ⟨⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩, hsum⟩
    refine ⟨((-y1, -y2), (-y3, -y4)), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨Finset.mem_neg.mpr ⟨y1, hy1, rfl⟩, Finset.mem_neg.mpr ⟨y2, hy2, rfl⟩⟩,
      ⟨Finset.mem_neg.mpr ⟨y3, hy3, rfl⟩, Finset.mem_neg.mpr ⟨y4, hy4, rfl⟩⟩⟩, by omega⟩

/-- General discrete `(4, 4, 2)` bound for `{(x, y) ∈ A × B : x + y ∈ C}`. -/
theorem card_sum_in_pow_four_le (A B C : Finset ℤ) :
    ((A ×ˢ B).filter fun xy => xy.1 + xy.2 ∈ C).card ^ 4 ≤
      C.card ^ 2 * Finset.addEnergy A A * Finset.addEnergy B B := by
  have h1 := Finset.card_sq_le_card_mul_addEnergy A B C
  have h2 := addEnergy_sq_le_mul A B
  calc ((A ×ˢ B).filter fun xy => xy.1 + xy.2 ∈ C).card ^ 4
      = (((A ×ˢ B).filter fun xy => xy.1 + xy.2 ∈ C).card ^ 2) ^ 2 := by ring
    _ ≤ (C.card * Finset.addEnergy A B) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = C.card ^ 2 * Finset.addEnergy A B ^ 2 := by ring
    _ ≤ C.card ^ 2 * (Finset.addEnergy A A * Finset.addEnergy B B) :=
        Nat.mul_le_mul_left _ h2
    _ = C.card ^ 2 * Finset.addEnergy A A * Finset.addEnergy B B := by ring

/-- Proposition 2.3(ii): All three asymmetric `(4,4,2)` additive-energy bounds on any finite
    set `T` of integer triples satisfying `a + b = c`. -/
theorem card_abc_pow_four_le (T : Finset (ℕ × ℕ × ℕ))
    (habc : ∀ t ∈ T, t.1 + t.2.1 = t.2.2) :
    let Na : Finset ℤ := T.image fun t => (t.1 : ℤ)
    let Nb : Finset ℤ := T.image fun t => (t.2.1 : ℤ)
    let Nc : Finset ℤ := T.image fun t => (t.2.2 : ℤ)
    (T.card ^ 4 ≤ Nc.card ^ 2 * Finset.addEnergy Na Na * Finset.addEnergy Nb Nb) ∧
    (T.card ^ 4 ≤ Nb.card ^ 2 * Finset.addEnergy Na Na * Finset.addEnergy Nc Nc) ∧
    (T.card ^ 4 ≤ Na.card ^ 2 * Finset.addEnergy Nb Nb * Finset.addEnergy Nc Nc) := by
  intro Na Nb Nc
  refine ⟨?_, ?_, ?_⟩
  · -- (a, b, c): a + b = c
    have hinj : T.card ≤ ((Na ×ˢ Nb).filter fun xy => xy.1 + xy.2 ∈ Nc).card := by
      refine Finset.card_le_card_of_injOn (fun t => ((t.1 : ℤ), (t.2.1 : ℤ))) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩, ?_⟩
        have heq : (t.1 : ℤ) + (t.2.1 : ℤ) = (t.2.2 : ℤ) := by exact_mod_cast habc t ht
        rw [heq]
        exact Finset.mem_image_of_mem _ ht
      · intro t₁ ht₁ t₂ ht₂ h
        rcases t₁ with ⟨a1, b1, c1⟩
        rcases t₂ with ⟨a2, b2, c2⟩
        have hc1 := habc (a1, b1, c1) ht₁
        have hc2 := habc (a2, b2, c2) ht₂
        simp only [Prod.mk.injEq, Nat.cast_inj] at h hc1 hc2
        ext <;> dsimp <;> omega
    exact (Nat.pow_le_pow_left hinj 4).trans (card_sum_in_pow_four_le Na Nb Nc)
  · -- (a, c, b): c + (-a) = b
    have hinj : T.card ≤ ((Nc ×ˢ (-Na)).filter fun xy => xy.1 + xy.2 ∈ Nb).card := by
      refine Finset.card_le_card_of_injOn (fun t => ((t.2.2 : ℤ), -(t.1 : ℤ))) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨Finset.mem_image_of_mem _ ht,
          Finset.mem_neg.mpr ⟨(t.1 : ℤ), Finset.mem_image_of_mem _ ht, rfl⟩⟩, ?_⟩
        have heq : (t.2.2 : ℤ) + -(t.1 : ℤ) = (t.2.1 : ℤ) := by
          have := habc t ht; omega
        rw [heq]
        exact Finset.mem_image_of_mem _ ht
      · intro t₁ ht₁ t₂ ht₂ h
        rcases t₁ with ⟨a1, b1, c1⟩
        rcases t₂ with ⟨a2, b2, c2⟩
        have hc1 := habc (a1, b1, c1) ht₁
        have hc2 := habc (a2, b2, c2) ht₂
        simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h hc1 hc2
        ext <;> dsimp <;> omega
    have h4 := (Nat.pow_le_pow_left hinj 4).trans (card_sum_in_pow_four_le Nc (-Na) Nb)
    rw [addEnergy_neg] at h4
    calc T.card ^ 4 ≤ Nb.card ^ 2 * Finset.addEnergy Nc Nc * Finset.addEnergy Na Na := h4
      _ = Nb.card ^ 2 * Finset.addEnergy Na Na * Finset.addEnergy Nc Nc := by ring
  · -- (b, c, a): c + (-b) = a
    have hinj : T.card ≤ ((Nc ×ˢ (-Nb)).filter fun xy => xy.1 + xy.2 ∈ Na).card := by
      refine Finset.card_le_card_of_injOn (fun t => ((t.2.2 : ℤ), -(t.2.1 : ℤ))) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨Finset.mem_image_of_mem _ ht,
          Finset.mem_neg.mpr ⟨(t.2.1 : ℤ), Finset.mem_image_of_mem _ ht, rfl⟩⟩, ?_⟩
        have heq : (t.2.2 : ℤ) + -(t.2.1 : ℤ) = (t.1 : ℤ) := by
          have := habc t ht; omega
        rw [heq]
        exact Finset.mem_image_of_mem _ ht
      · intro t₁ ht₁ t₂ ht₂ h
        rcases t₁ with ⟨a1, b1, c1⟩
        rcases t₂ with ⟨a2, b2, c2⟩
        have hc1 := habc (a1, b1, c1) ht₁
        have hc2 := habc (a2, b2, c2) ht₂
        simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h hc1 hc2
        ext <;> dsimp <;> omega
    have h4 := (Nat.pow_le_pow_left hinj 4).trans (card_sum_in_pow_four_le Nc (-Nb) Na)
    rw [addEnergy_neg] at h4
    calc T.card ^ 4 ≤ Na.card ^ 2 * Finset.addEnergy Nc Nc * Finset.addEnergy Nb Nb := h4
      _ = Na.card ^ 2 * Finset.addEnergy Nb Nb * Finset.addEnergy Nc Nc := by ring

/-! ## 2. Strict Monotonicity of `(t + h)^p - t^p` and Prime-Saving Energy Bound -/

/-- Strict monotonicity of `t ↦ (t + h)^p - t^p` on positive integers for `h ≥ 1, p ≥ 2`. -/
lemma pow_add_sub_pow_strictMono {p h t₁ t₂ : ℕ}
    (hp : 2 ≤ p) (hh : 1 ≤ h) (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂) :
    ((t₁ + h : ℤ) ^ p - (t₁ : ℤ) ^ p) < ((t₂ + h : ℤ) ^ p - (t₂ : ℤ) ^ p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction d with
  | zero =>
    norm_num
    have hh' : (0 : ℤ) < (h : ℤ) := by omega
    have ht' : (t₁ : ℤ) < (t₂ : ℤ) := by omega
    nlinarith
  | succ k ih =>
    have hp' : 2 ≤ 2 + k := by omega
    have hprev := ih hp'
    have hnonneg : 0 ≤ (t₁ + h : ℤ) ^ (2 + k) - (t₁ : ℤ) ^ (2 + k) := by
      have : (t₁ : ℤ) ^ (2 + k) ≤ (t₁ + h : ℤ) ^ (2 + k) :=
        pow_le_pow_left₀ (by omega) (by omega) _
      linarith
    have hpow_lt : (t₁ : ℤ) ^ (2 + k) < (t₂ : ℤ) ^ (2 + k) := by
      exact_mod_cast Nat.pow_lt_pow_left hlt (by omega)
    have hid1 : (t₁ + h : ℤ) ^ (2 + (k + 1)) - (t₁ : ℤ) ^ (2 + (k + 1)) =
        (t₁ + h : ℤ) * ((t₁ + h : ℤ) ^ (2 + k) - (t₁ : ℤ) ^ (2 + k)) +
        (h : ℤ) * (t₁ : ℤ) ^ (2 + k) := by
      have : 2 + (k + 1) = (2 + k) + 1 := by omega
      rw [this, pow_succ, pow_succ]
      ring
    have hid2 : (t₂ + h : ℤ) ^ (2 + (k + 1)) - (t₂ : ℤ) ^ (2 + (k + 1)) =
        (t₂ + h : ℤ) * ((t₂ + h : ℤ) ^ (2 + k) - (t₂ : ℤ) ^ (2 + k)) +
        (h : ℤ) * (t₂ : ℤ) ^ (2 + k) := by
      have : 2 + (k + 1) = (2 + k) + 1 := by omega
      rw [this, pow_succ, pow_succ]
      ring
    rw [hid1, hid2]
    have hmul1 : (t₁ + h : ℤ) * ((t₁ + h : ℤ) ^ (2 + k) - (t₁ : ℤ) ^ (2 + k)) <
        (t₂ + h : ℤ) * ((t₂ + h : ℤ) ^ (2 + k) - (t₂ : ℤ) ^ (2 + k)) := by
      have ha : (t₁ + h : ℤ) ≤ (t₂ + h : ℤ) := by omega
      have hb : (0 : ℤ) < (t₂ + h : ℤ) := by omega
      calc (t₁ + h : ℤ) * ((t₁ + h : ℤ) ^ (2 + k) - (t₁ : ℤ) ^ (2 + k))
          ≤ (t₂ + h : ℤ) * ((t₁ + h : ℤ) ^ (2 + k) - (t₁ : ℤ) ^ (2 + k)) :=
            mul_le_mul_of_nonneg_right ha hnonneg
        _ < (t₂ + h : ℤ) * ((t₂ + h : ℤ) ^ (2 + k) - (t₂ : ℤ) ^ (2 + k)) :=
            mul_lt_mul_of_pos_left hprev hb
    have hmul2 : (h : ℤ) * (t₁ : ℤ) ^ (2 + k) < (h : ℤ) * (t₂ : ℤ) ^ (2 + k) :=
      mul_lt_mul_of_pos_left hpow_lt (by omega)
    linarith

/-- Uniqueness of `(x₁, x₂)` given `x₁ ≠ x₂`, `|x₁ - x₂| = h ≥ 1`, and `x₁^p - x₂^p = q`. -/
lemma eq_of_pow_sub_pow_eq {p : ℕ} (hp : 2 ≤ p) {x₁ x₂ y₁ y₂ : ℕ}
    (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂)
    (hne_x : x₁ ≠ x₂) (hne_y : y₁ ≠ y₂)
    (habs : (x₁ : ℤ).natAbs - (x₂ : ℤ).natAbs = 0 → True)
    (hh : ((x₁ : ℤ) - (x₂ : ℤ)).natAbs = ((y₁ : ℤ) - (y₂ : ℤ)).natAbs)
    (hpow : (x₁ : ℤ) ^ p - (x₂ : ℤ) ^ p = (y₁ : ℤ) ^ p - (y₂ : ℤ) ^ p) :
    x₁ = y₁ ∧ x₂ = y₂ := by
  let _ := habs
  let h := ((x₁ : ℤ) - (x₂ : ℤ)).natAbs
  have hh_pos : 1 ≤ h := by
    have : (x₁ : ℤ) - (x₂ : ℤ) ≠ 0 := by omega
    exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr this)
  rcases lt_or_gt_of_ne hne_x with hx_lt | hx_gt
  · -- x₁ < x₂, so x₁^p - x₂^p < 0, forcing y₁ < y₂
    have hx_neg : (x₁ : ℤ) ^ p - (x₂ : ℤ) ^ p < 0 := by
      have : (x₁ : ℤ) ^ p < (x₂ : ℤ) ^ p := by exact_mod_cast Nat.pow_lt_pow_left hx_lt (by omega)
      linarith
    have hy_lt : y₁ < y₂ := by
      rcases lt_or_gt_of_ne hne_y with hlt | hgt
      · exact hlt
      · exfalso
        have : (y₂ : ℤ) ^ p < (y₁ : ℤ) ^ p := by exact_mod_cast Nat.pow_lt_pow_left hgt (by omega)
        linarith
    have hx2_eq : x₂ = x₁ + h := by simp [h]; omega
    have hy2_eq : y₂ = y₁ + h := by
      have : h = ((y₁ : ℤ) - (y₂ : ℤ)).natAbs := hh
      rw [this]; omega
    have heq_pos : (x₁ + h : ℤ) ^ p - (x₁ : ℤ) ^ p = (y₁ + h : ℤ) ^ p - (y₁ : ℤ) ^ p := by
      have h1 : (x₂ : ℤ) = (x₁ + h : ℤ) := by exact_mod_cast hx2_eq
      have h2 : (y₂ : ℤ) = (y₁ + h : ℤ) := by exact_mod_cast hy2_eq
      rw [h1, h2] at hpow
      linarith
    have hx1_eq_y1 : x₁ = y₁ := by
      rcases lt_trichotomy x₁ y₁ with hlt | heq | hgt
      · exfalso
        exact (pow_add_sub_pow_strictMono hp hh_pos hx₁ hlt).ne heq_pos
      · exact heq
      · exfalso
        exact (pow_add_sub_pow_strictMono hp hh_pos hy₁ hgt).ne heq_pos.symm
    exact ⟨hx1_eq_y1, by omega⟩
  · -- x₂ < x₁, forcing y₂ < y₁
    have hx_pos : 0 < (x₁ : ℤ) ^ p - (x₂ : ℤ) ^ p := by
      have : (x₂ : ℤ) ^ p < (x₁ : ℤ) ^ p := by exact_mod_cast Nat.pow_lt_pow_left hx_gt (by omega)
      linarith
    have hy_gt : y₂ < y₁ := by
      rcases lt_or_gt_of_ne hne_y with hlt | hgt
      · exfalso
        have : (y₁ : ℤ) ^ p < (y₂ : ℤ) ^ p := by exact_mod_cast Nat.pow_lt_pow_left hlt (by omega)
        linarith
      · exact hgt
    have hx1_eq : x₁ = x₂ + h := by simp [h]; omega
    have hy1_eq : y₁ = y₂ + h := by
      have : h = ((y₁ : ℤ) - (y₂ : ℤ)).natAbs := hh
      rw [this]; omega
    have heq_pos : (x₂ + h : ℤ) ^ p - (x₂ : ℤ) ^ p = (y₂ + h : ℤ) ^ p - (y₂ : ℤ) ^ p := by
      have h1 : (x₁ : ℤ) = (x₂ + h : ℤ) := by exact_mod_cast hx1_eq
      have h2 : (y₁ : ℤ) = (y₂ + h : ℤ) := by exact_mod_cast hy1_eq
      rw [h1, h2] at hpow
      linarith
    have hx2_eq_y2 : x₂ = y₂ := by
      rcases lt_trichotomy x₂ y₂ with hlt | heq | hgt
      · exfalso
        exact (pow_add_sub_pow_strictMono hp hh_pos hx₂ hlt).ne heq_pos
      · exact heq
      · exfalso
        exact (pow_add_sub_pow_strictMono hp hh_pos hy₂ hgt).ne heq_pos.symm
    exact ⟨by omega, hx2_eq_y2⟩

/-- Proposition 2.3(i): Combinatorial prime-saving additive-energy inequality
    `E[S_ℤ, S_ℤ] ≤ |R| * |S|^2 * (1 + M_div^2)` for any decomposition `m = r * x^p` (`p ≥ 2`). -/
theorem prime_saving_addEnergy (S : Finset ℕ) {Y p : ℕ} (hp : 2 ≤ p)
    (hSY : ∀ m ∈ S, 1 ≤ m ∧ m ≤ Y)
    (decomp : ℕ → ℕ × ℕ)
    (hdecomp : ∀ m ∈ S, (decomp m).1 * (decomp m).2 ^ p = m ∧ 1 ≤ (decomp m).1 ∧ 1 ≤ (decomp m).2)
    {M_div : ℕ} (hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ Y → d.divisors.card ≤ M_div) :
    let R := S.image fun m => (decomp m).1
    let S_int : Finset ℤ := S.image Nat.cast
    Finset.addEnergy S_int S_int ≤ R.card * S.card ^ 2 * (1 + M_div ^ 2) := by
  classical
  intro R S_int
  let Sums : Finset ℤ := S_int + S_int
  -- Fiber count `g r s = #{(m, m') ∈ S × S : (decomp m).1 = r ∧ m + m' = s}`
  let g (r : ℕ) (s : ℤ) : ℕ :=
    ((S ×ˢ S).filter fun mm => (decomp mm.1).1 = r ∧ (mm.1 : ℤ) + (mm.2 : ℤ) = s).card
  have hsum_g : ∀ s ∈ Sums,
      ((S_int ×ˢ S_int).filter fun xy => xy.1 + xy.2 = s).card = ∑ r ∈ R, g r s := by
    intro s _
    have hbij : ((S_int ×ˢ S_int).filter fun xy => xy.1 + xy.2 = s).card =
        ((S ×ˢ S).filter fun mm => (mm.1 : ℤ) + (mm.2 : ℤ) = s).card := by
      refine Finset.card_bij (fun xy _ => (xy.1.toNat, xy.2.toNat)) ?_ ?_ ?_
      · intro xy hxy
        simp only [S_int, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hxy ⊢
        rcases hxy with ⟨⟨⟨m1, hm1, hm1_eq⟩, ⟨m2, hm2, hm2_eq⟩⟩, hsum⟩
        rw [← hm1_eq, ← hm2_eq] at hsum ⊢
        simpa using ⟨⟨hm1, hm2⟩, hsum⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [S_int, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hx₁ hx₂
        rcases hx₁ with ⟨⟨⟨m1, _, hm1_eq⟩, ⟨m2, _, hm2_eq⟩⟩, _⟩
        rcases hx₂ with ⟨⟨⟨n1, _, hn1_eq⟩, ⟨n2, _, hn2_eq⟩⟩, _⟩
        rw [← hm1_eq, ← hm2_eq, ← hn1_eq, ← hn2_eq] at heq
        simp only [Int.toNat_natCast, Prod.mk.injEq] at heq
        ext <;> [rw [← hm1_eq, ← hn1_eq, heq.1]; rw [← hm2_eq, ← hn2_eq, heq.2]]
      · intro mm hmm
        simp only [Finset.mem_filter, Finset.mem_product] at hmm
        refine ⟨((mm.1 : ℤ), (mm.2 : ℤ)), ?_, by simp⟩
        simp only [S_int, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨⟨⟨mm.1, hmm.1.1, rfl⟩, ⟨mm.2, hmm.1.2, rfl⟩⟩, hmm.2⟩
    rw [hbij]
    let Fs := (S ×ˢ S).filter fun mm => (mm.1 : ℤ) + (mm.2 : ℤ) = s
    have hmaps : (Fs : Set (ℕ × ℕ)).MapsTo (fun mm => (decomp mm.1).1) R := by
      intro mm hmm
      have hm1 := (Finset.mem_product.mp (Finset.mem_filter.mp hmm).1).1
      exact Finset.mem_image_of_mem _ hm1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold g
    congr 1
    ext mm
    simp only [Fs, Finset.mem_filter]
    tauto
  -- Cauchy-Schwarz over `r ∈ R` for each `s ∈ Sums`
  have hcs_energy : Finset.addEnergy S_int S_int ≤
      R.card * ∑ r ∈ R, ∑ s ∈ Sums, g r s ^ 2 := by
    rw [Finset.addEnergy_eq_sum_sq']
    have hstep : ∀ s ∈ Sums,
        ((S_int ×ˢ S_int).filter fun xy => xy.1 + xy.2 = s).card ^ 2 ≤
          R.card * ∑ r ∈ R, g r s ^ 2 := by
      intro s hs
      rw [hsum_g s hs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℕ)) (fun r => g r s)
      simpa [Finset.sum_const] using hcs
    calc ∑ s ∈ Sums, ((S_int ×ˢ S_int).filter fun xy => xy.1 + xy.2 = s).card ^ 2
        ≤ ∑ s ∈ Sums, R.card * ∑ r ∈ R, g r s ^ 2 := Finset.sum_le_sum hstep
      _ = R.card * ∑ s ∈ Sums, ∑ r ∈ R, g r s ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = R.card * ∑ r ∈ R, ∑ s ∈ Sums, g r s ^ 2 := by rw [Finset.sum_comm]
  -- Identify `∑_{r ∈ R} ∑_{s ∈ Sums} g r s ^ 2` with quadruples `(m₁, m₁', m₂, m₂')` sharing `r`
  let Qset := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q =>
    (decomp q.1.1).1 = (decomp q.2.1).1 ∧
    (q.1.1 : ℤ) + (q.1.2 : ℤ) = (q.2.1 : ℤ) + (q.2.2 : ℤ)
  have hquad_eq : (∑ r ∈ R, ∑ s ∈ Sums, g r s ^ 2) = Qset.card := by
    have h_inner : ∀ r ∈ R, ∑ s ∈ Sums, g r s ^ 2 =
        (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q =>
          (decomp q.1.1).1 = r ∧ (decomp q.2.1).1 = r ∧
          (q.1.1 : ℤ) + (q.1.2 : ℤ) = (q.2.1 : ℤ) + (q.2.2 : ℤ)).card := by
      intro r _
      let Kr := (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q =>
        (decomp q.1.1).1 = r ∧ (decomp q.2.1).1 = r ∧
        (q.1.1 : ℤ) + (q.1.2 : ℤ) = (q.2.1 : ℤ) + (q.2.2 : ℤ))
      have hmaps : (Kr : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo
          (fun q => (q.1.1 : ℤ) + (q.1.2 : ℤ)) Sums := by
        intro q hq
        have hq' := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        have h1 := Finset.mem_product.mp hq'.1
        exact Finset.add_mem_add (Finset.mem_image_of_mem _ h1.1) (Finset.mem_image_of_mem _ h1.2)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sq, ← Finset.card_product]
      refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Kr] at hp ⊢
        rcases hp with ⟨⟨h1, hr1, hs1⟩, ⟨h2, hr2, hs2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hr1, hr2, by omega⟩, hs1⟩
      · intro q hq
        simp only [Kr, Finset.mem_filter, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨⟨h1, h2⟩, hr1, hr2, hsum⟩, hs1⟩
        exact ⟨q, ⟨⟨h1, hr1, hs1⟩, ⟨h2, hr2, by omega⟩⟩, rfl⟩
    rw [Finset.sum_congr rfl h_inner]
    have hmaps_Q : (Qset : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo (fun q => (decomp q.1.1).1) R := by
      intro q hq
      have h1 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
      exact Finset.mem_image_of_mem _ h1
    rw [Finset.card_eq_sum_card_fiberwise hmaps_Q]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ext q
    simp only [Qset, Finset.mem_filter]
    exact ⟨fun ⟨h1, hr1, hr2, hs⟩ => ⟨⟨h1, hr1.trans hr2.symm, hs⟩, hr1⟩,
      fun ⟨⟨h1, hreq, hs⟩, hr1⟩ => ⟨h1, hr1, hreq.symm.trans hr1, hs⟩⟩
  -- Split `Qset` into diagonal (`q.1.1 = q.2.1`) and off-diagonal (`q.1.1 ≠ q.2.1`)
  let Qdiag := Qset.filter fun q => q.1.1 = q.2.1
  let Qoff := Qset.filter fun q => q.1.1 ≠ q.2.1
  have hQ_split : Qset.card = Qdiag.card + Qoff.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext q
      simp only [Finset.mem_union, Qdiag, Qoff, Finset.mem_filter]
      exact ⟨fun h => if heq : q.1.1 = q.2.1 then Or.inl ⟨h, heq⟩ else Or.inr ⟨h, heq⟩,
        fun h => h.elim And.left And.left⟩
    · rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Diagonal count `≤ S.card ^ 2`
  have hdiag_le : Qdiag.card ≤ S.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2)) ?_ ?_
    · intro q hq
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
    · intro q₁ hq₁ q₂ hq₂ heq
      rcases q₁ with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
      rcases q₂ with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      simp only [Qdiag, Qset, Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hq₁ hq₂ heq
      ext <;> dsimp <;> omega
  -- Off-diagonal count: group by `(m₁', m₂') = (q.1.2, q.2.2)` (`< S.card ^ 2` pairs)
  have hoff_le : Qoff.card ≤ S.card ^ 2 * M_div ^ 2 := by
    let SS : Finset (ℕ × ℕ) := S ×ˢ S
    have hmaps_off : (Qoff : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo
        (fun q => (q.1.2, q.2.2)) SS := by
      intro q hq
      have hprod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hprod.1).2, (Finset.mem_product.mp hprod.2).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps_off]
    have hfiber_le : ∀ mm ∈ SS,
        (Qoff.filter fun q => (q.1.2, q.2.2) = mm).card ≤ M_div ^ 2 := by
      intro mm hmm
      rcases mm with ⟨m1', m2'⟩
      by_cases hmeq : m1' = m2'
      · -- If m1' = m2', then q.1.1 = q.2.1, contradicting Qoff!
        have hemp : (Qoff.filter fun q => (q.1.2, q.2.2) = (m1', m2')) = ∅ := by
          ext q
          simp only [Finset.notMem_empty, iff_false, Qoff, Qset, Finset.mem_filter, Prod.mk.injEq]
          rintro ⟨⟨⟨_, _, hsum⟩, hne⟩, hm1_eq, hm2_eq⟩
          rw [hm1_eq, hm2_eq, hmeq] at hsum
          omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · -- m1' ≠ m2': w := |m2' - m1'| ∈ [1, Y]
        let w : ℕ := ((m2' : ℤ) - (m1' : ℤ)).natAbs
        have hm1_S := (Finset.mem_product.mp hmm).1
        have hm2_S := (Finset.mem_product.mp hmm).2
        have hb1 := hSY m1' hm1_S
        have hb2 := hSY m2' hm2_S
        have hw1 : 1 ≤ w := by
          have : (m2' : ℤ) - (m1' : ℤ) ≠ 0 := by omega
          exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr this)
        have hwY : w ≤ Y := by simp [w]; omega
        -- Inject the fiber into `w.divisors.biUnion (fun r => (w / r).divisors.image (fun h => (r, h)))`
        let Target : Finset (ℕ × ℕ) :=
          w.divisors.biUnion fun r => (w / r).divisors.image fun h => (r, h)
        have hTarget_card : Target.card ≤ M_div ^ 2 := by
          calc Target.card
              ≤ ∑ r ∈ w.divisors, ((w / r).divisors.image fun h => (r, h)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ r ∈ w.divisors, M_div := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hr_dvd := (Nat.mem_divisors.mp hr).1
                have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hw1
                have hwr1 : 1 ≤ w / r := Nat.div_pos (Nat.le_of_dvd hw1 hr_dvd) hr_pos
                have hwrY : w / r ≤ Y := (Nat.div_le_self w r).trans hwY
                exact Finset.card_image_le.trans (hdiv (w / r) hwr1 hwrY)
            _ = w.divisors.card * M_div := by simp [Finset.sum_const]
            _ ≤ M_div * M_div := Nat.mul_le_mul_right M_div (hdiv w hw1 hwY)
            _ = M_div ^ 2 := (sq M_div).symm
        refine (Finset.card_le_card_of_injOn
          (fun q => ((decomp q.1.1).1,
            (((decomp q.1.1).2 : ℤ) - ((decomp q.2.1).2 : ℤ)).natAbs)) ?_ ?_).trans hTarget_card
        · -- MapsTo Target
          intro q hq
          simp only [Finset.mem_coe, Finset.mem_filter, Qoff, Qset, Prod.mk.injEq] at hq
          rcases hq with ⟨⟨⟨hq_prod, hr_eq, hsum⟩, hne_m⟩, rfl, rfl⟩
          have hm1 := (Finset.mem_product.mp (Finset.mem_product.mp hq_prod).1).1
          have hm2 := (Finset.mem_product.mp (Finset.mem_product.mp hq_prod).2).1
          have hd1 := hdecomp q.1.1 hm1
          have hd2 := hdecomp q.2.1 hm2
          let r := (decomp q.1.1).1
          let x1 := (decomp q.1.1).2
          let x2 := (decomp q.2.1).2
          have hne_x : x1 ≠ x2 := by
            intro hx
            dsimp only [x1, x2] at hx
            apply hne_m
            rw [← hd1.1, ← hd2.1, hr_eq, hx]
          have hdiff_eq : (r : ℤ) * ((x1 : ℤ) ^ p - (x2 : ℤ) ^ p) = (q.2.2 : ℤ) - (q.1.2 : ℤ) := by
            have e1 : (q.1.1 : ℤ) = (r : ℤ) * (x1 : ℤ) ^ p := by exact_mod_cast hd1.1.symm
            have e2 : (q.2.1 : ℤ) = (r : ℤ) * (x2 : ℤ) ^ p := by
              have := hd2.1.symm; rw [← hr_eq] at this; exact_mod_cast this
            linarith
          have habs_eq : r * ((x1 : ℤ) ^ p - (x2 : ℤ) ^ p).natAbs = w := by
            have := congrArg Int.natAbs hdiff_eq
            simpa [Int.natAbs_mul, w] using this
          have hr_dvd_w : r ∣ w := ⟨((x1 : ℤ) ^ p - (x2 : ℤ) ^ p).natAbs, habs_eq.symm⟩
          have hsub_dvd : ((x1 : ℤ) - (x2 : ℤ)) ∣ ((x1 : ℤ) ^ p - (x2 : ℤ) ^ p) :=
            sub_dvd_pow_sub_pow (x1 : ℤ) (x2 : ℤ) p
          have hnat_dvd : ((x1 : ℤ) - (x2 : ℤ)).natAbs ∣ ((x1 : ℤ) ^ p - (x2 : ℤ) ^ p).natAbs :=
            Int.natAbs_dvd_natAbs.mpr hsub_dvd
          have hquot_eq : w / r = ((x1 : ℤ) ^ p - (x2 : ℤ) ^ p).natAbs := by
            rw [← habs_eq, Nat.mul_div_right _ hd1.2.1]
          simp only [Target, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Nat.mem_divisors]
          refine ⟨r, ⟨hr_dvd_w, by omega⟩, ((x1 : ℤ) - (x2 : ℤ)).natAbs,
            ⟨⟨hquot_eq ▸ hnat_dvd, ?_⟩, rfl⟩⟩
          rw [hquot_eq]
          have : (x1 : ℤ) ^ p - (x2 : ℤ) ^ p ≠ 0 := by
            rcases lt_or_gt_of_ne hne_x with hlt | hgt
            · have : (x1 : ℤ) ^ p < (x2 : ℤ) ^ p := by exact_mod_cast Nat.pow_lt_pow_left hlt (by omega)
              omega
            · have : (x2 : ℤ) ^ p < (x1 : ℤ) ^ p := by exact_mod_cast Nat.pow_lt_pow_left hgt (by omega)
              omega
          exact Int.natAbs_ne_zero.mpr this
        · -- InjOn
          intro q₁ hq₁ q₂ hq₂ himg
          simp only [Finset.mem_coe, Finset.mem_filter, Qoff, Qset, Prod.mk.injEq] at hq₁ hq₂ himg
          rcases hq₁ with ⟨⟨⟨hp₁, hr₁, hs₁⟩, hne₁⟩, hm1_1, hm2_1⟩
          rcases hq₂ with ⟨⟨⟨hp₂, hr₂, hs₂⟩, hne₂⟩, hm1_2, hm2_2⟩
          have hd1_1 := hdecomp q₁.1.1 (Finset.mem_product.mp (Finset.mem_product.mp hp₁).1).1
          have hd1_2 := hdecomp q₁.2.1 (Finset.mem_product.mp (Finset.mem_product.mp hp₁).2).1
          have hd2_1 := hdecomp q₂.1.1 (Finset.mem_product.mp (Finset.mem_product.mp hp₂).1).1
          have hd2_2 := hdecomp q₂.2.1 (Finset.mem_product.mp (Finset.mem_product.mp hp₂).2).1
          let r := (decomp q₁.1.1).1
          have hr_same : (decomp q₂.1.1).1 = r := himg.1.symm
          have hne_x1 : (decomp q₁.1.1).2 ≠ (decomp q₁.2.1).2 := by
            intro h; exact hne₁ (by rw [← hd1_1.1, ← hd1_2.1, hr₁, h])
          have hne_x2 : (decomp q₂.1.1).2 ≠ (decomp q₂.2.1).2 := by
            intro h; exact hne₂ (by rw [← hd2_1.1, ← hd2_2.1, hr₂, h])
          have hdiff1 : (r : ℤ) * (((decomp q₁.1.1).2 : ℤ) ^ p - ((decomp q₁.2.1).2 : ℤ) ^ p) =
              (m2' : ℤ) - (m1' : ℤ) := by
            have e1 : (q₁.1.1 : ℤ) = (r : ℤ) * ((decomp q₁.1.1).2 : ℤ) ^ p := by exact_mod_cast hd1_1.1.symm
            have e2 : (q₁.2.1 : ℤ) = (r : ℤ) * ((decomp q₁.2.1).2 : ℤ) ^ p := by
              have := hd1_2.1.symm; rw [← hr₁] at this; exact_mod_cast this
            subst hm1_1 hm2_1; linarith
          have hdiff2 : (r : ℤ) * (((decomp q₂.1.1).2 : ℤ) ^ p - ((decomp q₂.2.1).2 : ℤ) ^ p) =
              (m2' : ℤ) - (m1' : ℤ) := by
            have e1 : (q₂.1.1 : ℤ) = (r : ℤ) * ((decomp q₂.1.1).2 : ℤ) ^ p := by
              have := hd2_1.1.symm; rw [hr_same] at this; exact_mod_cast this
            have e2 : (q₂.2.1 : ℤ) = (r : ℤ) * ((decomp q₂.2.1).2 : ℤ) ^ p := by
              have := hd2_2.1.symm; rw [← hr₂, hr_same] at this; exact_mod_cast this
            subst hm1_2 hm2_2; linarith
          have hpow_eq : (((decomp q₁.1.1).2 : ℤ) ^ p - ((decomp q₁.2.1).2 : ℤ) ^ p) =
              (((decomp q₂.1.1).2 : ℤ) ^ p - ((decomp q₂.2.1).2 : ℤ) ^ p) :=
            mul_left_cancel₀ (by have := hd1_1.2.1; omega : (r : ℤ) ≠ 0) (hdiff1.trans hdiff2.symm)
          obtain ⟨hx1_eq, hx2_eq⟩ := eq_of_pow_sub_pow_eq hp
            hd1_1.2.2 hd1_2.2.2 hd2_1.2.2 hd2_2.2.2 hne_x1 hne_x2 (fun _ => trivial) himg.2 hpow_eq
          have hq11 : q₁.1.1 = q₂.1.1 := by
            rw [← hd1_1.1, ← hd2_1.1, hr_same, hx1_eq]
          have hq21 : q₁.2.1 = q₂.2.1 := by
            rw [← hd1_2.1, ← hd2_2.1, ← hr₁, ← hr₂, hr_same, hx2_eq]
          rcases q₁ with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
          rcases q₂ with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
          ext <;> simp_all
    calc ∑ mm ∈ SS, (Qoff.filter fun q => (q.1.2, q.2.2) = mm).card
        ≤ ∑ _mm ∈ SS, M_div ^ 2 := Finset.sum_le_sum hfiber_le
      _ = S.card ^ 2 * M_div ^ 2 := by simp [SS, Finset.sum_const, Finset.card_product, sq]
  calc Finset.addEnergy S_int S_int
      ≤ R.card * ∑ r ∈ R, ∑ s ∈ Sums, g r s ^ 2 := hcs_energy
    _ = R.card * Qset.card := by rw [hquad_eq]
    _ = R.card * (Qdiag.card + Qoff.card) := by rw [hQ_split]
    _ ≤ R.card * (S.card ^ 2 + S.card ^ 2 * M_div ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hdiag_le hoff_le)
    _ = R.card * S.card ^ 2 * (1 + M_div ^ 2) := by ring

end AbcElem916
