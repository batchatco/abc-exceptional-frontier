module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.WLOG

/-!
# Core Definitions, Dyadic Reduction, and Subpolynomial Arithmetic Bounds (`AbcElem916.Basic`)

Defines the squarefree radical `rad`, coprime `abc` triples `IsAbcTriple`, the exceptional-set
counts `N_lam` and `N_one`, and the dyadic shell count `N_star`, and proves:
* `N_lam_le_N_one`: monotonicity `N_λ(X) ≤ N₁(X)` for `0 < λ ≤ 1`;
* `N_one_le_two_mul_sum_N_star` & `bound_N_one_of_bound_N_star`: Lemma 2.1 (dyadic reduction);
* `pow_omega_le_rpow`: `B ^ ω(Q) ≪_{B,η} Q^η`;
* `card_divisors_le_rpow`: `τ(n) ≪_η n^η`;
* `card_fixed_rad_le_rpow`: Lemma 2.2 (`#{n ≤ X : rad(n) = R} ≪_η X^η`, uniformly in `R`).
-/

@[expose] public section

namespace AbcElem916

open Finset

/-! ## 1. Squarefree radical `rad` -/

/-- The squarefree kernel (radical) `rad(n) = ∏_{p ∣ n} p` of a natural number `n`. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

@[simp]
lemma rad_zero : rad 0 = 1 := by
  simp [rad]

@[simp]
lemma rad_one : rad 1 = 1 := by
  simp [rad]

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_ne_zero (n : ℕ) : rad n ≠ 0 :=
  (rad_pos n).ne'

lemma dvd_rad_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ rad n ↔ p ∣ n := by
  constructor
  · intro h
    rcases (hp.prime.dvd_finsetProd_iff id).mp h with ⟨q, hq, hpq⟩
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hqp : p = q := ((Nat.dvd_prime hq_prime).mp hpq).resolve_left hp.ne_one
    subst hqp
    exact Nat.dvd_of_mem_primeFactors hq
  · intro h
    have hmem : p ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hp, h⟩
    exact Finset.dvd_prod_of_mem (fun x => x) hmem

lemma primeFactors_rad {n : ℕ} (hn : n ≠ 0) :
    (rad n).primeFactors = n.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (rad_ne_zero n), Nat.mem_primeFactors_of_ne_zero hn]
  exact and_congr_right fun hp => dvd_rad_iff hp hn

lemma rad_dvd {n : ℕ} (hn : n ≠ 0) : rad n ∣ n := by
  have hneq := @Nat.prod_primeFactors_pow_factorization n hn
  conv_rhs => rw [hneq]
  unfold rad
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hpos : 0 < n.factorization p :=
    Finsupp.mem_support_iff.mp (by simpa using hp) |> Nat.pos_of_ne_zero
  exact dvd_pow_self p hpos.ne'

lemma rad_le_self {n : ℕ} (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rad_dvd hn)

lemma rad_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    rad (m * n) = rad m * rad n := by
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hunion : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Nat.mem_primeFactors_of_ne_zero hmn,
      Nat.mem_primeFactors_of_ne_zero hm, Nat.mem_primeFactors_of_ne_zero hn]
    constructor
    · rintro ⟨hp, hpmn⟩
      rcases hp.dvd_mul.mp hpmn with hpm | hpn
      · exact Or.inl ⟨hp, hpm⟩
      · exact Or.inr ⟨hp, hpn⟩
    · rintro (⟨hp, hpm⟩ | ⟨hp, hpn⟩)
      · exact ⟨hp, dvd_mul_of_dvd_left hpm n⟩
      · exact ⟨hp, dvd_mul_of_dvd_right hpn m⟩
  have hdisj : Disjoint m.primeFactors n.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpm hpn
    have hp := Nat.prime_of_mem_primeFactors hpm
    have h1 : p ∣ Nat.gcd m n :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpn)
    rw [hcop] at h1
    exact hp.not_dvd_one h1
  unfold rad
  rw [hunion, Finset.prod_union hdisj]

lemma rad_pow {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) : rad (n ^ k) = rad n := by
  have hnk : n ^ k ≠ 0 := pow_ne_zero k hn
  have hpf : (n ^ k).primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hnk, Nat.mem_primeFactors_of_ne_zero hn]
    exact and_congr_right fun hp => ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h hk⟩
  unfold rad
  rw [hpf]

/-! ## 2. Coprime `abc` triples, `N_λ(X)`, `N₁(X)`, and `N*(Y)` -/

/-- A coprime positive integer `abc` triple `a + b = c` with `gcd(a, b, c) = 1`. -/
def IsAbcTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.gcd a (Nat.gcd b c) = 1

lemma IsAbcTriple.c_pos {a b c : ℕ} (h : IsAbcTriple a b c) : 0 < c := by
  rcases h with ⟨ha, hb, habc, _⟩
  omega

lemma IsAbcTriple.coprime_ab {a b c : ℕ} (h : IsAbcTriple a b c) : Nat.Coprime a b := by
  rcases h with ⟨_, _, habc, hgcd⟩
  rw [Nat.Coprime]
  apply Nat.eq_one_of_dvd_one
  rw [← hgcd]
  refine Nat.dvd_gcd (Nat.gcd_dvd_left a b) (Nat.dvd_gcd (Nat.gcd_dvd_right a b) ?_)
  rw [← habc]
  exact dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

lemma IsAbcTriple.coprime_ac {a b c : ℕ} (h : IsAbcTriple a b c) : Nat.Coprime a c := by
  have hab := h.coprime_ab
  rcases h with ⟨_, _, habc, _⟩
  rw [Nat.Coprime] at hab ⊢
  apply Nat.eq_one_of_dvd_one
  rw [← hab]
  refine Nat.dvd_gcd (Nat.gcd_dvd_left a c) ?_
  have hda : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
  have hdc : Nat.gcd a c ∣ a + b := habc ▸ Nat.gcd_dvd_right a c
  exact (Nat.dvd_add_right hda).mp hdc

lemma IsAbcTriple.coprime_bc {a b c : ℕ} (h : IsAbcTriple a b c) : Nat.Coprime b c := by
  have hab := h.coprime_ab
  rcases h with ⟨_, _, habc, _⟩
  rw [Nat.Coprime] at hab ⊢
  apply Nat.eq_one_of_dvd_one
  rw [← hab]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left b c)
  have hdb : Nat.gcd b c ∣ b := Nat.gcd_dvd_left b c
  have hdc : Nat.gcd b c ∣ b + a := by rw [add_comm, habc]; exact Nat.gcd_dvd_right b c
  exact (Nat.dvd_add_right hdb).mp hdc

lemma IsAbcTriple.symm_ab {a b c : ℕ} (h : IsAbcTriple a b c) : IsAbcTriple b a c := by
  have hba := h.coprime_ab.symm
  rcases h with ⟨ha, hb, habc, _⟩
  refine ⟨hb, ha, by omega, ?_⟩
  apply Nat.eq_one_of_dvd_one
  have hd : Nat.gcd b (Nat.gcd a c) ∣ Nat.gcd b a :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  rwa [hba] at hd

lemma IsAbcTriple.ne_ab_of_rad_lt {a b c : ℕ} (h : IsAbcTriple a b c)
    (hrad : rad (a * b * c) < c) : a ≠ b := by
  intro heq
  subst heq
  have ha1 : a = 1 := by
    have := h.coprime_ab
    simpa [Nat.Coprime] using this
  rcases h with ⟨_, _, habc, _⟩
  subst ha1
  have hc2 : c = 2 := by omega
  subst hc2
  have hrad2 : rad (1 * 1 * 2) = 2 := by
    change rad 2 = 2
    simp [rad, Nat.prime_two.primeFactors]
  omega

/-- The exceptional set `{(a,b,c) ∈ [1,X]³ : a+b=c, gcd(a,b,c)=1, rad(abc) < c^λ}`. -/
noncomputable def exceptionalSet (lam : ℝ) (X : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun t =>
    IsAbcTriple t.1 t.2.1 t.2.2 ∧ (rad (t.1 * t.2.1 * t.2.2) : ℝ) < (t.2.2 : ℝ) ^ lam

/-- Exceptional-set counting function `N_λ(X)`. -/
noncomputable def N_lam (lam : ℝ) (X : ℕ) : ℕ :=
  (exceptionalSet lam X).card

/-- Endpoint exceptional-set counting function `N₁(X)`. -/
noncomputable def N_one (X : ℕ) : ℕ :=
  N_lam 1 X

/-- Monotonicity inclusion `N_λ(X) ≤ N₁(X)` uniformly for all `λ ≤ 1`. -/
theorem N_lam_le_N_one {lam : ℝ} (hlam : lam ≤ 1) (X : ℕ) :
    N_lam lam X ≤ N_one X := by
  classical
  unfold N_lam N_one
  apply Finset.card_le_card
  intro t ht
  simp only [exceptionalSet, Finset.mem_filter] at ht ⊢
  refine ⟨ht.1, ht.2.1, ?_⟩
  have hc1 : (1 : ℝ) ≤ (t.2.2 : ℝ) := by
    exact_mod_cast ht.2.1.c_pos
  exact ht.2.2.trans_le (Real.rpow_le_rpow_of_exponent_le hc1 hlam)

/-- Dyadic-`c` shell `{(a,b,c) : a+b=c, gcd(a,b,c)=1, a < b, Y/2 < c ≤ Y, rad(abc) ≤ Y}`. -/
noncomputable def dyadicShell (Y : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).filter fun t =>
    IsAbcTriple t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ Y < 2 * t.2.2 ∧ t.2.2 ≤ Y ∧
      rad (t.1 * t.2.1 * t.2.2) ≤ Y

/-- Dyadic shell count `N*(Y)`. -/
noncomputable def N_star (Y : ℕ) : ℕ :=
  (dyadicShell Y).card

/-- Lemma 2.1(a): Exact integer dyadic decomposition `N₁(X) ≤ 2 * ∑_{k=0}^{⌊log₂ X⌋} N*(2^{k+1})`. -/
theorem N_one_le_two_mul_sum_N_star (X : ℕ) :
    N_one X ≤ 2 * ∑ k ∈ Finset.range (Nat.log 2 X + 1), N_star (2 ^ (k + 1)) := by
  classical
  let L := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun t =>
    IsAbcTriple t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ rad (t.1 * t.2.1 * t.2.2) < t.2.2
  have hcard_le : N_one X ≤ 2 * L.card := by
    let R := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun t =>
      IsAbcTriple t.1 t.2.1 t.2.2 ∧ t.2.1 < t.1 ∧ rad (t.1 * t.2.1 * t.2.2) < t.2.2
    have hsub : exceptionalSet 1 X ⊆ L ∪ R := by
      intro t ht
      simp only [exceptionalSet, Finset.mem_filter, Real.rpow_one] at ht
      have hrad : rad (t.1 * t.2.1 * t.2.2) < t.2.2 := by exact_mod_cast ht.2.2
      have hne : t.1 ≠ t.2.1 := ht.2.1.ne_ab_of_rad_lt hrad
      rw [Finset.mem_union]
      rcases lt_trichotomy t.1 t.2.1 with hlt | heq | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨ht.1, ht.2.1, hlt, hrad⟩)
      · exact absurd heq hne
      · exact Or.inr (Finset.mem_filter.mpr ⟨ht.1, ht.2.1, hgt, hrad⟩)
    have hR_le : R.card ≤ L.card := by
      refine Finset.card_le_card_of_injOn (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
      · intro t ht
        simp only [R, L, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
        refine ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, ht.2.1.symm_ab, ht.2.2.1, ?_⟩
        have hmul : t.2.1 * t.1 * t.2.2 = t.1 * t.2.1 * t.2.2 := by ring
        rw [hmul]
        exact ht.2.2.2
      · intro t₁ _ t₂ _ heq
        rcases t₁ with ⟨a₁, b₁, c₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂⟩
        simp only [Prod.mk.injEq] at heq
        ext <;> simp [heq]
    calc N_one X = (exceptionalSet 1 X).card := rfl
      _ ≤ (L ∪ R).card := Finset.card_le_card hsub
      _ ≤ L.card + R.card := Finset.card_union_le L R
      _ ≤ L.card + L.card := Nat.add_le_add_left hR_le _
      _ = 2 * L.card := by omega
  have hL_sub : L ⊆ (Finset.range (Nat.log 2 X + 1)).biUnion (fun k => dyadicShell (2 ^ (k + 1))) := by
    intro t ht
    simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨ha, hb, hc1, hcX⟩, habc, halt, hrad⟩
    have hc2 : 2 ≤ t.2.2 := by
      rcases habc with ⟨ha0, hb0, hab_eq, _⟩
      omega
    let k := Nat.log 2 (t.2.2 - 1)
    rw [Finset.mem_biUnion]
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.log_mono_right (by omega)
    · have hk_lo : 2 ^ k ≤ t.2.2 - 1 := Nat.pow_log_le_self 2 (by omega)
      have hk_hi : t.2.2 - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (t.2.2 - 1)
      have hc_le_Y : t.2.2 ≤ 2 ^ (k + 1) := by omega
      have hY_lt_2c : 2 ^ (k + 1) < 2 * t.2.2 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rcases habc with ⟨ha0, hb0, hab_eq, hgcd⟩
      simp only [dyadicShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨ha.1, by omega⟩, ⟨hb.1, by omega⟩, ⟨hc1, hc_le_Y⟩⟩,
        ⟨ha0, hb0, hab_eq, hgcd⟩, halt, hY_lt_2c, hc_le_Y, by omega⟩
  calc N_one X ≤ 2 * L.card := hcard_le
    _ ≤ 2 * ((Finset.range (Nat.log 2 X + 1)).biUnion (fun k => dyadicShell (2 ^ (k + 1)))).card :=
        Nat.mul_le_mul_left 2 (Finset.card_le_card hL_sub)
    _ ≤ 2 * ∑ k ∈ Finset.range (Nat.log 2 X + 1), N_star (2 ^ (k + 1)) :=
        Nat.mul_le_mul_left 2 Finset.card_biUnion_le

/-! ## 3. Elementary Bernoulli & Subpolynomial Arithmetic Bounds -/

lemma one_add_mul_le_pow_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast
    calc 1 + ((m : ℝ) + 1) * δ
        = (1 + (m : ℝ) * δ) + δ := by ring
      _ ≤ (1 + δ) ^ m + δ := by linarith
      _ ≤ (1 + δ) ^ m + (1 + δ) ^ m * δ := by
          have h1 : (1 : ℝ) ≤ (1 + δ) ^ m := one_le_pow₀ (by linarith)
          nlinarith
      _ = (1 + δ) ^ (m + 1) := by ring

/-- Polylogarithmic base-2 bound `(⌊log₂ X⌋ + 2)^d ≪_{d,α} X^α` for `X ≥ 1, α > 0`. -/
lemma log2_add_two_pow_le_rpow (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((Nat.log 2 X + 2 : ℕ) : ℝ) ^ d ≤ C * (X : ℝ) ^ α := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    simpa using Real.one_le_rpow hX1 hα.le
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let β := α / (d : ℝ)
    have hβ : 0 < β := div_pos hα hd_pos
    let δ := (2 : ℝ) ^ β - 1
    have hδ : 0 < δ := by
      have : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ
      linarith
    let K : ℝ := 1 / δ + 2
    have hK_pos : 0 < K := by positivity
    refine ⟨K ^ d, pow_pos hK_pos d, fun X hX => ?_⟩
    let k := Nat.log 2 X
    have h2k : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hpow_le : ((2 : ℝ) ^ β) ^ k ≤ (X : ℝ) ^ β := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ β) k, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2k) hβ.le
    have hbern : (k : ℝ) * δ ≤ ((2 : ℝ) ^ β) ^ k := by
      have h1 := one_add_mul_le_pow_nonneg hδ.le k
      have h2 : 1 + δ = (2 : ℝ) ^ β := by simp [δ]
      rw [h2] at h1
      linarith
    have hk_le : (k : ℝ) ≤ (1 / δ) * (X : ℝ) ^ β := by
      have : (k : ℝ) * δ ≤ (X : ℝ) ^ β := hbern.trans hpow_le
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]
      exact this
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hX) hβ.le
    have hbase : ((k + 2 : ℕ) : ℝ) ≤ K * (X : ℝ) ^ β := by
      push_cast
      calc (k : ℝ) + 2 ≤ (1 / δ) * (X : ℝ) ^ β + 2 * (X : ℝ) ^ β := by linarith
        _ = K * (X : ℝ) ^ β := by simp [K]; ring
    calc (((k + 2 : ℕ) : ℝ) ^ d)
        ≤ (K * (X : ℝ) ^ β) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = K ^ d * ((X : ℝ) ^ β) ^ d := mul_pow K _ d
      _ = K ^ d * (X : ℝ) ^ α := by
          congr 1
          rw [← Real.rpow_natCast ((X : ℝ) ^ β) d, ← Real.rpow_mul (by positivity)]
          congr 1
          simp [β, hd]

/-- Lemma 2.1(b): Dyadic transfer from `N*(Y) ≪_ε Y^{δ+ε}` to `N₁(X) ≪_ε X^{δ+ε}`. -/
theorem bound_N_one_of_bound_N_star {δ : ℝ} (hδ : 0 ≤ δ)
    (hstar : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 1 ≤ Y →
      (N_star Y : ℝ) ≤ C * (Y : ℝ) ^ (δ + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (N_one X : ℝ) ≤ C * (X : ℝ) ^ (δ + ε) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases hstar (ε / 2) hε2 with ⟨C₁, hC₁, hC₁_bd⟩
  rcases log2_add_two_pow_le_rpow 1 hε2 with ⟨C₂, hC₂, hC₂_bd⟩
  let C : ℝ := 2 * C₁ * (2 : ℝ) ^ (δ + ε / 2) * C₂
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  have hsum := N_one_le_two_mul_sum_N_star X
  have hterm : ∀ k ∈ Finset.range (Nat.log 2 X + 1),
      (N_star (2 ^ (k + 1)) : ℝ) ≤ C₁ * (2 : ℝ) ^ (δ + ε / 2) * (X : ℝ) ^ (δ + ε / 2) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have h2k_le : 2 ^ k ≤ X := (Nat.pow_le_pow_right (by norm_num) hk).trans (Nat.pow_log_le_self 2 (by omega))
    have hY_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hY_le : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
      have : 2 ^ (k + 1) ≤ 2 * X := by
        calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          _ ≤ 2 * X := Nat.mul_le_mul_left 2 h2k_le
      exact_mod_cast this
    calc (N_star (2 ^ (k + 1)) : ℝ)
        ≤ C₁ * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (δ + ε / 2) := hC₁_bd _ hY_pos
      _ ≤ C₁ * (2 * (X : ℝ)) ^ (δ + ε / 2) := by
          gcongr
      _ = C₁ * ((2 : ℝ) ^ (δ + ε / 2) * (X : ℝ) ^ (δ + ε / 2)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ = C₁ * (2 : ℝ) ^ (δ + ε / 2) * (X : ℝ) ^ (δ + ε / 2) := by ring
  have hlog := hC₂_bd X hX
  simp only [pow_one] at hlog
  have hcard_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ C₂ * (X : ℝ) ^ (ε / 2) := by
    have : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact this.trans hlog
  calc (N_one X : ℝ)
      ≤ 2 * ∑ k ∈ Finset.range (Nat.log 2 X + 1), (N_star (2 ^ (k + 1)) : ℝ) := by
        exact_mod_cast hsum
    _ ≤ 2 * ∑ _k ∈ Finset.range (Nat.log 2 X + 1),
          (C₁ * (2 : ℝ) ^ (δ + ε / 2) * (X : ℝ) ^ (δ + ε / 2)) := by
        gcongr with k hk
        exact hterm k hk
    _ = 2 * (((Nat.log 2 X + 1 : ℕ) : ℝ) * (C₁ * (2 : ℝ) ^ (δ + ε / 2) * (X : ℝ) ^ (δ + ε / 2))) := by
        simp [Finset.sum_const]
    _ ≤ 2 * ((C₂ * (X : ℝ) ^ (ε / 2)) * (C₁ * (2 : ℝ) ^ (δ + ε / 2) * (X : ℝ) ^ (δ + ε / 2))) := by
        gcongr
    _ = C * ((X : ℝ) ^ (δ + ε / 2) * (X : ℝ) ^ (ε / 2)) := by
        simp only [C]; ring
    _ = C * (X : ℝ) ^ (δ + ε) := by
        rw [← Real.rpow_add (by exact_mod_cast hX)]
        ring_nf

/-- Subpolynomial bound `B ^ ω(Q) ≪_{B,η} Q^η` for any `B ≥ 1` and `η > 0`. -/
theorem pow_omega_le_rpow (B : ℕ) (hB : 1 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      ((B ^ Q.primeFactors.card : ℕ) : ℝ) ≤ C * (Q : ℝ) ^ η := by
  let M : ℕ := Nat.ceil ((B : ℝ) ^ (1 / η)) + 2
  let C : ℝ := ((B ^ M : ℕ) : ℝ)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun Q hQ => ?_⟩
  classical
  let S_small := Q.primeFactors.filter (· < M)
  let S_big := Q.primeFactors.filter (M ≤ ·)
  have hunion : Q.primeFactors = S_small ∪ S_big := by
    ext p
    simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp => if h : p < M then Or.inl ⟨hp, h⟩ else Or.inr ⟨hp, not_lt.mp h⟩,
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint S_small S_big := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_small, S_big, Finset.mem_filter] at hp1 hp2
    omega
  have hcard : Q.primeFactors.card = S_small.card + S_big.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall_card : S_small.card ≤ M := by
    calc S_small.card ≤ (Finset.range M).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = M := Finset.card_range M
  have hsmall_pow : B ^ S_small.card ≤ B ^ M := Nat.pow_le_pow_right hB hsmall_card
  have hB_le_M : (B : ℝ) ≤ (M : ℝ) ^ η := by
    have h1 : (B : ℝ) ^ (1 / η) ≤ (M : ℝ) := by
      have hceil : (B : ℝ) ^ (1 / η) ≤ (Nat.ceil ((B : ℝ) ^ (1 / η)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil ((B : ℝ) ^ (1 / η)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega)
      exact hceil.trans hle
    calc (B : ℝ) = ((B : ℝ) ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ (M : ℝ) ^ η := Real.rpow_le_rpow (by positivity) h1 hη.le
  have hbig_term : ∀ p ∈ S_big, (B : ℝ) ≤ (((p ^ Q.factorization p : ℕ) : ℝ)) ^ η := by
    intro p hp
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_ge : M ≤ p := (Finset.mem_filter.mp hp).2
    have he_ne : Q.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by simpa using hp_mem)
    have hp_le_pe : p ≤ p ^ Q.factorization p := Nat.le_self_pow he_ne p
    calc (B : ℝ) ≤ (M : ℝ) ^ η := hB_le_M
      _ ≤ ((p ^ Q.factorization p : ℕ) : ℝ) ^ η :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_ge.trans hp_le_pe) hη.le
  have hbig_prod : ((B ^ S_big.card : ℕ) : ℝ) ≤ (Q : ℝ) ^ η := by
    have hprod1 : ((B ^ S_big.card : ℕ) : ℝ) = ∏ _p ∈ S_big, (B : ℝ) := by
      simp [Finset.prod_const]
    have hQ_eq := @Nat.prod_primeFactors_pow_factorization Q (by omega)
    have hprod_dvd : (∏ p ∈ S_big, p ^ Q.factorization p) ≤ Q := by
      apply Nat.le_of_dvd hQ
      conv_rhs => rw [hQ_eq]
      exact Finset.prod_dvd_prod_of_subset S_big Q.primeFactors
        (fun p => p ^ Q.factorization p) (Finset.filter_subset _ _)
    calc ((B ^ S_big.card : ℕ) : ℝ)
        = ∏ _p ∈ S_big, (B : ℝ) := hprod1
      _ ≤ ∏ p ∈ S_big, (((p ^ Q.factorization p : ℕ) : ℝ) ^ η) := by
          gcongr with p hp
          exact hbig_term p hp
      _ = ((∏ p ∈ S_big, p ^ Q.factorization p : ℕ) : ℝ) ^ η := by
          push_cast
          exact Real.finsetProd_rpow S_big (fun p => (p : ℝ) ^ Q.factorization p)
            (fun _ _ => by positivity) η
      _ ≤ (Q : ℝ) ^ η :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hprod_dvd) hη.le
  calc ((B ^ Q.primeFactors.card : ℕ) : ℝ)
      = ((B ^ S_small.card : ℕ) : ℝ) * ((B ^ S_big.card : ℕ) : ℝ) := by
        rw [hcard, pow_add]; push_cast; rfl
    _ ≤ C * (Q : ℝ) ^ η := by
        dsimp only [C]
        exact mul_le_mul (by exact_mod_cast hsmall_pow) hbig_prod (by positivity) (by positivity)

/-- Subpolynomial divisor bound `τ(n) = #n.divisors ≪_η n^η` for all `n ≥ 1`. -/
theorem card_divisors_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  have hη2 : 0 < η / 2 := half_pos hη
  let δ : ℝ := (2 : ℝ) ^ (η / 2) - 1
  have hδ : 0 < δ := by
    have : (1 : ℝ) < (2 : ℝ) ^ (η / 2) := Real.one_lt_rpow (by norm_num) hη2
    linarith
  let B : ℕ := Nat.ceil (1 + 1 / δ) + 1
  have hB1 : 1 ≤ B := by omega
  rcases pow_omega_le_rpow B hB1 hη2 with ⟨C₁, hC₁, hC₁_bd⟩
  refine ⟨C₁, hC₁, fun n hn => ?_⟩
  rw [Nat.card_divisors (by omega)]
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤ (B : ℝ) * ((p ^ n.factorization p : ℕ) : ℝ) ^ (η / 2) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    let e := n.factorization p
    have hbern := one_add_mul_le_pow_nonneg hδ.le e
    have h1d : 1 + δ = (2 : ℝ) ^ (η / 2) := by simp [δ]
    rw [h1d] at hbern
    have he_le : ((e + 1 : ℕ) : ℝ) ≤ (1 + 1 / δ) * ((2 : ℝ) ^ (η / 2)) ^ e := by
      have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (η / 2)) ^ e :=
        one_le_pow₀ (Real.one_le_rpow (by norm_num) hη2.le)
      have he_mul : (e : ℝ) ≤ (1 / δ) * ((2 : ℝ) ^ (η / 2)) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]
        linarith
      push_cast
      calc (e : ℝ) + 1 ≤ (1 / δ) * ((2 : ℝ) ^ (η / 2)) ^ e + ((2 : ℝ) ^ (η / 2)) ^ e := by linarith
        _ = (1 + 1 / δ) * ((2 : ℝ) ^ (η / 2)) ^ e := by ring
    have hB_ge : 1 + 1 / δ ≤ (B : ℝ) := by
      have hc : 1 + 1 / δ ≤ (Nat.ceil (1 + 1 / δ) : ℝ) := Nat.le_ceil _
      exact hc.trans (by exact_mod_cast (by omega : Nat.ceil (1 + 1 / δ) ≤ B))
    have hpow_p : ((2 : ℝ) ^ (η / 2)) ^ e ≤ ((p ^ e : ℕ) : ℝ) ^ (η / 2) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (η / 2)) e, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast Nat.pow_le_pow_left hp2 e) hη2.le
    calc ((e + 1 : ℕ) : ℝ)
        ≤ (1 + 1 / δ) * ((2 : ℝ) ^ (η / 2)) ^ e := he_le
      _ ≤ (B : ℝ) * ((p ^ e : ℕ) : ℝ) ^ (η / 2) := by gcongr
  calc ((∏ p ∈ n.primeFactors, (n.factorization p + 1) : ℕ) : ℝ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∏ p ∈ n.primeFactors, ((B : ℝ) * ((p ^ n.factorization p : ℕ) : ℝ) ^ (η / 2)) := by
        gcongr with p hp
        exact hterm p hp
    _ = ((B ^ n.primeFactors.card : ℕ) : ℝ) *
          ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) ^ (η / 2) := by
        rw [Finset.prod_mul_distrib]
        congr 1
        · simp [Finset.prod_const]
        · push_cast
          exact Real.finsetProd_rpow n.primeFactors (fun p => (p : ℝ) ^ n.factorization p)
            (fun _ _ => by positivity) (η / 2)
    _ = ((B ^ n.primeFactors.card : ℕ) : ℝ) * (n : ℝ) ^ (η / 2) := by
        rw [← @Nat.prod_primeFactors_pow_factorization n (by omega)]
    _ ≤ (C₁ * (n : ℝ) ^ (η / 2)) * (n : ℝ) ^ (η / 2) := by
        gcongr
        exact hC₁_bd n hn
    _ = C₁ * (n : ℝ) ^ η := by
        rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hn), add_halves]

/-- Factored Dirichlet-series inequality over integers with exact prime support `P` (by induction on `P`). -/
private lemma sum_rpow_neg_primeFactors_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (X : ℕ) (η : ℝ) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors = P), (n : ℝ) ^ (-η) ≤
      ∏ p ∈ P, ∑ e ∈ Finset.Icc 1 X, ((p : ℝ) ^ (-η)) ^ e := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 X).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_eq := @Nat.prod_primeFactors_pow_factorization n (by omega)
      rw [hn.2, Finset.prod_empty] at hn_eq
      exact Finset.mem_singleton.mpr hn_eq
    calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors = ∅), (n : ℝ) ^ (-η)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (-η) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert q Q hq_not_mem ih =>
    have hq_prime : q.Prime := hP q (Finset.mem_insert_self q Q)
    have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq_not_mem]
    let SQ := (Finset.Icc 1 X).filter (fun m => m.primeFactors = Q)
    let S_ins := (Finset.Icc 1 X).filter (fun n => n.primeFactors = insert q Q)
    -- Map `n ∈ S_ins` injectively to `(n.factorization q, n / q ^ n.factorization q) ∈ Icc 1 X ×ˢ SQ`
    let ψ : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ n.factorization q)
    have hψ_mem : ∀ n ∈ S_ins, ψ n ∈ Finset.Icc 1 X ×ˢ SQ := by
      intro n hn
      simp only [S_ins, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_ne : n ≠ 0 := by omega
      have hq_in : q ∈ n.primeFactors := hn.2 ▸ Finset.mem_insert_self q Q
      have he_pos : 1 ≤ n.factorization q :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa using hq_in))
      have he_le : n.factorization q ≤ X := by
        have h1 : n.factorization q < 2 ^ n.factorization q := Nat.lt_two_pow_self
        have h2 : 2 ^ n.factorization q ≤ q ^ n.factorization q :=
          Nat.pow_le_pow_left hq_prime.two_le _
        have h3 : q ^ n.factorization q ≤ n := Nat.ordProj_le q hn_ne
        omega
      have hmul : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
        Nat.ordProj_mul_ordCompl_eq_self n q
      let m := n / q ^ n.factorization q
      have hm_ne : m ≠ 0 := by
        intro hm_z
        change n / q ^ n.factorization q = 0 at hm_z
        rw [hm_z, mul_zero] at hmul
        omega
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
      have hm_le : m ≤ X := (Nat.div_le_self n _).trans hn.1.2
      have hq_not_dvd_m : ¬ q ∣ m := by
        have hcop : Nat.Coprime (q ^ n.factorization q) m := by
          have hprod := @Nat.prod_primeFactors_pow_factorization n hn_ne
          rw [hn.2, Finset.prod_insert hq_not_mem] at hprod
          have hm_eq : m = ∏ p ∈ Q, p ^ n.factorization p :=
            mul_left_cancel₀ (pow_ne_zero _ hq_prime.ne_zero) (hmul.trans hprod)
          rw [hm_eq, Nat.coprime_prod_right_iff]
          intro p hp
          exact Nat.coprime_pow_primes _ _ hq_prime (hQ_prime p hp) (fun h => hq_not_mem (h ▸ hp))
        intro hqm
        have hdvd1 : q ∣ Nat.gcd (q ^ n.factorization q) m :=
          Nat.dvd_gcd (dvd_pow_self q (by omega : n.factorization q ≠ 0)) hqm
        rw [hcop] at hdvd1
        exact hq_prime.not_dvd_one hdvd1
      have hm_pf : m.primeFactors = Q := by
        ext p
        rw [Nat.mem_primeFactors_of_ne_zero hm_ne]
        constructor
        · rintro ⟨hp, hpm⟩
          have hpn : p ∣ n := hmul ▸ dvd_mul_of_dvd_right hpm _
          have hp_ins : p ∈ insert q Q := hn.2 ▸ (Nat.mem_primeFactors_of_ne_zero hn_ne).mpr ⟨hp, hpn⟩
          rcases Finset.mem_insert.mp hp_ins with rfl | hpQ
          · exact absurd hpm hq_not_dvd_m
          · exact hpQ
        · intro hpQ
          have hp_ins : p ∈ n.primeFactors := hn.2 ▸ Finset.mem_insert_of_mem hpQ
          have hp := Nat.prime_of_mem_primeFactors hp_ins
          have hpn := Nat.dvd_of_mem_primeFactors hp_ins
          rw [← hmul] at hpn
          rcases hp.dvd_mul.mp hpn with hpq_pow | hpm
          · have hp_eq_q : p = q :=
              ((Nat.dvd_prime hq_prime).mp (hp.dvd_of_dvd_pow hpq_pow)).resolve_left hp.ne_one
            exact absurd (hp_eq_q ▸ hpQ) hq_not_mem
          · exact ⟨hp, hpm⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hψ_inj : Set.InjOn ψ S_ins := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : n₁ = q ^ (ψ n₁).1 * (ψ n₁).2 := (Nat.ordProj_mul_ordCompl_eq_self n₁ q).symm
      have h2 : n₂ = q ^ (ψ n₂).1 * (ψ n₂).2 := (Nat.ordProj_mul_ordCompl_eq_self n₂ q).symm
      rw [h1, h2, heq]
    have hψ_val : ∀ n ∈ S_ins,
        (n : ℝ) ^ (-η) = ((q : ℝ) ^ (-η)) ^ (ψ n).1 * ((ψ n).2 : ℝ) ^ (-η) := by
      intro n _
      have hmul : n = q ^ (ψ n).1 * (ψ n).2 := (Nat.ordProj_mul_ordCompl_eq_self n q).symm
      conv_lhs => rw [hmul]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
      rw [← Real.rpow_natCast ((q : ℝ) ^ (-η)), ← Real.rpow_mul hq_nonneg,
        mul_comm, Real.rpow_mul hq_nonneg, Real.rpow_natCast]
    calc ∑ n ∈ S_ins, (n : ℝ) ^ (-η)
        = ∑ n ∈ S_ins, (((q : ℝ) ^ (-η)) ^ (ψ n).1 * ((ψ n).2 : ℝ) ^ (-η)) :=
          Finset.sum_congr rfl hψ_val
      _ = ∑ em ∈ S_ins.image ψ, (((q : ℝ) ^ (-η)) ^ em.1 * (em.2 : ℝ) ^ (-η)) :=
          (Finset.sum_image (f := fun em : ℕ × ℕ => ((q : ℝ) ^ (-η)) ^ em.1 * (em.2 : ℝ) ^ (-η))
            hψ_inj).symm
      _ ≤ ∑ em ∈ Finset.Icc 1 X ×ˢ SQ, (((q : ℝ) ^ (-η)) ^ em.1 * (em.2 : ℝ) ^ (-η)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hψ_mem)
            (fun _ _ _ => by positivity)
      _ = (∑ e ∈ Finset.Icc 1 X, ((q : ℝ) ^ (-η)) ^ e) * (∑ m ∈ SQ, (m : ℝ) ^ (-η)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ e ∈ Finset.Icc 1 X, ((q : ℝ) ^ (-η)) ^ e) *
            (∏ p ∈ Q, ∑ e ∈ Finset.Icc 1 X, ((p : ℝ) ^ (-η)) ^ e) := by
          gcongr
          exact ih hQ_prime

/-- Lemma 2.2: Uniform fixed-radical bound `#{1 ≤ n ≤ X : rad(n) = R} ≪_η X^η` (Rankin's trick). -/
theorem card_fixed_rad_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X R : ℕ), 1 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => rad n = R)).card : ℝ) ≤ C * (X : ℝ) ^ η := by
  classical
  let δ : ℝ := (2 : ℝ) ^ η - 1
  have hδ : 0 < δ := by
    have : (1 : ℝ) < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
    linarith
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / η)) + 2
  let K : ℝ := max 1 (1 / δ)
  have hK1 : 1 ≤ K := le_max_left 1 _
  let C : ℝ := K ^ M
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun X R hX => ?_⟩
  let S := (Finset.Icc 1 X).filter (fun n => rad n = R)
  change (S.card : ℝ) ≤ C * (X : ℝ) ^ η
  by_cases hS : S.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hS
    have hR_eq : R = rad n₀ := (Finset.mem_filter.mp hn₀).2.symm
    have hR_ne : R ≠ 0 := hR_eq ▸ rad_ne_zero n₀
    let P := R.primeFactors
    have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hS_sub : S ⊆ (Finset.Icc 1 X).filter (fun n => n.primeFactors = P) := by
      intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn.1).1; omega
      refine ⟨hn.1, ?_⟩
      dsimp only [P]
      rw [← hn.2, primeFactors_rad hn_ne]
    have hrankin : (S.card : ℝ) ≤ (X : ℝ) ^ η * ∑ n ∈ S, ((n : ℝ) ^ (-η)) := by
      have h1 : ∀ n ∈ S, (1 : ℝ) ≤ (X : ℝ) ^ η * (n : ℝ) ^ (-η) := by
        intro n hn
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_Icc.1
        rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn_pos η)]
        exact Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_Icc.2) hη.le
      calc (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ S, ((X : ℝ) ^ η * (n : ℝ) ^ (-η)) := Finset.sum_le_sum h1
        _ = (X : ℝ) ^ η * ∑ n ∈ S, (n : ℝ) ^ (-η) := (Finset.mul_sum _ _ _).symm
    have hgeom : ∀ p ∈ P, ∑ e ∈ Finset.Icc 1 X, ((p : ℝ) ^ (-η)) ^ e ≤
        if p < M then K else 1 := by
      intro p hp
      have hp2 : 2 ≤ p := (hP_prime p hp).two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      let q : ℝ := (p : ℝ) ^ η
      have hq_gt1 : 1 < q := Real.one_lt_rpow (by exact_mod_cast hp2) hη
      let r : ℝ := (p : ℝ) ^ (-η)
      have hr_eq : r = 1 / q := by simp [r, q, Real.rpow_neg hp_pos.le]
      have hr_lt1 : r < 1 := by rw [hr_eq, div_lt_one (by linarith)]; exact hq_gt1
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos (-η)
      have hsum_r : ∑ e ∈ Finset.Icc 1 X, r ^ e ≤ 1 / (q - 1) := by
        have hsub : ∑ e ∈ Finset.Icc 1 X, r ^ e ≤ r * ∑ i ∈ Finset.range X, r ^ i := by
          have hbij : ∑ e ∈ Finset.Icc 1 X, r ^ e = ∑ i ∈ Finset.range X, r ^ (i + 1) := by
            refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
            · intro e he
              have := Finset.mem_Icc.mp he
              exact Finset.mem_range.mpr (by omega)
            · intro e₁ he₁ e₂ he₂ h
              have h1 := (Finset.mem_Icc.mp he₁).1
              have h2 := (Finset.mem_Icc.mp he₂).1
              omega
            · intro i hi
              have hiX := Finset.mem_range.mp hi
              exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro e he
              have h1 := (Finset.mem_Icc.mp he).1
              congr 1; omega
          rw [hbij, Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
        have hgs : (1 - r) * ∑ i ∈ Finset.range X, r ^ i ≤ 1 := by
          have := geom_sum_mul_neg r X
          have hrX : 0 ≤ r ^ X := pow_nonneg hr_pos.le X
          linarith
        have hsum_le : r * ∑ i ∈ Finset.range X, r ^ i ≤ r / (1 - r) := by
          rw [le_div_iff₀ (by linarith)]
          calc (r * ∑ i ∈ Finset.range X, r ^ i) * (1 - r)
              = r * ((1 - r) * ∑ i ∈ Finset.range X, r ^ i) := by ring
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left hgs hr_pos.le
            _ = r := mul_one r
        have hsimp : r / (1 - r) = 1 / (q - 1) := by
          rw [hr_eq]
          field_simp [hq_gt1.ne', (by linarith : q ≠ 0), (by linarith : q - 1 ≠ 0)]
        exact hsub.trans (hsum_le.trans_eq hsimp)
      split_ifs with hlt
      · have hq2 : (2 : ℝ) ^ η ≤ q := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hη.le
        have h1 : 1 / (q - 1) ≤ 1 / δ := by
          apply one_div_le_one_div_of_le hδ
          simp only [δ]; linarith
        exact hsum_r.trans (h1.trans (le_max_right 1 _))
      · have hpM : M ≤ p := not_lt.mp hlt
        have hM2 : (2 : ℝ) ≤ (M : ℝ) ^ η := by
          have hc : (2 : ℝ) ^ (1 / η) ≤ (M : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (1 / η)) ≤ M))
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
            _ ≤ (M : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hc hη.le
        have hq2 : 2 ≤ q := hM2.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpM) hη.le)
        exact hsum_r.trans (by rw [div_le_one (by linarith)]; linarith)
    have hprod_bound : (∏ p ∈ P, ∑ e ∈ Finset.Icc 1 X, ((p : ℝ) ^ (-η)) ^ e) ≤ C := by
      calc ∏ p ∈ P, ∑ e ∈ Finset.Icc 1 X, ((p : ℝ) ^ (-η)) ^ e
          ≤ ∏ p ∈ P, (if p < M then K else 1) := by
            gcongr with p hp
            exact hgeom p hp
        _ = K ^ (P.filter (· < M)).card := by
            rw [← Finset.prod_filter, Finset.prod_const]
        _ ≤ K ^ M := by
            apply pow_le_pow_right₀ hK1
            calc (P.filter (· < M)).card ≤ (Finset.range M).card := by
                  apply Finset.card_le_card
                  intro p hp
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
              _ = M := Finset.card_range M
    calc (S.card : ℝ)
        ≤ (X : ℝ) ^ η * ∑ n ∈ S, (n : ℝ) ^ (-η) := hrankin
      _ ≤ (X : ℝ) ^ η *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors = P), (n : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ (X : ℝ) ^ η * ∏ p ∈ P, ∑ e ∈ Finset.Icc 1 X, ((p : ℝ) ^ (-η)) ^ e :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_primeFactors_eq P hP_prime X η) (by positivity)
      _ ≤ (X : ℝ) ^ η * C := mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = C * (X : ℝ) ^ η := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

end AbcElem916
