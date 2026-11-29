module

public import AbcElem916.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Max

/-!
# CRT `k`-th Root Bound and Lagrange–Gauss 2D Congruence Lattices (`AbcElem916.Lattice2D`)

Proves the two foundational congruence/lattice lemmas of Section 3:
* `card_units_pow_eq_le` & `card_coprime_pow_congr_le`: Lemma 3.1
  (`#{t ∈ range Q : Coprime t Q ∧ t^k ≡ r (mod Q)} ≤ (2*k)^{ω(Q)}`);
* `sheared_lattice_dichotomy` & `card_prim_sheared_lattice_le`: Lemma 3.2, giving both
  - the primitive sheared parallelogram bound `≤ 1 + 36 * H₁ * H₂ / Q`, and
  - the difference-set dichotomy (`PrimBox.card ≤ 1`, OR `DiffBox.card ≤ 100 * H₁ * H₂ / Q`)
    used directly in Theorem 3.4 (`diffCL`).
-/

@[expose] public section

namespace AbcElem916

open Finset

/-! ## 1. Lemma 3.1: Chinese Remainder Theorem `k`-th Root Bound -/

/-- In any finite commutative group, every fiber of `u ↦ u^k` is at most as large as the kernel. -/
lemma card_pow_eq_le_card_pow_eq_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (r : G) :
    ((Finset.univ : Finset G).filter fun u => u ^ k = r).card ≤
      ((Finset.univ : Finset G).filter fun u => u ^ k = 1).card := by
  let Fr := (Finset.univ : Finset G).filter fun u => u ^ k = r
  by_cases hne : Fr.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀_pow : u₀ ^ k = r := (Finset.mem_filter.mp hu₀).2
    refine Finset.card_le_card_of_injOn (fun u => u * u₀⁻¹) ?_ ?_
    · intro u hu
      have hu_pow : u ^ k = r := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_pow, inv_pow, hu_pow, hu₀_pow, mul_inv_cancel]
    · intro u₁ _ u₂ _ h
      exact mul_right_cancel h
  · dsimp only [Fr] at hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Kernel bound `#{u ∈ (ZMod (2^e))ˣ : u^k = 1} ≤ 2 * k` for all `e : ℕ` and `k ≥ 1`. -/
lemma card_units_two_pow_pow_eq_one_le (e k : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (ZMod (2 ^ e))ˣ).filter fun u => u ^ k = 1).card ≤ 2 * k := by
  classical
  by_cases he2 : e ≤ 2
  · have : IsCyclic (ZMod (2 ^ e))ˣ := (ZMod.isCyclic_units_two_pow_iff e).mpr he2
    exact (IsCyclic.card_pow_eq_one_le hk).trans (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, e = m + 2 := ⟨e - 2, by omega⟩
    have hm1 : 1 ≤ m := by omega
    let N := 2 ^ (m + 2)
    have : NeZero N := ⟨by dsimp [N]; positivity⟩
    have hcop5 : Nat.Coprime 5 N := (by decide : Nat.Coprime 5 2).pow_right (m + 2)
    let g : (ZMod N)ˣ := ZMod.unitsEquivCoprime.symm ⟨((5 : ℕ) : ZMod N), by
      have hNgt : 5 < N := by
        have : 8 ≤ 2 ^ (m + 2) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        dsimp [N]; omega
      have h5_val : ZMod.val ((5 : ℕ) : ZMod N) = 5 := ZMod.val_natCast_of_lt hNgt
      change Nat.Coprime (ZMod.val ((5 : ℕ) : ZMod N)) N
      rwa [h5_val]⟩
    have hg_val : (g : ZMod N) = 5 := by
      simp [g, ZMod.unitsEquivCoprime]
    have hord5 : orderOf (5 : ZMod N) = 2 ^ m := ZMod.orderOf_five m
    let H0 : Finset (ZMod N)ˣ := (Finset.range (2 ^ m)).image (fun j => g ^ j)
    let H1 : Finset (ZMod N)ˣ := (Finset.range (2 ^ m)).image (fun j => -(g ^ j))
    have hinj_le : ∀ i j : ℕ, i < 2 ^ m → j < 2 ^ m → i ≤ j → g ^ i = g ^ j → i = j := by
      intro i j hi hj hij heq
      by_contra hne
      have hlt : 0 < j - i := by omega
      have hpow1 : g ^ (j - i) = 1 := by
        have hmul : g ^ i * g ^ (j - i) = g ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hij, mul_one]
          exact heq.symm
        exact mul_left_cancel hmul
      have h5_pow : (5 : ZMod N) ^ (j - i) = 1 := by
        have := congrArg Units.val hpow1
        simpa [Units.val_pow_eq_pow_val, hg_val] using this
      have hdvd : 2 ^ m ∣ (j - i) := hord5 ▸ orderOf_dvd_iff_pow_eq_one.mpr h5_pow
      have hle : 2 ^ m ≤ j - i := Nat.le_of_dvd hlt hdvd
      omega
    have hinj_g : Set.InjOn (fun j : ℕ => g ^ j) (Finset.range (2 ^ m)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases le_total i j with hij | hji
      · exact hinj_le i j hi hj hij heq
      · exact (hinj_le j i hj hi hji heq.symm).symm
    have hH0_card : H0.card = 2 ^ m := Finset.card_image_of_injOn hinj_g ▸ Finset.card_range _
    have hinj_neg : Set.InjOn (fun j : ℕ => -(g ^ j)) (Finset.range (2 ^ m)) := by
      intro i hi j hj heq
      exact hinj_g hi hj (neg_inj.mp heq)
    have hH1_card : H1.card = 2 ^ m := Finset.card_image_of_injOn hinj_neg ▸ Finset.card_range _
    have h4_dvd : 4 ∣ N := ⟨2 ^ m, by dsimp [N]; ring⟩
    let π4 := ZMod.castHom h4_dvd (ZMod 4)
    have hdisj : Disjoint H0 H1 := by
      rw [Finset.disjoint_left]
      intro u hu0 hu1
      rcases Finset.mem_image.mp hu0 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hu1 with ⟨j, _, hneg⟩
      have hval : (g : ZMod N) ^ i = -((g : ZMod N) ^ j) := by
        have := congrArg Units.val hneg.symm
        simpa [Units.val_pow_eq_pow_val] using this
      rw [hg_val] at hval
      have hmod4 := congrArg π4 hval
      simp only [map_pow, map_neg, map_ofNat] at hmod4
      have h5_4 : (5 : ZMod 4) = 1 := by decide
      rw [h5_4, one_pow, one_pow] at hmod4
      revert hmod4; decide
    have huniv : H0 ∪ H1 = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hH0_card, hH1_card, ZMod.card_units_eq_totient]
      dsimp [N]
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      have hexp : m + 2 - 1 = m + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hH0_ker : (H0.filter fun u => u ^ k = 1).card ≤ k := by
      let d := Nat.gcd (2 ^ m) k
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hk
      have hd_le_k : d ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
      let q := 2 ^ m / d
      have hq_mul : q * d = 2 ^ m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hq_pos : 0 < q := by
        by_contra hq0
        have hq_z : q = 0 := Nat.eq_zero_of_not_pos hq0
        rw [hq_z, zero_mul] at hq_mul
        have : 0 < 2 ^ m := by positivity
        omega
      have hsub_idx : (Finset.range (2 ^ m)).filter (fun j => (g ^ j) ^ k = 1) ⊆
          (Finset.range d).image (fun t => q * t) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have h5_jk : (5 : ZMod N) ^ (j * k) = 1 := by
          have := congrArg Units.val hj.2
          simpa [← pow_mul, Units.val_pow_eq_pow_val, hg_val] using this
        have hdvd_jk : 2 ^ m ∣ j * k := hord5 ▸ orderOf_dvd_iff_pow_eq_one.mpr h5_jk
        have hcop_qk : Nat.Coprime q (k / d) := Nat.coprime_div_gcd_div_gcd hd_pos
        have hqd_dvd : q * d ∣ j * ((k / d) * d) := by
          rwa [hq_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
        have hq_dvd_jk : q ∣ j * (k / d) := by
          have h1 : d * q ∣ d * (j * (k / d)) := by convert hqd_dvd using 1 <;> ring
          exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1
        have hq_dvd_j : q ∣ j := hcop_qk.dvd_of_dvd_mul_right hq_dvd_jk
        rcases hq_dvd_j with ⟨t, rfl⟩
        have ht_lt : t < d := by
          have : q * t < q * d := hq_mul.symm ▸ hj.1
          exact (Nat.mul_lt_mul_left hq_pos).mp this
        exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, rfl⟩
      have himg_filter : H0.filter (fun u => u ^ k = 1) =
          ((Finset.range (2 ^ m)).filter (fun j => (g ^ j) ^ k = 1)).image (fun j => g ^ j) := by
        ext u
        simp only [H0, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨j, hj, hj_eq⟩, huk⟩ => ⟨j, ⟨hj, hj_eq ▸ huk⟩, hj_eq⟩,
          fun ⟨j, ⟨hj, huk⟩, hj_eq⟩ => ⟨⟨j, hj, hj_eq⟩, hj_eq ▸ huk⟩⟩
      rw [himg_filter]
      calc (((Finset.range (2 ^ m)).filter (fun j => (g ^ j) ^ k = 1)).image (fun j => g ^ j)).card
          ≤ ((Finset.range (2 ^ m)).filter (fun j => (g ^ j) ^ k = 1)).card := Finset.card_image_le
        _ ≤ ((Finset.range d).image (fun t => q * t)).card := Finset.card_le_card hsub_idx
        _ ≤ (Finset.range d).card := Finset.card_image_le
        _ = d := Finset.card_range d
        _ ≤ k := hd_le_k
    have hH1_ker : (H1.filter fun u => u ^ k = 1).card ≤ k := by
      by_cases hne1 : (H1.filter fun u => u ^ k = 1).Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne1
        have hu₀_H1 := (Finset.mem_filter.mp hu₀).1
        have hu₀_k := (Finset.mem_filter.mp hu₀).2
        rcases Finset.mem_image.mp hu₀_H1 with ⟨j₀, hj₀, rfl⟩
        have hinj1 : (H1.filter fun u => u ^ k = 1).card ≤
            (H0.filter fun u => u ^ k = 1).card := by
          refine Finset.card_le_card_of_injOn (fun u => u * (-(g ^ j₀))⁻¹) ?_ ?_
          · intro u hu
            have hu_H1 := (Finset.mem_filter.mp hu).1
            have hu_k := (Finset.mem_filter.mp hu).2
            rcases Finset.mem_image.mp hu_H1 with ⟨j, hj, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter]
            refine ⟨?_, by rw [mul_pow, inv_pow, hu_k, hu₀_k, mul_inv_cancel]⟩
            have hneg_cancel : (-(g ^ j)) * (-(g ^ j₀))⁻¹ = g ^ j * (g ^ j₀)⁻¹ := by
              apply Units.ext
              have hinv : ((- (g ^ j₀) : (ZMod N)ˣ)⁻¹ : (ZMod N)ˣ) = -((g ^ j₀)⁻¹) := by
                apply mul_left_cancel (a := -(g ^ j₀))
                rw [mul_inv_cancel]
                apply Units.ext
                simp
              rw [hinv]
              simp
            rw [hneg_cancel]
            have hg_ord : g ^ (2 ^ m) = 1 := by
              apply Units.ext
              simpa [Units.val_pow_eq_pow_val, hg_val] using
                (hord5 ▸ pow_orderOf_eq_one (5 : ZMod N))
            let idx := (j + 2 ^ m - j₀) % (2 ^ m)
            have hj_lt := Finset.mem_range.mp hj
            have hj₀_lt := Finset.mem_range.mp hj₀
            refine Finset.mem_image.mpr
              ⟨idx, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
            apply mul_right_cancel (b := g ^ j₀)
            rw [inv_mul_cancel_right, ← pow_add]
            have hdiv_mod := Nat.div_add_mod (j + 2 ^ m - j₀) (2 ^ m)
            have hsum_idx : (2 ^ m) * ((j + 2 ^ m - j₀) / (2 ^ m)) + (idx + j₀) = j + 2 ^ m := by
              dsimp [idx] at *; omega
            calc g ^ (idx + j₀)
                = 1 * g ^ (idx + j₀) := (one_mul _).symm
              _ = (g ^ (2 ^ m)) ^ ((j + 2 ^ m - j₀) / (2 ^ m)) * g ^ (idx + j₀) := by
                  rw [hg_ord, one_pow]
              _ = g ^ ((2 ^ m) * ((j + 2 ^ m - j₀) / (2 ^ m)) + (idx + j₀)) := by
                  rw [← pow_mul, ← pow_add]
              _ = g ^ (j + 2 ^ m) := by rw [hsum_idx]
              _ = g ^ j * g ^ (2 ^ m) := pow_add g j (2 ^ m)
              _ = g ^ j := by rw [hg_ord, mul_one]
          · intro u₁ _ u₂ _ h
            exact mul_right_cancel h
        exact hinj1.trans hH0_ker
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne1, Finset.card_empty]
        exact Nat.zero_le k
    calc ((Finset.univ : Finset (ZMod N)ˣ).filter fun u => u ^ k = 1).card
        = ((H0 ∪ H1).filter fun u => u ^ k = 1).card := by rw [huniv]
      _ = (H0.filter (fun u => u ^ k = 1) ∪ H1.filter (fun u => u ^ k = 1)).card := by
          rw [Finset.filter_union]
      _ ≤ (H0.filter fun u => u ^ k = 1).card + (H1.filter fun u => u ^ k = 1).card :=
          Finset.card_union_le _ _
      _ ≤ k + k := Nat.add_le_add hH0_ker hH1_ker
      _ = 2 * k := by omega

/-- Prime-power unit `k`-th root bound `#{u ∈ (ZMod (p^e))ˣ : u^k = 1} ≤ 2 * k`. -/
lemma card_units_prime_pow_pow_eq_one_le {p : ℕ} (hp : p.Prime) (e k : ℕ) (hk : 1 ≤ k) :
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    ((Finset.univ : Finset (ZMod (p ^ e))ˣ).filter fun u => u ^ k = 1).card ≤ 2 * k := by
  intro _
  by_cases hp2 : p = 2
  · subst hp2
    exact card_units_two_pow_pow_eq_one_le e k hk
  · have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    exact (IsCyclic.card_pow_eq_one_le hk).trans (Nat.le_mul_of_pos_left k (by decide))

/-- Lemma 3.1 (Units form): For every `Q ≥ 1`, `k ≥ 1`, and `r ∈ (ZMod Q)ˣ`,
    `#{u ∈ (ZMod Q)ˣ : u^k = r} ≤ (2*k)^{ω(Q)}`. -/
theorem card_units_pow_eq_le (Q k : ℕ) [NeZero Q] (hk : 1 ≤ k) (r : (ZMod Q)ˣ) :
    ((Finset.univ : Finset (ZMod Q)ˣ).filter fun u => u ^ k = r).card ≤
      (2 * k) ^ Q.primeFactors.card := by
  classical
  have hQ_ne : Q ≠ 0 := NeZero.ne Q
  refine (card_pow_eq_le_card_pow_eq_one k r).trans ?_
  let P := Q.primeFactors
  have hne_p : ∀ p : P, NeZero (p.1 ^ Q.factorization p.1) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  let iso : (ZMod Q)ˣ ≃* ∀ p : P, (ZMod (p.1 ^ Q.factorization p.1))ˣ :=
    (Units.mapEquiv (ZMod.equivPi Q hQ_ne).toMulEquiv).trans MulEquiv.piUnits
  let Fp : ∀ p : P, Finset (ZMod (p.1 ^ Q.factorization p.1))ˣ :=
    fun p => Finset.univ.filter fun u => u ^ k = 1
  have hbij : ((Finset.univ : Finset (ZMod Q)ˣ).filter fun u => u ^ k = 1).card =
      (Fintype.piFinset Fp).card := by
    refine Finset.card_bij (fun u _ => iso u) ?_ ?_ ?_
    · intro u hu
      have huk := (Finset.mem_filter.mp hu).2
      rw [Fintype.mem_piFinset]
      intro p
      simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (iso u) ^ k = 1 := by rw [← map_pow, huk, map_one]
      exact congrFun this p
    · intro u₁ _ u₂ _ h
      exact iso.injective h
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨iso.symm f, ?_, iso.apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply iso.injective
      rw [map_pow, iso.apply_symm_apply, map_one]
      ext p
      have hfp : f p ^ k = 1 := (Finset.mem_filter.mp (hf p)).2
      exact congrArg Units.val hfp
  rw [hbij, Fintype.card_piFinset]
  calc ∏ p : P, (Fp p).card
      ≤ ∏ _p : P, (2 * k) := by
        gcongr with p _
        exact card_units_prime_pow_pow_eq_one_le (Nat.prime_of_mem_primeFactors p.2) _ k hk
    _ = (2 * k) ^ P.card := by simp [Finset.prod_const]

/-- Lemma 3.1 (Residue form on `Finset.range Q`):
    For `Q ≥ 1`, `k ≥ 1`, and `r : (ZMod Q)ˣ`, at most `(2*k)^{ω(Q)}` residues
    `t ∈ Finset.range Q` satisfy `Nat.Coprime t Q` and `(t : ZMod Q)^k = r`. -/
theorem card_coprime_pow_congr_le (Q k : ℕ) (hQ : 1 ≤ Q) (hk : 1 ≤ k) (r : (ZMod Q)ˣ) :
    ((Finset.range Q).filter fun t => Nat.Coprime t Q ∧ ((t : ZMod Q) ^ k = (r : ZMod Q))).card ≤
      (2 * k) ^ Q.primeFactors.card := by
  classical
  have : NeZero Q := ⟨by omega⟩
  by_cases hQ1 : Q = 1
  · subst hQ1
    have hle : ((Finset.range 1).filter fun t =>
        Nat.Coprime t 1 ∧ ((t : ZMod 1) ^ k = (r : ZMod 1))).card ≤ (Finset.range 1).card :=
      Finset.card_filter_le _ _
    simpa using hle
  · let S_res := (Finset.range Q).filter fun t => Nat.Coprime t Q ∧ ((t : ZMod Q) ^ k = (r : ZMod Q))
    let S_unit := (Finset.univ : Finset (ZMod Q)ˣ).filter fun u => u ^ k = r
    have hsub : S_res ⊆ S_unit.image (fun u : (ZMod Q)ˣ => ZMod.val u.val) := by
      intro t ht
      simp only [S_res, Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨ht_lt, hcop, hpow⟩
      have hval : ZMod.val (t : ZMod Q) = t := ZMod.val_natCast_of_lt ht_lt
      let u : (ZMod Q)ˣ := ZMod.unitsEquivCoprime.symm ⟨(t : ZMod Q), by simpa [hval] using hcop⟩
      have hu_val : u.val = (t : ZMod Q) := by simp [u, ZMod.unitsEquivCoprime]
      have hu_pow : u ^ k = r := by
        apply Units.ext
        simpa [Units.val_pow_eq_pow_val, hu_val] using hpow
      have hu_mem : u ∈ S_unit := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_pow⟩
      exact Finset.mem_image.mpr ⟨u, hu_mem, by rw [hu_val, hval]⟩
    calc S_res.card ≤ (S_unit.image fun u : (ZMod Q)ˣ => ZMod.val u.val).card := Finset.card_le_card hsub
      _ ≤ S_unit.card := Finset.card_image_le
      _ ≤ (2 * k) ^ Q.primeFactors.card := card_units_pow_eq_le Q k hk r

/-! ## 2. Lemma 3.2: Lagrange–Gauss 2D Sheared-Parallelogram & Difference Dichotomy -/

/-- Congruence lattice predicate `(Q : ℤ) ∣ (x - t * y)` on `ℤ × ℤ`. -/
def inCongLat (Q : ℕ) (t : ℤ) (xy : ℤ × ℤ) : Prop :=
  (Q : ℤ) ∣ (xy.1 - t * xy.2)

/-- Basis parametrization `(a, b) ↦ (a * Q + b * t, b)` of `inCongLat Q t`. -/
def latVec (Q : ℕ) (t : ℤ) (ab : ℤ × ℤ) : ℤ × ℤ :=
  (ab.1 * (Q : ℤ) + ab.2 * t, ab.2)

/-- Inverse coordinates `(x, y) ↦ ((x - t * y) / Q, y)` on `inCongLat Q t`. -/
def latCoords (Q : ℕ) (t : ℤ) (xy : ℤ × ℤ) : ℤ × ℤ :=
  ((xy.1 - t * xy.2) / (Q : ℤ), xy.2)

lemma latVec_latCoords {Q : ℕ} {t : ℤ} {xy : ℤ × ℤ} (h : inCongLat Q t xy) :
    latVec Q t (latCoords Q t xy) = xy := by
  rcases xy with ⟨x, y⟩
  unfold latVec latCoords inCongLat at *
  dsimp only
  have hdiv : ((x - t * y) / (Q : ℤ)) * (Q : ℤ) = x - t * y := Int.ediv_mul_cancel h
  ext
  · dsimp; linarith
  · dsimp

lemma latCoords_latVec {Q : ℕ} (hQ : 1 ≤ Q) (t : ℤ) (ab : ℤ × ℤ) :
    latCoords Q t (latVec Q t ab) = ab := by
  rcases ab with ⟨a, b⟩
  unfold latCoords latVec
  dsimp only
  have hsub : a * (Q : ℤ) + b * t - t * b = a * (Q : ℤ) := by ring
  rw [hsub, Int.mul_ediv_cancel a (by omega : (Q : ℤ) ≠ 0)]

lemma gcd_latCoords_eq_one {Q : ℕ} {t : ℤ} {xy : ℤ × ℤ}
    (hl : inCongLat Q t xy) (hprim : Int.gcd xy.1 xy.2 = 1) :
    Int.gcd (latCoords Q t xy).1 (latCoords Q t xy).2 = 1 := by
  let ab := latCoords Q t xy
  have hvec := latVec_latCoords hl
  change (ab.1 * (Q : ℤ) + ab.2 * t, ab.2) = xy at hvec
  have hx : xy.1 = ab.1 * (Q : ℤ) + ab.2 * t := (congrArg Prod.fst hvec).symm
  have hy : xy.2 = ab.2 := (congrArg Prod.snd hvec).symm
  let g := Int.gcd ab.1 ab.2
  have hg1 : (g : ℤ) ∣ ab.1 := Int.gcd_dvd_left ab.1 ab.2
  have hg2 : (g : ℤ) ∣ ab.2 := Int.gcd_dvd_right ab.1 ab.2
  have hgx : (g : ℤ) ∣ xy.1 := by
    rw [hx]
    exact dvd_add (dvd_mul_of_dvd_left hg1 _) (dvd_mul_of_dvd_left hg2 _)
  have hgy : (g : ℤ) ∣ xy.2 := hy ▸ hg2
  have hgdvd : g ∣ Int.gcd xy.1 xy.2 := Int.dvd_coe_gcd hgx hgy |> Int.ofNat_dvd.mp
  rw [hprim] at hgdvd
  exact Nat.eq_one_of_dvd_one hgdvd

/-- Sheared Euclidean map `T(a, b) = ((a*Q + b*(t - θ))/H₁, b/H₂)` in `ℝ × ℝ`. -/
noncomputable def transVec (Q : ℕ) (t : ℤ) (θ H₁ H₂ : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  ((ab.1 * (Q : ℝ) + ab.2 * ((t : ℝ) - θ)) / H₁, ab.2 / H₂)

/-- Squared Euclidean norm on `ℝ × ℝ`. -/
def normSq2 (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Euclidean inner product on `ℝ × ℝ`. -/
def inner2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

lemma lagrange_det_identity (u v : ℝ × ℝ) :
    (u.1 * v.2 - u.2 * v.1) ^ 2 + inner2 u v ^ 2 = normSq2 u * normSq2 v := by
  unfold inner2 normSq2
  ring

/-- Quadratic lower bounds for any Lagrange–Gauss reduced pair `(u, v)` in `ℝ²`. -/
lemma reduced_quad_lower {u v : ℝ × ℝ}
    (hu_pos : 0 < normSq2 u) (huv : normSq2 u ≤ normSq2 v)
    (hred : |inner2 u v| ≤ (1 / 2) * normSq2 u) (α β : ℝ) :
    (3 / 4) * α ^ 2 * normSq2 u ≤ normSq2 (α * u.1 + β * v.1, α * u.2 + β * v.2) ∧
    (3 / 4) * β ^ 2 * normSq2 v ≤ normSq2 (α * u.1 + β * v.1, α * u.2 + β * v.2) := by
  have hexpand : normSq2 (α * u.1 + β * v.1, α * u.2 + β * v.2) =
      α ^ 2 * normSq2 u + 2 * α * β * inner2 u v + β ^ 2 * normSq2 v := by
    unfold normSq2 inner2; ring
  have habs_in : -( |α| * |β| * normSq2 u ) ≤ 2 * α * β * inner2 u v := by
    have h1 : |2 * α * β * inner2 u v| ≤ 2 * |α| * |β| * ((1 / 2) * normSq2 u) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
    have h2 : 2 * |α| * |β| * ((1 / 2) * normSq2 u) = |α| * |β| * normSq2 u := by ring
    rw [h2] at h1
    exact neg_le_of_abs_le h1
  have hsq_a : |α| ^ 2 = α ^ 2 := sq_abs α
  have hsq_b : |β| ^ 2 = β ^ 2 := sq_abs β
  constructor
  · rw [hexpand]
    have hbv : β ^ 2 * normSq2 u ≤ β ^ 2 * normSq2 v :=
      mul_le_mul_of_nonneg_left huv (sq_nonneg β)
    have hcomp : 0 ≤ (|β| - (1 / 2) * |α|) ^ 2 := sq_nonneg _
    nlinarith
  · rw [hexpand]
    let Lu := Real.sqrt (normSq2 u)
    let Lv := Real.sqrt (normSq2 v)
    have hLu_pos : 0 < Lu := Real.sqrt_pos.mpr hu_pos
    have hLu_le_Lv : Lu ≤ Lv := Real.sqrt_le_sqrt huv
    have hLu_sq : Lu ^ 2 = normSq2 u := Real.sq_sqrt hu_pos.le
    have hLv_sq : Lv ^ 2 = normSq2 v := Real.sq_sqrt (hu_pos.le.trans huv)
    have hprod_le : |α| * |β| * normSq2 u ≤ (|α| * Lu) * (|β| * Lv) := by
      calc |α| * |β| * normSq2 u = |α| * |β| * (Lu * Lu) := by rw [← sq, hLu_sq]
        _ ≤ |α| * |β| * (Lu * Lv) := by
            gcongr
        _ = (|α| * Lu) * (|β| * Lv) := by ring
    have hcomp : 0 ≤ (|α| * Lu - (1 / 2) * (|β| * Lv)) ^ 2 := sq_nonneg _
    have ha_sq : (|α| * Lu) ^ 2 = α ^ 2 * normSq2 u := by rw [mul_pow, hsq_a, hLu_sq]
    have hb_sq : (|β| * Lv) ^ 2 = β ^ 2 * normSq2 v := by rw [mul_pow, hsq_b, hLv_sq]
    nlinarith

/-- Integer interval bound `#(Icc (-⌊B⌋) ⌊B⌋) ≤ 2 * B + 1` for `B ≥ 0`. -/
lemma card_Icc_neg_floor_floor_le {B : ℝ} (hB : 0 ≤ B) :
    ((Finset.Icc (-⌊B⌋) ⌊B⌋).card : ℝ) ≤ 2 * B + 1 := by
  have hf_nonneg : (0 : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by simpa using hB)
  have hf_le : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
  rw [Int.card_Icc]
  have hpos : 0 ≤ ⌊B⌋ + 1 - -⌊B⌋ := by omega
  have hcast : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - -⌊B⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos
  rw [hcast]
  push_cast
  linarith

set_option maxHeartbeats 800000 in
/-- Master 2D Congruence-Lattice Dichotomy (Lemma 3.2 + Theorem 3.4 `P - P` count):
    For any `Q ≥ 1`, `t : ℤ`, `θ : ℝ`, `H₁, H₂ > 0`, any finite set `PrimBox` of primitive points
    `(x, y) ∈ Λ_t` with `y > 0`, `|x - θ*y| ≤ H₁`, `|y| ≤ H₂`, and any finite set `DiffBox` of
    points `(u, v) ∈ Λ_t` with `|u - θ*v| ≤ 2*H₁`, `|v| ≤ 2*H₂`:
    either `PrimBox.card ≤ 1`, OR both `PrimBox.card ≤ 36 * H₁ * H₂ / Q` and
    `DiffBox.card ≤ 100 * H₁ * H₂ / Q`. -/
theorem sheared_lattice_dichotomy (Q : ℕ) (hQ : 1 ≤ Q) (t : ℤ) (θ H₁ H₂ : ℝ)
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (PrimBox : Finset (ℤ × ℤ))
    (hPrim : ∀ p ∈ PrimBox, 0 < p.2 ∧ Int.gcd p.1 p.2 = 1 ∧ inCongLat Q t p ∧
      |(p.1 : ℝ) - θ * (p.2 : ℝ)| ≤ H₁ ∧ |(p.2 : ℝ)| ≤ H₂)
    (DiffBox : Finset (ℤ × ℤ))
    (hDiff : ∀ p ∈ DiffBox, inCongLat Q t p ∧
      |(p.1 : ℝ) - θ * (p.2 : ℝ)| ≤ 2 * H₁ ∧ |(p.2 : ℝ)| ≤ 2 * H₂) :
    PrimBox.card ≤ 1 ∨
      ((PrimBox.card : ℝ) ≤ 36 * H₁ * H₂ / (Q : ℝ) ∧
       (DiffBox.card : ℝ) ≤ 100 * H₁ * H₂ / (Q : ℝ)) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let T := fun ab : ℤ × ℤ => transVec Q t θ H₁ H₂ (ab.1, ab.2)
  let Nsq := fun ab : ℤ × ℤ => normSq2 (T ab)
  have hNsq_pos : ∀ ab : ℤ × ℤ, ab ≠ (0, 0) → 0 < Nsq ab := by
    intro ab hab
    dsimp [Nsq, T, transVec, normSq2]
    by_cases hb0 : ab.2 = 0
    · have ha0 : ab.1 ≠ 0 := fun ha => hab (Prod.ext ha hb0)
      have h1 : (ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ) ≠ 0 := by
        rw [hb0]; simp [ha0, hQ_pos.ne']
      have hdiv : ((ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)) / H₁ ≠ 0 :=
        div_ne_zero h1 hH₁.ne'
      positivity
    · have hdiv : (ab.2 : ℝ) / H₂ ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hb0) hH₂.ne'
      positivity
  -- Step 1: Select a global minimizer `v₁ = (a₁, b₁)` of `Nsq` on `(ℤ × ℤ) \ {(0, 0)}`
  let R₀ : ℝ := (Q : ℝ) / H₁
  have hR₀_pos : 0 < R₀ := div_pos hQ_pos hH₁
  have hN10 : Nsq (1, 0) = R₀ ^ 2 := by dsimp [Nsq, T, transVec, normSq2, R₀]; ring
  let B_max : ℤ := ⌊R₀ * H₂⌋ + 1
  have hB_max_pos : (0 : ℤ) < B_max := by
    have : (0 : ℝ) ≤ R₀ * H₂ := by positivity
    have hf : (0 : ℤ) ≤ ⌊R₀ * H₂⌋ := Int.le_floor.mpr (by simpa using this)
    omega
  let A_max : ℤ := ⌊(Q : ℝ) + (B_max : ℝ) * |(t : ℝ) - θ|⌋ + 2
  have hA_max_ge1 : (1 : ℤ) ≤ A_max := by
    have : (0 : ℝ) ≤ (Q : ℝ) + (B_max : ℝ) * |(t : ℝ) - θ| := by positivity
    have hf : (0 : ℤ) ≤ ⌊(Q : ℝ) + (B_max : ℝ) * |(t : ℝ) - θ|⌋ := Int.le_floor.mpr (by simpa using this)
    omega
  let Cand : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-A_max) A_max ×ˢ Finset.Icc (-B_max) B_max).erase (0, 0))
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ Cand := by
    rw [Finset.mem_erase]
    refine ⟨by decide, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hA_max_ge1⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  obtain ⟨v₁, hv₁_mem, hv₁_min_cand⟩ := Finset.exists_min_image Cand Nsq ⟨(1, 0), h10_mem⟩
  have hv₁_ne : v₁ ≠ (0, 0) := (Finset.mem_erase.mp hv₁_mem).1
  have hv₁_le_R₀ : Nsq v₁ ≤ R₀ ^ 2 := hN10 ▸ hv₁_min_cand (1, 0) h10_mem
  have hv₁_global_min : ∀ ab : ℤ × ℤ, ab ≠ (0, 0) → Nsq v₁ ≤ Nsq ab := by
    intro ab hab
    by_cases hle : Nsq ab ≤ R₀ ^ 2
    · apply hv₁_min_cand ab
      rw [Finset.mem_erase]
      refine ⟨hab, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩⟩
      · -- `|ab.1| ≤ A_max`
        have hb_sq : ((ab.2 : ℝ) / H₂) ^ 2 ≤ R₀ ^ 2 := by
          dsimp [Nsq, T, transVec, normSq2] at hle
          linarith [sq_nonneg (((ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)) / H₁)]
        have hb_abs : |(ab.2 : ℝ)| ≤ R₀ * H₂ := by
          have h1 : |(ab.2 : ℝ) / H₂| ≤ R₀ := by
            simpa [abs_of_pos hR₀_pos] using (sq_le_sq.mp hb_sq)
          rwa [abs_div, abs_of_pos hH₂, div_le_iff₀ hH₂] at h1
        have hb_le_B : |(ab.2 : ℝ)| ≤ (B_max : ℝ) := by
          have hlt := Int.lt_floor_add_one (R₀ * H₂)
          dsimp [B_max]; push_cast; linarith
        have ha_sq : (((ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)) / H₁) ^ 2 ≤ R₀ ^ 2 := by
          dsimp [Nsq, T, transVec, normSq2] at hle
          linarith [sq_nonneg ((ab.2 : ℝ) / H₂)]
        have ha_num : |(ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)| ≤ (Q : ℝ) := by
          have h1 : |((ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)) / H₁| ≤ R₀ := by
            simpa [abs_of_pos hR₀_pos] using (sq_le_sq.mp ha_sq)
          rw [abs_div, abs_of_pos hH₁, div_le_iff₀ hH₁] at h1
          simpa [R₀, div_mul_cancel₀ _ hH₁.ne'] using h1
        have haQ_abs : |(ab.1 : ℝ)| * (Q : ℝ) ≤ (Q : ℝ) + (B_max : ℝ) * |(t : ℝ) - θ| := by
          have htri := abs_sub_le ((ab.1 : ℝ) * (Q : ℝ))
            ((ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)) 0
          have hdiff : (ab.1 : ℝ) * (Q : ℝ) -
              ((ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)) =
              -((ab.2 : ℝ) * ((t : ℝ) - θ)) := by ring
          rw [sub_zero, sub_zero, hdiff, abs_neg, abs_mul, abs_of_pos hQ_pos, abs_mul] at htri
          have hmul_b : |(ab.2 : ℝ)| * |(t : ℝ) - θ| ≤ (B_max : ℝ) * |(t : ℝ) - θ| :=
            mul_le_mul_of_nonneg_right hb_le_B (abs_nonneg _)
          linarith
        have ha_abs : |(ab.1 : ℝ)| ≤ (Q : ℝ) + (B_max : ℝ) * |(t : ℝ) - θ| := by
          have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
          nlinarith [abs_nonneg (ab.1 : ℝ)]
        have ha_lt : |(ab.1 : ℝ)| < (A_max : ℝ) := by
          have hlt := Int.lt_floor_add_one ((Q : ℝ) + (B_max : ℝ) * |(t : ℝ) - θ|)
          dsimp [A_max]; push_cast; linarith
        have h1 : -(A_max : ℝ) < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < (A_max : ℝ) := abs_lt.mp ha_lt
        exact ⟨le_of_lt (by exact_mod_cast h1.1), le_of_lt (by exact_mod_cast h1.2)⟩
      · -- `|ab.2| ≤ B_max`
        have hb_sq : ((ab.2 : ℝ) / H₂) ^ 2 ≤ R₀ ^ 2 := by
          dsimp [Nsq, T, transVec, normSq2] at hle
          linarith [sq_nonneg (((ab.1 : ℝ) * (Q : ℝ) + (ab.2 : ℝ) * ((t : ℝ) - θ)) / H₁)]
        have hb_abs : |(ab.2 : ℝ)| ≤ R₀ * H₂ := by
          have h1 : |(ab.2 : ℝ) / H₂| ≤ R₀ := by
            simpa [abs_of_pos hR₀_pos] using (sq_le_sq.mp hb_sq)
          rwa [abs_div, abs_of_pos hH₂, div_le_iff₀ hH₂] at h1
        have hb_lt : |(ab.2 : ℝ)| < (B_max : ℝ) := by
          have hlt := Int.lt_floor_add_one (R₀ * H₂)
          dsimp [B_max]; push_cast; linarith
        have h1 : -(B_max : ℝ) < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < (B_max : ℝ) := abs_lt.mp hb_lt
        exact ⟨le_of_lt (by exact_mod_cast h1.1), le_of_lt (by exact_mod_cast h1.2)⟩
    · exact hv₁_le_R₀.trans (le_of_lt (not_le.mp hle))
  -- Step 2: Primitivity of `v₁` and Bézout extension to a Lagrange–Gauss reduced basis `(v₁, v₂)`
  let a₁ := v₁.1
  let b₁ := v₁.2
  have hgcd_v₁ : Int.gcd a₁ b₁ = 1 := by
    let g := Int.gcd a₁ b₁
    have hg_pos : 1 ≤ g := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hg0
      have := Int.gcd_eq_zero_iff.mp hg0
      exact hv₁_ne (Prod.ext this.1 this.2)
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    let a₁' := a₁ / (g : ℤ)
    let b₁' := b₁ / (g : ℤ)
    have ha1_eq : a₁ = a₁' * (g : ℤ) := (Int.ediv_mul_cancel (Int.gcd_dvd_left a₁ b₁)).symm
    have hb1_eq : b₁ = b₁' * (g : ℤ) := (Int.ediv_mul_cancel (Int.gcd_dvd_right a₁ b₁)).symm
    have hv1'_ne : (a₁', b₁') ≠ (0, 0) := by
      intro h0
      simp only [Prod.mk.injEq] at h0
      rw [h0.1, zero_mul] at ha1_eq
      rw [h0.2, zero_mul] at hb1_eq
      exact hv₁_ne (Prod.ext ha1_eq hb1_eq)
    have hscale : Nsq v₁ = ((g : ℝ) ^ 2) * Nsq (a₁', b₁') := by
      dsimp [Nsq, T, transVec, normSq2]
      change (((a₁ : ℝ) * (Q : ℝ) + (b₁ : ℝ) * ((t : ℝ) - θ)) / H₁) ^ 2 + ((b₁ : ℝ) / H₂) ^ 2 = _
      have ha_r : (a₁ : ℝ) = (a₁' : ℝ) * (g : ℝ) := by exact_mod_cast ha1_eq
      have hb_r : (b₁ : ℝ) = (b₁' : ℝ) * (g : ℝ) := by exact_mod_cast hb1_eq
      rw [ha_r, hb_r]; ring
    have hmin' := hv₁_global_min (a₁', b₁') hv1'_ne
    have hpos' := hNsq_pos (a₁', b₁') hv1'_ne
    have hg_sq : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
      nlinarith
    nlinarith
  let u₀ := Int.gcdA a₁ b₁
  let v₀ := Int.gcdB a₁ b₁
  have hbezout : a₁ * u₀ + b₁ * v₀ = 1 := by
    have h := Int.gcd_eq_gcd_ab a₁ b₁
    rw [hgcd_v₁] at h
    exact_mod_cast h.symm
  let w₂ : ℤ × ℤ := (-v₀, u₀)
  let N₁ := Nsq v₁
  have hN₁_pos : 0 < N₁ := hNsq_pos v₁ hv₁_ne
  let q_shift : ℤ := ⌊inner2 (T v₁) (T w₂) / N₁ + 1 / 2⌋
  let a₂ : ℤ := -v₀ - q_shift * a₁
  let b₂ : ℤ := u₀ - q_shift * b₁
  let v₂ : ℤ × ℤ := (a₂, b₂)
  have hdet_int : a₁ * b₂ - b₁ * a₂ = 1 := by
    dsimp [a₂, b₂]
    linear_combination hbezout
  have hv₂_ne : v₂ ≠ (0, 0) := by
    intro h0
    simp only [v₂, Prod.mk.injEq] at h0
    rw [h0.1, h0.2] at hdet_int
    omega
  let N₂ := Nsq v₂
  have hN₁_le_N₂ : N₁ ≤ N₂ := hv₁_global_min v₂ hv₂_ne
  have hT_v₂ : T v₂ = ((T w₂).1 - (q_shift : ℝ) * (T v₁).1, (T w₂).2 - (q_shift : ℝ) * (T v₁).2) := by
    dsimp [T, v₂, w₂, a₂, b₂, transVec, a₁, b₁]
    push_cast
    ext <;> dsimp <;> ring
  have hred : |inner2 (T v₁) (T v₂)| ≤ (1 / 2) * N₁ := by
    have hin : inner2 (T v₁) (T v₂) = inner2 (T v₁) (T w₂) - (q_shift : ℝ) * N₁ := by
      rw [hT_v₂]
      dsimp [inner2, N₁, Nsq, normSq2]
      ring
    rw [hin]
    have hfl_le : (q_shift : ℝ) ≤ inner2 (T v₁) (T w₂) / N₁ + 1 / 2 := Int.floor_le _
    have hfl_gt : inner2 (T v₁) (T w₂) / N₁ + 1 / 2 < (q_shift : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_right hfl_le hN₁_pos.le
      rw [add_mul, div_mul_cancel₀ _ hN₁_pos.ne'] at this
      linarith
    · have := mul_lt_mul_of_pos_right hfl_gt hN₁_pos
      rw [add_mul, div_mul_cancel₀ _ hN₁_pos.ne', add_mul, one_mul] at this
      linarith
  have hdet_real : (T v₁).1 * (T v₂).2 - (T v₁).2 * (T v₂).1 = (Q : ℝ) / (H₁ * H₂) := by
    dsimp [T, v₂, transVec, a₁, b₁]
    have hdet_r : (v₁.1 : ℝ) * (b₂ : ℝ) - (v₁.2 : ℝ) * (a₂ : ℝ) = 1 := by exact_mod_cast hdet_int
    field_simp [hH₁.ne', hH₂.ne']
    linear_combination (Q : ℝ) * hdet_r
  have hhadamard : ((Q : ℝ) / (H₁ * H₂)) ^ 2 ≤ N₁ * N₂ := by
    have hlag := lagrange_det_identity (T v₁) (T v₂)
    rw [hdet_real] at hlag
    dsimp [N₁, N₂, Nsq]
    linarith [sq_nonneg (inner2 (T v₁) (T v₂))]
  -- Basis representation of any `xy ∈ inCongLat Q t`
  let sCoord (xy : ℤ × ℤ) : ℤ := (latCoords Q t xy).1 * b₂ - (latCoords Q t xy).2 * a₂
  let rCoord (xy : ℤ × ℤ) : ℤ := a₁ * (latCoords Q t xy).2 - b₁ * (latCoords Q t xy).1
  have hab_decomp : ∀ ab : ℤ × ℤ,
      ab.1 = (ab.1 * b₂ - ab.2 * a₂) * a₁ + (a₁ * ab.2 - b₁ * ab.1) * a₂ ∧
      ab.2 = (ab.1 * b₂ - ab.2 * a₂) * b₁ + (a₁ * ab.2 - b₁ * ab.1) * b₂ := by
    intro ab
    constructor
    · calc ab.1 = ab.1 * 1 := (mul_one _).symm
        _ = ab.1 * (a₁ * b₂ - b₁ * a₂) := by rw [hdet_int]
        _ = (ab.1 * b₂ - ab.2 * a₂) * a₁ + (a₁ * ab.2 - b₁ * ab.1) * a₂ := by ring
    · calc ab.2 = ab.2 * 1 := (mul_one _).symm
        _ = ab.2 * (a₁ * b₂ - b₁ * a₂) := by rw [hdet_int]
        _ = (ab.1 * b₂ - ab.2 * a₂) * b₁ + (a₁ * ab.2 - b₁ * ab.1) * b₂ := by ring
  have hsr_inj_on_lat : ∀ p₁ p₂ : ℤ × ℤ, inCongLat Q t p₁ → inCongLat Q t p₂ →
      (sCoord p₁, rCoord p₁) = (sCoord p₂, rCoord p₂) → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ heq
    simp only [Prod.mk.injEq] at heq
    have hab1 := hab_decomp (latCoords Q t p₁)
    have hab2 := hab_decomp (latCoords Q t p₂)
    change (latCoords Q t p₁).1 = sCoord p₁ * a₁ + rCoord p₁ * a₂ ∧
      (latCoords Q t p₁).2 = sCoord p₁ * b₁ + rCoord p₁ * b₂ at hab1
    change (latCoords Q t p₂).1 = sCoord p₂ * a₁ + rCoord p₂ * a₂ ∧
      (latCoords Q t p₂).2 = sCoord p₂ * b₁ + rCoord p₂ * b₂ at hab2
    have hcoords : latCoords Q t p₁ = latCoords Q t p₂ := by
      ext
      · rw [hab1.1, hab2.1, heq.1, heq.2]
      · rw [hab1.2, hab2.2, heq.1, heq.2]
    rw [← latVec_latCoords hp₁, ← latVec_latCoords hp₂, hcoords]
  have hnorm_bound : ∀ (p : ℤ × ℤ) (K : ℝ), 0 ≤ K → inCongLat Q t p →
      |(p.1 : ℝ) - θ * (p.2 : ℝ)| ≤ K * H₁ → |(p.2 : ℝ)| ≤ K * H₂ →
      (3 / 4) * (sCoord p : ℝ) ^ 2 * N₁ ≤ 2 * K ^ 2 ∧
      (3 / 4) * (rCoord p : ℝ) ^ 2 * N₂ ≤ 2 * K ^ 2 := by
    intro p K hK hlat hx hy
    let ab := latCoords Q t p
    have hvec := latVec_latCoords hlat
    have hp1 : p.1 = ab.1 * (Q : ℤ) + ab.2 * t := (congrArg Prod.fst hvec).symm
    have hp2 : p.2 = ab.2 := (congrArg Prod.snd hvec).symm
    have hTab_eq : T ab = ((sCoord p : ℝ) * (T v₁).1 + (rCoord p : ℝ) * (T v₂).1,
        (sCoord p : ℝ) * (T v₁).2 + (rCoord p : ℝ) * (T v₂).2) := by
      have hab := hab_decomp ab
      change ab.1 = sCoord p * a₁ + rCoord p * a₂ ∧ ab.2 = sCoord p * b₁ + rCoord p * b₂ at hab
      dsimp [T, transVec, v₂, a₁, b₁]
      rw [hab.1, hab.2]
      push_cast
      ext <;> dsimp <;> ring
    have hTab_norm : normSq2 (T ab) ≤ 2 * K ^ 2 := by
      have hc1 : (T ab).1 = ((p.1 : ℝ) - θ * (p.2 : ℝ)) / H₁ := by
        dsimp [T, transVec]
        rw [hp1, hp2]; push_cast; ring
      have hc2 : (T ab).2 = (p.2 : ℝ) / H₂ := by dsimp [T, transVec]; rw [hp2]
      unfold normSq2
      rw [hc1, hc2]
      have h1 : (((p.1 : ℝ) - θ * (p.2 : ℝ)) / H₁) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        have habs : |((p.1 : ℝ) - θ * (p.2 : ℝ)) / H₁| ≤ K := by
          rwa [abs_div, abs_of_pos hH₁, div_le_iff₀ hH₁]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have h2 : ((p.2 : ℝ) / H₂) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        have habs : |(p.2 : ℝ) / H₂| ≤ K := by
          rwa [abs_div, abs_of_pos hH₂, div_le_iff₀ hH₂]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    have hq := reduced_quad_lower hN₁_pos hN₁_le_N₂ hred (sCoord p : ℝ) (rCoord p : ℝ)
    rw [← hTab_eq] at hq
    exact ⟨hq.1.trans hTab_norm, hq.2.trans hTab_norm⟩
  -- Step 3: Dichotomy on `N₂ ≥ 3` vs `N₂ < 3`
  by_cases hN₂_big : 3 ≤ N₂
  · -- Case 1: `N₂ ≥ 3` forces `rCoord p = 0` on `PrimBox`, hence `PrimBox.card ≤ 1`
    left
    by_cases hP_ne : PrimBox.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hP_ne
      have hsub_singleton : PrimBox ⊆ {p₀} := by
        intro p hp
        rw [Finset.mem_singleton]
        have hp_prop := hPrim p hp
        have hp₀_prop := hPrim p₀ hp₀
        have hb_p := hnorm_bound p 1 zero_le_one hp_prop.2.2.1
          (by simpa using hp_prop.2.2.2.1) (by simpa using hp_prop.2.2.2.2)
        have hb_p₀ := hnorm_bound p₀ 1 zero_le_one hp₀_prop.2.2.1
          (by simpa using hp₀_prop.2.2.2.1) (by simpa using hp₀_prop.2.2.2.2)
        have hr_zero : ∀ q_pt : ℤ × ℤ, (3 / 4) * (rCoord q_pt : ℝ) ^ 2 * N₂ ≤ 2 * 1 ^ 2 →
            rCoord q_pt = 0 := by
          intro q_pt hr_ineq
          by_contra hr_ne
          have hr_sq1 : (1 : ℝ) ≤ (rCoord q_pt : ℝ) ^ 2 := by
            rcases lt_or_gt_of_ne hr_ne with hlt | hgt
            · have hle : rCoord q_pt ≤ -1 := by omega
              have hle_r : (rCoord q_pt : ℝ) ≤ -1 := by exact_mod_cast hle
              nlinarith
            · have hge : 1 ≤ rCoord q_pt := by omega
              have hge_r : (1 : ℝ) ≤ (rCoord q_pt : ℝ) := by exact_mod_cast hge
              nlinarith
          nlinarith
        have hr_p : rCoord p = 0 := hr_zero p hb_p.2
        have hr_p₀ : rCoord p₀ = 0 := hr_zero p₀ hb_p₀.2
        -- When `rCoord q_pt = 0` and `gcd = 1`, `|sCoord q_pt| = 1`
        have hs_unit : ∀ q_pt : ℤ × ℤ, inCongLat Q t q_pt → Int.gcd q_pt.1 q_pt.2 = 1 →
            rCoord q_pt = 0 → sCoord q_pt = 1 ∨ sCoord q_pt = -1 := by
          intro q_pt hlat hgcd hr0
          have hgcd_ab := gcd_latCoords_eq_one hlat hgcd
          have hab := hab_decomp (latCoords Q t q_pt)
          change (latCoords Q t q_pt).1 = sCoord q_pt * a₁ + rCoord q_pt * a₂ ∧
            (latCoords Q t q_pt).2 = sCoord q_pt * b₁ + rCoord q_pt * b₂ at hab
          rcases hab with ⟨hab1, hab2⟩
          rw [hr0, zero_mul, add_zero] at hab1 hab2
          have hdvd1 : (sCoord q_pt).natAbs ∣ (latCoords Q t q_pt).1.natAbs := by
            rw [hab1, Int.natAbs_mul]; exact dvd_mul_right _ _
          have hdvd2 : (sCoord q_pt).natAbs ∣ (latCoords Q t q_pt).2.natAbs := by
            rw [hab2, Int.natAbs_mul]; exact dvd_mul_right _ _
          have hdvd_g : (sCoord q_pt).natAbs ∣ Int.gcd (latCoords Q t q_pt).1 (latCoords Q t q_pt).2 :=
            Nat.dvd_gcd hdvd1 hdvd2
          rw [hgcd_ab] at hdvd_g
          have habs1 : (sCoord q_pt).natAbs = 1 := Nat.eq_one_of_dvd_one hdvd_g
          exact Int.natAbs_eq_iff.mp habs1
        have hy_eq : ∀ q_pt : ℤ × ℤ, inCongLat Q t q_pt → rCoord q_pt = 0 →
            q_pt.2 = sCoord q_pt * b₁ := by
          intro q_pt hlat hr0
          have hab := (hab_decomp (latCoords Q t q_pt)).2
          change (latCoords Q t q_pt).2 = sCoord q_pt * b₁ + rCoord q_pt * b₂ at hab
          rw [hr0, zero_mul, add_zero] at hab
          exact hab
        have hy_p := hy_eq p hp_prop.2.2.1 hr_p
        have hy_p₀ := hy_eq p₀ hp₀_prop.2.2.1 hr_p₀
        have hp_pos : 0 < p.2 := hp_prop.1
        have hp₀_pos : 0 < p₀.2 := hp₀_prop.1
        have hs_eq : sCoord p = sCoord p₀ := by
          rcases hs_unit p hp_prop.2.2.1 hp_prop.2.1 hr_p with hsp | hsp <;>
          rcases hs_unit p₀ hp₀_prop.2.2.1 hp₀_prop.2.1 hr_p₀ with hsp₀ | hsp₀ <;>
          rw [hsp] at hy_p ⊢ <;> rw [hsp₀] at hy_p₀ ⊢ <;> omega
        exact hsr_inj_on_lat p p₀ hp_prop.2.2.1 hp₀_prop.2.2.1 (Prod.ext hs_eq (hr_p.trans hr_p₀.symm))
      exact (Finset.card_le_card hsub_singleton).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.card_empty]
      exact Nat.zero_le 1
  · -- Case 2: `N₂ < 3`, hence `L₁ ≤ L₂ < √3 < 2` and Hadamard gives both box bounds!
    right
    have hN₂_lt3 : N₂ < 3 := not_le.mp hN₂_big
    let L₁ := Real.sqrt N₁
    let L₂ := Real.sqrt N₂
    have hL₁_pos : 0 < L₁ := Real.sqrt_pos.mpr hN₁_pos
    have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (hN₁_pos.trans_le hN₁_le_N₂)
    have hL₂_lt2 : L₂ < 2 := by
      have : Real.sqrt N₂ < Real.sqrt (2 ^ 2) :=
        Real.sqrt_lt_sqrt (hN₁_pos.le.trans hN₁_le_N₂) (by norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hL₁_lt2 : L₁ < 2 := (Real.sqrt_le_sqrt hN₁_le_N₂).trans_lt hL₂_lt2
    have hprod_L : (Q : ℝ) / (H₁ * H₂) ≤ L₁ * L₂ := by
      have h := Real.sqrt_le_sqrt hhadamard
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul hN₁_pos.le] at h
      exact h
    have hinv_prod : (1 / L₁) * (1 / L₂) ≤ H₁ * H₂ / (Q : ℝ) := by
      rw [one_div_mul_one_div, div_le_div_iff₀ (mul_pos hL₁_pos hL₂_pos) hQ_pos, one_mul]
      have := (div_le_iff₀ (mul_pos hH₁ hH₂)).mp hprod_L
      linarith
    -- General box-counting helper for scale `K ∈ {1, 2}`
    have hbox_count : ∀ (Box : Finset (ℤ × ℤ)) (K : ℝ), 0 < K →
        (∀ p ∈ Box, inCongLat Q t p ∧ |(p.1 : ℝ) - θ * (p.2 : ℝ)| ≤ K * H₁ ∧ |(p.2 : ℝ)| ≤ K * H₂) →
        (Box.card : ℝ) ≤ (4 * K / L₁ + 1) * (4 * K / L₂ + 1) := by
      intro Box K hK hBox
      let Bs : ℝ := 2 * K / L₁
      let Br : ℝ := 2 * K / L₂
      have hBs_pos : 0 ≤ Bs := by positivity
      have hBr_pos : 0 ≤ Br := by positivity
      let Grid : Finset (ℤ × ℤ) := Finset.Icc (-⌊Bs⌋) ⌊Bs⌋ ×ˢ Finset.Icc (-⌊Br⌋) ⌊Br⌋
      have hinj_grid : Box.card ≤ Grid.card := by
        refine Finset.card_le_card_of_injOn (fun p => (sCoord p, rCoord p)) ?_ ?_
        · intro p hp
          have hp' := hBox p hp
          have hnb := hnorm_bound p K hK.le hp'.1 hp'.2.1 hp'.2.2
          have hs_sq : ((sCoord p : ℝ) * L₁) ^ 2 ≤ (2 * K) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hN₁_pos.le]
            nlinarith
          have hr_sq : ((rCoord p : ℝ) * L₂) ^ 2 ≤ (2 * K) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hN₁_pos.le.trans hN₁_le_N₂)]
            nlinarith
          have hs_abs : |(sCoord p : ℝ)| ≤ Bs := by
            have h1 : |(sCoord p : ℝ) * L₁| ≤ 2 * K := by
              simpa [abs_of_pos (by positivity : 0 < 2 * K)] using (sq_le_sq.mp hs_sq)
            rwa [abs_mul, abs_of_pos hL₁_pos, ← le_div_iff₀ hL₁_pos] at h1
          have hr_abs : |(rCoord p : ℝ)| ≤ Br := by
            have h1 : |(rCoord p : ℝ) * L₂| ≤ 2 * K := by
              simpa [abs_of_pos (by positivity : 0 < 2 * K)] using (sq_le_sq.mp hr_sq)
            rwa [abs_mul, abs_of_pos hL₂_pos, ← le_div_iff₀ hL₂_pos] at h1
          have hs_mem : sCoord p ∈ Finset.Icc (-⌊Bs⌋) ⌊Bs⌋ := by
            have h := abs_le.mp hs_abs
            have hneg : -sCoord p ≤ ⌊Bs⌋ := Int.le_floor.mpr (by push_cast; linarith)
            exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr h.2⟩
          have hr_mem : rCoord p ∈ Finset.Icc (-⌊Br⌋) ⌊Br⌋ := by
            have h := abs_le.mp hr_abs
            have hneg : -rCoord p ≤ ⌊Br⌋ := Int.le_floor.mpr (by push_cast; linarith)
            exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr h.2⟩
          exact Finset.mem_product.mpr ⟨hs_mem, hr_mem⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          exact hsr_inj_on_lat p₁ p₂ (hBox p₁ hp₁).1 (hBox p₂ hp₂).1 heq
      calc (Box.card : ℝ)
          ≤ (Grid.card : ℝ) := by exact_mod_cast hinj_grid
        _ = ((Finset.Icc (-⌊Bs⌋) ⌊Bs⌋).card : ℝ) * ((Finset.Icc (-⌊Br⌋) ⌊Br⌋).card : ℝ) := by
            dsimp only [Grid]
            rw [Finset.card_product, Nat.cast_mul]
        _ ≤ (2 * Bs + 1) * (2 * Br + 1) :=
            mul_le_mul (card_Icc_neg_floor_floor_le hBs_pos) (card_Icc_neg_floor_floor_le hBr_pos)
              (Nat.cast_nonneg _) (by linarith)
        _ = (4 * K / L₁ + 1) * (4 * K / L₂ + 1) := by dsimp [Bs, Br]; ring
    have h1_lt_L₁ : 1 ≤ 2 / L₁ := by rw [le_div_iff₀ hL₁_pos]; linarith
    have h1_lt_L₂ : 1 ≤ 2 / L₂ := by rw [le_div_iff₀ hL₂_pos]; linarith
    constructor
    · -- `K = 1`: `(4/L₁ + 1)(4/L₂ + 1) ≤ (6/L₁)(6/L₂) = 36 * (1/L₁)*(1/L₂) ≤ 36*H₁*H₂/Q`
      have hc1 := hbox_count PrimBox 1 zero_lt_one fun p hp =>
        ⟨(hPrim p hp).2.2.1, by simpa using (hPrim p hp).2.2.2.1, by simpa using (hPrim p hp).2.2.2.2⟩
      calc (PrimBox.card : ℝ)
          ≤ (4 * 1 / L₁ + 1) * (4 * 1 / L₂ + 1) := hc1
        _ ≤ (4 / L₁ + 2 / L₁) * (4 / L₂ + 2 / L₂) := by
            have a1 : 4 * 1 / L₁ + 1 ≤ 4 / L₁ + 2 / L₁ := by linarith
            have a2 : 4 * 1 / L₂ + 1 ≤ 4 / L₂ + 2 / L₂ := by linarith
            exact mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = 36 * ((1 / L₁) * (1 / L₂)) := by ring
        _ ≤ 36 * (H₁ * H₂ / (Q : ℝ)) := mul_le_mul_of_nonneg_left hinv_prod (by norm_num)
        _ = 36 * H₁ * H₂ / (Q : ℝ) := by ring
    · -- `K = 2`: `(8/L₁ + 1)(8/L₂ + 1) ≤ (10/L₁)(10/L₂) = 100 * (1/L₁)*(1/L₂) ≤ 100*H₁*H₂/Q`
      have hc2 := hbox_count DiffBox 2 zero_lt_two hDiff
      calc (DiffBox.card : ℝ)
          ≤ (4 * 2 / L₁ + 1) * (4 * 2 / L₂ + 1) := hc2
        _ ≤ (8 / L₁ + 2 / L₁) * (8 / L₂ + 2 / L₂) := by
            have a1 : 4 * 2 / L₁ + 1 ≤ 8 / L₁ + 2 / L₁ := by linarith
            have a2 : 4 * 2 / L₂ + 1 ≤ 8 / L₂ + 2 / L₂ := by linarith
            exact mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = 100 * ((1 / L₁) * (1 / L₂)) := by ring
        _ ≤ 100 * (H₁ * H₂ / (Q : ℝ)) := mul_le_mul_of_nonneg_left hinv_prod (by norm_num)
        _ = 100 * H₁ * H₂ / (Q : ℝ) := by ring

/-- Lemma 3.2: Primitive lattice points in a sheared parallelogram satisfy
    `#PrimBox ≤ 1 + 36 * H₁ * H₂ / Q`. -/
theorem card_prim_sheared_lattice_le (Q : ℕ) (hQ : 1 ≤ Q) (t : ℤ) (θ H₁ H₂ : ℝ)
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (PrimBox : Finset (ℤ × ℤ))
    (hPrim : ∀ p ∈ PrimBox, 0 < p.2 ∧ Int.gcd p.1 p.2 = 1 ∧ inCongLat Q t p ∧
      |(p.1 : ℝ) - θ * (p.2 : ℝ)| ≤ H₁ ∧ |(p.2 : ℝ)| ≤ H₂) :
    (PrimBox.card : ℝ) ≤ 1 + 36 * H₁ * H₂ / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  rcases sheared_lattice_dichotomy Q hQ t θ H₁ H₂ hH₁ hH₂ PrimBox hPrim ∅
    (fun _ hp => absurd hp (Finset.notMem_empty _)) with h1 | ⟨h36, _⟩
  · have h1r : (PrimBox.card : ℝ) ≤ 1 := by exact_mod_cast h1
    have hnonneg : 0 ≤ 36 * H₁ * H₂ / (Q : ℝ) := by positivity
    linarith
  · linarith

end AbcElem916
