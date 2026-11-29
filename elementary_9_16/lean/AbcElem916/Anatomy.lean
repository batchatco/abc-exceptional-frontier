module

public import AbcElem916.CertSpec
public import AbcElem916.Basic
public import AbcElem916.AdditiveEnergy

/-!
# Fixed-Cutoff `d₀ = 6` Multiplicative Anatomy & Base-Row Soundness (`AbcElem916.Anatomy`)

Formalizes:
1. Exact prime-multiplicity block/tail decomposition (`block h n` for `1 ≤ h ≤ 6` and `tailPart n`
   for `e ≥ 7`), proving `tailPart n * ∏_{h=1}^6 (block h n)^h = n` and `(rad (tailPart n))^7 ≤ tailPart n`.
2. Bitmask (`maskVal`, `maskRad`) and multiplicity-list (`multBase`, `multCofactor`) factorizations
   shared across all four disjunction families (`GoN`, `stCL`, `diffCL`, `qcoll`).
3. Dyadic cell partition `cellGrid Y` (`6 * (Nat.log 2 Y + 2)^24` cells, including fixed `S₃`
   radical-sorting permutation `perm < 6`), the 31-variable multiplicative vector `cellVec Y c`
   (`∀ j, 1 ≤ cellVec Y c j`), `evalCoeffs`, `RowHolds`, and soundness of all 30 base rows in
   `baseRows60`.
-/

@[expose] public section

namespace AbcElem916

open Finset

/-! ## 1. Prime-Multiplicity Blocks `u_h(n)` (`1 ≤ h ≤ 6`) and Tail `n_tail` (`e ≥ 7`) -/

/-- Squarefree product `u_h(n) = ∏_{v_p(n) = h} p` of primes dividing `n` to exact multiplicity `h`. -/
def block (h n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = h), p

/-- Tail factor `n_tail = ∏_{v_p(n) ≥ 7} p^{v_p(n)}` collecting prime powers of multiplicity `≥ 7`. -/
def tailPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 7 ≤ n.factorization p), p ^ n.factorization p

lemma block_pos (h n : ℕ) : 0 < block h n := by
  unfold block
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma block_ne_zero (h n : ℕ) : block h n ≠ 0 :=
  (block_pos h n).ne'

lemma tailPart_pos (n : ℕ) : 0 < tailPart n := by
  unfold tailPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma tailPart_ne_zero (n : ℕ) : tailPart n ≠ 0 :=
  (tailPart_pos n).ne'

lemma dvd_block_iff {q : ℕ} (hq : q.Prime) (h n : ℕ) :
    q ∣ block h n ↔ q ∈ n.primeFactors.filter (fun p => n.factorization p = h) := by
  unfold block
  constructor
  · intro hdvd
    rcases (hq.prime.dvd_finsetProd_iff id).mp hdvd with ⟨p, hp, hqp⟩
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have heq : q = p := ((Nat.dvd_prime hp_prime).mp hqp).resolve_left hq.ne_one
    rwa [heq]
  · intro hmem
    exact Finset.dvd_prod_of_mem (fun x => x) hmem

lemma dvd_tailPart_iff {q : ℕ} (hq : q.Prime) (n : ℕ) :
    q ∣ tailPart n ↔ q ∈ n.primeFactors.filter (fun p => 7 ≤ n.factorization p) := by
  unfold tailPart
  constructor
  · intro hdvd
    rcases (hq.prime.dvd_finsetProd_iff (fun p => p ^ n.factorization p)).mp hdvd with ⟨p, hp, hqp⟩
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hqp
    have heq : q = p := ((Nat.dvd_prime hp_prime).mp hq_dvd_p).resolve_left hq.ne_one
    rwa [heq]
  · intro hmem
    have hge7 := (Finset.mem_filter.mp hmem).2
    have hqp : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    exact dvd_trans hqp (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hmem)

lemma primeFactors_block (h n : ℕ) :
    (block h n).primeFactors = n.primeFactors.filter (fun p => n.factorization p = h) := by
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero (block_ne_zero h n)]
  constructor
  · rintro ⟨hq, hdvd⟩
    exact (dvd_block_iff hq h n).mp hdvd
  · intro hmem
    have hq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
    exact ⟨hq, (dvd_block_iff hq h n).mpr hmem⟩

lemma primeFactors_tailPart (n : ℕ) :
    (tailPart n).primeFactors = n.primeFactors.filter (fun p => 7 ≤ n.factorization p) := by
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero (tailPart_ne_zero n)]
  constructor
  · rintro ⟨hq, hdvd⟩
    exact (dvd_tailPart_iff hq n).mp hdvd
  · intro hmem
    have hq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
    exact ⟨hq, (dvd_tailPart_iff hq n).mpr hmem⟩

@[simp]
lemma rad_block (h n : ℕ) : rad (block h n) = block h n := by
  unfold rad
  rw [primeFactors_block, block]

lemma rad_tailPart_eq (n : ℕ) :
    rad (tailPart n) = ∏ p ∈ n.primeFactors.filter (fun p => 7 ≤ n.factorization p), p := by
  unfold rad
  rw [primeFactors_tailPart]

/-- Crucial `d₀ = 6` tail-exponent inequality `(rad (tailPart n))^7 ≤ tailPart n`. -/
theorem rad_tailPart_pow_seven_le (n : ℕ) : (rad (tailPart n)) ^ 7 ≤ tailPart n := by
  rw [rad_tailPart_eq, ← Finset.prod_pow]
  unfold tailPart
  refine Finset.prod_le_prod fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hge7 := (Finset.mem_filter.mp hp).2
  exact Nat.pow_le_pow_right hp_prime.pos hge7

lemma coprime_block_block {h₁ h₂ : ℕ} (hne : h₁ ≠ h₂) (n : ℕ) :
    Nat.Coprime (block h₁ n) (block h₂ n) := by
  rw [Nat.Coprime]
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hd1 := (dvd_block_iff hp h₁ n).mp (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
  have hd2 := (dvd_block_iff hp h₂ n).mp (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
  have e1 := (Finset.mem_filter.mp hd1).2
  have e2 := (Finset.mem_filter.mp hd2).2
  omega

lemma coprime_block_tailPart {h : ℕ} (hh : h ≤ 6) (n : ℕ) :
    Nat.Coprime (block h n) (tailPart n) := by
  rw [Nat.Coprime]
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hd1 := (dvd_block_iff hp h n).mp (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
  have hd2 := (dvd_tailPart_iff hp n).mp (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
  have e1 := (Finset.mem_filter.mp hd1).2
  have e2 := (Finset.mem_filter.mp hd2).2
  omega

/-- Exact prime-power anatomy factorization `tailPart n * ∏_{h=1}^6 (block h n)^h = n`. -/
theorem anatomy_mul_eq {n : ℕ} (hn : n ≠ 0) :
    tailPart n * ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h = n := by
  classical
  have hblocks : ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h =
      ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p ≤ 6), p ^ n.factorization p := by
    have hpart : n.primeFactors.filter (fun p => n.factorization p ≤ 6) =
        (Finset.Icc 1 6).biUnion (fun h => n.primeFactors.filter (fun p => n.factorization p = h)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hp, hle6⟩
        have hpos : 1 ≤ n.factorization p :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa using hp))
        exact ⟨n.factorization p, ⟨hpos, hle6⟩, hp, rfl⟩
      · rintro ⟨h, ⟨_, hle6⟩, hp, heq⟩
        exact ⟨hp, heq ▸ hle6⟩
    have hdisj : (Finset.Icc 1 6 : Set ℕ).PairwiseDisjoint
        (fun h => n.primeFactors.filter (fun p => n.factorization p = h)) := by
      intro h₁ _ h₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have e1 := (Finset.mem_filter.mp hp1).2
      have e2 := (Finset.mem_filter.mp hp2).2
      omega
    rw [hpart, Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun h _ => ?_
    unfold block
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hblocks]
  unfold tailPart
  have hunion : n.primeFactors.filter (fun p => 7 ≤ n.factorization p) ∪
      n.primeFactors.filter (fun p => n.factorization p ≤ 6) = n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hp => if h7 : 7 ≤ n.factorization p then Or.inl ⟨hp, h7⟩ else Or.inr ⟨hp, by omega⟩⟩
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 7 ≤ n.factorization p))
      (n.primeFactors.filter (fun p => n.factorization p ≤ 6)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have e1 := (Finset.mem_filter.mp hp1).2
    have e2 := (Finset.mem_filter.mp hp2).2
    omega
  rw [← Finset.prod_union hdisj, hunion]
  exact (@Nat.prod_primeFactors_pow_factorization n hn).symm

/-- Exact radical anatomy factorization `rad (tailPart n) * ∏_{h=1}^6 block h n = rad n`. -/
theorem anatomy_rad_eq {n : ℕ} (hn : n ≠ 0) :
    rad (tailPart n) * ∏ h ∈ Finset.Icc 1 6, block h n = rad n := by
  have hcop_blocks : ∀ s ⊆ Finset.Icc 1 6,
      rad (∏ h ∈ s, (block h n) ^ h) = ∏ h ∈ s, block h n := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert h₀ s' hh₀ ih =>
      have hs' : s' ⊆ Finset.Icc 1 6 := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hh₀_mem : h₀ ∈ Finset.Icc 1 6 := hs (Finset.mem_insert_self h₀ s')
      have hh₀_pos : h₀ ≠ 0 := by have := (Finset.mem_Icc.mp hh₀_mem).1; omega
      have hcop : Nat.Coprime ((block h₀ n) ^ h₀) (∏ h ∈ s', (block h n) ^ h) := by
        rw [Nat.coprime_prod_right_iff]
        intro h hh
        exact ((coprime_block_block (fun heq : h₀ = h => hh₀ (heq.symm ▸ hh)) n).pow_left h₀).pow_right h
      rw [Finset.prod_insert hh₀, Finset.prod_insert hh₀,
        rad_mul_of_coprime (pow_ne_zero _ (block_ne_zero _ _))
          (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (block_ne_zero _ _)) hcop,
        rad_pow (block_ne_zero _ _) hh₀_pos, rad_block, ih hs']
  have hcop_tail : Nat.Coprime (tailPart n) (∏ h ∈ Finset.Icc 1 6, (block h n) ^ h) := by
    rw [Nat.coprime_prod_right_iff]
    intro h hh
    exact ((coprime_block_tailPart (Finset.mem_Icc.mp hh).2 n).symm).pow_right h
  calc rad (tailPart n) * ∏ h ∈ Finset.Icc 1 6, block h n
      = rad (tailPart n) * rad (∏ h ∈ Finset.Icc 1 6, (block h n) ^ h) := by
        rw [hcop_blocks _ Subset.rfl]
    _ = rad (tailPart n * ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h) :=
        (rad_mul_of_coprime (tailPart_ne_zero n)
          (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (block_ne_zero _ _)) hcop_tail).symm
    _ = rad n := by rw [anatomy_mul_eq hn]

/-! ## 2. Bitmask & Multiplicity-List Factorizations -/

/-- Value extracted from `n` by a 7-bit mask (`0..5` = blocks `1..6`, bit `6` = `tailPart`). -/
def maskVal (mask n : ℕ) : ℕ :=
  (if testBitNat mask 6 then tailPart n else 1) *
    ∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then (block h n) ^ h else 1

/-- Radical extracted from `n` by a 7-bit mask. -/
def maskRad (mask n : ℕ) : ℕ :=
  (if testBitNat mask 6 then rad (tailPart n) else 1) *
    ∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then block h n else 1

lemma maskVal_pos (mask n : ℕ) : 0 < maskVal mask n := by
  unfold maskVal
  apply mul_pos
  · split_ifs <;> [exact tailPart_pos n; exact zero_lt_one]
  · apply Finset.prod_pos
    intro h _
    split_ifs <;> [exact pow_pos (block_pos h n) h; exact zero_lt_one]

lemma maskVal_ne_zero (mask n : ℕ) : maskVal mask n ≠ 0 :=
  (maskVal_pos mask n).ne'

lemma rad_maskVal (mask n : ℕ) : rad (maskVal mask n) = maskRad mask n := by
  classical
  have hblocks : ∀ s ⊆ Finset.Icc 1 6,
      rad (∏ h ∈ s, if testBitNat mask (h - 1) then (block h n) ^ h else 1) =
        ∏ h ∈ s, if testBitNat mask (h - 1) then block h n else 1 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert h₀ s' hh₀ ih =>
      have hs' : s' ⊆ Finset.Icc 1 6 := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hh₀_pos : h₀ ≠ 0 := by have := (Finset.mem_Icc.mp (hs (Finset.mem_insert_self _ _))).1; omega
      have hcop : Nat.Coprime (if testBitNat mask (h₀ - 1) then (block h₀ n) ^ h₀ else 1)
          (∏ h ∈ s', if testBitNat mask (h - 1) then (block h n) ^ h else 1) := by
        rw [Nat.coprime_prod_right_iff]
        intro h hh
        split_ifs
        · exact ((coprime_block_block (fun heq : h₀ = h => hh₀ (heq.symm ▸ hh)) n).pow_left h₀).pow_right h
        · exact Nat.coprime_one_right _
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_left _
      rw [Finset.prod_insert hh₀, Finset.prod_insert hh₀,
        rad_mul_of_coprime (by split_ifs <;> [exact pow_ne_zero _ (block_ne_zero _ _); exact one_ne_zero])
          (Finset.prod_ne_zero_iff.mpr fun _ _ => by split_ifs <;> [exact pow_ne_zero _ (block_ne_zero _ _); exact one_ne_zero])
          hcop, ih hs']
      congr 1
      split_ifs
      · rw [rad_pow (block_ne_zero _ _) hh₀_pos, rad_block]
      · exact rad_one
  have hcop_t : Nat.Coprime (if testBitNat mask 6 then tailPart n else 1)
      (∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) then (block h n) ^ h else 1) := by
    rw [Nat.coprime_prod_right_iff]
    intro h hh
    split_ifs
    · exact ((coprime_block_tailPart (Finset.mem_Icc.mp hh).2 n).symm).pow_right h
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
  unfold maskVal maskRad
  rw [rad_mul_of_coprime (by split_ifs <;> [exact tailPart_ne_zero n; exact one_ne_zero])
    (Finset.prod_ne_zero_iff.mpr fun _ _ => by split_ifs <;> [exact pow_ne_zero _ (block_ne_zero _ _); exact one_ne_zero])
    hcop_t, hblocks _ Subset.rfl]
  congr 1
  split_ifs <;> [rfl; exact rad_one]

set_option maxRecDepth 4096 in
lemma testBitNat_compl_check :
    ∀ mask ∈ Finset.range 128, ∀ b ∈ Finset.range 7,
      testBitNat (127 - mask) b = !testBitNat mask b := by
  decide

lemma testBitNat_sub_127 {mask b : ℕ} (hm : mask ≤ 127) (hb : b < 7) :
    testBitNat (127 - mask) b = !testBitNat mask b :=
  testBitNat_compl_check mask (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr hb)

/-- Complementary masks `mask` and `127 - mask` multiply to `n`. -/
theorem maskVal_mul_compl {mask n : ℕ} (hmask : mask ≤ 127) (hn : n ≠ 0) :
    maskVal mask n * maskVal (127 - mask) n = n := by
  unfold maskVal
  rw [testBitNat_sub_127 hmask (by omega : 6 < 7)]
  have ht : (if testBitNat mask 6 = true then tailPart n else 1) *
      (if (!testBitNat mask 6) = true then tailPart n else 1) = tailPart n := by
    cases testBitNat mask 6 <;> simp
  have hb : (∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) = true then (block h n) ^ h else 1) *
      (∏ h ∈ Finset.Icc 1 6, if testBitNat (127 - mask) (h - 1) = true then (block h n) ^ h else 1) =
      ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h hh => ?_
    have hlt : h - 1 < 7 := by have := Finset.mem_Icc.mp hh; omega
    rw [testBitNat_sub_127 hmask hlt]
    cases testBitNat mask (h - 1) <;> simp
  calc ((if testBitNat mask 6 = true then tailPart n else 1) *
          ∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) = true then (block h n) ^ h else 1) *
        ((if (!testBitNat mask 6) = true then tailPart n else 1) *
          ∏ h ∈ Finset.Icc 1 6, if testBitNat (127 - mask) (h - 1) = true then (block h n) ^ h else 1)
      = ((if testBitNat mask 6 = true then tailPart n else 1) *
          (if (!testBitNat mask 6) = true then tailPart n else 1)) *
        ((∏ h ∈ Finset.Icc 1 6, if testBitNat mask (h - 1) = true then (block h n) ^ h else 1) *
          (∏ h ∈ Finset.Icc 1 6, if testBitNat (127 - mask) (h - 1) = true then (block h n) ^ h else 1)) := by ring
    _ = tailPart n * ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h := by rw [ht, hb]
    _ = n := anatomy_mul_eq hn

/-- Disjoint bitmasks extract coprime divisors of `n`. -/
lemma coprime_maskVal_of_disjoint {m₁ m₂ : ℕ}
    (hdisj : ∀ b < 7, ¬(testBitNat m₁ b = true ∧ testBitNat m₂ b = true)) (n : ℕ) :
    Nat.Coprime (maskVal m₁ n) (maskVal m₂ n) := by
  rw [Nat.Coprime]
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hd1 : p ∣ maskVal m₁ n := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hd2 : p ∣ maskVal m₂ n := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hmem_bit : ∀ m : ℕ, p ∣ maskVal m n →
      (testBitNat m 6 = true ∧ p ∣ tailPart n) ∨
      ∃ h ∈ Finset.Icc 1 6, testBitNat m (h - 1) = true ∧ p ∣ block h n := by
    intro m hm
    unfold maskVal at hm
    rcases hp.dvd_mul.mp hm with ht | hb
    · cases h6 : testBitNat m 6
      · rw [h6] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
        exact absurd ht hp.not_dvd_one
      · rw [h6] at ht; simp only [↓reduceIte] at ht
        exact Or.inl ⟨rfl, ht⟩
    · rcases (hp.prime.dvd_finsetProd_iff _).mp hb with ⟨h, hh, hph⟩
      cases hbit : testBitNat m (h - 1)
      · rw [hbit] at hph; simp only [Bool.false_eq_true, ↓reduceIte] at hph
        exact absurd hph hp.not_dvd_one
      · rw [hbit] at hph; simp only [↓reduceIte] at hph
        exact Or.inr ⟨h, hh, hbit, hp.dvd_of_dvd_pow hph⟩
  rcases hmem_bit m₁ hd1 with ⟨hb1, ht1⟩ | ⟨h₁, hh₁, hb1, hblk1⟩ <;>
  rcases hmem_bit m₂ hd2 with ⟨hb2, ht2⟩ | ⟨h₂, hh₂, hb2, hblk2⟩
  · exact hdisj 6 (by omega) ⟨hb1, hb2⟩
  · have := coprime_block_tailPart (Finset.mem_Icc.mp hh₂).2 n
    exact hp.not_dvd_one (this ▸ Nat.dvd_gcd hblk2 ht1)
  · have := coprime_block_tailPart (Finset.mem_Icc.mp hh₁).2 n
    exact hp.not_dvd_one (this ▸ Nat.dvd_gcd hblk1 ht2)
  · by_cases heq : h₁ = h₂
    · subst heq
      have hlt : h₁ - 1 < 7 := by have := Finset.mem_Icc.mp hh₁; omega
      exact hdisj (h₁ - 1) hlt ⟨hb1, hb2⟩
    · have := coprime_block_block heq n
      exact hp.not_dvd_one (this ▸ Nat.dvd_gcd hblk1 hblk2)

/-- Convert a multiplicity list `el : List Nat` (`0` = tail, `1..6` = block `h`) into a 7-bit mask. -/
def multListMask (el : List ℕ) : ℕ :=
  (if el.contains 0 then 64 else 0) +
    [1, 2, 3, 4, 5, 6].foldl (fun acc h => acc + if el.contains h then 2 ^ (h - 1) else 0) 0

/-- Root factor `X = n_tail^{[0 ∈ el]} * ∏_{h ∈ el} u_h(n)^{h / div}` for `n = κ * X^div`. -/
def multBase (div : ℕ) (el : List ℕ) (n : ℕ) : ℕ :=
  (if el.contains 0 then tailPart n else 1) *
    ∏ h ∈ Finset.Icc 1 6, if el.contains h then (block h n) ^ (h / div) else 1

/-- Complementary cofactor `κ = n / X^div`. -/
def multCofactor (el : List ℕ) (n : ℕ) : ℕ :=
  (if el.contains 0 then 1 else tailPart n) *
    ∏ h ∈ Finset.Icc 1 6, if el.contains h then 1 else (block h n) ^ h

lemma multBase_pos (div : ℕ) (el : List ℕ) (n : ℕ) : 0 < multBase div el n := by
  unfold multBase
  apply mul_pos
  · split_ifs <;> [exact tailPart_pos n; exact zero_lt_one]
  · apply Finset.prod_pos
    intro h _
    split_ifs <;> [exact pow_pos (block_pos h n) _; exact zero_lt_one]

lemma multCofactor_pos (el : List ℕ) (n : ℕ) : 0 < multCofactor el n := by
  unfold multCofactor
  apply mul_pos
  · split_ifs <;> [exact zero_lt_one; exact tailPart_pos n]
  · apply Finset.prod_pos
    intro h _
    split_ifs <;> [exact zero_lt_one; exact pow_pos (block_pos h n) _]

lemma checkMultListAux_spec {el seen : List ℕ} {div : ℕ}
    (h : checkMultListAux el seen div = true) :
    el.Nodup ∧ (∀ x ∈ el, x ∉ seen) ∧
    ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0 := by
  induction el generalizing seen with
  | nil => simp
    | cons m rest ih =>
      unfold checkMultListAux at h
      cases hseen : seen.contains m
      · rw [hseen] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hm_not_seen : m ∉ seen := by
          intro hm; have := List.contains_iff_mem.mpr hm; rw [hseen] at this; cases this
        obtain ⟨hnodup_rest, hdisj_rest, hprop_rest⟩ := ih h.2
        have hm_not_rest : m ∉ rest := fun hm => hdisj_rest m hm (by simp)
        refine ⟨List.nodup_cons.mpr ⟨hm_not_rest, hnodup_rest⟩, ?_, ?_⟩
        · intro x hx hs
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · exact hm_not_seen hs
          · exact hdisj_rest x hx_rest (List.mem_cons_of_mem m hs)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · by_cases hx0 : x = 0
            · subst hx0; simpa using h.1
            · have hx_beq : (x == 0) = false := beq_false_of_ne hx0
              have h1 := h.1
              rw [hx_beq] at h1
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
              simp only [hx0, ↓reduceIte]
              exact ⟨h1.1.1, h1.1.2, h1.2⟩
          · exact hprop_rest x hx_rest
      · rw [hseen] at h; cases h

lemma checkMultList_spec {el : List ℕ} {div : ℕ} {nonempty : Bool}
    (h : checkMultList el div nonempty = true) :
    el.Nodup ∧ (nonempty = true → el ≠ []) ∧
    ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0 := by
  unfold checkMultList at h
  cases hne : nonempty && el.isEmpty
  · rw [hne] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hnodup, _, hprop⟩ := checkMultListAux_spec h
    refine ⟨hnodup, ?_, hprop⟩
    intro htrue hemp
    have : (nonempty && el.isEmpty) = true := by simp [htrue, hemp]
    rw [hne] at this; cases this
  · rw [hne] at h; cases h

/-- Exact `div`-th power decomposition `multCofactor el n * (multBase div el n)^div = n`. -/
theorem multCofactor_mul_pow_eq {el : List ℕ} {div n : ℕ}
    (hdiv : 1 ≤ div) (hn : n ≠ 0)
    (hel : ∀ m ∈ el, if m = 0 then div = 1 else div ≤ m ∧ m ≤ 6 ∧ m % div = 0) :
    multCofactor el n * (multBase div el n) ^ div = n := by
  unfold multCofactor multBase
  rw [mul_pow, ← Finset.prod_pow]
  have ht : (if el.contains 0 = true then 1 else tailPart n) *
      (if el.contains 0 = true then tailPart n else 1) ^ div = tailPart n := by
    cases h0 : el.contains 0
    · simp
    · have h0_mem : 0 ∈ el := List.contains_iff_mem.mp h0
      have hd1 : div = 1 := by simpa using hel 0 h0_mem
      simp [hd1]
  have hb : (∏ h ∈ Finset.Icc 1 6, if el.contains h = true then 1 else (block h n) ^ h) *
      (∏ h ∈ Finset.Icc 1 6, (if el.contains h = true then (block h n) ^ (h / div) else 1) ^ div) =
      ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h hh => ?_
    have hh_ne0 : h ≠ 0 := by have := (Finset.mem_Icc.mp hh).1; omega
    cases hh_in : el.contains h
    · simp
    · have hh_mem : h ∈ el := List.contains_iff_mem.mp hh_in
      have hprop := hel h hh_mem
      simp only [hh_ne0, ↓reduceIte] at hprop
      have hmul : (h / div) * div = h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hprop.2.2)
      simp [← pow_mul, hmul]
  let _ := hdiv
  calc ((if el.contains 0 = true then 1 else tailPart n) *
          ∏ h ∈ Finset.Icc 1 6, if el.contains h = true then 1 else (block h n) ^ h) *
        ((if el.contains 0 = true then tailPart n else 1) ^ div *
          ∏ h ∈ Finset.Icc 1 6, (if el.contains h = true then (block h n) ^ (h / div) else 1) ^ div)
      = ((if el.contains 0 = true then 1 else tailPart n) *
          (if el.contains 0 = true then tailPart n else 1) ^ div) *
        ((∏ h ∈ Finset.Icc 1 6, if el.contains h = true then 1 else (block h n) ^ h) *
          (∏ h ∈ Finset.Icc 1 6, (if el.contains h = true then (block h n) ^ (h / div) else 1) ^ div)) := by ring
    _ = tailPart n * ∏ h ∈ Finset.Icc 1 6, (block h n) ^ h := by rw [ht, hb]
    _ = n := anatomy_mul_eq hn

lemma rad_multCofactor (el : List ℕ) (n : ℕ) :
    rad (multCofactor el n) =
      (if el.contains 0 then 1 else rad (tailPart n)) *
        ∏ h ∈ Finset.Icc 1 6, if el.contains h then 1 else block h n := by
  classical
  have hblocks : ∀ s ⊆ Finset.Icc 1 6,
      rad (∏ h ∈ s, if el.contains h then 1 else (block h n) ^ h) =
        ∏ h ∈ s, if el.contains h then 1 else block h n := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert h₀ s' hh₀ ih =>
      have hs' : s' ⊆ Finset.Icc 1 6 := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hh₀_pos : h₀ ≠ 0 := by have := (Finset.mem_Icc.mp (hs (Finset.mem_insert_self _ _))).1; omega
      have hcop : Nat.Coprime (if el.contains h₀ then 1 else (block h₀ n) ^ h₀)
          (∏ h ∈ s', if el.contains h then 1 else (block h n) ^ h) := by
        rw [Nat.coprime_prod_right_iff]
        intro h hh
        split_ifs
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_right _
        · exact ((coprime_block_block (fun heq : h₀ = h => hh₀ (heq.symm ▸ hh)) n).pow_left h₀).pow_right h
      rw [Finset.prod_insert hh₀, Finset.prod_insert hh₀,
        rad_mul_of_coprime (by split_ifs <;> [exact one_ne_zero; exact pow_ne_zero _ (block_ne_zero _ _)])
          (Finset.prod_ne_zero_iff.mpr fun _ _ => by split_ifs <;> [exact one_ne_zero; exact pow_ne_zero _ (block_ne_zero _ _)])
          hcop, ih hs']
      congr 1
      split_ifs <;> [exact rad_one; rw [rad_pow (block_ne_zero _ _) hh₀_pos, rad_block]]
  have hcop_t : Nat.Coprime (if el.contains 0 then 1 else tailPart n)
      (∏ h ∈ Finset.Icc 1 6, if el.contains h then 1 else (block h n) ^ h) := by
    rw [Nat.coprime_prod_right_iff]
    intro h hh
    split_ifs
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_right _
    · exact ((coprime_block_tailPart (Finset.mem_Icc.mp hh).2 n).symm).pow_right h
  unfold multCofactor
  rw [rad_mul_of_coprime (by split_ifs <;> [exact one_ne_zero; exact tailPart_ne_zero n])
    (Finset.prod_ne_zero_iff.mpr fun _ _ => by split_ifs <;> [exact one_ne_zero; exact pow_ne_zero _ (block_ne_zero _ _)])
    hcop_t, hblocks _ Subset.rfl]
  congr 1
  split_ifs <;> [exact rad_one; rfl]

/-- When `qMask` is disjoint from `el` (`checkQMaskDisjoint`), `maskVal qMask n ∣ multCofactor el n`. -/
lemma maskVal_dvd_multCofactor {qMask : ℕ} {el : List ℕ} (n : ℕ)
    (h0 : testBitNat qMask 6 = true → el.contains 0 = false)
    (hb : ∀ h ∈ Finset.Icc 1 6, testBitNat qMask (h - 1) = true → el.contains h = false) :
    maskVal qMask n ∣ multCofactor el n := by
  unfold maskVal multCofactor
  apply mul_dvd_mul
  · cases h6 : testBitNat qMask 6
    · simp
    · rw [h0 h6]; simp
  · apply Finset.prod_dvd_prod_of_dvd
    intro h hh
    cases hbit : testBitNat qMask (h - 1)
    · simp
    · rw [hb h hh hbit]; simp

/-! ## 3. Multiplicative Linear-Row Evaluation (`evalCoeffs`, `RowHolds`) -/

/-- Structural monomial evaluation `∏_k (v (idx + k))^{cs[k]}` matching `CertSpec.lean`. -/
noncomputable def evalCoeffs : List Int → (ℕ → ℝ) → ℕ → ℝ
  | [], _, _ => 1
  | c :: cs, v, idx => (v idx) ^ c * evalCoeffs cs v (idx + 1)

lemma evalCoeffs_pos (cs : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) (idx : ℕ) :
    0 < evalCoeffs cs v idx := by
  induction cs generalizing idx with
  | nil => simp [evalCoeffs]
  | cons c cs' ih =>
    unfold evalCoeffs
    exact mul_pos (zpow_pos (hv idx) c) (ih (idx + 1))

lemma length_addTerm (cs : List Int) (k : ℕ) (delta : Int) :
    (addTerm cs k delta).length = cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs' ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [addTerm, ih]

lemma length_addTerms (vec : List Int) (terms : List (ℕ × Int)) :
    (addTerms vec terms).length = vec.length := by
  induction terms generalizing vec with
  | nil => rfl
  | cons p rest ih =>
    have hcons : addTerms vec (p :: rest) = addTerms (addTerm vec p.1 p.2) rest := rfl
    rw [hcons, ih, length_addTerm]

lemma evalCoeffs_zeroVec {v : ℕ → ℝ} : evalCoeffs zeroVec v 0 = 1 := by
  have hrep : ∀ n idx, evalCoeffs (List.replicate n (0 : Int)) v idx = 1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih => intro idx; simp [List.replicate_succ, evalCoeffs, ih]
  exact hrep numVars 0

lemma evalCoeffs_addTerm (cs : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    (k : ℕ) (delta : Int) (idx : ℕ) (hk : k < cs.length) :
    evalCoeffs (addTerm cs k delta) v idx = (v (idx + k)) ^ delta * evalCoeffs cs v idx := by
  induction cs generalizing k idx with
  | nil => simp at hk
  | cons c cs' ih =>
    cases k with
    | zero =>
      simp only [addTerm, evalCoeffs, Nat.add_zero]
      rw [zpow_add₀ (hv idx).ne']
      ring
    | succ k' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      simp only [addTerm, evalCoeffs]
      rw [ih k' (idx + 1) hk]
      have hidx : idx + 1 + k' = idx + (k' + 1) := by omega
      rw [hidx]
      ring

lemma evalCoeffs_addTerms (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    (terms : List (ℕ × Int)) (ht : ∀ p ∈ terms, p.1 < vec.length) :
    evalCoeffs (addTerms vec terms) v 0 =
      (terms.foldr (fun p acc => (v p.1) ^ p.2 * acc) 1) * evalCoeffs vec v 0 := by
  induction terms generalizing vec with
  | nil => simp [addTerms]
  | cons p rest ih =>
    have hcons : addTerms vec (p :: rest) = addTerms (addTerm vec p.1 p.2) rest := rfl
    rw [hcons, List.foldr_cons]
    have hp : p.1 < vec.length := ht p (by simp)
    have hrest : ∀ q ∈ rest, q.1 < (addTerm vec p.1 p.2).length := by
      rw [length_addTerm]
      exact fun q hq => ht q (List.mem_cons_of_mem _ hq)
    rw [ih (addTerm vec p.1 p.2) hrest, evalCoeffs_addTerm vec hv p.1 p.2 0 hp]
    simp only [Nat.zero_add]
    ring

/-- Multiplicative evaluation of `addScaledVec` (key identity for dual leaf soundness). -/
lemma evalCoeffs_addScaledVec (as cs : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    (w : Int) (idx : ℕ) (hlen : as.length = cs.length) :
    evalCoeffs (addScaledVec as w cs) v idx =
      evalCoeffs as v idx * (evalCoeffs cs v idx) ^ w := by
  induction as generalizing cs idx with
  | nil =>
    cases cs with
    | nil => simp [addScaledVec, evalCoeffs]
    | cons _ _ => simp at hlen
  | cons a as' ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [addScaledVec, evalCoeffs]
      rw [ih cs' (idx + 1) hlen, zpow_add₀ (hv idx).ne', mul_comm w c, zpow_mul, mul_zpow]
      ring

lemma length_addScaledVec (as cs : List Int) (w : Int) (hlen : as.length = cs.length) :
    (addScaledVec as w cs).length = as.length := by
  induction as generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as' ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [addScaledVec, ih cs' hlen]

/-- Multiplicative satisfaction of a `60`-scaled linear row `(coeffs, rhs)` with slack `E`. -/
def RowHolds (Y : ℕ) (E : ℝ) (v : ℕ → ℝ) (row : LinRow) : Prop :=
  row.1.length = numVars ∧ evalCoeffs row.1 v 0 ≤ E * (Y : ℝ) ^ row.2

lemma RowHolds.mono_E {Y : ℕ} {E₁ E₂ : ℝ} {v : ℕ → ℝ} {row : LinRow}
    (h : RowHolds Y E₁ v row) (hle : E₁ ≤ E₂) (hY : 1 ≤ Y) :
    RowHolds Y E₂ v row := by
  refine ⟨h.1, h.2.trans ?_⟩
  have hYp : (0 : ℝ) ≤ (Y : ℝ) ^ row.2 := by
    have : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    exact (zpow_pos this row.2).le
  exact mul_le_mul_of_nonneg_right hle hYp

/-! ## 4. Dyadic Cell Partition (`cellGrid Y`) and Cell Vector (`cellVec Y c`) -/

/-- The 6 permutations of `(a, b, c)`. -/
def applyPerm (perm : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match perm with
  | 0 => (t.1, t.2.1, t.2.2)
  | 1 => (t.1, t.2.2, t.2.1)
  | 2 => (t.2.1, t.1, t.2.2)
  | 3 => (t.2.1, t.2.2, t.1)
  | 4 => (t.2.2, t.1, t.2.1)
  | _ => (t.2.2, t.2.1, t.1)

/-- Inverse of `applyPerm perm` for `perm < 6`. -/
def unapplyPerm (perm : ℕ) (u : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match perm with
  | 0 => (u.1, u.2.1, u.2.2)
  | 1 => (u.1, u.2.2, u.2.1)
  | 2 => (u.2.1, u.1, u.2.2)
  | 3 => (u.2.2, u.1, u.2.1)
  | 4 => (u.2.1, u.2.2, u.1)
  | _ => (u.2.2, u.2.1, u.1)

lemma unapplyPerm_applyPerm {perm : ℕ} (hp : perm < 6) (t : ℕ × ℕ × ℕ) :
    unapplyPerm perm (applyPerm perm t) = t := by
  rcases t with ⟨a, b, c⟩
  match perm with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | n + 6 => omega

/-- Slot accessor `slotVal l (n₀, n₁, n₂)`. -/
def slotVal (l : ℕ) (u : ℕ × ℕ × ℕ) : ℕ :=
  match l with
  | 0 => u.1
  | 1 => u.2.1
  | _ => u.2.2

/-- 8 dyadic integer exponents `((kb₁..kb₆), kr, kt)` of a single integer `n`. -/
abbrev LetterExp := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ

/-- Extract the `h`-th block exponent (`1 ≤ h ≤ 6`) from `e : LetterExp`. -/
def expBlock (e : LetterExp) (h : ℕ) : ℕ :=
  match h with
  | 1 => e.1.1
  | 2 => e.1.2.1
  | 3 => e.1.2.2.1
  | 4 => e.1.2.2.2.1
  | 5 => e.1.2.2.2.2.1
  | _ => e.1.2.2.2.2.2

def expRem (e : LetterExp) : ℕ := e.2.1
def expTail (e : LetterExp) : ℕ := e.2.2
def expRad (e : LetterExp) : ℕ :=
  expBlock e 1 + expBlock e 2 + expBlock e 3 + expBlock e 4 + expBlock e 5 + expBlock e 6 + expRem e

/-- Compute the 8 dyadic exponents of `n : ℕ`. -/
def letterExpOf (n : ℕ) : LetterExp :=
  ((Nat.log 2 (block 1 n), Nat.log 2 (block 2 n), Nat.log 2 (block 3 n),
    Nat.log 2 (block 4 n), Nat.log 2 (block 5 n), Nat.log 2 (block 6 n)),
   Nat.log 2 (rad (tailPart n)),
   Nat.log 2 (tailPart n))

lemma expBlock_letterExpOf (n h : ℕ) (hh : h ∈ Finset.Icc 1 6) :
    expBlock (letterExpOf n) h = Nat.log 2 (block h n) := by
  have := Finset.mem_Icc.mp hh
  match h with
  | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | 0 => omega
  | k + 7 => omega

/-- Choose a canonical permutation `perm < 6` sorting `(k₀, k₁, k₂)` in nondecreasing order. -/
def sortPerm3 (k₀ k₁ k₂ : ℕ) : ℕ :=
  if k₀ ≤ k₁ then
    if k₁ ≤ k₂ then 0
    else if k₀ ≤ k₂ then 1 else 4
  else
    if k₀ ≤ k₂ then 2
    else if k₁ ≤ k₂ then 3 else 5

lemma sortPerm3_lt_six (k₀ k₁ k₂ : ℕ) : sortPerm3 k₀ k₁ k₂ < 6 := by
  unfold sortPerm3
  split_ifs <;> omega

lemma sortPerm3_sorted (k₀ k₁ k₂ : ℕ) :
    let u := applyPerm (sortPerm3 k₀ k₁ k₂) (k₀, k₁, k₂)
    u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 := by
  dsimp only
  unfold sortPerm3
  split_ifs <;> simp [applyPerm] <;> omega

/-- Full 25-component cell index `(perm, e₀, e₁, e₂)`. -/
abbrev CellIdx := ℕ × LetterExp × LetterExp × LetterExp

def cellExp (c : CellIdx) (l : ℕ) : LetterExp :=
  match l with
  | 0 => c.2.1
  | 1 => c.2.2.1
  | _ => c.2.2.2

/-- Finite grid of `6 * (Nat.log 2 Y + 2)^24` cell indices covering `dyadicShell Y`. -/
def letterGrid (B : ℕ) : Finset LetterExp :=
  let I := Finset.range B
  (I ×ˢ I ×ˢ I ×ˢ I ×ˢ I ×ˢ I) ×ˢ I ×ˢ I

def cellGrid (Y : ℕ) : Finset CellIdx :=
  let L := letterGrid (Nat.log 2 Y + 2)
  Finset.range 6 ×ˢ L ×ˢ L ×ˢ L

lemma card_cellGrid (Y : ℕ) :
    (cellGrid Y).card = 6 * (Nat.log 2 Y + 2) ^ 24 := by
  unfold cellGrid letterGrid
  simp only [Finset.card_product, Finset.card_range]
  ring

/-- Canonical cell assignment for `t = (a, b, c) ∈ dyadicShell Y`. -/
def cellOfTriple (t : ℕ × ℕ × ℕ) : CellIdx :=
  let ea := letterExpOf t.1
  let eb := letterExpOf t.2.1
  let ec := letterExpOf t.2.2
  let perm := sortPerm3 (expRad ea) (expRad eb) (expRad ec)
  let u := applyPerm perm t
  (perm, letterExpOf u.1, letterExpOf u.2.1, letterExpOf u.2.2)

lemma letterExpOf_mem_letterGrid {n Y : ℕ} (hn1 : 1 ≤ n) (hnY : n ≤ Y) :
    letterExpOf n ∈ letterGrid (Nat.log 2 Y + 2) := by
  have hn_ne : n ≠ 0 := by omega
  have hmul := anatomy_mul_eq hn_ne
  have hblk_le : ∀ h ∈ Finset.Icc 1 6, block h n ≤ Y := by
    intro h hh
    have hh_pos : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hdvd1 : block h n ∣ (block h n) ^ h := dvd_pow_self _ (by omega)
    have hdvd2 : (block h n) ^ h ∣ ∏ j ∈ Finset.Icc 1 6, (block j n) ^ j :=
      Finset.dvd_prod_of_mem (fun j => (block j n) ^ j) hh
    have hdvd3 : (block h n) ^ h ∣ n := by
      conv_rhs => rw [← hmul]
      exact dvd_mul_of_dvd_right hdvd2 _
    exact (Nat.le_of_dvd hn1 (dvd_trans hdvd1 hdvd3)).trans hnY
  have htail_le : tailPart n ≤ Y := by
    have hdvd : tailPart n ∣ n := by
      conv_rhs => rw [← hmul]
      exact dvd_mul_right _ _
    exact (Nat.le_of_dvd hn1 hdvd).trans hnY
  have hrad_le : rad (tailPart n) ≤ Y :=
    (rad_le_self (tailPart_ne_zero n)).trans htail_le
  have hlog : ∀ m : ℕ, m ≤ Y → Nat.log 2 m ∈ Finset.range (Nat.log 2 Y + 2) := by
    intro m hm
    exact Finset.mem_range.mpr ((Nat.log_mono_right hm).trans_lt (by omega))
  unfold letterExpOf letterGrid
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨hlog _ hrad_le, hlog _ htail_le⟩⟩
  refine Finset.mem_product.mpr ⟨hlog _ (hblk_le 1 (by decide)),
    Finset.mem_product.mpr ⟨hlog _ (hblk_le 2 (by decide)),
    Finset.mem_product.mpr ⟨hlog _ (hblk_le 3 (by decide)),
    Finset.mem_product.mpr ⟨hlog _ (hblk_le 4 (by decide)),
    Finset.mem_product.mpr ⟨hlog _ (hblk_le 5 (by decide)), hlog _ (hblk_le 6 (by decide))⟩⟩⟩⟩⟩

lemma cellOfTriple_mem_cellGrid {Y : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ dyadicShell Y) :
    cellOfTriple t ∈ cellGrid Y := by
  simp only [dyadicShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
  rcases ht with ⟨⟨ha, hb, hc⟩, _⟩
  unfold cellOfTriple cellGrid
  dsimp only
  let perm := sortPerm3 (expRad (letterExpOf t.1)) (expRad (letterExpOf t.2.1)) (expRad (letterExpOf t.2.2))
  have hp_lt : perm < 6 := sortPerm3_lt_six _ _ _
  have hu_bounds : ∀ l < 3, 1 ≤ (slotVal l (applyPerm perm t)) ∧ (slotVal l (applyPerm perm t)) ≤ Y := by
    intro l hl
    match perm, l with
    | 0, 0 | 1, 0 | 2, 1 | 3, 2 | 4, 1 | 5, 2 => exact ha
    | 0, 1 | 1, 2 | 2, 0 | 3, 0 | 4, 2 | 5, 1 => exact hb
    | 0, 2 | 1, 1 | 2, 2 | 3, 1 | 4, 0 | 5, 0 => exact hc
    | n + 6, _ => omega
    | _, m + 3 => omega
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_lt,
    Finset.mem_product.mpr ⟨letterExpOf_mem_letterGrid (hu_bounds 0 (by omega)).1 (hu_bounds 0 (by omega)).2,
    Finset.mem_product.mpr ⟨letterExpOf_mem_letterGrid (hu_bounds 1 (by omega)).1 (hu_bounds 1 (by omega)).2,
      letterExpOf_mem_letterGrid (hu_bounds 2 (by omega)).1 (hu_bounds 2 (by omega)).2⟩⟩⟩

/-- Raw unpermuted triples in `dyadicShell Y` belonging to cell `c`, and permuted `cellTriples`. -/
noncomputable def rawCell (Y : ℕ) (c : CellIdx) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (dyadicShell Y).filter (fun t => cellOfTriple t = c)

noncomputable def cellTriples (Y : ℕ) (c : CellIdx) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (rawCell Y c).image (applyPerm c.1)

lemma card_cellTriples_eq (Y : ℕ) {c : CellIdx} (hc : c ∈ cellGrid Y) :
    (cellTriples Y c).card = (rawCell Y c).card := by
  classical
  have hp : c.1 < 6 := Finset.mem_range.mp (Finset.mem_product.mp hc).1
  unfold cellTriples
  apply Finset.card_image_of_injOn
  intro t₁ _ t₂ _ heq
  have h1 := unapplyPerm_applyPerm hp t₁
  have h2 := unapplyPerm_applyPerm hp t₂
  rw [← h1, ← h2, heq]

/-- Exact cell decomposition `N*(Y) = ∑_{c ∈ cellGrid Y} #(cellTriples Y c)`. -/
theorem N_star_eq_sum_cellTriples (Y : ℕ) :
    N_star Y = ∑ c ∈ cellGrid Y, (cellTriples Y c).card := by
  classical
  unfold N_star
  have hmaps : (dyadicShell Y : Set (ℕ × ℕ × ℕ)).MapsTo cellOfTriple (cellGrid Y) :=
    fun _ ht => cellOfTriple_mem_cellGrid ht
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [card_cellTriples_eq Y hc]
  rfl

/-- Distinct integers appearing in slot `l` across `T := cellTriples Y c`, cast to `ℤ`. -/
noncomputable def slotNatSet (T : Finset (ℕ × ℕ × ℕ)) (l : ℕ) : Finset ℕ := by
  classical
  exact T.image (slotVal l)

noncomputable def slotIntSet (T : Finset (ℕ × ℕ × ℕ)) (l : ℕ) : Finset ℤ := by
  classical
  exact (slotNatSet T l).image Nat.cast

/-- The 31-coordinate multiplicative cell vector `v : ℕ → ℝ` (`1 ≤ v j` for all `j`). -/
noncomputable def cellVec (Y : ℕ) (c : CellIdx) (j : ℕ) : ℝ :=
  let T := cellTriples Y c
  if j < 21 then
    let l := j / 7
    let rem := j % 7
    if rem < 6 then ((2 ^ expBlock (cellExp c l) (rem + 1) : ℕ) : ℝ)
    else ((2 ^ expRem (cellExp c l) : ℕ) : ℝ)
  else if j < 24 then
    let l := j - 21
    ((2 ^ expRad (cellExp c l) : ℕ) : ℝ)
  else if j < 27 then
    let l := j - 24
    let v_rad : ℝ := ((2 ^ expRad (cellExp c l) : ℕ) : ℝ)
    max 1 (v_rad ^ 3 / (Finset.addEnergy (slotIntSet T l) (slotIntSet T l) : ℝ))
  else if j == 27 then
    max 1 (T.card : ℝ)
  else if j < 31 then
    let l := j - 28
    ((2 ^ (expTail (cellExp c l) - expRem (cellExp c l)) : ℕ) : ℝ)
  else
    1

lemma cellVec_ge_one (Y : ℕ) (c : CellIdx) (j : ℕ) : 1 ≤ cellVec Y c j := by
  unfold cellVec
  dsimp only
  split_ifs
  · exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  · exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  · exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  · exact le_max_left 1 _
  · exact le_max_left 1 _
  · exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  · exact le_refl 1

lemma cellVec_pos (Y : ℕ) (c : CellIdx) (j : ℕ) : 0 < cellVec Y c j :=
  zero_lt_one.trans_le (cellVec_ge_one Y c j)

lemma cellVec_blockIdx (Y : ℕ) (c : CellIdx) {l h : ℕ} (hl : l < 3) (hh : h ∈ Finset.Icc 1 6) :
    cellVec Y c (blockIdx l h) = ((2 ^ expBlock (cellExp c l) h : ℕ) : ℝ) := by
  have hh_b := Finset.mem_Icc.mp hh
  unfold cellVec blockIdx
  have hlt21 : 7 * l + (h - 1) < 21 := by omega
  have hdiv : (7 * l + (h - 1)) / 7 = l := by omega
  have hmod : (7 * l + (h - 1)) % 7 = h - 1 := by omega
  have hrem6 : h - 1 < 6 := by omega
  have hadd : (h - 1) + 1 = h := by omega
  simp [hlt21, hdiv, hmod, hrem6, hadd]

lemma cellVec_remIdx (Y : ℕ) (c : CellIdx) {l : ℕ} (hl : l < 3) :
    cellVec Y c (remIdx l) = ((2 ^ expRem (cellExp c l) : ℕ) : ℝ) := by
  unfold cellVec remIdx
  have hlt21 : 7 * l + 6 < 21 := by omega
  have hdiv : (7 * l + 6) / 7 = l := by omega
  have hmod : (7 * l + 6) % 7 = 6 := by omega
  simp [hlt21, hdiv, hmod]

lemma cellVec_vIdx (Y : ℕ) (c : CellIdx) {l : ℕ} (hl : l < 3) :
    cellVec Y c (vIdx l) = ((2 ^ expRad (cellExp c l) : ℕ) : ℝ) := by
  unfold cellVec vIdx
  have h1 : ¬(21 + l < 21) := by omega
  have h2 : 21 + l < 24 := by omega
  have hsub : 21 + l - 21 = l := by omega
  simp [h1, h2, hsub]

lemma cellVec_fIdx (Y : ℕ) (c : CellIdx) {l : ℕ} (hl : l < 3) :
    cellVec Y c (fIdx l) =
      max 1 ((cellVec Y c (vIdx l)) ^ 3 /
        (Finset.addEnergy (slotIntSet (cellTriples Y c) l) (slotIntSet (cellTriples Y c) l) : ℝ)) := by
  rw [cellVec_vIdx Y c hl]
  unfold cellVec fIdx
  have h1 : ¬(24 + l < 21) := by omega
  have h2 : ¬(24 + l < 24) := by omega
  have h3 : 24 + l < 27 := by omega
  have hsub : 24 + l - 24 = l := by omega
  simp [h1, h2, h3, hsub]

lemma cellVec_dIdx {Y : ℕ} {c : CellIdx} (hne : (cellTriples Y c).Nonempty) :
    cellVec Y c dIdx = ((cellTriples Y c).card : ℝ) := by
  unfold cellVec dIdx
  have hcard : 1 ≤ ((cellTriples Y c).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  simp [max_eq_right hcard]

lemma cellVec_wIdx (Y : ℕ) (c : CellIdx) {l : ℕ} (hl : l < 3) :
    cellVec Y c (wIdx l) = ((2 ^ (expTail (cellExp c l) - expRem (cellExp c l)) : ℕ) : ℝ) := by
  unfold cellVec wIdx
  have h1 : ¬(28 + l < 21) := by omega
  have h2 : ¬(28 + l < 24) := by omega
  have h3 : ¬(28 + l < 27) := by omega
  have h4 : (28 + l == 27) = false := beq_false_of_ne (by omega)
  have h5 : 28 + l < 31 := by omega
  have hsub : 28 + l - 28 = l := by omega
  simp [h1, h2, h3, h4, h5, hsub]

/-! ## 5. Per-Triple Dyadic Shell Properties on `cellTriples Y c` -/

lemma mem_cellTriples_props {Y : ℕ} {c : CellIdx} {u : ℕ × ℕ × ℕ}
    (hu : u ∈ cellTriples Y c) :
    let raw := unapplyPerm c.1 u
    c.1 < 6 ∧ u = applyPerm c.1 raw ∧ raw ∈ dyadicShell Y ∧
    (∀ l < 3, letterExpOf (slotVal l u) = cellExp c l) ∧
    expRad (cellExp c 0) ≤ expRad (cellExp c 1) ∧
    expRad (cellExp c 1) ≤ expRad (cellExp c 2) := by
  classical
  simp only [cellTriples, rawCell, Finset.mem_image, Finset.mem_filter] at hu
  rcases hu with ⟨t, ⟨ht_shell, ht_cell⟩, rfl⟩
  have hp_lt : c.1 < 6 := by
    rw [← ht_cell]; exact sortPerm3_lt_six _ _ _
  have hun : unapplyPerm c.1 (applyPerm c.1 t) = t := unapplyPerm_applyPerm hp_lt t
  refine ⟨hp_lt, by rw [hun], by rwa [hun], ?_, ?_, ?_⟩
  · intro l hl
    rw [← ht_cell]
    unfold cellOfTriple cellExp slotVal
    match l with
    | 0 | 1 | 2 => rfl
    | m + 3 => omega
  · rw [← ht_cell]
    let ea := letterExpOf t.1
    let eb := letterExpOf t.2.1
    let ec := letterExpOf t.2.2
    let p0 := sortPerm3 (expRad ea) (expRad eb) (expRad ec)
    change expRad (letterExpOf (applyPerm p0 t).1) ≤ expRad (letterExpOf (applyPerm p0 t).2.1)
    have hsort := sortPerm3_sorted (expRad ea) (expRad eb) (expRad ec)
    have hperm_rad : ∀ p < 6,
        let w := applyPerm p t
        (expRad (letterExpOf w.1), expRad (letterExpOf w.2.1), expRad (letterExpOf w.2.2)) =
        applyPerm p (expRad ea, expRad eb, expRad ec) := by
      intro p hp
      match p with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | n + 6 => omega
    have heq := hperm_rad p0 (sortPerm3_lt_six _ _ _)
    dsimp only at heq hsort
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.1) heq
    dsimp only at h1 h2
    rw [h1, h2]
    exact hsort.1
  · rw [← ht_cell]
    let ea := letterExpOf t.1
    let eb := letterExpOf t.2.1
    let ec := letterExpOf t.2.2
    let p0 := sortPerm3 (expRad ea) (expRad eb) (expRad ec)
    change expRad (letterExpOf (applyPerm p0 t).2.1) ≤ expRad (letterExpOf (applyPerm p0 t).2.2)
    have hsort := sortPerm3_sorted (expRad ea) (expRad eb) (expRad ec)
    have hperm_rad : ∀ p < 6,
        let w := applyPerm p t
        (expRad (letterExpOf w.1), expRad (letterExpOf w.2.1), expRad (letterExpOf w.2.2)) =
        applyPerm p (expRad ea, expRad eb, expRad ec) := by
      intro p hp
      match p with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | n + 6 => omega
    have heq := hperm_rad p0 (sortPerm3_lt_six _ _ _)
    dsimp only at heq hsort
    have h2 := congrArg (fun x => x.2.1) heq
    have h3 := congrArg (fun x => x.2.2) heq
    dsimp only at h2 h3
    rw [h2, h3]
    exact hsort.2

/-- Exact two-sided dyadic bounds on blocks, tail, and radical of `n = slotVal l u`. -/
lemma slot_dyadic_bounds {Y : ℕ} {c : CellIdx} {u : ℕ × ℕ × ℕ}
    (hu : u ∈ cellTriples Y c) {l : ℕ} (hl : l < 3) :
    let n := slotVal l u
    let e := cellExp c l
    1 ≤ n ∧ n ≤ Y ∧
    (∀ h ∈ Finset.Icc 1 6, 2 ^ expBlock e h ≤ block h n ∧ block h n < 2 * 2 ^ expBlock e h) ∧
    (2 ^ expRem e ≤ rad (tailPart n) ∧ rad (tailPart n) < 2 * 2 ^ expRem e) ∧
    (2 ^ expTail e ≤ tailPart n ∧ tailPart n < 2 * 2 ^ expTail e) ∧
    7 * expRem e ≤ expTail e ∧
    (2 ^ expRad e ≤ rad n ∧ rad n ≤ 128 * 2 ^ expRad e) := by
  obtain ⟨hp_lt, hu_eq, hraw_shell, hexp, _, _⟩ := mem_cellTriples_props hu
  simp only [dyadicShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hraw_shell
  rcases hraw_shell with ⟨⟨ha, hb, hc⟩, _⟩
  let n := slotVal l u
  have hn_bounds : 1 ≤ n ∧ n ≤ Y := by
    have hslot_raw : slotVal l u = slotVal l (applyPerm c.1 (unapplyPerm c.1 u)) := by rw [← hu_eq]
    rw [show n = slotVal l u from rfl, hslot_raw]
    generalize unapplyPerm c.1 u = r₀ at ha hb hc ⊢
    have hc_cases : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 ∨ c.1 = 5 := by omega
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hc_cases with hp | hp | hp | hp | hp | hp <;>
    rcases hl_cases with rfl | rfl | rfl <;>
    (rw [hp]; dsimp [applyPerm, slotVal]; first | exact ha | exact hb | exact hc)
  have he_eq : letterExpOf n = cellExp c l := hexp l hl
  have hblk : ∀ h ∈ Finset.Icc 1 6,
      2 ^ expBlock (cellExp c l) h ≤ block h n ∧ block h n < 2 * 2 ^ expBlock (cellExp c l) h := by
    intro h hh
    rw [← he_eq, expBlock_letterExpOf n h hh]
    refine ⟨Nat.pow_log_le_self 2 (block_ne_zero h n), ?_⟩
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two (block h n)
    rwa [pow_succ'] at this
  have hrem : 2 ^ expRem (cellExp c l) ≤ rad (tailPart n) ∧
      rad (tailPart n) < 2 * 2 ^ expRem (cellExp c l) := by
    rw [← he_eq]
    dsimp [expRem, letterExpOf]
    refine ⟨Nat.pow_log_le_self 2 (rad_ne_zero _), ?_⟩
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two (rad (tailPart n))
    rwa [pow_succ'] at this
  have htail : 2 ^ expTail (cellExp c l) ≤ tailPart n ∧
      tailPart n < 2 * 2 ^ expTail (cellExp c l) := by
    rw [← he_eq]
    dsimp [expTail, letterExpOf]
    refine ⟨Nat.pow_log_le_self 2 (tailPart_ne_zero n), ?_⟩
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two (tailPart n)
    rwa [pow_succ'] at this
  have h7 : 7 * expRem (cellExp c l) ≤ expTail (cellExp c l) := by
    have hpow : 2 ^ (7 * expRem (cellExp c l)) ≤ tailPart n := by
      calc 2 ^ (7 * expRem (cellExp c l))
          = (2 ^ expRem (cellExp c l)) ^ 7 := by rw [mul_comm, pow_mul]
        _ ≤ (rad (tailPart n)) ^ 7 := Nat.pow_le_pow_left hrem.1 7
        _ ≤ tailPart n := rad_tailPart_pow_seven_le n
    have hlog_le := Nat.le_log_of_pow_le Nat.one_lt_two hpow
    have htail_eq : expTail (cellExp c l) = Nat.log 2 (tailPart n) := by
      rw [← he_eq]; rfl
    rwa [htail_eq]
  have hrad : 2 ^ expRad (cellExp c l) ≤ rad n ∧ rad n ≤ 128 * 2 ^ expRad (cellExp c l) := by
    have hn_ne : n ≠ 0 := by omega
    rw [← anatomy_rad_eq hn_ne]
    have h1 := hblk 1 (by decide)
    have h2 := hblk 2 (by decide)
    have h3 := hblk 3 (by decide)
    have h4 := hblk 4 (by decide)
    have h5 := hblk 5 (by decide)
    have h6 := hblk 6 (by decide)
    have hprod_eq : ∏ h ∈ Finset.Icc 1 6, block h n =
        block 1 n * block 2 n * block 3 n * block 4 n * block 5 n * block 6 n := by
      have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [hset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
        or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      ring
    rw [hprod_eq]
    have hexp_pow : 2 ^ expRad (cellExp c l) =
        2 ^ expRem (cellExp c l) *
          (2 ^ expBlock (cellExp c l) 1 * 2 ^ expBlock (cellExp c l) 2 *
           2 ^ expBlock (cellExp c l) 3 * 2 ^ expBlock (cellExp c l) 4 *
           2 ^ expBlock (cellExp c l) 5 * 2 ^ expBlock (cellExp c l) 6) := by
      unfold expRad
      simp only [pow_add]
      ring
    rw [hexp_pow]
    constructor
    · exact Nat.mul_le_mul hrem.1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1.1 h2.1) h3.1) h4.1) h5.1) h6.1)
    · calc rad (tailPart n) * (block 1 n * block 2 n * block 3 n * block 4 n * block 5 n * block 6 n)
          ≤ (2 * 2 ^ expRem (cellExp c l)) *
            ((2 * 2 ^ expBlock (cellExp c l) 1) * (2 * 2 ^ expBlock (cellExp c l) 2) *
             (2 * 2 ^ expBlock (cellExp c l) 3) * (2 * 2 ^ expBlock (cellExp c l) 4) *
             (2 * 2 ^ expBlock (cellExp c l) 5) * (2 * 2 ^ expBlock (cellExp c l) 6)) :=
            Nat.mul_le_mul hrem.2.le (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul h1.2.le h2.2.le) h3.2.le) h4.2.le) h5.2.le) h6.2.le)
        _ = 128 * (2 ^ expRem (cellExp c l) *
            (2 ^ expBlock (cellExp c l) 1 * 2 ^ expBlock (cellExp c l) 2 *
             2 ^ expBlock (cellExp c l) 3 * 2 ^ expBlock (cellExp c l) 4 *
             2 ^ expBlock (cellExp c l) 5 * 2 ^ expBlock (cellExp c l) 6)) := by ring
  exact ⟨hn_bounds.1, hn_bounds.2, hblk, hrem, htail, h7, hrad⟩

/-- Master radical-sublevel bound (from Lemma 2.2 `card_fixed_rad_le_rpow`):
    any subset `A ⊆ Icc 1 Y` whose elements have `rad m ≤ R_max` (`R_max ≥ 1`) has
    `(A.card : ℝ) ≤ C_rad * R_max * Y^η`. -/
theorem card_rad_le_bound {η : ℝ} (hη : 0 < η) :
    ∃ C_rad : ℝ, 1 ≤ C_rad ∧ ∀ (Y R_max : ℕ), 1 ≤ Y → 1 ≤ R_max →
      ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m ∧ m ≤ Y ∧ rad m ≤ R_max) →
      (A.card : ℝ) ≤ C_rad * (R_max : ℝ) * (Y : ℝ) ^ η := by
  classical
  rcases card_fixed_rad_le_rpow hη with ⟨C₀, hC₀_pos, hC₀_bd⟩
  let C_rad : ℝ := max 1 C₀
  refine ⟨C_rad, le_max_left 1 _, fun Y R_max hY hR A hA => ?_⟩
  let Rads := Finset.Icc 1 R_max
  have hsub : A ⊆ Rads.biUnion (fun R => (Finset.Icc 1 Y).filter (fun m => rad m = R)) := by
    intro m hm
    obtain ⟨hm1, hmY, hrad_le⟩ := hA m hm
    simp only [Finset.mem_biUnion, Finset.mem_filter, Rads, Finset.mem_Icc]
    exact ⟨rad m, ⟨rad_pos m, hrad_le⟩, ⟨hm1, hmY⟩, rfl⟩
  have hcard_Rads : (Rads.card : ℝ) = (R_max : ℝ) := by
    simp only [Rads, Nat.card_Icc]
    have : R_max + 1 - 1 = R_max := by omega
    exact_mod_cast this
  calc (A.card : ℝ)
      ≤ ((Rads.biUnion (fun R => (Finset.Icc 1 Y).filter (fun m => rad m = R))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ R ∈ Rads, (((Finset.Icc 1 Y).filter (fun m => rad m = R)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _R ∈ Rads, (C_rad * (Y : ℝ) ^ η) := by
        gcongr with R _
        exact (hC₀_bd Y R hY).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by positivity))
    _ = (Rads.card : ℝ) * (C_rad * (Y : ℝ) ^ η) := by simp [Finset.sum_const]
    _ = C_rad * (R_max : ℝ) * (Y : ℝ) ^ η := by rw [hcard_Rads]; ring

/-- Bound on `#(slotNatSet (cellTriples Y c) l)` via `card_rad_le_bound`. -/
lemma card_slotNatSet_le {η : ℝ} (hη : 0 < η) :
    ∃ K_slot : ℝ, 1 ≤ K_slot ∧ ∀ (Y : ℕ), 1 ≤ Y → ∀ c ∈ cellGrid Y,
      (cellTriples Y c).Nonempty → ∀ l < 3,
      ((slotNatSet (cellTriples Y c) l).card : ℝ) ≤
        K_slot * (Y : ℝ) ^ η * cellVec Y c (vIdx l) := by
  rcases card_rad_le_bound hη with ⟨C_rad, hC_rad1, hrad_bd⟩
  refine ⟨128 * C_rad, by linarith, fun Y hY c _ _ l hl => ?_⟩
  let V := 2 ^ expRad (cellExp c l)
  have hV1 : 1 ≤ 128 * V := by have := Nat.one_le_pow (expRad (cellExp c l)) 2 (by decide); omega
  rw [cellVec_vIdx Y c hl]
  have hbd := hrad_bd Y (128 * V) hY hV1 (slotNatSet (cellTriples Y c) l) fun m hm => by
    classical
    rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
    have hb := slot_dyadic_bounds hu hl
    exact ⟨hb.1, hb.2.1, hb.2.2.2.2.2.2.2⟩
  calc ((slotNatSet (cellTriples Y c) l).card : ℝ)
      ≤ C_rad * ((128 * V : ℕ) : ℝ) * (Y : ℝ) ^ η := hbd
    _ = (128 * C_rad) * (Y : ℝ) ^ η * (V : ℝ) := by push_cast; ring

/-- Trivial upper bound `addEnergy A A ≤ A.card ^ 3` on `Finset ℤ`. -/
lemma addEnergy_le_card_cubed (A : Finset ℤ) :
    Finset.addEnergy A A ≤ A.card ^ 3 := by
  rw [Finset.addEnergy_eq_card_filter]
  have hcube : A.card ^ 3 = (A ×ˢ A ×ˢ A).card := by
    simp [Finset.card_product]; ring
  rw [hcube]
  refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2, q.2.1)) ?_ ?_
  · intro q hq
    have hp := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have hp1 := Finset.mem_product.mp hp.1
    have hp2 := Finset.mem_product.mp hp.2
    exact Finset.mem_product.mpr ⟨hp1.1, Finset.mem_product.mpr ⟨hp1.2, hp2.1⟩⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    rcases q₁ with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    rcases q₂ with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
    have hs1 := (Finset.mem_filter.mp hq₁).2
    have hs2 := (Finset.mem_filter.mp hq₂).2
    simp only [Prod.mk.injEq] at heq hs1 hs2
    ext <;> dsimp <;> omega

lemma addEnergy_pos_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    1 ≤ Finset.addEnergy A A := by
  obtain ⟨x, hx⟩ := hA
  rw [Finset.addEnergy_eq_card_filter]
  apply Finset.card_pos.mpr
  refine ⟨((x, x), (x, x)), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, Finset.mem_product.mpr ⟨hx, hx⟩⟩

/-! ## 6. Soundness of All 30 Base Rows (`baseRows60_sound`) -/

lemma eval_mkRow {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    (terms : List (ℕ × Int)) (rhs : Int) (ht : ∀ p ∈ terms, p.1 < numVars) :
    (mkRow terms rhs).1.length = numVars ∧
    evalCoeffs (mkRow terms rhs).1 v 0 =
      terms.foldr (fun p acc => (v p.1) ^ p.2 * acc) 1 := by
  have hzlen : zeroVec.length = numVars := by simp [zeroVec]
  unfold mkRow
  refine ⟨by rw [length_addTerms, hzlen], ?_⟩
  rw [evalCoeffs_addTerms zeroVec hv terms (hzlen ▸ ht), evalCoeffs_zeroVec, mul_one]

lemma length_addSigmaTerms (vec : List Int) (l : ℕ) (coeff : Int) :
    (addSigmaTerms vec l coeff).length = vec.length := by
  unfold addSigmaTerms
  simp [length_addTerm]

lemma evalCoeffs_addSigmaTerms (vec : List Int) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    {l : ℕ} (hl : l < 3) (coeff : Int) (hlen : vec.length = numVars) :
    evalCoeffs (addSigmaTerms vec l coeff) v 0 =
      ((v (blockIdx l 1)) ^ (1 : ℕ) * (v (blockIdx l 2)) ^ (2 : ℕ) *
       (v (blockIdx l 3)) ^ (3 : ℕ) * (v (blockIdx l 4)) ^ (4 : ℕ) *
       (v (blockIdx l 5)) ^ (5 : ℕ) * (v (blockIdx l 6)) ^ (6 : ℕ) *
       v (remIdx l) * v (wIdx l)) ^ coeff * evalCoeffs vec v 0 := by
  have hb : ∀ h ∈ ([1, 2, 3, 4, 5, 6] : List ℕ), blockIdx l h < numVars := by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    unfold blockIdx numVars
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hr : remIdx l < numVars := by unfold remIdx numVars; omega
  have hw : wIdx l < numVars := by unfold wIdx numVars; omega
  unfold addSigmaTerms
  simp only [List.foldl_cons, List.foldl_nil]
  repeat rw [evalCoeffs_addTerm _ hv _ _ 0 (by simp [length_addTerm, hlen]; first | exact hw | exact hr | exact hb _ (by simp))]
  simp only [Nat.zero_add]
  repeat rw [mul_zpow]
  repeat rw [← zpow_natCast, ← zpow_mul]
  norm_num
  ring_nf

private lemma zpow60 (x : ℝ) : x ^ (60 : Int) = x ^ (60 : ℕ) :=
  zpow_ofNat x 60

private lemma zpow_neg60 (x : ℝ) : x ^ (-60 : Int) = (x⁻¹) ^ (60 : ℕ) := by
  change x ^ (-((60 : ℕ) : Int)) = _
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma zpow240 (x : ℝ) : x ^ (240 : Int) = (x ^ (4 : ℕ)) ^ (60 : ℕ) := by
  rw [zpow_ofNat x 240, ← pow_mul]

private lemma zpow360 (x : ℝ) : x ^ (360 : Int) = (x ^ (6 : ℕ)) ^ (60 : ℕ) := by
  rw [zpow_ofNat x 360, ← pow_mul]

private lemma zpow_neg180 (x : ℝ) : x ^ (-180 : Int) = ((x ^ (3 : ℕ))⁻¹) ^ (60 : ℕ) := by
  change x ^ (-((180 : ℕ) : Int)) = _
  rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul]

private lemma zpow_neg120 (x : ℝ) : x ^ (-120 : Int) = ((x ^ (2 : ℕ))⁻¹) ^ (60 : ℕ) := by
  change x ^ (-((120 : ℕ) : Int)) = _
  rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul]

set_option maxHeartbeats 1600000 in
/-- Soundness of all 30 base rows in `baseRows60` on every non-empty cell of `dyadicShell Y`. -/
theorem baseRows60_sound {η : ℝ} (hη : 0 < η) :
    ∃ K_base : ℝ, 1 ≤ K_base ∧ ∀ (Y : ℕ), 1 ≤ Y → ∀ c ∈ cellGrid Y,
      (cellTriples Y c).Nonempty →
      ∀ r ∈ baseRows60, RowHolds Y (K_base * (Y : ℝ) ^ (480 * η)) (cellVec Y c) r := by
  classical
  rcases card_rad_le_bound hη with ⟨C_rad, hC_rad1, hrad_bd⟩
  rcases card_divisors_le_rpow hη with ⟨C_div, hC_div_pos, hdiv_bd⟩
  let K_slot : ℝ := 128 * C_rad
  have hK_slot1 : 1 ≤ K_slot := by dsimp [K_slot]; linarith
  let C_div1 : ℝ := max 1 C_div
  have hC_div1 : 1 ≤ C_div1 := le_max_left 1 _
  let K_p : ℝ := (5 * C_div1 ^ 2) * K_slot ^ 3
  let K_l442 : ℝ := K_slot ^ 8
  let K_base : ℝ := max K_p K_l442 ^ 60
  have hK_p1 : 1 ≤ K_p := by
    have hc2 : 1 ≤ C_div1 ^ 2 := one_le_pow₀ hC_div1
    have hk3 : 1 ≤ K_slot ^ 3 := one_le_pow₀ hK_slot1
    dsimp [K_p]; nlinarith
  have hK_l442_1 : 1 ≤ K_l442 := one_le_pow₀ hK_slot1
  have hK_base1 : 1 ≤ K_base := one_le_pow₀ (hK_p1.trans (le_max_left _ _))
  refine ⟨K_base, hK_base1, fun Y hY c hc hne => ?_⟩
  let v := cellVec Y c
  have hv_pos : ∀ j, 0 < v j := cellVec_pos Y c
  let E_full : ℝ := K_base * (Y : ℝ) ^ (480 * η)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hE_ge1 : 1 ≤ E_full := by
    have : 1 ≤ (Y : ℝ) ^ (480 * η) := Real.one_le_rpow hY1 (by positivity)
    exact one_le_mul_of_one_le_of_one_le hK_base1 this
  obtain ⟨u₀, hu₀⟩ := hne
  have hne' : (cellTriples Y c).Nonempty := ⟨u₀, hu₀⟩
  obtain ⟨hp_lt, hu₀_eq, hraw₀_shell, _, hsort01, hsort12⟩ := mem_cellTriples_props hu₀
  have hc_cases : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 ∨ c.1 = 5 := by omega
  -- Slot cardinality bound `#(slotNatSet T l) ≤ K_slot * Y^η * v(vIdx l)`
  have hslot_card : ∀ l < 3,
      ((slotNatSet (cellTriples Y c) l).card : ℝ) ≤ K_slot * (Y : ℝ) ^ η * v (vIdx l) := by
    intro l hl
    let V := 2 ^ expRad (cellExp c l)
    have hV1 : 1 ≤ 128 * V := by have := Nat.one_le_pow (expRad (cellExp c l)) 2 (by decide); omega
    dsimp only [v]
    rw [cellVec_vIdx Y c hl]
    have hbd := hrad_bd Y (128 * V) hY hV1 (slotNatSet (cellTriples Y c) l) fun m hm => by
      rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
      have hb := slot_dyadic_bounds hu hl
      exact ⟨hb.1, hb.2.1, hb.2.2.2.2.2.2.2⟩
    calc ((slotNatSet (cellTriples Y c) l).card : ℝ)
        ≤ C_rad * ((128 * V : ℕ) : ℝ) * (Y : ℝ) ^ η := hbd
      _ = K_slot * (Y : ℝ) ^ η * (V : ℝ) := by dsimp [K_slot]; push_cast; ring
  have lift1 : ∀ row : LinRow, RowHolds Y 1 v row → RowHolds Y E_full v row :=
    fun _ hr => hr.mono_E hE_ge1 hY
  -- 0. Global radical bound `r0`: `(vIdx 0, 60), (vIdx 1, 60), (vIdx 2, 60) ≤ 60`
  have hr0 : RowHolds Y E_full v (mkRow [(vIdx 0, 60), (vIdx 1, 60), (vIdx 2, 60)] 60) := by
    apply lift1
    have hmk := eval_mkRow hv_pos [(vIdx 0, 60), (vIdx 1, 60), (vIdx 2, 60)] 60 (by decide)
    refine ⟨hmk.1, ?_⟩
    rw [hmk.2]
    dsimp only [mkRow]
    simp only [List.foldr_cons, List.foldr_nil, mul_one, one_mul]
    have hb0 := (slot_dyadic_bounds hu₀ (by decide : 0 < 3)).2.2.2.2.2.2.1
    have hb1 := (slot_dyadic_bounds hu₀ (by decide : 1 < 3)).2.2.2.2.2.2.1
    have hb2 := (slot_dyadic_bounds hu₀ (by decide : 2 < 3)).2.2.2.2.2.2.1
    have hrad_abc : rad (slotVal 0 u₀) * rad (slotVal 1 u₀) * rad (slotVal 2 u₀) ≤ Y := by
      have hraw₀_in : unapplyPerm c.1 u₀ ∈ dyadicShell Y := hraw₀_shell
      simp only [dyadicShell, Finset.mem_filter] at hraw₀_in
      rcases hraw₀_in with ⟨_, habc, _, _, _, hradY⟩
      have ha_ne : (unapplyPerm c.1 u₀).1 ≠ 0 := habc.1.ne'
      have hb_ne : (unapplyPerm c.1 u₀).2.1 ≠ 0 := habc.2.1.ne'
      have hc_ne : (unapplyPerm c.1 u₀).2.2 ≠ 0 := habc.c_pos.ne'
      have hrad_prod : rad ((unapplyPerm c.1 u₀).1 * (unapplyPerm c.1 u₀).2.1 * (unapplyPerm c.1 u₀).2.2) =
          rad (unapplyPerm c.1 u₀).1 * rad (unapplyPerm c.1 u₀).2.1 * rad (unapplyPerm c.1 u₀).2.2 := by
        rw [rad_mul_of_coprime (mul_ne_zero ha_ne hb_ne) hc_ne
              (habc.coprime_ac.mul_left habc.coprime_bc),
            rad_mul_of_coprime ha_ne hb_ne habc.coprime_ab]
      have hperm_prod : rad (slotVal 0 u₀) * rad (slotVal 1 u₀) * rad (slotVal 2 u₀) =
          rad (unapplyPerm c.1 u₀).1 * rad (unapplyPerm c.1 u₀).2.1 * rad (unapplyPerm c.1 u₀).2.2 := by
        have hs0 : slotVal 0 u₀ = slotVal 0 (applyPerm c.1 (unapplyPerm c.1 u₀)) := congrArg (slotVal 0) hu₀_eq
        have hs1 : slotVal 1 u₀ = slotVal 1 (applyPerm c.1 (unapplyPerm c.1 u₀)) := congrArg (slotVal 1) hu₀_eq
        have hs2 : slotVal 2 u₀ = slotVal 2 (applyPerm c.1 (unapplyPerm c.1 u₀)) := congrArg (slotVal 2) hu₀_eq
        rw [hs0, hs1, hs2]
        generalize unapplyPerm c.1 u₀ = r₀
        rcases r₀ with ⟨a₀, b₀, c₀⟩
        rcases hc_cases with hp | hp | hp | hp | hp | hp <;>
        (rw [hp]; simp only [applyPerm, slotVal]; try ring)
      rw [hperm_prod, ← hrad_prod]
      exact hradY
    have hv_prod : v (vIdx 0) * v (vIdx 1) * v (vIdx 2) ≤ (Y : ℝ) := by
      dsimp only [v]
      rw [cellVec_vIdx Y c (by decide), cellVec_vIdx Y c (by decide), cellVec_vIdx Y c (by decide)]
      have hnat : 2 ^ expRad (cellExp c 0) * 2 ^ expRad (cellExp c 1) * 2 ^ expRad (cellExp c 2) ≤ Y :=
        (Nat.mul_le_mul (Nat.mul_le_mul hb0 hb1) hb2).trans hrad_abc
      exact_mod_cast hnat
    have hv_prod_nn : 0 ≤ v (vIdx 0) * v (vIdx 1) * v (vIdx 2) :=
      mul_nonneg (mul_nonneg (hv_pos _).le (hv_pos _).le) (hv_pos _).le
    have hpow60 : (v (vIdx 0) * v (vIdx 1) * v (vIdx 2)) ^ (60 : ℕ) ≤ (Y : ℝ) ^ (60 : ℕ) :=
      pow_le_pow_left₀ hv_prod_nn hv_prod 60
    have hlhs60 : (v (vIdx 0)) ^ (60 : Int) * ((v (vIdx 1)) ^ (60 : Int) * (v (vIdx 2)) ^ (60 : Int)) =
        (v (vIdx 0) * v (vIdx 1) * v (vIdx 2)) ^ (60 : ℕ) := by
      rw [zpow60, zpow60, zpow60]; ring
    rw [hlhs60, zpow60]
    exact hpow60
  -- Per-letter 7 rows (`l ∈ {0, 1, 2}`)
  have hletter : ∀ l < 3, ∀ r ∈ letterBaseRows60 l, RowHolds Y E_full v r := by
    intro l hl r hr_mem
    have hdb := slot_dyadic_bounds hu₀ hl
    have hv_b : ∀ h ∈ Finset.Icc 1 6, v (blockIdx l h) = ((2 ^ expBlock (cellExp c l) h : ℕ) : ℝ) :=
      fun h hh => cellVec_blockIdx Y c hl hh
    have hv_r : v (remIdx l) = ((2 ^ expRem (cellExp c l) : ℕ) : ℝ) := cellVec_remIdx Y c hl
    have hv_v : v (vIdx l) = ((2 ^ expRad (cellExp c l) : ℕ) : ℝ) := cellVec_vIdx Y c hl
    have hv_w : v (wIdx l) = ((2 ^ (expTail (cellExp c l) - expRem (cellExp c l)) : ℕ) : ℝ) :=
      cellVec_wIdx Y c hl
    have hrad_id : v (blockIdx l 1) * v (blockIdx l 2) * v (blockIdx l 3) *
        v (blockIdx l 4) * v (blockIdx l 5) * v (blockIdx l 6) * v (remIdx l) = v (vIdx l) := by
      rw [hv_b 1 (by decide), hv_b 2 (by decide), hv_b 3 (by decide),
          hv_b 4 (by decide), hv_b 5 (by decide), hv_b 6 (by decide), hv_r, hv_v]
      unfold expRad
      push_cast
      simp only [pow_add]
    -- Uniform prime-saving inequality for `p ∈ {2, 3, 5}`
    have hp_row : ∀ p : ℕ, (p = 2 ∨ p = 3 ∨ p = 5) →
        RowHolds Y E_full v
          (mkRow ((([1, 2, 3, 4, 5, 6].filter fun h => h % p == 0).map fun h =>
            (blockIdx l h, (60 : Int))) ++ [(fIdx l, -60)]) 0) := by
      intro p hp_cases
      let el := [1, 2, 3, 4, 5, 6].filter fun h => h % p == 0
      have hel_2 : p = 2 → el = [2, 4, 6] := by rintro rfl; decide
      have hel_3 : p = 3 → el = [3, 6] := by rintro rfl; decide
      have hel_5 : p = 5 → el = [5] := by rintro rfl; decide
      let S := slotNatSet (cellTriples Y c) l
      let S_int := slotIntSet (cellTriples Y c) l
      have hSint_ne : S_int.Nonempty :=
        ⟨(slotVal l u₀ : ℤ), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu₀)⟩
      have hE_pos : (0 : ℝ) < (Finset.addEnergy S_int S_int : ℝ) := by
        exact_mod_cast addEnergy_pos_of_nonempty hSint_ne
      let decomp (m : ℕ) : ℕ × ℕ := (multCofactor el m, multBase p el m)
      have hp2 : 2 ≤ p := by rcases hp_cases with rfl | rfl | rfl <;> omega
      have hel_spec : ∀ h ∈ el, if h = 0 then p = 1 else p ≤ h ∧ h ≤ 6 ∧ h % p = 0 := by
        intro h hh
        rcases hp_cases with hp_eq | hp_eq | hp_eq
        · rw [hel_2 hp_eq] at hh; subst hp_eq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl <;> decide
        · rw [hel_3 hp_eq] at hh; subst hp_eq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> decide
        · rw [hel_5 hp_eq] at hh; subst hp_eq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl; decide
      have hSY : ∀ m ∈ S, 1 ≤ m ∧ m ≤ Y := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
        exact ⟨(slot_dyadic_bounds hu hl).1, (slot_dyadic_bounds hu hl).2.1⟩
      have hdecomp : ∀ m ∈ S, (decomp m).1 * (decomp m).2 ^ p = m ∧ 1 ≤ (decomp m).1 ∧ 1 ≤ (decomp m).2 := by
        intro m hm
        have hm1 := (hSY m hm).1
        exact ⟨multCofactor_mul_pow_eq (by omega) (by omega) hel_spec,
          multCofactor_pos el m, multBase_pos p el m⟩
      let M_div : ℕ := Nat.ceil (C_div1 * (Y : ℝ) ^ η)
      have hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ Y → d.divisors.card ≤ M_div := by
        intro d hd1 hdY
        have h1 : (d.divisors.card : ℝ) ≤ C_div1 * (Y : ℝ) ^ η := by
          calc (d.divisors.card : ℝ) ≤ C_div * (d : ℝ) ^ η := hdiv_bd d hd1
            _ ≤ C_div1 * (Y : ℝ) ^ η :=
                mul_le_mul (le_max_right 1 C_div)
                  (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdY) hη.le)
                  (by positivity) (by positivity)
        exact_mod_cast h1.trans (Nat.le_ceil _)
      have hps := prime_saving_addEnergy S hp2 hSY decomp hdecomp hdiv
      let P_nat : ℕ := el.foldr (fun h acc => 2 ^ expBlock (cellExp c l) h * acc) 1
      have hP_pos_nat : 0 < P_nat := by
        dsimp only [P_nat]
        rcases hp_cases with hp_eq | hp_eq | hp_eq
        · rw [hel_2 hp_eq]; simp
        · rw [hel_3 hp_eq]; simp
        · rw [hel_5 hp_eq]; simp
      let V := 2 ^ expRad (cellExp c l)
      let V_cof : ℕ := V / P_nat
      have hP_dvd_V : P_nat * V_cof = V := by
        apply Nat.mul_div_cancel'
        change el.foldr (fun h acc => 2 ^ expBlock (cellExp c l) h * acc) 1 ∣ 2 ^ expRad (cellExp c l)
        unfold expRad; simp only [pow_add]
        rcases hp_cases with hp_eq | hp_eq | hp_eq
        · rw [hel_2 hp_eq]; simp only [List.foldr_cons, List.foldr_nil, mul_one]
          exact ⟨2 ^ expBlock (cellExp c l) 1 * 2 ^ expBlock (cellExp c l) 3 *
            2 ^ expBlock (cellExp c l) 5 * 2 ^ expRem (cellExp c l), by ring⟩
        · rw [hel_3 hp_eq]; simp only [List.foldr_cons, List.foldr_nil, mul_one]
          exact ⟨2 ^ expBlock (cellExp c l) 1 * 2 ^ expBlock (cellExp c l) 2 *
            2 ^ expBlock (cellExp c l) 4 * 2 ^ expBlock (cellExp c l) 5 *
            2 ^ expRem (cellExp c l), by ring⟩
        · rw [hel_5 hp_eq]; simp only [List.foldr_cons, List.foldr_nil, mul_one]
          exact ⟨2 ^ expBlock (cellExp c l) 1 * 2 ^ expBlock (cellExp c l) 2 *
            2 ^ expBlock (cellExp c l) 3 * 2 ^ expBlock (cellExp c l) 4 *
            2 ^ expBlock (cellExp c l) 6 * 2 ^ expRem (cellExp c l), by ring⟩
      have hVcof_pos : 1 ≤ V_cof := by
        by_contra h0
        have hv0 : V_cof = 0 := Nat.eq_zero_of_not_pos (by omega)
        rw [hv0, mul_zero] at hP_dvd_V
        have : 0 < V := by dsimp [V]; positivity
        omega
      -- Bound `#R` via `card_rad_le_bound` with `R_max := 128 * V_cof`
      let R := S.image (fun m => (decomp m).1)
      have hR_card : (R.card : ℝ) ≤ K_slot * (Y : ℝ) ^ η * (V_cof : ℝ) := by
        have hbd := hrad_bd Y (128 * V_cof) hY (by omega) R fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
          rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
          have hb_u := slot_dyadic_bounds hu hl
          let n := slotVal l u
          have hd_n := hdecomp n hm
          have hr_le_Y : multCofactor el n ≤ Y := by
            have hpow1 : 1 ≤ (multBase p el n) ^ p := Nat.one_le_pow _ _ hd_n.2.2
            have : multCofactor el n ≤ multCofactor el n * (multBase p el n) ^ p :=
              Nat.le_mul_of_pos_right _ hpow1
            exact (this.trans_eq hd_n.1).trans hb_u.2.1
          have hrad_cof : rad (multCofactor el n) ≤ 128 * V_cof := by
            have hmul_le : P_nat * rad (multCofactor el n) ≤ P_nat * (128 * V_cof) := by
              let P_blk : ℕ := ∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1
              have hP_le : P_nat ≤ P_blk := by
                have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
                change el.foldr (fun h acc => 2 ^ expBlock (cellExp c l) h * acc) 1 ≤
                  ∏ h ∈ Finset.Icc 1 6, if el.contains h then block h n else 1
                rw [hset]
                rcases hp_cases with hp_eq | hp_eq | hp_eq
                · rw [hel_2 hp_eq]
                  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
                    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
                    List.foldr_cons, List.foldr_nil, List.contains]
                  have b2 := (hb_u.2.2.1 2 (by decide)).1
                  have b4 := (hb_u.2.2.1 4 (by decide)).1
                  have b6 := (hb_u.2.2.1 6 (by decide)).1
                  simpa [mul_assoc] using Nat.mul_le_mul b2 (Nat.mul_le_mul b4 b6)
                · rw [hel_3 hp_eq]
                  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
                    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
                    List.foldr_cons, List.foldr_nil, List.contains]
                  have b3 := (hb_u.2.2.1 3 (by decide)).1
                  have b6 := (hb_u.2.2.1 6 (by decide)).1
                  simpa [mul_assoc] using Nat.mul_le_mul b3 b6
                · rw [hel_5 hp_eq]
                  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
                    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
                    List.foldr_cons, List.foldr_nil, List.contains]
                  have b5 := (hb_u.2.2.1 5 (by decide)).1
                  simpa using b5
              have hprod_rad : P_blk * rad (multCofactor el n) = rad n := by
                rw [rad_multCofactor]
                conv_rhs => rw [← anatomy_rad_eq (by have := hb_u.1; omega)]
                have h0_false : el.contains 0 = false := by
                  rcases hp_cases with hp_eq | hp_eq | hp_eq
                  · rw [hel_2 hp_eq]; decide
                  · rw [hel_3 hp_eq]; decide
                  · rw [hel_5 hp_eq]; decide
                rw [h0_false]
                have hcomb : (∏ h ∈ Finset.Icc 1 6, if el.contains h = true then block h n else 1) *
                    (∏ h ∈ Finset.Icc 1 6, if el.contains h = true then 1 else block h n) =
                    ∏ h ∈ Finset.Icc 1 6, block h n := by
                  rw [← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun h _ => ?_
                  cases el.contains h <;> simp
                calc P_blk * ((if false = true then 1 else rad (tailPart n)) *
                        ∏ h ∈ Finset.Icc 1 6, if el.contains h = true then 1 else block h n)
                    = rad (tailPart n) * ((∏ h ∈ Finset.Icc 1 6, if el.contains h = true then block h n else 1) *
                        (∏ h ∈ Finset.Icc 1 6, if el.contains h = true then 1 else block h n)) := by
                        dsimp [P_blk]; simp; ring
                  _ = rad (tailPart n) * ∏ h ∈ Finset.Icc 1 6, block h n := by rw [hcomb]
              calc P_nat * rad (multCofactor el n)
                  ≤ P_blk * rad (multCofactor el n) := Nat.mul_le_mul_right _ hP_le
                _ = rad n := hprod_rad
                _ ≤ 128 * V := hb_u.2.2.2.2.2.2.2
                _ = 128 * (P_nat * V_cof) := by rw [hP_dvd_V]
                _ = P_nat * (128 * V_cof) := by ring
            exact (Nat.mul_le_mul_left_iff hP_pos_nat).mp hmul_le
          exact ⟨hd_n.2.1, hr_le_Y, hrad_cof⟩
        calc (R.card : ℝ) ≤ C_rad * ((128 * V_cof : ℕ) : ℝ) * (Y : ℝ) ^ η := hbd
          _ = K_slot * (Y : ℝ) ^ η * (V_cof : ℝ) := by dsimp [K_slot]; push_cast; ring
      -- Bound `1 + M_div ^ 2 ≤ 5 * C_div1 ^ 2 * Y ^ (2 * η)`
      have hM_div_bd : ((1 + M_div ^ 2 : ℕ) : ℝ) ≤ 5 * C_div1 ^ 2 * (Y : ℝ) ^ (2 * η) := by
        have hYη1 : 1 ≤ (Y : ℝ) ^ η := Real.one_le_rpow hY1 hη.le
        have hceil_lt : (M_div : ℝ) ≤ C_div1 * (Y : ℝ) ^ η + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hM_le : (M_div : ℝ) ≤ 2 * C_div1 * (Y : ℝ) ^ η := by nlinarith
        have hM_sq : (M_div : ℝ) ^ 2 ≤ 4 * C_div1 ^ 2 * ((Y : ℝ) ^ η) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hM_le 2
          linarith [show (2 * C_div1 * (Y : ℝ) ^ η) ^ 2 = 4 * C_div1 ^ 2 * ((Y : ℝ) ^ η) ^ 2 by ring]
        have h1_le : (1 : ℝ) ≤ C_div1 ^ 2 * ((Y : ℝ) ^ η) ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC_div1) (one_le_pow₀ hYη1)
        have hrpow2 : ((Y : ℝ) ^ η) ^ 2 = (Y : ℝ) ^ (2 * η) := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ η) 2, ← Real.rpow_mul hY_pos.le]
          ring_nf
        push_cast
        rw [← hrpow2]
        linarith
      -- Combine into `addEnergy ≤ K_p * Y^(5*η) * (V^3 / P_nat)`
      have hS_bd := hslot_card l hl
      rw [hv_v] at hS_bd
      have hE_upper : (Finset.addEnergy S_int S_int : ℝ) * (P_nat : ℝ) ≤
          K_p * (Y : ℝ) ^ (5 * η) * (V : ℝ) ^ 3 := by
        have hps_r : (Finset.addEnergy S_int S_int : ℝ) ≤
            (R.card : ℝ) * (S.card : ℝ) ^ 2 * ((1 + M_div ^ 2 : ℕ) : ℝ) := by exact_mod_cast hps
        have hprod_le : (R.card : ℝ) * (S.card : ℝ) ^ 2 * ((1 + M_div ^ 2 : ℕ) : ℝ) ≤
            (K_slot * (Y : ℝ) ^ η * (V_cof : ℝ)) * (K_slot * (Y : ℝ) ^ η * (V : ℝ)) ^ 2 *
            (5 * C_div1 ^ 2 * (Y : ℝ) ^ (2 * η)) :=
          mul_le_mul
            (mul_le_mul hR_card (pow_le_pow_left₀ (Nat.cast_nonneg _) hS_bd 2)
              (pow_nonneg (Nat.cast_nonneg _) 2) (by positivity))
            hM_div_bd (Nat.cast_nonneg _) (by positivity)
        have hrpow5 : (Y : ℝ) ^ η * ((Y : ℝ) ^ η) ^ 2 * (Y : ℝ) ^ (2 * η) = (Y : ℝ) ^ (5 * η) := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ η) 2, ← Real.rpow_mul hY_pos.le,
              ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
          ring_nf
        have hPV_r : (P_nat : ℝ) * (V_cof : ℝ) = (V : ℝ) := by exact_mod_cast hP_dvd_V
        calc (Finset.addEnergy S_int S_int : ℝ) * (P_nat : ℝ)
            ≤ ((K_slot * (Y : ℝ) ^ η * (V_cof : ℝ)) * (K_slot * (Y : ℝ) ^ η * (V : ℝ)) ^ 2 *
                (5 * C_div1 ^ 2 * (Y : ℝ) ^ (2 * η))) * (P_nat : ℝ) :=
              mul_le_mul_of_nonneg_right (hps_r.trans hprod_le) (by positivity)
          _ = K_p * ((Y : ℝ) ^ η * ((Y : ℝ) ^ η) ^ 2 * (Y : ℝ) ^ (2 * η)) *
                (((P_nat : ℝ) * (V_cof : ℝ)) * (V : ℝ) ^ 2) := by dsimp [K_p]; ring
          _ = K_p * (Y : ℝ) ^ (5 * η) * (V : ℝ) ^ 3 := by rw [hrpow5, hPV_r]; ring
      have hP_le_f : (P_nat : ℝ) * (v (fIdx l))⁻¹ ≤ K_p * (Y : ℝ) ^ (5 * η) := by
        have hf_ge : (V : ℝ) ^ 3 / (Finset.addEnergy S_int S_int : ℝ) ≤ v (fIdx l) := by
          dsimp only [v]
          rw [cellVec_fIdx Y c hl, cellVec_vIdx Y c hl]
          exact le_max_right 1 _
        rw [← div_eq_mul_inv, div_le_iff₀ (hv_pos _)]
        have h1 : (P_nat : ℝ) ≤ K_p * (Y : ℝ) ^ (5 * η) *
            ((V : ℝ) ^ 3 / (Finset.addEnergy S_int S_int : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hE_pos, mul_comm]
          exact hE_upper
        exact h1.trans (mul_le_mul_of_nonneg_left hf_ge (by positivity))
      -- Evaluate `mkRow` for `p ∈ {2, 3, 5}`
      have hmk := eval_mkRow hv_pos
        ((el.map fun h => (blockIdx l h, (60 : Int))) ++ [(fIdx l, -60)]) 0 (by
          intro q hq
          rcases hp_cases with hp_eq | hp_eq | hp_eq
          · rw [hel_2 hp_eq] at hq
            simp only [List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl <;> (dsimp [blockIdx, fIdx, numVars]; omega)
          · rw [hel_3 hp_eq] at hq
            simp only [List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> (dsimp [blockIdx, fIdx, numVars]; omega)
          · rw [hel_5 hp_eq] at hq
            simp only [List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl <;> (dsimp [blockIdx, fIdx, numVars]; omega))
      refine ⟨hmk.1, ?_⟩
      rw [hmk.2]
      dsimp only [mkRow]
      have hlhs_eq : List.foldr (fun (q : ℕ × Int) (acc : ℝ) => (v q.1) ^ q.2 * acc) 1
          ((el.map fun h => (blockIdx l h, (60 : Int))) ++ [(fIdx l, -60)]) =
          ((P_nat : ℝ) * (v (fIdx l))⁻¹) ^ (60 : ℕ) := by
        dsimp only [P_nat]
        rcases hp_cases with hp_eq | hp_eq | hp_eq
        · rw [hel_2 hp_eq]
          simp only [List.map, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
          rw [zpow60, zpow60, zpow60, zpow_neg60, hv_b 2 (by decide), hv_b 4 (by decide), hv_b 6 (by decide)]
          push_cast; ring
        · rw [hel_3 hp_eq]
          simp only [List.map, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
          rw [zpow60, zpow60, zpow_neg60, hv_b 3 (by decide), hv_b 6 (by decide)]
          push_cast; ring
        · rw [hel_5 hp_eq]
          simp only [List.map, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
          rw [zpow60, zpow_neg60, hv_b 5 (by decide)]
          push_cast; ring
      rw [hlhs_eq, zpow_zero, mul_one]
      have hnn : 0 ≤ (P_nat : ℝ) * (v (fIdx l))⁻¹ :=
        mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (hv_pos _).le)
      calc ((P_nat : ℝ) * (v (fIdx l))⁻¹) ^ (60 : ℕ)
          ≤ (K_p * (Y : ℝ) ^ (5 * η)) ^ (60 : ℕ) := pow_le_pow_left₀ hnn hP_le_f 60
        _ = K_p ^ 60 * ((Y : ℝ) ^ (5 * η)) ^ (60 : ℕ) := mul_pow _ _ 60
        _ = K_p ^ 60 * (Y : ℝ) ^ (300 * η) := by
            rw [← Real.rpow_natCast ((Y : ℝ) ^ (5 * η)) 60, ← Real.rpow_mul hY_pos.le]
            congr 2; ring
        _ ≤ K_base * (Y : ℝ) ^ (480 * η) := by
            apply mul_le_mul
            · exact pow_le_pow_left₀ (by positivity) (le_max_left K_p K_l442) 60
            · exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
            · positivity
            · positivity
    -- Dispatch all 7 rows of `letterBaseRows60 l`
    unfold letterBaseRows60 at hr_mem
    have hsplit : r = mkRow (([1, 2, 3, 4, 5, 6].map fun h => (blockIdx l h, (60 : Int))) ++ [(remIdx l, 60), (vIdx l, -60)]) 0 ∨
        r = mkRow (([1, 2, 3, 4, 5, 6].map fun h => (blockIdx l h, (-60 : Int))) ++ [(remIdx l, -60), (vIdx l, 60)]) 0 ∨
        r = (addSigmaTerms zeroVec l 60, 60) ∨
        r = mkRow [(remIdx l, 360), (wIdx l, -60)] 0 ∨
        r ∈ ([2, 3, 5].map fun p =>
          mkRow ((([1, 2, 3, 4, 5, 6].filter fun h => h % p == 0).map fun h =>
            (blockIdx l h, (60 : Int))) ++ [(fIdx l, -60)]) 0) := by
      simpa using hr_mem
    rcases hsplit with rfl | rfl | rfl | rfl | hp_mem
    · -- 1. idPos
      apply lift1
      have hmk := eval_mkRow hv_pos
        (([1, 2, 3, 4, 5, 6].map fun h => (blockIdx l h, (60 : Int))) ++ [(remIdx l, 60), (vIdx l, -60)]) 0
        (by intro q hq
            simp only [List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (dsimp [blockIdx, remIdx, vIdx, numVars]; omega))
      refine ⟨hmk.1, ?_⟩
      rw [hmk.2]
      dsimp only [mkRow]
      simp only [List.map, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, mul_one, zpow_zero]
      repeat rw [zpow60]
      rw [zpow_neg60]
      have hid1 : (v (blockIdx l 1) * v (blockIdx l 2) * v (blockIdx l 3) *
          v (blockIdx l 4) * v (blockIdx l 5) * v (blockIdx l 6) * v (remIdx l)) * (v (vIdx l))⁻¹ = 1 := by
        rw [hrad_id, mul_inv_cancel₀ (hv_pos _).ne']
      have hid60 : ((v (blockIdx l 1) * v (blockIdx l 2) * v (blockIdx l 3) *
          v (blockIdx l 4) * v (blockIdx l 5) * v (blockIdx l 6) * v (remIdx l)) * (v (vIdx l))⁻¹) ^ (60 : ℕ) = 1 := by
        rw [hid1, one_pow]
      exact le_of_eq (by linear_combination hid60)
    · -- 2. idNeg
      apply lift1
      have hmk := eval_mkRow hv_pos
        (([1, 2, 3, 4, 5, 6].map fun h => (blockIdx l h, (-60 : Int))) ++ [(remIdx l, -60), (vIdx l, 60)]) 0
        (by intro q hq
            simp only [List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (dsimp [blockIdx, remIdx, vIdx, numVars]; omega))
      refine ⟨hmk.1, ?_⟩
      rw [hmk.2]
      dsimp only [mkRow]
      simp only [List.map, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, mul_one, zpow_zero]
      repeat rw [zpow_neg60]
      rw [zpow60]
      have hid1 : (v (blockIdx l 1))⁻¹ * (v (blockIdx l 2))⁻¹ * (v (blockIdx l 3))⁻¹ *
          (v (blockIdx l 4))⁻¹ * (v (blockIdx l 5))⁻¹ * (v (blockIdx l 6))⁻¹ * (v (remIdx l))⁻¹ * v (vIdx l) = 1 := by
        rw [← hrad_id]
        field_simp [(hv_pos (blockIdx l 1)).ne', (hv_pos (blockIdx l 2)).ne',
          (hv_pos (blockIdx l 3)).ne', (hv_pos (blockIdx l 4)).ne',
          (hv_pos (blockIdx l 5)).ne', (hv_pos (blockIdx l 6)).ne', (hv_pos (remIdx l)).ne']
      have hid60 : ((v (blockIdx l 1))⁻¹ * (v (blockIdx l 2))⁻¹ * (v (blockIdx l 3))⁻¹ *
          (v (blockIdx l 4))⁻¹ * (v (blockIdx l 5))⁻¹ * (v (blockIdx l 6))⁻¹ * (v (remIdx l))⁻¹ * v (vIdx l)) ^ (60 : ℕ) = 1 := by
        rw [hid1, one_pow]
      exact le_of_eq (by linear_combination hid60)
    · -- 3. szRow
      apply lift1
      have hzlen : zeroVec.length = numVars := by simp [zeroVec]
      refine ⟨by rw [length_addSigmaTerms, hzlen], ?_⟩
      rw [evalCoeffs_addSigmaTerms zeroVec hv_pos hl 60 hzlen, evalCoeffs_zeroVec, mul_one, one_mul]
      have h7 : 7 * expRem (cellExp c l) ≤ expTail (cellExp c l) := hdb.2.2.2.2.2.1
      have hrw : v (remIdx l) * v (wIdx l) = ((2 ^ expTail (cellExp c l) : ℕ) : ℝ) := by
        rw [hv_r, hv_w]
        have : expRem (cellExp c l) + (expTail (cellExp c l) - expRem (cellExp c l)) = expTail (cellExp c l) := by omega
        push_cast
        rw [← pow_add, this]
      have hsz_nat : (2 ^ expBlock (cellExp c l) 1) ^ 1 * (2 ^ expBlock (cellExp c l) 2) ^ 2 *
          (2 ^ expBlock (cellExp c l) 3) ^ 3 * (2 ^ expBlock (cellExp c l) 4) ^ 4 *
          (2 ^ expBlock (cellExp c l) 5) ^ 5 * (2 ^ expBlock (cellExp c l) 6) ^ 6 *
          2 ^ expTail (cellExp c l) ≤ Y := by
        have hb1 := Nat.pow_le_pow_left (hdb.2.2.1 1 (by decide)).1 1
        have hb2 := Nat.pow_le_pow_left (hdb.2.2.1 2 (by decide)).1 2
        have hb3 := Nat.pow_le_pow_left (hdb.2.2.1 3 (by decide)).1 3
        have hb4 := Nat.pow_le_pow_left (hdb.2.2.1 4 (by decide)).1 4
        have hb5 := Nat.pow_le_pow_left (hdb.2.2.1 5 (by decide)).1 5
        have hb6 := Nat.pow_le_pow_left (hdb.2.2.1 6 (by decide)).1 6
        have ht := hdb.2.2.2.2.1.1
        have hprod_eq : ∏ h ∈ Finset.Icc 1 6, (block h (slotVal l u₀)) ^ h =
            (block 1 (slotVal l u₀)) ^ 1 * (block 2 (slotVal l u₀)) ^ 2 *
            (block 3 (slotVal l u₀)) ^ 3 * (block 4 (slotVal l u₀)) ^ 4 *
            (block 5 (slotVal l u₀)) ^ 5 * (block 6 (slotVal l u₀)) ^ 6 := by
          have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
          rw [hset]
          simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
            or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
          ring
        calc _ ≤ (block 1 (slotVal l u₀)) ^ 1 * (block 2 (slotVal l u₀)) ^ 2 *
              (block 3 (slotVal l u₀)) ^ 3 * (block 4 (slotVal l u₀)) ^ 4 *
              (block 5 (slotVal l u₀)) ^ 5 * (block 6 (slotVal l u₀)) ^ 6 *
              tailPart (slotVal l u₀) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3) hb4) hb5) hb6) ht
          _ = tailPart (slotVal l u₀) * ∏ h ∈ Finset.Icc 1 6, (block h (slotVal l u₀)) ^ h := by
              rw [hprod_eq]; ring
          _ = slotVal l u₀ := anatomy_mul_eq (by have := hdb.1; omega)
          _ ≤ Y := hdb.2.1
      have hsz_r : v (blockIdx l 1) ^ 1 * v (blockIdx l 2) ^ 2 * v (blockIdx l 3) ^ 3 *
          v (blockIdx l 4) ^ 4 * v (blockIdx l 5) ^ 5 * v (blockIdx l 6) ^ 6 *
          v (remIdx l) * v (wIdx l) ≤ (Y : ℝ) := by
        rw [mul_assoc _ (v (remIdx l)) (v (wIdx l)), hrw,
            hv_b 1 (by decide), hv_b 2 (by decide), hv_b 3 (by decide),
            hv_b 4 (by decide), hv_b 5 (by decide), hv_b 6 (by decide)]
        exact_mod_cast hsz_nat
      have hsz_nn : 0 ≤ v (blockIdx l 1) ^ 1 * v (blockIdx l 2) ^ 2 * v (blockIdx l 3) ^ 3 *
          v (blockIdx l 4) ^ 4 * v (blockIdx l 5) ^ 5 * v (blockIdx l 6) ^ 6 *
          v (remIdx l) * v (wIdx l) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (pow_nonneg (hv_pos _).le _) (pow_nonneg (hv_pos _).le _))
          (pow_nonneg (hv_pos _).le _)) (pow_nonneg (hv_pos _).le _))
          (pow_nonneg (hv_pos _).le _)) (pow_nonneg (hv_pos _).le _))
          (hv_pos _).le) (hv_pos _).le
      rw [zpow60, zpow60]
      exact pow_le_pow_left₀ hsz_nn hsz_r 60
    · -- 4. tailRow
      apply lift1
      have hmk := eval_mkRow hv_pos [(remIdx l, 360), (wIdx l, -60)] 0
        (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl <;> (dsimp [remIdx, wIdx, numVars]; omega))
      refine ⟨hmk.1, ?_⟩
      rw [hmk.2]
      dsimp only [mkRow]
      simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow_zero]
      have h7 : 7 * expRem (cellExp c l) ≤ expTail (cellExp c l) := hdb.2.2.2.2.2.1
      have hle_w : v (remIdx l) ^ (6 : ℕ) ≤ v (wIdx l) := by
        rw [hv_r, hv_w]
        have hexp_le : 6 * expRem (cellExp c l) ≤ expTail (cellExp c l) - expRem (cellExp c l) := by omega
        have hpow_le : (2 ^ expRem (cellExp c l)) ^ 6 ≤ 2 ^ (expTail (cellExp c l) - expRem (cellExp c l)) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right (by decide) hexp_le
        exact_mod_cast hpow_le
      have h1 : (v (remIdx l) ^ (6 : ℕ)) * (v (wIdx l))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (hv_pos _)]
        exact hle_w
      have h60 := pow_le_one₀ (mul_nonneg (pow_nonneg (hv_pos _).le 6) (inv_nonneg.mpr (hv_pos _).le)) h1 (n := 60)
      have hlhs : (v (remIdx l)) ^ (360 : Int) * (v (wIdx l)) ^ (-60 : Int) =
          ((v (remIdx l) ^ (6 : ℕ)) * (v (wIdx l))⁻¹) ^ (60 : ℕ) := by
        rw [zpow360, zpow_neg60, mul_pow]
      rwa [hlhs]
    · -- 5, 6, 7. pRows (`p ∈ {2, 3, 5}`)
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with ⟨p, hp_in, rfl⟩
      exact hp_row p hp_in
  -- Pairwise injection bound `T.card ≤ #(slotNatSet T i) * #(slotNatSet T j)` (`i < j < 3`)
  have hpair_row : ∀ (i j : ℕ), i < j → j < 3 →
      RowHolds Y E_full v (mkRow [(dIdx, 60), (vIdx i, -60), (vIdx j, -60)] 0) := by
    intro i j hij hj3
    have hinj : (cellTriples Y c).card ≤
        (slotNatSet (cellTriples Y c) i).card * (slotNatSet (cellTriples Y c) j).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun u => (slotVal i u, slotVal j u)) ?_ ?_
      · intro u hu
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        obtain ⟨_, hu1_eq, hraw1, _, _, _⟩ := mem_cellTriples_props hu₁
        obtain ⟨_, hu2_eq, hraw2, _, _, _⟩ := mem_cellTriples_props hu₂
        simp only [dyadicShell, Finset.mem_filter] at hraw1 hraw2
        have habc1 : (unapplyPerm c.1 u₁).1 + (unapplyPerm c.1 u₁).2.1 = (unapplyPerm c.1 u₁).2.2 := hraw1.2.1.2.2.1
        have habc2 : (unapplyPerm c.1 u₂).1 + (unapplyPerm c.1 u₂).2.1 = (unapplyPerm c.1 u₂).2.2 := hraw2.2.1.2.2.1
        rw [hu1_eq, hu2_eq] at heq ⊢
        generalize unapplyPerm c.1 u₁ = r1 at habc1 heq ⊢
        generalize unapplyPerm c.1 u₂ = r2 at habc2 heq ⊢
        rcases r1 with ⟨a1, b1, c1⟩
        rcases r2 with ⟨a2, b2, c2⟩
        dsimp only at habc1 habc2
        have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
        rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hc_cases with hp | hp | hp | hp | hp | hp <;>
        (rw [hp] at heq ⊢;
         simp only [applyPerm, slotVal, Prod.mk.injEq] at heq ⊢;
         exact ⟨by omega, by omega, by omega⟩)
    have hcard_r : v dIdx * (v (vIdx i))⁻¹ * (v (vIdx j))⁻¹ ≤ K_slot ^ 2 * (Y : ℝ) ^ (2 * η) := by
      have hd_eq : v dIdx = ((cellTriples Y c).card : ℝ) := cellVec_dIdx hne'
      rw [hd_eq]
      have h1 : ((cellTriples Y c).card : ℝ) ≤
          (K_slot * (Y : ℝ) ^ η * v (vIdx i)) * (K_slot * (Y : ℝ) ^ η * v (vIdx j)) :=
        (by exact_mod_cast hinj : ((cellTriples Y c).card : ℝ) ≤ _).trans
          (mul_le_mul (hslot_card i (by omega)) (hslot_card j hj3)
            (Nat.cast_nonneg _) (mul_nonneg (by positivity) (hv_pos _).le))
      have hrpow2 : (Y : ℝ) ^ η * (Y : ℝ) ^ η = (Y : ℝ) ^ (2 * η) := by
        rw [← Real.rpow_add hY_pos]; ring_nf
      calc ((cellTriples Y c).card : ℝ) * (v (vIdx i))⁻¹ * (v (vIdx j))⁻¹
          ≤ ((K_slot * (Y : ℝ) ^ η * v (vIdx i)) * (K_slot * (Y : ℝ) ^ η * v (vIdx j))) *
              (v (vIdx i))⁻¹ * (v (vIdx j))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (hv_pos _).le))
              (inv_nonneg.mpr (hv_pos _).le)
        _ = K_slot ^ 2 * ((Y : ℝ) ^ η * (Y : ℝ) ^ η) *
              (v (vIdx i) * (v (vIdx i))⁻¹) * (v (vIdx j) * (v (vIdx j))⁻¹) := by ring
        _ = K_slot ^ 2 * (Y : ℝ) ^ (2 * η) := by
            rw [hrpow2, mul_inv_cancel₀ (hv_pos _).ne', mul_inv_cancel₀ (hv_pos _).ne']
            ring
    have hmk := eval_mkRow hv_pos [(dIdx, 60), (vIdx i, -60), (vIdx j, -60)] 0
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> (dsimp [dIdx, vIdx, numVars]; omega))
    refine ⟨hmk.1, ?_⟩
    rw [hmk.2]
    dsimp only [mkRow]
    simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow_zero]
    have hlhs : (v dIdx) ^ (60 : Int) * ((v (vIdx i)) ^ (-60 : Int) * (v (vIdx j)) ^ (-60 : Int)) =
        (v dIdx * (v (vIdx i))⁻¹ * (v (vIdx j))⁻¹) ^ (60 : ℕ) := by
      rw [zpow60, zpow_neg60, zpow_neg60]; ring
    rw [hlhs]
    have hnn : 0 ≤ v dIdx * (v (vIdx i))⁻¹ * (v (vIdx j))⁻¹ :=
      mul_nonneg (mul_nonneg (hv_pos _).le (inv_nonneg.mpr (hv_pos _).le)) (inv_nonneg.mpr (hv_pos _).le)
    calc (v dIdx * (v (vIdx i))⁻¹ * (v (vIdx j))⁻¹) ^ (60 : ℕ)
        ≤ (K_slot ^ 2 * (Y : ℝ) ^ (2 * η)) ^ (60 : ℕ) := pow_le_pow_left₀ hnn hcard_r 60
      _ = (K_slot ^ 2) ^ 60 * ((Y : ℝ) ^ (2 * η)) ^ (60 : ℕ) := mul_pow _ _ 60
      _ = (K_slot ^ 2) ^ 60 * (Y : ℝ) ^ (120 * η) := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ (2 * η)) 60, ← Real.rpow_mul hY_pos.le]
          congr 2; ring
      _ ≤ K_base * (Y : ℝ) ^ (480 * η) := by
          apply mul_le_mul
          · have h2_le_8 : K_slot ^ 2 ≤ K_l442 := by
              dsimp [K_l442]; exact pow_le_pow_right₀ hK_slot1 (by omega)
            exact pow_le_pow_left₀ (by positivity) (h2_le_8.trans (le_max_right K_p K_l442)) 60
          · exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
          · positivity
          · positivity
  -- L442 rows (`(i, j, k) ∈ {(0,1,2), (0,2,1), (1,2,0)}`)
  have hl442_row : ∀ (i j k : ℕ),
      ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 2 ∧ k = 0)) →
      RowHolds Y E_full v
        (mkRow [(dIdx, 240), (fIdx i, 60), (fIdx j, 60), (vIdx i, -180), (vIdx j, -180), (vIdx k, -120)] 0) := by
    intro i j k hijk
    have hi3 : i < 3 := by rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have hj3 : j < 3 := by rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have hk3 : k < 3 := by rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have hT_pow4 : (cellTriples Y c).card ^ 4 ≤
        (slotIntSet (cellTriples Y c) k).card ^ 2 *
        Finset.addEnergy (slotIntSet (cellTriples Y c) i) (slotIntSet (cellTriples Y c) i) *
        Finset.addEnergy (slotIntSet (cellTriples Y c) j) (slotIntSet (cellTriples Y c) j) := by
      have hraw_abc : ∀ t ∈ rawCell Y c, t.1 + t.2.1 = t.2.2 := by
        intro t ht
        have hs := (Finset.mem_filter.mp ht).1
        simp only [dyadicShell, Finset.mem_filter] at hs
        exact hs.2.1.2.2.1
      have habc4 := card_abc_pow_four_le (rawCell Y c) hraw_abc
      set A_raw := (rawCell Y c).image (fun t => (t.1 : ℤ))
      set B_raw := (rawCell Y c).image (fun t => (t.2.1 : ℤ))
      set C_raw := (rawCell Y c).image (fun t => (t.2.2 : ℤ))
      change (rawCell Y c).card ^ 4 ≤ C_raw.card ^ 2 * Finset.addEnergy A_raw A_raw * Finset.addEnergy B_raw B_raw ∧
             (rawCell Y c).card ^ 4 ≤ B_raw.card ^ 2 * Finset.addEnergy A_raw A_raw * Finset.addEnergy C_raw C_raw ∧
             (rawCell Y c).card ^ 4 ≤ A_raw.card ^ 2 * Finset.addEnergy B_raw B_raw * Finset.addEnergy C_raw C_raw at habc4
      rcases habc4 with ⟨hab1, hab2, hab3⟩
      have hcomp : ∀ l : ℕ, slotIntSet (cellTriples Y c) l =
          (rawCell Y c).image (fun t => (slotVal l (applyPerm c.1 t) : ℤ)) := by
        intro l
        unfold slotIntSet slotNatSet cellTriples
        rw [Finset.image_image, Finset.image_image]
        rfl
      have hcomm1 : C_raw.card ^ 2 * Finset.addEnergy B_raw B_raw * Finset.addEnergy A_raw A_raw =
          C_raw.card ^ 2 * Finset.addEnergy A_raw A_raw * Finset.addEnergy B_raw B_raw :=
        Nat.mul_right_comm _ _ _
      have hcomm2 : B_raw.card ^ 2 * Finset.addEnergy C_raw C_raw * Finset.addEnergy A_raw A_raw =
          B_raw.card ^ 2 * Finset.addEnergy A_raw A_raw * Finset.addEnergy C_raw C_raw :=
        Nat.mul_right_comm _ _ _
      have hcomm3 : A_raw.card ^ 2 * Finset.addEnergy C_raw C_raw * Finset.addEnergy B_raw B_raw =
          A_raw.card ^ 2 * Finset.addEnergy B_raw B_raw * Finset.addEnergy C_raw C_raw :=
        Nat.mul_right_comm _ _ _
      rw [card_cellTriples_eq Y hc]
      rcases hc_cases with hp | hp | hp | hp | hp | hp
      · have hs0 : slotIntSet (cellTriples Y c) 0 = A_raw := by rw [hcomp, hp]; rfl
        have hs1 : slotIntSet (cellTriples Y c) 1 = B_raw := by rw [hcomp, hp]; rfl
        have hs2 : slotIntSet (cellTriples Y c) 2 = C_raw := by rw [hcomp, hp]; rfl
        rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [hs0, hs1, hs2]; linarith [hab1, hab2, hab3, hcomm1, hcomm2, hcomm3])
      · have hs0 : slotIntSet (cellTriples Y c) 0 = A_raw := by rw [hcomp, hp]; rfl
        have hs1 : slotIntSet (cellTriples Y c) 1 = C_raw := by rw [hcomp, hp]; rfl
        have hs2 : slotIntSet (cellTriples Y c) 2 = B_raw := by rw [hcomp, hp]; rfl
        rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [hs0, hs1, hs2]; linarith [hab1, hab2, hab3, hcomm1, hcomm2, hcomm3])
      · have hs0 : slotIntSet (cellTriples Y c) 0 = B_raw := by rw [hcomp, hp]; rfl
        have hs1 : slotIntSet (cellTriples Y c) 1 = A_raw := by rw [hcomp, hp]; rfl
        have hs2 : slotIntSet (cellTriples Y c) 2 = C_raw := by rw [hcomp, hp]; rfl
        rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [hs0, hs1, hs2]; linarith [hab1, hab2, hab3, hcomm1, hcomm2, hcomm3])
      · have hs0 : slotIntSet (cellTriples Y c) 0 = B_raw := by rw [hcomp, hp]; rfl
        have hs1 : slotIntSet (cellTriples Y c) 1 = C_raw := by rw [hcomp, hp]; rfl
        have hs2 : slotIntSet (cellTriples Y c) 2 = A_raw := by rw [hcomp, hp]; rfl
        rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [hs0, hs1, hs2]; linarith [hab1, hab2, hab3, hcomm1, hcomm2, hcomm3])
      · have hs0 : slotIntSet (cellTriples Y c) 0 = C_raw := by rw [hcomp, hp]; rfl
        have hs1 : slotIntSet (cellTriples Y c) 1 = A_raw := by rw [hcomp, hp]; rfl
        have hs2 : slotIntSet (cellTriples Y c) 2 = B_raw := by rw [hcomp, hp]; rfl
        rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [hs0, hs1, hs2]; linarith [hab1, hab2, hab3, hcomm1, hcomm2, hcomm3])
      · have hs0 : slotIntSet (cellTriples Y c) 0 = C_raw := by rw [hcomp, hp]; rfl
        have hs1 : slotIntSet (cellTriples Y c) 1 = B_raw := by rw [hcomp, hp]; rfl
        have hs2 : slotIntSet (cellTriples Y c) 2 = A_raw := by rw [hcomp, hp]; rfl
        rcases hijk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [hs0, hs1, hs2]; linarith [hab1, hab2, hab3, hcomm1, hcomm2, hcomm3])
    -- Upper bound `v (fIdx l) * E_l ≤ K_slot^3 * Y^(3*η) * v_l^3`
    have hf_upper : ∀ l < 3,
        v (fIdx l) * (Finset.addEnergy (slotIntSet (cellTriples Y c) l) (slotIntSet (cellTriples Y c) l) : ℝ) ≤
          K_slot ^ 3 * (Y : ℝ) ^ (3 * η) * (v (vIdx l)) ^ (3 : ℕ) := by
      intro l hl_lt
      let S_int := slotIntSet (cellTriples Y c) l
      have hSint_card : S_int.card = (slotNatSet (cellTriples Y c) l).card :=
        Finset.card_image_of_injective _ Nat.cast_injective
      have hSint_ne : S_int.Nonempty :=
        ⟨(slotVal l u₀ : ℤ), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu₀)⟩
      have hE_pos : (0 : ℝ) < (Finset.addEnergy S_int S_int : ℝ) := by
        exact Nat.cast_pos.mpr (addEnergy_pos_of_nonempty hSint_ne)
      have hE_cubed : (Finset.addEnergy S_int S_int : ℝ) ≤ K_slot ^ 3 * (Y : ℝ) ^ (3 * η) * (v (vIdx l)) ^ (3 : ℕ) := by
        have h1 : (Finset.addEnergy S_int S_int : ℝ) ≤ ((slotNatSet (cellTriples Y c) l).card : ℝ) ^ (3 : ℕ) := by
          rw [← hSint_card]; exact_mod_cast addEnergy_le_card_cubed S_int
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hslot_card l hl_lt) 3
        have hrpow3 : ((Y : ℝ) ^ η) ^ (3 : ℕ) = (Y : ℝ) ^ (3 * η) := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ η) 3, ← Real.rpow_mul hY_pos.le]
          congr 1; ring
        calc (Finset.addEnergy S_int S_int : ℝ)
            ≤ (K_slot * (Y : ℝ) ^ η * v (vIdx l)) ^ (3 : ℕ) := h1.trans h2
          _ = K_slot ^ 3 * ((Y : ℝ) ^ η) ^ (3 : ℕ) * (v (vIdx l)) ^ (3 : ℕ) := by ring
          _ = K_slot ^ 3 * (Y : ℝ) ^ (3 * η) * (v (vIdx l)) ^ (3 : ℕ) := by rw [hrpow3]
      have hK3_ge1 : 1 ≤ K_slot ^ 3 * (Y : ℝ) ^ (3 * η) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK_slot1) (Real.one_le_rpow hY1 (by positivity))
      dsimp only [v]
      rw [cellVec_fIdx Y c hl_lt]
      change max 1 ((v (vIdx l)) ^ 3 / (Finset.addEnergy S_int S_int : ℝ)) *
          (Finset.addEnergy S_int S_int : ℝ) ≤ _
      rw [max_mul_of_nonneg _ _ hE_pos.le, one_mul, div_mul_cancel₀ _ hE_pos.ne']
      exact max_le hE_cubed (by nlinarith [pow_pos (hv_pos (vIdx l)) 3])
    -- Combine `hT_pow4`, `hf_upper i`, `hf_upper j`, and `hslot_card k`
    let Ei : ℝ := (Finset.addEnergy (slotIntSet (cellTriples Y c) i) (slotIntSet (cellTriples Y c) i) : ℝ)
    let Ej : ℝ := (Finset.addEnergy (slotIntSet (cellTriples Y c) j) (slotIntSet (cellTriples Y c) j) : ℝ)
    have hEi_pos : 0 < Ei := by
      dsimp only [Ei]
      exact Nat.cast_pos.mpr (addEnergy_pos_of_nonempty
        ⟨(slotVal i u₀ : ℤ), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu₀)⟩)
    have hEj_pos : 0 < Ej := by
      dsimp only [Ej]
      exact Nat.cast_pos.mpr (addEnergy_pos_of_nonempty
        ⟨(slotVal j u₀ : ℤ), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu₀)⟩)
    have hSk_card : ((slotIntSet (cellTriples Y c) k).card : ℝ) ≤ K_slot * (Y : ℝ) ^ η * v (vIdx k) := by
      unfold slotIntSet
      rw [Finset.card_image_of_injective _ Nat.cast_injective]
      exact hslot_card k hk3
    have hbase4 : (v dIdx) ^ (4 : ℕ) * v (fIdx i) * v (fIdx j) *
        ((v (vIdx i)) ^ (3 : ℕ))⁻¹ * ((v (vIdx j)) ^ (3 : ℕ))⁻¹ * ((v (vIdx k)) ^ (2 : ℕ))⁻¹ ≤
        K_l442 * (Y : ℝ) ^ (8 * η) := by
      have hd_eq : v dIdx = ((cellTriples Y c).card : ℝ) := cellVec_dIdx hne'
      have hT_r : (v dIdx) ^ (4 : ℕ) ≤ ((slotIntSet (cellTriples Y c) k).card : ℝ) ^ (2 : ℕ) * Ei * Ej := by
        rw [hd_eq]; dsimp only [Ei, Ej]; exact_mod_cast hT_pow4
      have hmul_E : (v dIdx) ^ (4 : ℕ) * (v (fIdx i) * Ei) * (v (fIdx j) * Ej) ≤
          ((K_slot * (Y : ℝ) ^ η * v (vIdx k)) ^ (2 : ℕ) * Ei * Ej) *
          (K_slot ^ 3 * (Y : ℝ) ^ (3 * η) * (v (vIdx i)) ^ (3 : ℕ)) *
          (K_slot ^ 3 * (Y : ℝ) ^ (3 * η) * (v (vIdx j)) ^ (3 : ℕ)) := by
        have hT_r2 : (v dIdx) ^ (4 : ℕ) ≤ (K_slot * (Y : ℝ) ^ η * v (vIdx k)) ^ (2 : ℕ) * Ei * Ej :=
          hT_r.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSk_card 2) hEi_pos.le) hEj_pos.le)
        exact mul_le_mul
          (mul_le_mul hT_r2 (hf_upper i hi3) (mul_nonneg (hv_pos _).le hEi_pos.le)
            (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (hv_pos _).le) 2) hEi_pos.le) hEj_pos.le))
          (hf_upper j hj3) (mul_nonneg (hv_pos _).le hEj_pos.le)
          (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (hv_pos _).le) 2) hEi_pos.le) hEj_pos.le)
            (mul_nonneg (by positivity) (pow_nonneg (hv_pos _).le 3)))
      have hrpow8 : ((Y : ℝ) ^ η) ^ (2 : ℕ) * (Y : ℝ) ^ (3 * η) * (Y : ℝ) ^ (3 * η) = (Y : ℝ) ^ (8 * η) := by
        rw [← Real.rpow_natCast ((Y : ℝ) ^ η) 2, ← Real.rpow_mul hY_pos.le,
            ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
        congr 1; ring
      have hcancel_E : (v dIdx) ^ (4 : ℕ) * v (fIdx i) * v (fIdx j) ≤
          K_l442 * (Y : ℝ) ^ (8 * η) * (v (vIdx i)) ^ (3 : ℕ) * (v (vIdx j)) ^ (3 : ℕ) * (v (vIdx k)) ^ (2 : ℕ) := by
        apply le_of_mul_le_mul_right _ (mul_pos hEi_pos hEj_pos)
        calc ((v dIdx) ^ (4 : ℕ) * v (fIdx i) * v (fIdx j)) * (Ei * Ej)
            = (v dIdx) ^ (4 : ℕ) * (v (fIdx i) * Ei) * (v (fIdx j) * Ej) := by ring
          _ ≤ ((K_slot * (Y : ℝ) ^ η * v (vIdx k)) ^ (2 : ℕ) * Ei * Ej) *
              (K_slot ^ 3 * (Y : ℝ) ^ (3 * η) * (v (vIdx i)) ^ (3 : ℕ)) *
              (K_slot ^ 3 * (Y : ℝ) ^ (3 * η) * (v (vIdx j)) ^ (3 : ℕ)) := hmul_E
          _ = K_l442 * (((Y : ℝ) ^ η) ^ (2 : ℕ) * (Y : ℝ) ^ (3 * η) * (Y : ℝ) ^ (3 * η)) *
              (v (vIdx i)) ^ (3 : ℕ) * (v (vIdx j)) ^ (3 : ℕ) * (v (vIdx k)) ^ (2 : ℕ) * (Ei * Ej) := by
              dsimp [K_l442]; ring
          _ = (K_l442 * (Y : ℝ) ^ (8 * η) * (v (vIdx i)) ^ (3 : ℕ) * (v (vIdx j)) ^ (3 : ℕ) * (v (vIdx k)) ^ (2 : ℕ)) *
              (Ei * Ej) := by rw [hrpow8]
      calc (v dIdx) ^ (4 : ℕ) * v (fIdx i) * v (fIdx j) *
              ((v (vIdx i)) ^ (3 : ℕ))⁻¹ * ((v (vIdx j)) ^ (3 : ℕ))⁻¹ * ((v (vIdx k)) ^ (2 : ℕ))⁻¹
          ≤ (K_l442 * (Y : ℝ) ^ (8 * η) * (v (vIdx i)) ^ (3 : ℕ) * (v (vIdx j)) ^ (3 : ℕ) * (v (vIdx k)) ^ (2 : ℕ)) *
              ((v (vIdx i)) ^ (3 : ℕ))⁻¹ * ((v (vIdx j)) ^ (3 : ℕ))⁻¹ * ((v (vIdx k)) ^ (2 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcancel_E (inv_nonneg.mpr (pow_nonneg (hv_pos _).le 3)))
                (inv_nonneg.mpr (pow_nonneg (hv_pos _).le 3)))
              (inv_nonneg.mpr (pow_nonneg (hv_pos _).le 2))
        _ = K_l442 * (Y : ℝ) ^ (8 * η) *
              ((v (vIdx i)) ^ (3 : ℕ) * ((v (vIdx i)) ^ (3 : ℕ))⁻¹) *
              ((v (vIdx j)) ^ (3 : ℕ) * ((v (vIdx j)) ^ (3 : ℕ))⁻¹) *
              ((v (vIdx k)) ^ (2 : ℕ) * ((v (vIdx k)) ^ (2 : ℕ))⁻¹) := by ring
        _ = K_l442 * (Y : ℝ) ^ (8 * η) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ (hv_pos _).ne'),
                mul_inv_cancel₀ (pow_ne_zero _ (hv_pos _).ne'),
                mul_inv_cancel₀ (pow_ne_zero _ (hv_pos _).ne')]
            ring
    have hmk := eval_mkRow hv_pos
      [(dIdx, 240), (fIdx i, 60), (fIdx j, 60), (vIdx i, -180), (vIdx j, -180), (vIdx k, -120)] 0
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [dIdx, fIdx, vIdx, numVars]; omega))
    refine ⟨hmk.1, ?_⟩
    rw [hmk.2]
    dsimp only [mkRow]
    simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow_zero]
    have hlhs60 : (v dIdx) ^ (240 : Int) * ((v (fIdx i)) ^ (60 : Int) * ((v (fIdx j)) ^ (60 : Int) *
        ((v (vIdx i)) ^ (-180 : Int) * ((v (vIdx j)) ^ (-180 : Int) * (v (vIdx k)) ^ (-120 : Int))))) =
        ((v dIdx) ^ (4 : ℕ) * v (fIdx i) * v (fIdx j) *
         ((v (vIdx i)) ^ (3 : ℕ))⁻¹ * ((v (vIdx j)) ^ (3 : ℕ))⁻¹ * ((v (vIdx k)) ^ (2 : ℕ))⁻¹) ^ (60 : ℕ) := by
      rw [zpow240, zpow60, zpow60, zpow_neg180, zpow_neg180, zpow_neg120]; ring
    rw [hlhs60]
    have hnn4 : 0 ≤ (v dIdx) ^ (4 : ℕ) * v (fIdx i) * v (fIdx j) *
         ((v (vIdx i)) ^ (3 : ℕ))⁻¹ * ((v (vIdx j)) ^ (3 : ℕ))⁻¹ * ((v (vIdx k)) ^ (2 : ℕ))⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (hv_pos _).le 4) (hv_pos _).le) (hv_pos _).le)
        (inv_nonneg.mpr (pow_nonneg (hv_pos _).le 3)))
        (inv_nonneg.mpr (pow_nonneg (hv_pos _).le 3)))
        (inv_nonneg.mpr (pow_nonneg (hv_pos _).le 2))
    calc _ ≤ (K_l442 * (Y : ℝ) ^ (8 * η)) ^ (60 : ℕ) := pow_le_pow_left₀ hnn4 hbase4 60
      _ = K_l442 ^ 60 * ((Y : ℝ) ^ (8 * η)) ^ (60 : ℕ) := mul_pow _ _ 60
      _ = K_l442 ^ 60 * (Y : ℝ) ^ (480 * η) := by
          rw [← Real.rpow_natCast ((Y : ℝ) ^ (8 * η)) 60, ← Real.rpow_mul hY_pos.le]
          congr 2; ring
      _ ≤ K_base * (Y : ℝ) ^ (480 * η) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (le_max_right K_p K_l442) 60) (by positivity)
  -- S3 symmetry rows (`v₁ ≤ v₂` and `v₀ ≤ v₁`)
  have hsym_row : ∀ (i j : ℕ), i < 3 → j < 3 → expRad (cellExp c i) ≤ expRad (cellExp c j) →
      RowHolds Y E_full v (mkRow [(vIdx i, 60), (vIdx j, -60)] 0) := by
    intro i j hi hj hle_exp
    apply lift1
    have hmk := eval_mkRow hv_pos [(vIdx i, 60), (vIdx j, -60)] 0
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> (dsimp [vIdx, numVars]; omega))
    refine ⟨hmk.1, ?_⟩
    rw [hmk.2]
    dsimp only [mkRow]
    simp only [List.foldr_cons, List.foldr_nil, mul_one, zpow_zero]
    have hvi_le : v (vIdx i) ≤ v (vIdx j) := by
      dsimp only [v]
      rw [cellVec_vIdx Y c hi, cellVec_vIdx Y c hj]
      exact_mod_cast Nat.pow_le_pow_right (by decide) hle_exp
    have h1 : v (vIdx i) * (v (vIdx j))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hv_pos _)]
      exact hvi_le
    have h60 := pow_le_one₀ (mul_nonneg (hv_pos _).le (inv_nonneg.mpr (hv_pos _).le)) h1 (n := 60)
    have hlhs : (v (vIdx i)) ^ (60 : Int) * (v (vIdx j)) ^ (-60 : Int) =
        (v (vIdx i) * (v (vIdx j))⁻¹) ^ (60 : ℕ) := by
      rw [zpow60, zpow_neg60, mul_pow]
    rwa [hlhs]
  -- Final dispatch over all 30 elements of `baseRows60`
  intro r hr_in
  unfold baseRows60 at hr_in
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr_in
  rcases hr_in with ((((rfl | hr_l0) | hr_l1) | hr_l2) | hr_tail8)
  · exact hr0
  · exact hletter 0 (by decide) r hr_l0
  · exact hletter 1 (by decide) r hr_l1
  · exact hletter 2 (by decide) r hr_l2
  · rcases hr_tail8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpair_row 0 1 (by decide) (by decide)
    · exact hpair_row 0 2 (by decide) (by decide)
    · exact hpair_row 1 2 (by decide) (by decide)
    · exact hl442_row 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hl442_row 0 2 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact hl442_row 1 2 0 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · exact hsym_row 1 2 (by decide) (by decide) hsort12
    · exact hsym_row 0 1 (by decide) (by decide) hsort01

end AbcElem916
