# Standalone Elementary $9/16$ Package (`elementary_9_16/`)

Self-contained manuscript, **end-to-end Lean 4 (`v4.35.0` / Mathlib) formalization**, pruned exact rational dual proof certificate, Python 3 standard-library zero-float verifier, and empirical integer lemma audit for the purely elementary $9/16$ bound on the $abc$ exceptional set:

$$
N_\lambda(X) \le N_1(X) \ll_\varepsilon X^{9/16 + \varepsilon} \qquad (0 < \lambda \le 1,\; 9/16 = 0.5625).
$$

At $\lambda = 1$, this improves R. Zhang's $7/12$ bound by $1/48 \approx 0.02083$; for fixed $\lambda < 1$, it improves the $3/5$ bound of Bernert, Browning, Lichtman, and Teräväinen by $3/80 = 0.0375$ while holding uniformly up to $\lambda = 1$.

For the companion two-tier study across imbalanced triples $a \le c^\alpha$ and the determinant-method $4224/7637 \approx 0.55310$ bound, see the parent repository (`../paper/main.pdf`, [DOI: 10.5281/zenodo.24449077](https://doi.org/10.5281/zenodo.24449077)).

## Why This Standalone Package Exists

Compared with Tier 1 of the full two-parameter $(\alpha,\lambda)$ sweep (`../certificates/elem_unres_alpha1_lam1.json`), this standalone $9/16$ package **completely removes** six auxiliary mechanisms:
- **Disabled:** Hua's Weyl-sum lemma (`Hua`), 1-/2-block and 3-block modular character-sum collisions (`modcoll`, `modcoll3`), Coppersmith's bivariate polynomial-lattice rule (`cop_elem`), standalone prime collisions (`coll_p`), and self-thinned cofactor strips (`st_qcoll`).
- **Retained minimal elementary core ($d_0 = 6$):**
  1. `L442` — finite-set Cauchy–Schwarz prime-saving additive energy and asymmetric $(4,4,2)$ bound (proved purely combinatorially with zero Fourier/circle integrals);
  2. `GoN` — 2-branch geometry-of-numbers linear lattice disjunction;
  3. `stCL` — 2-branch self-thinning 2D congruence-lattice disjunction;
  4. `diffCL` — 2-/3-branch self-thinning 2D difference-lattice disjunction;
  5. `qcoll` — 3-branch unthinned cofactor-divisor collision disjunction (using only 1D progressions and axis-aligned 2D boxes).

Every retained ingredient is strictly irredundant for $9/16$:

| Ablation on Pruned $d_0=6$ Core | Exact Optimum | Decimal | Degradation vs. $9/16$ |
| :--- | ---: | ---: | ---: |
| **Full 4-disjunction elementary core (`elem_9_16_pruned.json`)** | **$9/16$** | **`0.562500`** | **`0`** |
| Drop `diffCL` | $31/55$ | `0.563636` | `+1/880` |
| Drop `qcoll` | $56/99$ | `0.565657` | `+5/1584` |
| Drop `L442` | $4/7$ | `0.571429` | `+1/112` |
| Lower cutoff $d_0 = 6 \to d_0 = 5$ | $4/7$ | `0.571429` | `+1/112` |
| Drop `stCL` | $27/47$ | `0.574468` | `+9/752` |

## Certificate Summary (`certificates/elem_9_16_pruned.json`)

- **Schema:** `abc-elementary-9-16-v1` ($d_0 = 6$, $31$ variables, $30$ base rows, $(\alpha,\lambda) = (1,1)$, $S_3$ symmetry)
- **Certified bound:** $D \le 9/16$ (`max_dual_rhs = 9/16`)
- **Tree size:** `7,349` internal branch nodes (`4,847` `cl`, `1,389` `gon`, `627` `diffcl`, `486` `qcoll` [`277` `ap`, `209` `ac`]), `8,463` dual leaves, `0` Farkas leaves, max depth `59`, max dual leaf $\ell^1$ norm `815/159` ($\approx 5.1258$)
- **Canonical zero-tail primal witnesses attaining $9/16$:**
  - $(a_1, a_5) = (1/16, 3/16),\; (b_2, b_3) = (3/16, 3/16),\; (c_1, c_4) = (3/16, 3/16)$
  - $(a_1, a_5) = (1/16, 3/16),\; (b_1, b_4) = (c_1, c_4) = (3/16, 3/16)$

## End-to-End Lean 4 Formalization (`lean/`)

Theorem 1.1 is proved unconditionally end-to-end in Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) starting from literal arithmetic definitions (`rad (n : ℕ) := ∏ p ∈ n.primeFactors, p`, `IsAbcTriple`, `exceptionalSet`, `N_lam`, `N_one`), with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**:

- `AbcElem916/Basic.lean` — Core `abc` definitions, inclusion `N_lam_le_N_one`, dyadic shell reduction `bound_N_one_of_bound_N_star` (Lemma 2.1), and uniform subpolynomial bounds `pow_omega_le_rpow`, `card_divisors_le_rpow`, and `card_fixed_rad_le_rpow` (Lemma 2.2).
- `AbcElem916/AdditiveEnergy.lean` — Purely combinatorial Cauchy–Schwarz proofs of `card_abc_pow_four_le` and `prime_saving_addEnergy` (`L442`, Proposition 2.3).
- `AbcElem916/Lattice2D.lean` — Chinese Remainder Theorem $k$-th root bound `card_coprime_pow_congr_le` (Lemma 3.1) and Lagrange–Gauss reduced-basis counting in sheared 2D lattices `sheared_lattice_dichotomy` and `card_prim_sheared_lattice_le` (Lemma 3.2).
- `AbcElem916/Anatomy.lean` — Exact prime-multiplicity block/tail decomposition at $d_0 = 6$, dyadic anatomy cell partition `N_star_eq_sum_cellTriples`, and base-inequality soundness `baseRows60_sound`.
- `AbcElem916/DisjunctionHelpers.lean`, `AbcElem916/SplitLattice.lean`, `AbcElem916/Disjunctions.lean` — Soundness of all four elementary disjunction families: `gon_sound` (Proposition 2.4), `cl_sound` (Theorem 3.3), `diffcl_sound` (Theorem 3.4), `qcoll_sound` (Theorem 3.5, both `ap` and `ac`), and master dispatcher `splitBranches60_sound`.
- `AbcElem916/CertSpec.lean`, `AbcElem916/CertSoundness.lean`, `AbcElem916/Tree/Part00..59.lean`, `AbcElem916/Tree/Root.lean` — Cleared-integer dual certificate checker, pure kernel verification (`by decide`, zero `native_decide`) of all `8,463` dual leaves (`Tree.rootTree_valid`), and proof-tree sensitivity soundness `checkCertNode_sound` (Theorem 4.1).
- `AbcElem916/MainTheorem.lean` & `AxiomAudit.lean` — Proves `AbcElem916.abc_N_star_bound_9_16`, `AbcElem916.abc_N_one_bound_9_16`, and `AbcElem916.abc_exceptional_set_9_16`:
  ```lean
  theorem abc_N_one_bound_9_16 :
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (N_one X : ℝ) ≤ C * (X : ℝ) ^ ((9 : ℝ) / 16 + ε)

  theorem abc_exceptional_set_9_16 :
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ X : ℕ, 1 ≤ X →
          (N_lam lam X : ℝ) ≤ C * (X : ℝ) ^ ((9 : ℝ) / 16 + ε)
  ```

## Quick Verification & Build Commands

### 0. Build the Lean 4 proof and run the machine-checked axiom audit (`AxiomAudit.lean`)
```bash
python3 elementary_9_16/src/build_lean_limited.py
lake --dir=elementary_9_16/lean env lean elementary_9_16/lean/AxiomAudit.lean
```
Prints `AxiomAudit PASSED: all 29 declarations depend strictly on [propext, Classical.choice, Quot.sound].`

### 1. Independently verify the pruned $9/16$ certificate (`~5 s`, `~53 MiB` RAM, Python 3 stdlib only, zero floats)
```bash
python3 elementary_9_16/src/verify_9_16.py --self-test
```
Reconstructs all 30 base rows and all 4 retained disjunction families from scratch using `fractions.Fraction`, rejects all pruned/Tier-2 rules, verifies all `8,463` dual leaves, checks both zero-tail $9/16$ primal witnesses, verifies `MANIFEST.sha256` and `results/summary_9_16_pruned.json`, and passes `7` positive controls plus `33/33` reason-checked adversarial corruption tests.

### 2. Run the empirical exact-integer lemma audit (zero Fourier integrals)
```bash
python3 elementary_9_16/src/audit_9_16_lemmas.py
```

### 3. Build the standalone LaTeX manuscript (containerized TeX Live)
```bash
make -C elementary_9_16/paper pdf
make -C elementary_9_16/paper clean
```

### 4. Regenerate the pruned certificate and ablation summary from scratch (optional)
```bash
python3 elementary_9_16/src/generate_9_16_pruned.py
```
