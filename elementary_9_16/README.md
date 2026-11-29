# Standalone Elementary $9/16$ Package (`elementary_9_16/`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24660984.svg)](https://doi.org/10.5281/zenodo.24660984)

Self-contained manuscript, **end-to-end Lean 4 (`v4.35.0` / Mathlib) formalization**, minimal 3-disjunction exact rational dual proof certificate, independently verified ablation suite, Python 3 standard-library zero-float verifier, and empirical integer lemma audit for the purely elementary $9/16$ bound on the $abc$ exceptional set:

$$
N_\lambda(X) \le N_1(X) \ll_\varepsilon X^{9/16 + \varepsilon} \qquad (0 < \lambda \le 1,\; 9/16 = 0.5625).
$$

**Preprint (Zenodo):** Bradley Arthur Taylor, *An Elementary $9/16$ Bound for the Exceptional Set in the $abc$ Conjecture* (November 29, 2026), [DOI: 10.5281/zenodo.24660984](https://doi.org/10.5281/zenodo.24660984) ([local PDF](paper/main.pdf)).

At $\lambda = 1$, this improves R. Zhang's $7/12$ bound by $1/48 \approx 0.02083$; for fixed $\lambda < 1$, it improves the $3/5$ bound of Bernert, Browning, Lichtman, and Teräväinen by $3/80 = 0.0375$ while holding uniformly up to $\lambda = 1$.

For the companion two-tier study across imbalanced triples $a \le c^\alpha$ and the determinant-method $4224/7637 \approx 0.55310$ bound, see the parent repository (`../paper/main.pdf`, [DOI: 10.5281/zenodo.24449077](https://doi.org/10.5281/zenodo.24449077)).

## Minimal 3-Disjunction Elementary Core & Verified Irredundancy

Compared with Tier 1 of the full two-parameter $(\alpha,\lambda)$ sweep (`../certificates/elem_unres_alpha1_lam1.json`), this standalone $9/16$ package **completely removes** six auxiliary mechanisms as well as redundant geometry-of-numbers (`GoN`) splits (which follow directly from `stCL` at degree $k = 1$, Remark 1):
- **Disabled / eliminated:** `GoN` (subsumed by $k=1$ `stCL`), Hua's Weyl-sum lemma (`Hua`), 1-/2-block and 3-block modular character-sum collisions (`modcoll`, `modcoll3`), Coppersmith's bivariate polynomial-lattice rule (`cop_elem`), standalone prime collisions (`coll_p`), and self-thinned cofactor strips (`st_qcoll`).
- **Retained minimal elementary core ($d_0 = 6$):**
  1. `L442` — finite-set Cauchy–Schwarz prime-saving additive energy and asymmetric $(4,4,2)$ bound (proved purely combinatorially with zero Fourier/circle integrals, Proposition 2.3);
  2. `stCL` — 2-branch self-thinning 2D congruence-lattice disjunction (Theorem 3.3);
  3. `diffCL` — 2-/3-branch self-thinning 2D difference-lattice disjunction (Theorem 3.4);
  4. `qcoll` — 3-branch unthinned cofactor-divisor collision disjunction using only 1D progressions and axis-aligned 2D boxes (Theorem 3.5).

Every retained ingredient is strictly irredundant for $9/16$, and every row of the ablation table is independently machine-verified by `src/verify_9_16.py` against `certificates/elem_9_16_ablations.json`:

| Ablation on Minimal $d_0=6$ Core | Certified Bound | Decimal | Loss vs. $9/16$ | Independent Verification (`verify_9_16.py`) |
| :--- | ---: | ---: | ---: | :--- |
| **Full 3-disjunction core (`elem_9_16_pruned.json`)** | **`= 9/16`** | **`0.562500`** | **`0`** | Dual tree (`8,569` leaves) + primal |
| Drop `diffCL` | `= 31/55` | `0.563636` | `+1/880` | Dual tree (`5,226` leaves) + primal |
| Drop `qcoll` | `= 4/7` | `0.571429` | `+1/112` | Dual tree (`2,168` leaves) + primal |
| Lower cutoff $d_0 = 6 \to d_0 = 5$ | `= 4/7` | `0.571429` | `+1/112` | Dual tree (`2,809` leaves) + primal |
| Drop `stCL` | `>= 7/12` | `>= 0.583333` | `>= +1/48` | Exhaustive zero-tail primal `(1/6, 1/6)^3` |
| Drop `L442` | `= 3/5` | `0.600000` | `+3/80` | Dual tree (`5,810` leaves) + primal |

## Certificate Summary (`certificates/elem_9_16_pruned.json`)

- **Schema:** `abc-elementary-9-16-v1` ($d_0 = 6$, $31$ variables, $30$ base rows, $(\alpha,\lambda) = (1,1)$, $S_3$ symmetry)
- **Certified bound:** $D \le 9/16$ (`max_dual_rhs = 9/16`)
- **Tree size:** `7,433` internal branch nodes (`6,298` `cl`, `631` `diffcl`, `504` `qcoll` [`291` `ap`, `213` `ac`]; **zero `gon`**), `8,569` dual leaves, `0` Farkas leaves, max depth `61`, max dual leaf $\ell^1$ norm `827/159` ($\approx 5.2013$)
- **Sharpness witnesses attaining $9/16$ (all verified by `verify_9_16.py`):**
  - Zero-tail witnesses ($S_3$-symmetric): $(a_1, a_5) = (1/16, 3/16),\; (b_2, b_3) = (3/16, 3/16),\; (c_1, c_4) = (3/16, 3/16)$ and $(a_1, a_5) = (1/16, 3/16),\; (b_1, b_4) = (c_1, c_4) = (3/16, 3/16)$
  - Archimedean-shell witness ($\sigma_b = \sigma_c = 1$, $b_V \le c_V$): $(a_1, a_4) = (c_1, c_4) = (3/16, 3/16),\; (b_1, b_5) = (1/16, 3/16),\; W_c = 1/16$

## End-to-End Lean 4 Formalization (`lean/`)

Theorem 1.1 is proved unconditionally end-to-end in Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) starting from literal arithmetic definitions (`rad (n : ℕ) := ∏ p ∈ n.primeFactors, p`, `IsAbcTriple`, `exceptionalSet`, `N_lam`, `N_one`), with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**:

- `AbcElem916/Basic.lean` — Core `abc` definitions, inclusion `N_lam_le_N_one`, dyadic shell reduction `bound_N_one_of_bound_N_star` (Lemma 2.1), and uniform subpolynomial bounds `pow_omega_le_rpow`, `card_divisors_le_rpow`, and `card_fixed_rad_le_rpow` (Lemma 2.2).
- `AbcElem916/AdditiveEnergy.lean` — Purely combinatorial Cauchy–Schwarz proofs of `card_abc_pow_four_le` and `prime_saving_addEnergy` (`L442`, Proposition 2.3).
- `AbcElem916/Lattice2D.lean` — Chinese Remainder Theorem $k$-th root bound `card_coprime_pow_congr_le` (Lemma 3.1) and Lagrange–Gauss reduced-basis counting in sheared 2D lattices `sheared_lattice_dichotomy` and `card_prim_sheared_lattice_le` (Lemma 3.2).
- `AbcElem916/Anatomy.lean` — Exact prime-multiplicity block/tail decomposition at $d_0 = 6$, dyadic anatomy cell partition `N_star_eq_sum_cellTriples`, and base-inequality soundness `baseRows60_sound`.
- `AbcElem916/DisjunctionHelpers.lean`, `AbcElem916/SplitLattice.lean`, `AbcElem916/Disjunctions.lean` — Soundness of all three elementary disjunction families: `cl_sound` (Theorem 3.3), `diffcl_sound` (Theorem 3.4), `qcoll_sound` (Theorem 3.5, both `ap` and `ac`), and master dispatcher `splitBranches60_sound`.
- `AbcElem916/CertSpec.lean`, `AbcElem916/CertSoundness.lean`, `AbcElem916/Tree/Part00..62.lean`, `AbcElem916/Tree/Root.lean` — Cleared-integer dual certificate checker, pure kernel verification (`by decide`, zero `native_decide`) of all `8,569` dual leaves (`Tree.rootTree_valid`), and proof-tree sensitivity soundness `checkCertNode_sound` (Theorem 4.1).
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
(cd elementary_9_16/lean && lake env lean AxiomAudit.lean)
```
Prints `AxiomAudit PASSED: all 28 declarations depend strictly on [propext, Classical.choice, Quot.sound].`

### 1. Independently verify the 3-disjunction $9/16$ certificate and all 5 ablations (`~29 s` with `--self-test`, `~7 s` without; Python 3 stdlib only, zero floats)
```bash
python3 elementary_9_16/src/verify_9_16.py --self-test
```
Reconstructs all 30 base rows and all 3 retained disjunction families from scratch using `fractions.Fraction`, `math.gcd`, and `math.isqrt`, rejects `gon` and all pruned/Tier-2 rules, verifies all `8,569` dual leaves, checks all three $9/16$ sharpness witnesses, verifies `MANIFEST.sha256` and all 5 ablation certificates in `elem_9_16_ablations.json` (`16,013` ablation dual leaves + `7,414` ablation primal checks), and passes `7` positive controls plus `38/38` reason-checked adversarial corruption tests.

### 2. Run the empirical exact-integer lemma audit (zero Fourier integrals)
```bash
python3 elementary_9_16/src/audit_9_16_lemmas.py
```

### 3. Build the standalone LaTeX manuscript (containerized TeX Live)
```bash
make -C elementary_9_16/paper pdf
make -C elementary_9_16/paper clean
```

### 4. Regenerate the 3-disjunction certificate and ablation suite from scratch (optional)
```bash
python3 elementary_9_16/src/generate_9_16_pruned.py
```

## Citation

```bibtex
@misc{Taylor2026Elem916,
  author       = {Bradley Arthur Taylor},
  title        = {An elementary $9/16$ bound for the exceptional set in the $abc$ conjecture},
  year         = {2026},
  howpublished = {\url{https://doi.org/10.5281/zenodo.24660984}},
  doi          = {10.5281/zenodo.24660984},
  note         = {Preprint, November 2026}
}
```
