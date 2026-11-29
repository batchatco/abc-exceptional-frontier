import Lean
import AbcElem916

/-!
# Machine-Enforced Axiom Audit for `AbcElem916`

Verifies via `Lean.collectAxioms` that every headline theorem across all modules of `AbcElem916`
exists in the environment and depends **strictly** on Lean's three standard axioms
``[`propext, `Classical.choice, `Quot.sound]``, failing elaboration with an error if any
declaration introduces `sorryAx`, `Lean.ofReduceBool` / `native_decide`, or any custom axiom.

Run with:
```bash
lake env lean AxiomAudit.lean
```
-/

open Lean Elab Command

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def auditedDecls : List Name :=
  [ -- Module 1: CertSpec & Kernel-Verified 8,463-Leaf Proof Tree
    `AbcElem916.checkCertNode_branch2,
    `AbcElem916.checkCertNode_branch3,
    `AbcElem916.Tree.rootTree_valid,
    -- Module 2: Basic (Definitions, Dyadic Reduction, Subpolynomial Bounds)
    `AbcElem916.N_lam_le_N_one,
    `AbcElem916.N_one_le_two_mul_sum_N_star,
    `AbcElem916.bound_N_one_of_bound_N_star,
    `AbcElem916.pow_omega_le_rpow,
    `AbcElem916.card_divisors_le_rpow,
    `AbcElem916.card_fixed_rad_le_rpow,
    -- Module 3: AdditiveEnergy (Combinatorial L442)
    `AbcElem916.addEnergy_sq_le_mul,
    `AbcElem916.card_abc_pow_four_le,
    `AbcElem916.prime_saving_addEnergy,
    -- Module 4: Lattice2D (CRT Roots & Lagrange-Gauss Sheared Lattices)
    `AbcElem916.card_coprime_pow_congr_le,
    `AbcElem916.sheared_lattice_dichotomy,
    `AbcElem916.card_prim_sheared_lattice_le,
    -- Module 5: Anatomy (d₀ = 6 Block/Tail Factorization & Base-Row Soundness)
    `AbcElem916.rad_tailPart_pow_seven_le,
    `AbcElem916.anatomy_mul_eq,
    `AbcElem916.N_star_eq_sum_cellTriples,
    `AbcElem916.baseRows60_sound,
    -- Module 6: Disjunctions (GoN, stCL, diffCL, qcoll)
    `AbcElem916.gon_sound,
    `AbcElem916.cl_sound,
    `AbcElem916.diffcl_sound,
    `AbcElem916.qcoll_sound,
    `AbcElem916.splitBranches60_sound,
    -- Module 7: CertSoundness & MainTheorem
    `AbcElem916.checkDualLeaf_sound,
    `AbcElem916.checkCertNode_sound,
    `AbcElem916.abc_N_star_bound_9_16,
    `AbcElem916.abc_N_one_bound_9_16,
    `AbcElem916.abc_exceptional_set_9_16 ]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for decl in auditedDecls do
    if !env.contains decl then
      throwError "AxiomAudit: declaration '{decl}' not found in environment"
    let axioms := (← Lean.collectAxioms decl).toList
    let bad := axioms.filter fun ax => !allowedAxioms.contains ax
    if !bad.isEmpty then
      throwError "AxiomAudit: '{decl}' uses disallowed axioms: {bad}"
  IO.println s!"AxiomAudit PASSED: all {auditedDecls.length} declarations depend strictly on {allowedAxioms}."
