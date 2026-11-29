#!/usr/bin/env python3
"""Generate the pruned purely-elementary 9/16 certificate and irredundancy ablation table.

Retains ONLY:
  - Fixed cutoff d0 = 6 at (alpha, lam) = (1, 1) with S3 symmetry (aV <= bV <= cV)
  - Discrete additive-energy base rows (L442)
  - Four elementary disjunction families:
      1. GoN    (2-branch geometry of numbers)
      2. stCL   (2-branch self-thinning congruence lattice)
      3. diffCL (2-/3-branch self-thinning difference lattice)
      4. qcoll  (3-branch cofactor-divisor collision, unthinned)

Disables Hua, modcoll, modcoll3, cop_elem, coll_p, st_qcoll, cbp1, and salb_f.
"""

from __future__ import annotations

from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Tuple

ELEM_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = ELEM_ROOT.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

from branch_and_certify import build_certificate_tree, solve_exact_optimum  # noqa: E402
from model_grouped import GroupedModel, ModelConfig  # noqa: E402

CERT_DIR = ELEM_ROOT / "certificates"
RES_DIR = ELEM_ROOT / "results"
CERT_FILENAME = "elem_9_16_pruned.json"
SCHEMA_NAME = "abc-elementary-9-16-v1"


def make_pruned_cfg(**overrides: Any) -> ModelConfig:
    kw: Dict[str, Any] = dict(
        d0=6,
        alpha=Q(1),
        lam=Q(1),
        tier="elem",
        symmetry="abc",
        exact_bc_shell=False,
        include_l442=True,
        include_cl=True,
        include_stcl=True,
        include_coll_p=False,
        include_diffcl=True,
        include_qcoll=True,
        include_st_qcoll=False,
        include_modcoll=False,
        include_modcoll3=False,
        include_hua=False,
        include_cop_elem=False,
        include_cbp1=False,
        include_salb_f=False,
    )
    kw.update(overrides)
    return ModelConfig(**kw)


def run_ablation_suite() -> List[Dict[str, Any]]:
    ablations: List[Tuple[str, str, ModelConfig]] = [
        ("drop_l442", "Drop discrete additive-energy base rows (L442)", make_pruned_cfg(include_l442=False)),
        ("drop_diffcl", "Drop difference congruence lattice (diffCL)", make_pruned_cfg(include_diffcl=False)),
        ("drop_qcoll", "Drop cofactor-divisor collision (qcoll)", make_pruned_cfg(include_qcoll=False)),
        ("cutoff_d0_5", "Lower prime-multiplicity cutoff from d0=6 to d0=5", make_pruned_cfg(d0=5)),
    ]
    rows: List[Dict[str, Any]] = []
    for key, desc, cfg in ablations:
        t0 = time.perf_counter()
        model = GroupedModel(cfg)
        val, x_clean, sstats = solve_exact_optimum(
            model, max_nodes=40000, strong_k=2, verbose=False
        )
        dt = time.perf_counter() - t0
        primal = {nm: str(v) for nm, v in zip(model.names, x_clean) if v != 0}
        row = {
            "key": key,
            "description": desc,
            "d0": cfg.d0,
            "symmetry": cfg.symmetry,
            "exact_bc_shell": cfg.exact_bc_shell,
            "optimum": str(val),
            "optimum_decimal": round(float(val), 6),
            "delta_vs_9_16": str(val - Q(9, 16)),
            "nodes_expanded": sstats["nodes_expanded"],
            "solve_sec": round(dt, 2),
            "primal": primal,
        }
        rows.append(row)
        print(
            f"[ablation] {key:22s} | opt={str(val):10s} ({float(val):.6f}) "
            f"| nodes={sstats['nodes_expanded']:5d} | {dt:5.2f}s",
            flush=True,
        )
    return rows


def main() -> None:
    cfg = make_pruned_cfg()
    model = GroupedModel(cfg)

    print("Solving exact optimum for pruned elementary 9/16 model...", flush=True)
    t0 = time.perf_counter()
    val, x_clean, sstats = solve_exact_optimum(
        model, max_nodes=55000, strong_k=2, verbose=False
    )
    t1 = time.perf_counter()
    if val != Q(9, 16):
        raise RuntimeError(f"Expected exact optimum 9/16, got {val}")

    print(f"Solved optimum = {val} in {t1 - t0:.2f}s ({sstats['nodes_expanded']} nodes). Building certificate tree...", flush=True)
    tree, cstats = build_certificate_tree(
        model,
        val,
        max_nodes=110000,
        strong_k=2,
        strong_max_depth=10,
        verbose=False,
    )
    t2 = time.perf_counter()

    primal = {nm: str(v) for nm, v in zip(model.names, x_clean) if v != 0}
    cert = {
        "schema": SCHEMA_NAME,
        "config": cfg.to_metadata(),
        "variables": model.names,
        "base_row_count": len(model.all_base_rows),
        "bound": str(val),
        "primal": primal,
        "tree": tree,
    }

    CERT_DIR.mkdir(parents=True, exist_ok=True)
    cert_path = CERT_DIR / CERT_FILENAME
    cert_path.write_text(json.dumps(cert, separators=(",", ":")) + "\n")

    digest = hashlib.sha256(cert_path.read_bytes()).hexdigest()
    (CERT_DIR / "MANIFEST.sha256").write_text(f"{digest}  {CERT_FILENAME}\n")

    print(
        f"Built {CERT_FILENAME}: bound={val}, branches={cstats['branches']}, "
        f"dual_leaves={cstats['dual_leaves']}, farkas_leaves={cstats['farkas_leaves']}, "
        f"max_depth={cstats['max_depth']}, split_types={cstats['split_types']} "
        f"(certify {t2 - t1:.2f}s, total {t2 - t0:.2f}s)",
        flush=True,
    )

    ablations = run_ablation_suite()

    RES_DIR.mkdir(parents=True, exist_ok=True)
    summary = {
        "schema": SCHEMA_NAME,
        "file": CERT_FILENAME,
        "sha256": digest,
        "d0": cfg.d0,
        "alpha": str(cfg.alpha),
        "lam": str(cfg.lam),
        "symmetry": cfg.symmetry,
        "exact_bc_shell": cfg.exact_bc_shell,
        "bound": str(val),
        "bound_decimal": 0.5625,
        "base_rows": len(model.all_base_rows),
        "branches": cstats["branches"],
        "dual_leaves": cstats["dual_leaves"],
        "farkas_leaves": cstats["farkas_leaves"],
        "max_depth": cstats["max_depth"],
        "split_types": cstats["split_types"],
        "primal": primal,
        "solve_sec": round(t1 - t0, 2),
        "cert_sec": round(t2 - t1, 2),
        "ablations": ablations,
    }
    (RES_DIR / "summary_9_16_pruned.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("Wrote MANIFEST.sha256 and results/summary_9_16_pruned.json.", flush=True)


if __name__ == "__main__":
    main()
