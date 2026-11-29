#!/usr/bin/env python3
"""Generate the standalone 3-disjunction elementary 9/16 certificate and verified ablations.

Retains ONLY:
  - Fixed cutoff d0 = 6 at (alpha, lam) = (1, 1) with S3 symmetry (aV <= bV <= cV)
  - Discrete additive-energy base rows (L442, Proposition 2.3)
  - Three elementary disjunction families (zero GoN -- subsumed by k=1 stCL):
      1. stCL   (2-branch self-thinning congruence lattice, Theorem 3.3)
      2. diffCL (2-/3-branch self-thinning difference lattice, Theorem 3.4)
      3. qcoll  (3-branch unthinned cofactor-divisor collision, Theorem 3.5)

Also builds independently checkable certificates for all five irredundancy ablations in
`certificates/elem_9_16_ablations.json` (exact dual trees + primal witnesses for `drop_diffcl`,
`drop_qcoll`, `cutoff_d0_5`, and `drop_l442`; exact primal lower-bound witnesses for `drop_stcl`).
"""

from __future__ import annotations

from fractions import Fraction as Q
import hashlib
import heapq
from itertools import combinations
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

ELEM_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = ELEM_ROOT.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

from branch_and_certify import (  # noqa: E402
    NEG_INF,
    build_certificate_tree,
    build_root_tableau,
    canonicalize_primal,
    solve_exact_optimum,
)
from model_grouped import GroupedModel, ModelConfig  # noqa: E402

CERT_DIR = ELEM_ROOT / "certificates"
RES_DIR = ELEM_ROOT / "results"
CERT_FILENAME = "elem_9_16_pruned.json"
ABL_FILENAME = "elem_9_16_ablations.json"
SCHEMA_NAME = "abc-elementary-9-16-v1"
ABL_SCHEMA_NAME = "abc-elementary-9-16-ablations-v1"


def mask_to_e_k1(mask: int, d0: int) -> List[int]:
    out = [h for h in range(1, d0 + 1) if mask & (1 << (h - 1))]
    if mask & (1 << d0):
        out.append(0)
    return out


class ThreeDisjunctionModel(GroupedModel):
    """Exact 3-disjunction elementary model (`stCL`, `diffCL`, `qcoll`):
    - Translates `GoN` candidates to their equivalent `k = 1, tau = 0` `stCL` splits when
      `stCL` is enabled, and omits `GoN` completely when `stCL` is disabled (`drop_stcl`).
    - When `include_l442=False` (`drop_l442`), removes Proposition 2.3 (`fourier_p*` and
      `fourier_L*`) cleanly without substituting an unstated `L^3` energy row.
    - Separates zero-mass singleton `([h], 0, 0)` choices in `diffCL` and `qcoll` so primal
      feasibility matches the literal theorem statements without hidden support assumptions.
    """

    def _build_base_rows(self) -> List[Tuple[List[Q], Q, str]]:
        rows = super()._build_base_rows()
        if not self.cfg.include_l442:
            return [r for r in rows if not r[2].startswith("fourier_")]
        return rows

    def canonical_f_values(self, point: Sequence[Q]) -> List[Q]:
        if not self.cfg.include_l442:
            return [Q(0), Q(0), Q(0)]
        return super().canonical_f_values(point)

    def find_top_violated_splits(
        self, nums: Sequence[int], det: int
    ) -> List[Tuple[Q, Dict[str, Any]]]:
        cands = super().find_top_violated_splits(nums, det)
        full_mask = (1 << (self.d0 + 1)) - 1
        out: List[Tuple[Q, Dict[str, Any]]] = []
        seen = set()

        def key_of(sp: Dict[str, Any]) -> Any:
            t = sp["type"]
            if t == "cl":
                return ("cl", sp["target"], sp["k"], tuple(sp["e1"]), tuple(sp["e2"]), sp["j_mask"])
            if t == "diffcl":
                return ("diffcl", sp["target"], sp["h"], sp["ell"], tuple(sp["e1"]), tuple(sp["e2"]), sp["j_mask"])
            if t == "qcoll":
                return ("qcoll", sp["variant"], sp["i"], sp["j"], sp["k"], sp["p"], sp["q_mask"], sp["m"], tuple(sp["e_k"]))
            return repr(sp)

        for v, sp in cands:
            if sp["type"] == "gon":
                if not (self.cfg.include_cl and self.cfg.include_stcl):
                    continue
                ma, mb, mc = sp["masks"]
                sp = {
                    "type": "cl",
                    "target": 0,
                    "k": 1,
                    "e1": mask_to_e_k1(mb, self.d0),
                    "e2": mask_to_e_k1(mc, self.d0),
                    "j_mask": full_mask ^ ma,
                }
            if sp["type"] == "diffcl" and not sp.get("thinned", False):
                continue
            k_sp = key_of(sp)
            if k_sp not in seen:
                seen.add(k_sp)
                out.append((v, sp))

        D_num = nums[self.D]
        V_nums = [nums[v_i] for v_i in self.V]
        sigma_nums = [
            sum(h * nums[self.blk(l, h)] for h in range(1, self.d0 + 1))
            + nums[self.rem(l)] + nums[self.W[l]]
            for l in range(3)
        ]

        div_lists: List[List[Tuple[int, int, int]]] = []
        subs_all: Dict[Tuple[int, int], List[Tuple[List[int], int, int]]] = {}
        for l_idx in range(3):
            g_mass = [nums[self.blk(l_idx, i)] for i in range(1, self.d0 + 1)] + [nums[self.rem(l_idx)]]
            g_size = [i * nums[self.blk(l_idx, i)] for i in range(1, self.d0 + 1)] + [
                nums[self.rem(l_idx)] + nums[self.W[l_idx]]
            ]
            act_d = [g for g in range(1, self.g) if g_mass[g] != 0 or g_size[g] != 0]
            dl = [(0, 0, 0)]
            for bits in range(1, 1 << len(act_d)):
                mk, ms, sz = 0, 0, 0
                for bi, g in enumerate(act_d):
                    if bits & (1 << bi):
                        mk |= 1 << g
                        ms += g_mass[g]
                        sz += g_size[g]
                dl.append((mk, ms, sz))
            div_lists.append(dl)

            m1_b = nums[self.blk(l_idx, 1)]
            items1 = [h for h in range(2, self.d0 + 1) if nums[self.blk(l_idx, h)] != 0]
            if nums[self.rem(l_idx)] != 0 or nums[self.W[l_idx]] != 0:
                items1.append(0)
            s_h1: List[Tuple[List[int], int, int]] = [([1], m1_b, m1_b)]
            if m1_b > 0:
                z1 = [h for h in range(2, self.d0 + 1) if nums[self.blk(l_idx, h)] == 0]
                if z1:
                    s_h1.append(([z1[0]], 0, 0))
            for r in range(1, len(items1) + 1):
                for comb in combinations(items1, r):
                    el = [1] + list(comb)
                    ms = m1_b + sum(nums[self.rem(l_idx)] if h == 0 else nums[self.blk(l_idx, h)] for h in comb)
                    sz = m1_b + sum((nums[self.rem(l_idx)] + nums[self.W[l_idx]]) if h == 0 else h * nums[self.blk(l_idx, h)] for h in comb)
                    s_h1.append((el, ms, sz))
            subs_all[(l_idx, 1)] = s_h1

            for h in range(2, self.d0 + 1):
                cur: List[Tuple[List[int], int, int]] = []
                for el in self.mult_subs[h]:
                    ms = sum(nums[self.blk(l_idx, m)] for m in el)
                    if ms != 0:
                        sz = sum(m * nums[self.blk(l_idx, m)] for m in el)
                        cur.append((el, ms, sz))
                z_cands = [m for m in range(h, self.d0 + 1, h) if nums[self.blk(l_idx, m)] == 0]
                if z_cands:
                    cur.append(([z_cands[0]], 0, 0))
                subs_all[(l_idx, h)] = cur

        if self.cfg.include_diffcl:
            for tau in range(3):
                others = [l for l in range(3) if l != tau]
                l1, l2 = others[0], others[1]
                base = D_num - V_nums[l1] - V_nums[l2]
                sig_shift = det - sigma_nums[tau]
                jl = div_lists[tau]
                max_q_minus_2mq = max(q - 2 * mq for _, mq, q in jl)
                for is_3_target in (True, False):
                    best_num, best_den, best_sp = 0, 1, None
                    for h, ell in self.hl_pairs:
                        g = math.gcd(h, ell)
                        s, d = h // g, ell // g
                        is_3way = (s == 1 or d == 1)
                        if is_3way != is_3_target:
                            continue
                        two_g = 2 * g
                        for e1, m1, S1 in subs_all[(l1, h)]:
                            for e2, m2, S2 in subs_all[(l2, ell)]:
                                if self.cfg.include_stcl and m1 != 0 and m2 != 0:
                                    continue
                                b0_pre = base + m1 + m2
                                if b0_pre <= 0:
                                    continue
                                S12 = S1 + S2
                                if two_g * b0_pre - S12 + g * (max_q_minus_2mq + sig_shift) <= 0:
                                    continue
                                w_sc = (2 * S1 + S2) if s == 1 else (S1 + 2 * S2)
                                for mk, mq, q in jl:
                                    v0 = b0_pre - mq
                                    if v0 <= 0:
                                        continue
                                    v1_2g = two_g * v0 - S12 + g * (q + sig_shift)
                                    if v1_2g <= 0:
                                        continue
                                    if is_3way:
                                        v2_2g = two_g * v0 - w_sc + two_g * (q + sig_shift)
                                        if v2_2g <= 0:
                                            continue
                                        vn = min(two_g * v0, v1_2g, v2_2g)
                                    else:
                                        vn = min(two_g * v0, v1_2g)
                                    vd = two_g * det
                                    if vn * best_den > best_num * vd:
                                        best_num, best_den = vn, vd
                                        best_sp = {
                                            "type": "diffcl", "target": tau, "h": h, "ell": ell,
                                            "e1": e1, "e2": e2, "j_mask": mk, "thinned": True,
                                        }
                    if best_sp is not None:
                        k_sp = key_of(best_sp)
                        if k_sp not in seen:
                            seen.add(k_sp)
                            out.append((Q(best_num, best_den), best_sp))

        if self.cfg.include_qcoll:
            best_num, best_den, best_sp = 0, 1, None
            for i in range(3):
                for p in self.primes:
                    mp = sum(nums[self.blk(i, h)] for h in range(p, self.d0 + 1, p))
                    rp = V_nums[i] - mp
                    ql = [
                        (mk, mq, sq) for (mk, mq, sq) in div_lists[i]
                        if all((mk & (1 << (h - 1))) == 0 for h in range(p, self.d0 + 1, p))
                    ]
                    for j in range(3):
                        if j == i:
                            continue
                        k = 3 - i - j
                        v0 = D_num - rp - V_nums[j]
                        if v0 <= 0:
                            continue
                        vk = V_nums[k]
                        b1_base = 2 * D_num - rp - V_nums[j] - 2 * vk
                        b2_ac_base = 4 * D_num - 3 * V_nums[i] + mp - 2 * V_nums[j] - 3 * vk
                        for m in range(1, self.d0 + 1):
                            for e_k, mk_num, sk_num in subs_all[(k, m)]:
                                if mp != 0 and mk_num != 0:
                                    continue
                                b1_ac_pre = m * (b1_base + 2 * mk_num) - 2 * sk_num
                                b2_ac_pre = m * (b2_ac_base + 3 * mk_num) - sk_num
                                b1_ap_pre = b1_base + mk_num
                                b2_ap_pre = m * (b1_base + mk_num) - sk_num
                                for qm, mq, sq in ql:
                                    v1_ac = b1_ac_pre + m * (sq - mq)
                                    if v1_ac > 0:
                                        v2_ac = b2_ac_pre - m * mq
                                        if v2_ac > 0:
                                            vn = min(4 * m * v0, 2 * v1_ac, v2_ac)
                                            vd = 4 * m * det
                                            if vn * best_den > best_num * vd:
                                                best_num, best_den = vn, vd
                                                best_sp = {
                                                    "type": "qcoll", "variant": "ac",
                                                    "i": i, "j": j, "k": k, "p": p,
                                                    "q_mask": qm, "m": m, "e_k": e_k,
                                                }
                                    v1_ap = b1_ap_pre - mq
                                    if v1_ap > 0:
                                        v2_ap = b2_ap_pre + m * (sq - mq)
                                        if v2_ap > 0:
                                            vn = min(2 * m * v0, m * v1_ap, v2_ap)
                                            vd = 2 * m * det
                                            if vn * best_den > best_num * vd:
                                                best_num, best_den = vn, vd
                                                best_sp = {
                                                    "type": "qcoll", "variant": "ap",
                                                    "i": i, "j": j, "k": k, "p": p,
                                                    "q_mask": qm, "m": m, "e_k": e_k,
                                                }
            if best_sp is not None:
                k_sp = key_of(best_sp)
                if k_sp not in seen:
                    seen.add(k_sp)
                    out.append((Q(best_num, best_den), best_sp))

        out.sort(key=lambda pair: pair[0], reverse=True)
        return out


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


def solve_on_support(
    mod: ThreeDisjunctionModel, active_slots: List[List[int]], cutoff: Q = NEG_INF
) -> Tuple[Q, Optional[List[Q]]]:
    """Exact rational B&B restricted to `active_slots[l]` (`1..d0`, plus `0` for tail)."""
    tab, obj_scale = build_root_tableau(mod)
    for l_idx in range(3):
        allowed = set(active_slots[l_idx])
        for h in range(1, mod.d0 + 1):
            if h not in allowed:
                vec = [Q(0)] * mod.nvar
                vec[mod.blk(l_idx, h)] = Q(1)
                if tab.add_frac_cut_and_resolve(vec, Q(0), f"z_{l_idx}_{h}") != "optimal":
                    return NEG_INF, None
        if 0 not in allowed:
            for j in (mod.rem(l_idx), mod.W[l_idx]):
                vec = [Q(0)] * mod.nvar
                vec[j] = Q(1)
                if tab.add_frac_cut_and_resolve(vec, Q(0), f"zt_{l_idx}_{j}") != "optimal":
                    return NEG_INF, None
    rv = Q(tab.tab[-1][-1], tab.det * obj_scale)
    if rv <= cutoff:
        return NEG_INF, None
    best_v, best_pt = cutoff, None
    cnt = 0
    hp = [(-rv, cnt, tab)]
    for _ in range(500):
        if not hp:
            break
        nv, _, cur = heapq.heappop(hp)
        v = -nv
        if v <= best_v:
            continue
        cands = mod.find_top_violated_splits(cur.primal_numerators(), cur.det)
        if not cands:
            ev, ex, _ = cur.extract_exact_primal_dual(obj_scale)
            if ev > best_v:
                best_v, best_pt = ev, ex
            continue
        for cut in mod.split_branches_int(cands[0][1]):
            ch = cur.clone()
            if ch.add_int_cut_and_resolve(*cut) == "optimal":
                cv = Q(ch.tab[-1][-1], ch.det * obj_scale)
                if cv > best_v:
                    cnt += 1
                    heapq.heappush(hp, (-cv, cnt, ch))
    return best_v, best_pt


def run_ablation_suite() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Build exact certificates for all 5 irredundancy ablations."""
    dual_specs: List[Tuple[str, str, ModelConfig]] = [
        ("drop_diffcl", "Drop difference congruence lattice (diffCL)", make_pruned_cfg(include_diffcl=False)),
        ("drop_qcoll", "Drop cofactor-divisor collision (qcoll)", make_pruned_cfg(include_qcoll=False)),
        ("cutoff_d0_5", "Lower prime-multiplicity cutoff from d0=6 to d0=5", make_pruned_cfg(d0=5)),
        ("drop_l442", "Drop discrete additive-energy base rows (L442)", make_pruned_cfg(include_l442=False)),
    ]

    cert_entries: List[Dict[str, Any]] = []
    summary_rows: List[Dict[str, Any]] = []

    def add_exact_dual_row(key: str, desc: str, cfg: ModelConfig) -> Tuple[Dict[str, Any], Dict[str, Any]]:
        t0 = time.perf_counter()
        model = ThreeDisjunctionModel(cfg)
        val, x_clean, sstats = solve_exact_optimum(
            model, max_nodes=55000, strong_k=2, verbose=False
        )
        t1 = time.perf_counter()
        tree, cstats = build_certificate_tree(
            model, val, max_nodes=110000, strong_k=2, strong_max_depth=10, verbose=False
        )
        t2 = time.perf_counter()
        primal = {nm: str(v) for nm, v in zip(model.names, x_clean) if v != 0}
        cert_obj = {
            "key": key,
            "description": desc,
            "certification": "exact_dual_and_primal",
            "schema": SCHEMA_NAME,
            "config": cfg.to_metadata(),
            "variables": model.names,
            "base_row_count": len(model.all_base_rows),
            "bound": str(val),
            "primal": primal,
            "tree": tree,
        }
        sum_row = {
            "key": key,
            "description": desc,
            "certification": "exact_dual_and_primal",
            "d0": cfg.d0,
            "symmetry": cfg.symmetry,
            "exact_bc_shell": cfg.exact_bc_shell,
            "bound": str(val),
            "bound_decimal": round(float(val), 6),
            "delta_vs_9_16": str(val - Q(9, 16)),
            "nodes_expanded": sstats["nodes_expanded"],
            "branches": cstats["branches"],
            "dual_leaves": cstats["dual_leaves"],
            "farkas_leaves": cstats["farkas_leaves"],
            "max_depth": cstats["max_depth"],
            "split_types": cstats["split_types"],
            "solve_sec": round(t1 - t0, 2),
            "cert_sec": round(t2 - t1, 2),
            "primal": primal,
        }
        print(
            f"[ablation] {key:14s} | exact={str(val):8s} ({float(val):.6f}, +{val - Q(9, 16)}) "
            f"| br={cstats['branches']:4d} dual={cstats['dual_leaves']:4d} "
            f"| solve={t1 - t0:.2f}s cert={t2 - t1:.2f}s",
            flush=True,
        )
        return cert_obj, sum_row

    # 1..3: drop_diffcl, drop_qcoll, cutoff_d0_5
    for key, desc, cfg in dual_specs[:3]:
        co, sr = add_exact_dual_row(key, desc, cfg)
        cert_entries.append(co)
        summary_rows.append(sr)

    # 4: drop_stcl (certified exact zero-tail primal lower-bound witness >= 7/12)
    t_st0 = time.perf_counter()
    cfg_stcl = make_pruned_cfg(include_cl=False, include_stcl=False)
    mod_stcl = ThreeDisjunctionModel(cfg_stcl)
    val_st, x_st = solve_on_support(mod_stcl, [[1, 5], [1, 5], [1, 5]])
    assert x_st is not None and val_st > Q(9, 16)
    primal_st = {nm: str(v) for nm, v in zip(mod_stcl.names, canonicalize_primal(mod_stcl, x_st)) if v != 0}
    dt_st = time.perf_counter() - t_st0
    desc_st = "Drop self-thinning congruence lattice (stCL)"
    cert_entries.append({
        "key": "drop_stcl",
        "description": desc_st,
        "certification": "primal_lower_bound",
        "schema": SCHEMA_NAME,
        "config": cfg_stcl.to_metadata(),
        "variables": mod_stcl.names,
        "base_row_count": len(mod_stcl.all_base_rows),
        "bound": str(val_st),
        "primal": primal_st,
    })
    summary_rows.append({
        "key": "drop_stcl",
        "description": desc_st,
        "certification": "primal_lower_bound",
        "d0": cfg_stcl.d0,
        "symmetry": cfg_stcl.symmetry,
        "exact_bc_shell": cfg_stcl.exact_bc_shell,
        "bound": str(val_st),
        "bound_decimal": round(float(val_st), 6),
        "delta_vs_9_16": str(val_st - Q(9, 16)),
        "solve_sec": round(dt_st, 2),
        "primal": primal_st,
    })
    print(
        f"[ablation] {'drop_stcl':14s} | lb>={str(val_st):8s} ({float(val_st):.6f}, +{val_st - Q(9, 16)}) | {dt_st:.2f}s",
        flush=True,
    )

    # 5: drop_l442 (exact = 3/5)
    co_l4, sr_l4 = add_exact_dual_row(*dual_specs[3])
    cert_entries.append(co_l4)
    summary_rows.append(sr_l4)

    return cert_entries, summary_rows


def main() -> None:
    cfg = make_pruned_cfg()
    model = ThreeDisjunctionModel(cfg)

    print("Solving exact optimum for 3-disjunction elementary 9/16 model...", flush=True)
    t0 = time.perf_counter()
    val, x_clean, sstats = solve_exact_optimum(
        model, max_nodes=55000, strong_k=2, verbose=False
    )
    t1 = time.perf_counter()
    if val != Q(9, 16):
        raise RuntimeError(f"Expected exact optimum 9/16, got {val}")

    print(
        f"Solved optimum = {val} in {t1 - t0:.2f}s ({sstats['nodes_expanded']} nodes). "
        "Building GoN-free certificate tree...",
        flush=True,
    )
    tree, cstats = build_certificate_tree(
        model,
        val,
        max_nodes=110000,
        strong_k=2,
        strong_max_depth=10,
        verbose=False,
    )
    t2 = time.perf_counter()
    if "gon" in cstats["split_types"]:
        raise RuntimeError(f"Unexpected GoN split in 3-disjunction tree: {cstats['split_types']}")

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
    digest_main = hashlib.sha256(cert_path.read_bytes()).hexdigest()

    print(
        f"Built {CERT_FILENAME}: bound={val}, branches={cstats['branches']}, "
        f"dual_leaves={cstats['dual_leaves']}, farkas_leaves={cstats['farkas_leaves']}, "
        f"max_depth={cstats['max_depth']}, split_types={cstats['split_types']} "
        f"(certify {t2 - t1:.2f}s, total {t2 - t0:.2f}s)",
        flush=True,
    )

    abl_certs, abl_summary = run_ablation_suite()
    abl_doc = {
        "schema": ABL_SCHEMA_NAME,
        "entries": abl_certs,
    }
    abl_path = CERT_DIR / ABL_FILENAME
    abl_path.write_text(json.dumps(abl_doc, separators=(",", ":")) + "\n")
    digest_abl = hashlib.sha256(abl_path.read_bytes()).hexdigest()

    (CERT_DIR / "MANIFEST.sha256").write_text(
        f"{digest_abl}  {ABL_FILENAME}\n{digest_main}  {CERT_FILENAME}\n"
    )

    RES_DIR.mkdir(parents=True, exist_ok=True)
    summary = {
        "schema": SCHEMA_NAME,
        "file": CERT_FILENAME,
        "sha256": digest_main,
        "ablations_file": ABL_FILENAME,
        "ablations_sha256": digest_abl,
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
        "ablations": abl_summary,
    }
    (RES_DIR / "summary_9_16_pruned.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Wrote {ABL_FILENAME}, MANIFEST.sha256, and results/summary_9_16_pruned.json.", flush=True)


if __name__ == "__main__":
    main()
