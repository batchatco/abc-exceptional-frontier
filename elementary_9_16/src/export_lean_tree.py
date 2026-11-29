#!/usr/bin/env python3
"""Export certificates/elem_9_16_pruned.json to sharded Lean 4 kernel-checked subtree modules.

Decomposes the 8,463-leaf certificate into subtrees of `<= MAX_SUBTREE_LEAVES` leaves so each
generated Lean module `AbcElem916/Tree/PartXX.lean` imports ONLY `AbcElem916.CertSpec` (zero
Mathlib imports!) and proves its validity via pure kernel reduction (`by decide`, zero
`native_decide`). `AbcElem916/Tree/Root.lean` then composes the subtree theorems structurally
via `checkCertNode_branch2` / `checkCertNode_branch3` without re-evaluating the subtrees.
"""

from __future__ import annotations

from fractions import Fraction as Q
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Tuple

ELEM_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ELEM_ROOT / "certificates" / "elem_9_16_pruned.json"
LEAN_ROOT = ELEM_ROOT / "lean" / "AbcElem916"
TREE_DIR = LEAN_ROOT / "Tree"

MAX_SUBTREE_LEAVES = 300
MAX_DECIDE_LEAVES = 25


def count_leaves(node: Dict[str, Any]) -> int:
    if "dual" in node:
        return 1
    return sum(count_leaves(ch) for ch in node["children"])


def format_nat_list(xs: List[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def format_split(sp: Dict[str, Any]) -> str:
    kind = sp["type"]
    if kind == "gon":
        ma, mb, mc = sp["masks"]
        return f".gon {ma} {mb} {mc}"
    if kind == "cl":
        return (
            f".cl {sp['target']} {sp['k']} "
            f"{format_nat_list(sp['e1'])} {format_nat_list(sp['e2'])} {sp['j_mask']}"
        )
    if kind == "diffcl":
        return (
            f".diffcl {sp['target']} {sp['h']} {sp['ell']} "
            f"{format_nat_list(sp['e1'])} {format_nat_list(sp['e2'])} {sp['j_mask']}"
        )
    if kind == "qcoll":
        is_ac = "true" if sp["variant"] == "ac" else "false"
        return (
            f".qcoll {is_ac} {sp['i']} {sp['j']} {sp['k']} "
            f"{sp['p']} {sp['q_mask']} {sp['m']} {format_nat_list(sp['e_k'])}"
        )
    raise ValueError(f"Unexpected split type: {kind}")


def clear_dual_leaf(entries: List[List[Any]]) -> Tuple[int, List[Tuple[int, int]]]:
    parsed: List[Tuple[int, Q]] = []
    denom = 1
    for r_idx, w_str in entries:
        w = Q(w_str)
        if w == 0:
            continue
        parsed.append((int(r_idx), w))
        denom = math.lcm(denom, w.denominator)
    parsed.sort(key=lambda t: t[0])
    cleared = [(r_idx, int(w * denom)) for r_idx, w in parsed]
    return denom, cleared


def emit_node(node: Dict[str, Any], indent: int = 2) -> str:
    pad = " " * indent
    if "dual" in node:
        denom, cleared = clear_dual_leaf(node["dual"])
        w_str = "[" + ", ".join(f"({r}, {w})" for r, w in cleared) + "]"
        return f"{pad}.dual {denom} {w_str}"
    sp_str = format_split(node["split"])
    ch_strs = [emit_node(ch, indent + 2) for ch in node["children"]]
    joined = ",\n".join(ch_strs)
    return f"{pad}.branch ({sp_str}) [\n{joined}\n{pad}]"


def main() -> None:
    cert = json.loads(CERT_PATH.read_text())
    root = cert["tree"]
    TREE_DIR.mkdir(parents=True, exist_ok=True)
    for old in TREE_DIR.glob("Part*.lean"):
        old.unlink()

    parts: List[Tuple[str, List[Tuple[str, int]], Dict[str, Any], int]] = []

    def decompose(node: Dict[str, Any], path_steps: List[Tuple[str, int]], indent: int = 2) -> Tuple[str, str]:
        """Return (node_expr, proof_expr) at current path_steps."""
        pad = " " * indent
        n_leaves = count_leaves(node)
        if n_leaves <= MAX_SUBTREE_LEAVES or "dual" in node:
            idx = len(parts)
            name = f"part{idx:02d}"
            parts.append((name, list(path_steps), node, n_leaves))
            return name, f"{name}_valid"
        sp_str = format_split(node["split"])
        ch_pairs = [
            decompose(ch, path_steps + [(sp_str, b_idx)], indent + 2)
            for b_idx, ch in enumerate(node["children"])
        ]
        ch_nodes = ", ".join(ne for ne, _ in ch_pairs)
        node_expr = f"CertNode.branch ({sp_str}) [{ch_nodes}]"
        if len(ch_pairs) == 2:
            p0, p1 = ch_pairs[0][1], ch_pairs[1][1]
            proof_expr = f"checkCertNode_branch2 ⟨{p0}, {p1}⟩"
        elif len(ch_pairs) == 3:
            p0, p1, p2 = ch_pairs[0][1], ch_pairs[1][1], ch_pairs[2][1]
            proof_expr = f"checkCertNode_branch3 ⟨{p0}, {p1}, {p2}⟩"
        else:
            raise ValueError(f"Unexpected child count: {len(ch_pairs)}")
        return node_expr, proof_expr

    root_expr, root_proof = decompose(root, [])

    for idx, (name, path_steps, subnode, n_leaves) in enumerate(parts):
        mod_name = f"Part{idx:02d}"
        steps_lit = "[" + ", ".join(f"(({sp}), {bi})" for sp, bi in path_steps) + "]"
        rows_name = f"{name}_rows"

        local_subs: List[Tuple[str, List[Tuple[str, int]], Dict[str, Any], int]] = []

        def decompose_local(
            lnode: Dict[str, Any], local_steps: List[Tuple[str, int]]
        ) -> Tuple[str, str]:
            ln = count_leaves(lnode)
            if ln <= MAX_DECIDE_LEAVES or "dual" in lnode:
                s_idx = len(local_subs)
                s_name = f"{name}_s{s_idx:02d}"
                local_subs.append((s_name, list(local_steps), lnode, ln))
                return s_name, f"{s_name}_valid"
            sp_s = format_split(lnode["split"])
            ch_ps = [
                decompose_local(ch, local_steps + [(sp_s, b_i)])
                for b_i, ch in enumerate(lnode["children"])
            ]
            ch_ns = ", ".join(ne for ne, _ in ch_ps)
            n_expr = f"CertNode.branch ({sp_s}) [{ch_ns}]"
            if len(ch_ps) == 2:
                pr_expr = f"checkCertNode_branch2 ⟨{ch_ps[0][1]}, {ch_ps[1][1]}⟩"
            elif len(ch_ps) == 3:
                pr_expr = f"checkCertNode_branch3 ⟨{ch_ps[0][1]}, {ch_ps[1][1]}, {ch_ps[2][1]}⟩"
            else:
                raise ValueError(f"Unexpected child count: {len(ch_ps)}")
            return n_expr, pr_expr

        if n_leaves <= MAX_DECIDE_LEAVES or "dual" in subnode:
            node_src = emit_node(subnode, indent=2)
            body_blocks = f"""/-- Subtree `{name}` ({n_leaves} dual leaves). -/
def {name} : CertNode :=
{node_src}

theorem {name}_valid :
    checkCertNode (pushPath baseRows60 {steps_lit}) {name} = true := by
  decide"""
        else:
            part_expr, part_proof = decompose_local(subnode, [])
            chunks: List[str] = [f"def {rows_name} : List LinRow :=\n  pushPath baseRows60 {steps_lit}"]
            for s_name, l_steps, l_node, l_cnt in local_subs:
                l_steps_lit = "[" + ", ".join(f"(({sp}), {bi})" for sp, bi in l_steps) + "]"
                l_src = emit_node(l_node, indent=2)
                chunks.append(
                    f"""def {s_name} : CertNode :=
{l_src}

theorem {s_name}_valid :
    checkCertNode (pushPath {rows_name} {l_steps_lit}) {s_name} = true := by
  decide"""
                )
            chunks.append(
                f"""/-- Subtree `{name}` ({n_leaves} dual leaves). -/
def {name} : CertNode :=
  {part_expr}

theorem {name}_valid :
    checkCertNode (pushPath baseRows60 {steps_lit}) {name} = true :=
  {part_proof}"""
            )
            body_blocks = "\n\n".join(chunks)

        content = f"""module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

{body_blocks}

end AbcElem916.Tree
"""
        (TREE_DIR / f"{mod_name}.lean").write_text(content)

    print(f"Partitioned {count_leaves(root)} leaves into {len(parts)} parts (max <= {MAX_SUBTREE_LEAVES} leaves).")

    imports = "\n".join(f"public import AbcElem916.Tree.Part{i:02d}" for i in range(len(parts)))
    root_content = f"""module

public import AbcElem916.CertSpec
{imports}

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Complete 8,463-leaf exact rational dual certificate tree assembled from `{len(parts)}` kernel-verified parts. -/
def rootTree : CertNode :=
  {root_expr}

/-- Exact kernel-verified proof that all 8,463 leaves of `rootTree` certify `D ≤ 9/16` with `ℓ¹ ≤ 6`. -/
theorem rootTree_valid : checkCertNode baseRows60 rootTree = true :=
  {root_proof}

end AbcElem916.Tree
"""
    (TREE_DIR / "Root.lean").write_text(root_content)


if __name__ == "__main__":
    main()
