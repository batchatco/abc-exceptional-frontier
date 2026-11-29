#!/usr/bin/env python3
"""Independent zero-float rational verifier for the standalone elementary 9/16 certificate.

Uses ONLY the Python 3 standard library (argparse, copy, fractions, hashlib,
itertools, json, math, pathlib, sys, typing). Imports ZERO solver, simplex, or
model-generation code, and performs ZERO floating-point arithmetic anywhere in
the verification path.

Strictly enforces the pruned 4-disjunction elementary model (`abc-elementary-9-16-v1`):
  - Base rows: anatomy + radical budget + pair bounds + discrete additive energy (`L442`) + S3 symmetry
  - Retained disjunctions ONLY: `gon`, `cl` (`stCL`), `diffcl` (`diffCL`), and `qcoll`
  - Strictly forbids `hua`, `modcoll`, `modcoll3`, `cop_elem`, `coll_p`, `st_qcoll`, `cbp1`, and `salb_f`.
"""

from __future__ import annotations

import argparse
import copy
from fractions import Fraction as Q
import hashlib
from itertools import combinations, product
import json
import math
from pathlib import Path
import sys
from typing import Any, Dict, List, Sequence, Tuple


LETTERS = ("a", "b", "c")
SCHEMA_NAME = "abc-elementary-9-16-v1"
EXPECTED_CERT_FILE = "elem_9_16_pruned.json"
EXPECTED_BOUND = Q(9, 16)

REQUIRED_TRUE_FLAGS = (
    "include_l442",
    "include_cl",
    "include_stcl",
    "include_diffcl",
    "include_qcoll",
)
REQUIRED_FALSE_FLAGS = (
    "include_coll_p",
    "include_st_qcoll",
    "include_modcoll",
    "include_modcoll3",
    "include_hua",
    "include_cop_elem",
    "include_cbp1",
    "include_salb_f",
)


class InvalidCertificate(Exception):
    """Raised whenever a certificate fails any structural or mathematical check."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise InvalidCertificate(message)


def parse_rational(value: Any) -> Q:
    if isinstance(value, bool):
        raise InvalidCertificate(f"Boolean is not a rational number: {value!r}")
    if isinstance(value, (int, str)):
        try:
            return Q(value)
        except Exception as exc:
            raise InvalidCertificate(f"Invalid rational literal {value!r}") from exc
    raise InvalidCertificate(f"Unsupported rational type: {type(value).__name__}")


def primes_up_to(n: int) -> List[int]:
    out = []
    for p in range(2, n + 1):
        if all(p % d != 0 for d in range(2, math.isqrt(p) + 1)):
            out.append(p)
    return out


def build_variable_layout(d0: int) -> Tuple[List[str], Dict[str, int]]:
    names: List[str] = []
    for let in LETTERS:
        for i in range(1, d0 + 1):
            names.append(f"{let}{i}")
        names.append(f"{let}r")
    names.extend(["aV", "bV", "cV", "A", "B", "C", "D", "Wa", "Wb", "Wc"])
    return names, {nm: i for i, nm in enumerate(names)}


def make_row(
    idx: Dict[str, int], nvar: int, terms: Dict[str, Q | int], rhs: Q | int
) -> Tuple[List[Q], Q]:
    vec = [Q(0)] * nvar
    for name, coeff in terms.items():
        vec[idx[name]] += Q(coeff)
    return vec, Q(rhs)


def add_sigma_terms(terms: Dict[str, Q], let: str, d0: int, coeff: Q) -> None:
    for h in range(1, d0 + 1):
        terms[f"{let}{h}"] = terms.get(f"{let}{h}", Q(0)) + coeff * h
    terms[f"{let}r"] = terms.get(f"{let}r", Q(0)) + coeff
    terms[f"W{let}"] = terms.get(f"W{let}", Q(0)) + coeff


def add_mask_terms(
    terms: Dict[str, Q], let: str, d0: int, mask: int, cm: Q, cq: Q
) -> None:
    for h in range(1, d0 + 1):
        if mask & (1 << (h - 1)):
            terms[f"{let}{h}"] = terms.get(f"{let}{h}", Q(0)) + cm + cq * h
    if mask & (1 << d0):
        terms[f"{let}r"] = terms.get(f"{let}r", Q(0)) + cm + cq
        terms[f"W{let}"] = terms.get(f"W{let}", Q(0)) + cq


def check_perm(i: Any, j: Any, k: Any, label: str) -> Tuple[int, int, int]:
    require(
        type(i) is int and type(j) is int and type(k) is int and {i, j, k} == {0, 1, 2},
        f"Invalid letter permutation ({i!r}, {j!r}, {k!r}) in {label}",
    )
    return i, j, k


def check_mult_list(el: Any, div: int, d0: int, allow_zero_if_one: bool, label: str) -> List[int]:
    require(isinstance(el, list) and len(el) >= 1, f"{label} must be a nonempty list")
    seen = set()
    out: List[int] = []
    for m in el:
        require(type(m) is int and m not in seen, f"Duplicate or non-int multiplicity {m!r} in {label}")
        seen.add(m)
        if m == 0:
            require(
                allow_zero_if_one and div == 1,
                f"Remainder group 0 in {label} is only valid for degree 1",
            )
        else:
            require(
                div <= m <= d0 and m % div == 0,
                f"Invalid multiplicity {m!r} for degree {div} in {label}",
            )
        out.append(m)
    return out


def check_qmask_disjoint_from_p(q_mask: Any, p: int, d0: int, label: str) -> int:
    max_mask = (1 << (d0 + 1)) - 1
    require(
        type(q_mask) is int and 0 <= q_mask <= max_mask,
        f"Invalid q_mask {q_mask!r} in {label}",
    )
    for h in range(p, d0 + 1, p):
        require(
            (q_mask & (1 << (h - 1))) == 0,
            f"q_mask {q_mask} overlaps p={p} multiple h={h} in {label}",
        )
    return q_mask


def reconstruct_base_rows(
    cfg: Dict[str, Any], idx: Dict[str, int], nvar: int
) -> List[Tuple[List[Q], Q]]:
    d0 = cfg["d0"]
    alpha = parse_rational(cfg["alpha"])
    lam = parse_rational(cfg["lam"])
    sizes = [alpha, Q(1), Q(1)]
    primes = primes_up_to(d0)
    rows: List[Tuple[List[Q], Q]] = []

    def add(terms: Dict[str, Q | int], rhs: Q | int) -> None:
        rows.append(make_row(idx, nvar, terms, rhs))

    # 0. Radical budget: aV + bV + cV <= lam
    add({"aV": 1, "bV": 1, "cV": 1}, lam)

    # Per-letter anatomy + prime-saving discrete additive energy
    for l_idx, let in enumerate(LETTERS):
        id_t: Dict[str, Q | int] = {f"{let}{i}": 1 for i in range(1, d0 + 1)}
        id_t[f"{let}r"] = 1
        id_t[f"{let}V"] = -1
        add(id_t, 0)
        add({k: -v for k, v in id_t.items()}, 0)

        sz_t: Dict[str, Q | int] = {f"{let}{i}": i for i in range(1, d0 + 1)}
        sz_t[f"{let}r"] = 1
        sz_t[f"W{let}"] = 1
        add(sz_t, sizes[l_idx])

        add({f"{let}r": d0, f"W{let}": -1}, 0)

        f_name = ("A", "B", "C")[l_idx]
        for p in primes:
            p_t: Dict[str, Q | int] = {f"{let}{i}": 1 for i in range(p, d0 + 1, p)}
            p_t[f_name] = -1
            add(p_t, 0)

    # Pair bounds
    for x, y in (("aV", "bV"), ("aV", "cV"), ("bV", "cV")):
        add({"D": 1, x: -1, y: -1}, 0)

    # Asymmetric discrete (4,4,2) additive-energy bounds (L442)
    for fi, fj, vi, vj, vk in (
        ("A", "B", "aV", "bV", "cV"),
        ("A", "C", "aV", "cV", "bV"),
        ("B", "C", "bV", "cV", "aV"),
    ):
        add({"D": 4, fi: 1, fj: 1, vi: -3, vj: -3, vk: -2}, 0)

    # S3 symmetry-breaking rows (aV <= bV <= cV)
    add({"bV": 1, "cV": -1}, 0)
    add({"aV": 1, "bV": -1}, 0)

    return rows


def reconstruct_split_branches(
    split: Any, cfg: Dict[str, Any], idx: Dict[str, int], nvar: int
) -> List[Tuple[List[Q], Q]]:
    require(isinstance(split, dict) and "type" in split, "Split must be an object with 'type'")
    kind = split["type"]
    d0 = cfg["d0"]
    primes = set(primes_up_to(d0))
    max_mask = (1 << (d0 + 1)) - 1

    # 1. Geometry of Numbers GoN (2-branch)
    if kind == "gon":
        require(set(split) == {"type", "masks"}, "Malformed GoN split keys")
        masks = split["masks"]
        require(isinstance(masks, list) and len(masks) == 3, "GoN masks must have length 3")
        t0: Dict[str, Q | int] = {"D": 1, "aV": -1, "bV": -1, "cV": -1}
        t1: Dict[str, Q | int] = {"D": 1, "aV": -1, "bV": -1, "cV": -1}
        for let, mask in zip(LETTERS, masks):
            require(
                type(mask) is int and 1 <= mask <= max_mask and (mask & 1) == 1,
                f"Invalid GoN mask {mask!r}",
            )
            for h in range(1, d0 + 1):
                if mask & (1 << (h - 1)):
                    t0[f"{let}{h}"] = 1
                    if h > 1:
                        t1[f"{let}{h}"] = -(h - 1)
            if mask & (1 << d0):
                t0[f"{let}r"] = 1
                t1[f"W{let}"] = -1
        return [make_row(idx, nvar, t0, 0), make_row(idx, nvar, t1, -1)]

    # 2. Self-Thinning Congruence Lattice stCL (2-branch)
    if kind == "cl":
        require(
            set(split) == {"type", "target", "k", "e1", "e2", "j_mask"},
            f"Malformed CL split keys: {set(split)}",
        )
        tau, k, e1, e2, j_mask = split["target"], split["k"], split["e1"], split["e2"], split["j_mask"]
        require(type(tau) is int and tau in (0, 1, 2), f"Invalid CL target {tau!r}")
        require(type(k) is int and 1 <= k <= d0, f"Invalid CL degree k={k!r}")
        require(type(j_mask) is int and 0 <= j_mask <= max_mask, f"Invalid CL j_mask {j_mask!r}")
        require(isinstance(e1, list) and isinstance(e2, list), "CL e1/e2 must be lists")
        require(len(e1) + len(e2) >= 1, "At least one of CL e1, e2 must be nonempty")
        for el in (e1, e2):
            if el:
                check_mult_list(el, k, d0, allow_zero_if_one=True, label="CL")

        others = [l for l in range(3) if l != tau]
        l1_let, l2_let, tau_let = LETTERS[others[0]], LETTERS[others[1]], LETTERS[tau]
        t0_cl: Dict[str, Q] = {"D": Q(1), f"{l1_let}V": Q(-1), f"{l2_let}V": Q(-1)}
        t1_cl: Dict[str, Q] = {"D": Q(1), f"{l1_let}V": Q(-1), f"{l2_let}V": Q(-1)}

        for let, el in ((l1_let, e1), (l2_let, e2)):
            for m in el:
                if m == 0:
                    t0_cl[f"{let}r"] = t0_cl.get(f"{let}r", Q(0)) + 1
                    t1_cl[f"{let}r"] = t1_cl.get(f"{let}r", Q(0)) + (1 - Q(1, k))
                    t1_cl[f"W{let}"] = t1_cl.get(f"W{let}", Q(0)) - Q(1, k)
                else:
                    t0_cl[f"{let}{m}"] = t0_cl.get(f"{let}{m}", Q(0)) + 1
                    t1_cl[f"{let}{m}"] = t1_cl.get(f"{let}{m}", Q(0)) + (1 - Q(m, k))

        add_mask_terms(t0_cl, tau_let, d0, j_mask, Q(-1), Q(0))
        add_mask_terms(t1_cl, tau_let, d0, j_mask, Q(-1), Q(1))
        add_sigma_terms(t1_cl, tau_let, d0, Q(-1))
        return [make_row(idx, nvar, t0_cl, 0), make_row(idx, nvar, t1_cl, Q(-1))]

    # 3. Multi-block Self-Thinning Difference Congruence Lattice diffCL (2- or 3-branch)
    if kind == "diffcl":
        require(
            set(split) == {"type", "target", "h", "ell", "e1", "e2", "j_mask", "thinned"},
            f"Malformed diffcl keys: {set(split)}",
        )
        tau, h, ell = split["target"], split["h"], split["ell"]
        j_mask, thinned = split["j_mask"], split["thinned"]
        require(type(tau) is int and tau in (0, 1, 2), f"Invalid diffcl target {tau!r}")
        require(
            type(h) is int and type(ell) is int and 1 <= h <= d0 and 1 <= ell <= d0 and h != ell,
            f"Invalid diffcl degrees h={h!r}, ell={ell!r}",
        )
        require(type(j_mask) is int and 0 <= j_mask <= max_mask, f"Invalid diffcl j_mask {j_mask!r}")
        require(thinned is True, "diffcl thinned must be True in stCL-enabled model")
        e1 = check_mult_list(split["e1"], h, d0, allow_zero_if_one=True, label="diffcl e1")
        e2 = check_mult_list(split["e2"], ell, d0, allow_zero_if_one=True, label="diffcl e2")

        others = [l for l in range(3) if l != tau]
        l1_let, l2_let, tau_let = LETTERS[others[0]], LETTERS[others[1]], LETTERS[tau]
        g = math.gcd(h, ell)
        s, d = h // g, ell // g

        def base_f() -> Dict[str, Q]:
            t: Dict[str, Q] = {"D": Q(1), f"{l1_let}V": Q(-1), f"{l2_let}V": Q(-1)}
            for m in e1:
                key = f"{l1_let}r" if m == 0 else f"{l1_let}{m}"
                t[key] = t.get(key, Q(0)) + 1
            for m in e2:
                key = f"{l2_let}r" if m == 0 else f"{l2_let}{m}"
                t[key] = t.get(key, Q(0)) + 1
            add_mask_terms(t, tau_let, d0, j_mask, Q(-1), Q(0))
            return t

        def add_sz(t: Dict[str, Q], let: str, el: Sequence[int], cf: Q) -> None:
            for m in el:
                if m == 0:
                    t[f"{let}r"] = t.get(f"{let}r", Q(0)) + cf
                    t[f"W{let}"] = t.get(f"W{let}", Q(0)) + cf
                else:
                    t[f"{let}{m}"] = t.get(f"{let}{m}", Q(0)) + cf * m

        b0 = base_f()
        b1 = base_f()
        add_sz(b1, l1_let, e1, Q(-1, 2 * g))
        add_sz(b1, l2_let, e2, Q(-1, 2 * g))
        add_mask_terms(b1, tau_let, d0, j_mask, Q(0), Q(1, 2))
        add_sigma_terms(b1, tau_let, d0, Q(-1, 2))
        out = [make_row(idx, nvar, b0, 0), make_row(idx, nvar, b1, Q(-1, 2))]

        if s == 1 or d == 1:
            b2 = base_f()
            if s == 1:
                add_sz(b2, l1_let, e1, Q(-1, g))
                add_sz(b2, l2_let, e2, Q(-1, 2 * g))
            else:
                add_sz(b2, l1_let, e1, Q(-1, 2 * g))
                add_sz(b2, l2_let, e2, Q(-1, g))
            add_mask_terms(b2, tau_let, d0, j_mask, Q(0), Q(1))
            add_sigma_terms(b2, tau_let, d0, Q(-1))
            out.append(make_row(idx, nvar, b2, Q(-1)))
        return out

    # 4. Unthinned Cofactor-Divisor Collision qcoll (3-branch)
    if kind == "qcoll":
        require(
            set(split) == {"type", "variant", "i", "j", "k", "p", "q_mask", "m", "e_k"},
            f"Malformed qcoll keys: {set(split)}",
        )
        var = split["variant"]
        require(var in ("ac", "ap"), f"Invalid qcoll variant {var!r}")
        i, j, k = check_perm(split["i"], split["j"], split["k"], "qcoll")
        p = split["p"]
        require(type(p) is int and p in primes, f"Invalid prime p={p!r} in qcoll")
        q_mask = check_qmask_disjoint_from_p(split["q_mask"], p, d0, label="qcoll")
        m = split["m"]
        require(type(m) is int and 1 <= m <= d0, f"Invalid degree m={m!r} in qcoll")
        e_k = check_mult_list(split["e_k"], m, d0, allow_zero_if_one=True, label="qcoll e_k")
        li, lj, lk = LETTERS[i], LETTERS[j], LETTERS[k]
        p_mults = [h for h in range(p, d0 + 1, p)]

        def add_rp(t: Dict[str, Q], cf: Q) -> None:
            t[f"{li}V"] = t.get(f"{li}V", Q(0)) + cf
            for h in p_mults:
                t[f"{li}{h}"] = t.get(f"{li}{h}", Q(0)) - cf

        def add_mk_u(t: Dict[str, Q], cm: Q, cu: Q) -> None:
            for h in e_k:
                if h == 0:
                    t[f"{lk}r"] = t.get(f"{lk}r", Q(0)) + cm + cu
                    t[f"W{lk}"] = t.get(f"W{lk}", Q(0)) + cu
                else:
                    t[f"{lk}{h}"] = t.get(f"{lk}{h}", Q(0)) + cm + cu * Q(h, m)

        qb0: Dict[str, Q] = {"D": Q(1), f"{lj}V": Q(-1)}
        add_rp(qb0, Q(-1))

        if var == "ac":
            qb1: Dict[str, Q] = {"D": Q(2), f"{lj}V": Q(-1), f"{lk}V": Q(-2)}
            add_rp(qb1, Q(-1))
            add_mask_terms(qb1, li, d0, q_mask, Q(-1), Q(1))
            add_mk_u(qb1, Q(2), Q(-2))

            qb2: Dict[str, Q] = {"D": Q(4), f"{li}V": Q(-3), f"{lj}V": Q(-2), f"{lk}V": Q(-3)}
            for h in p_mults:
                qb2[f"{li}{h}"] = qb2.get(f"{li}{h}", Q(0)) + 1
            add_mask_terms(qb2, li, d0, q_mask, Q(-1), Q(0))
            add_mk_u(qb2, Q(3), Q(-1))
        else:
            qb1 = {"D": Q(2), f"{lj}V": Q(-1), f"{lk}V": Q(-2)}
            add_rp(qb1, Q(-1))
            add_mask_terms(qb1, li, d0, q_mask, Q(-1), Q(0))
            add_mk_u(qb1, Q(1), Q(0))

            qb2 = {"D": Q(2), f"{lj}V": Q(-1), f"{lk}V": Q(-2)}
            add_rp(qb2, Q(-1))
            add_mask_terms(qb2, li, d0, q_mask, Q(-1), Q(1))
            add_mk_u(qb2, Q(1), Q(-1))

        return [make_row(idx, nvar, qb0, 0), make_row(idx, nvar, qb1, 0), make_row(idx, nvar, qb2, 0)]

    raise InvalidCertificate(
        f"Forbidden or unsupported split type in pruned elementary 9/16 model: {kind!r}"
    )


def satisfies(row: Tuple[List[Q], Q], point: Sequence[Q]) -> bool:
    coeffs, rhs = row
    return sum(c * x for c, x in zip(coeffs, point)) <= rhs


def canonical_f_values(
    point: Sequence[Q], d0: int, idx: Dict[str, int]
) -> List[Q]:
    p_list = primes_up_to(d0)
    out: List[Q] = []
    for let in LETTERS:
        fn = max(
            (sum(point[idx[f"{let}{h}"]] for h in range(p, d0 + 1, p)) for p in p_list),
            default=Q(0),
        )
        out.append(fn)
    return out


def verify_primal_disjunctions(
    point: Sequence[Q], cfg: Dict[str, Any], idx: Dict[str, int], nvar: int
) -> int:
    """Exhaustively verify primal witness against ALL active GoN, stCL, diffCL, and qcoll disjunctions."""
    d0 = cfg["d0"]
    primes = primes_up_to(d0)
    checked = 0

    def check_split(sp: Dict[str, Any]) -> None:
        nonlocal checked
        brs = reconstruct_split_branches(sp, cfg, idx, nvar)
        require(any(satisfies(b, point) for b in brs), f"Primal violates {sp['type']}: {sp}")
        checked += 1

    active_gon: List[List[int]] = []
    active_tau: List[List[int]] = []
    active_div: List[List[int]] = []
    active_mult_e: Dict[Tuple[int, int], List[List[int]]] = {}

    for l_idx, let in enumerate(LETTERS):
        act_g = [h for h in range(2, d0 + 1) if point[idx[f"{let}{h}"]] != 0]
        if point[idx[f"{let}r"]] != 0 or point[idx[f"W{let}"]] != 0:
            act_g.append(d0 + 1)
        g_masks = []
        d_masks = []
        for bits in range(1 << len(act_g)):
            mg = 1
            md = 0
            for bi, g in enumerate(act_g):
                if bits & (1 << bi):
                    mg |= 1 << (g - 1)
                    md |= 1 << (g - 1)
            g_masks.append(mg)
            if md != 0:
                d_masks.append(md)
        active_gon.append(g_masks)
        active_div.append(d_masks)

        act_t = [h for h in range(1, d0 + 1) if point[idx[f"{let}{h}"]] != 0]
        if point[idx[f"{let}r"]] != 0 or point[idx[f"W{let}"]] != 0:
            act_t.append(d0 + 1)
        t_masks = []
        for bits in range(1, 1 << len(act_t)):
            mt = 0
            for bi, g in enumerate(act_t):
                if bits & (1 << bi):
                    mt |= 1 << (g - 1)
            t_masks.append(mt)
        if not t_masks:
            t_masks = [1]
        active_tau.append(t_masks)

        items_k1 = [h for h in range(1, d0 + 1) if point[idx[f"{let}{h}"]] != 0]
        if point[idx[f"{let}r"]] != 0 or point[idx[f"W{let}"]] != 0:
            items_k1.append(0)
        active_mult_e[(l_idx, 1)] = [
            list(c) for r in range(1, len(items_k1) + 1) for c in combinations(items_k1, r)
        ]
        for k_deg in range(2, d0 + 1):
            mults = [m for m in range(k_deg, d0 + 1, k_deg) if point[idx[f"{let}{m}"]] != 0]
            active_mult_e[(l_idx, k_deg)] = [
                list(c) for r in range(1, len(mults) + 1) for c in combinations(mults, r)
            ]

    # 1. GoN
    for ma, mb, mc in product(*active_gon):
        check_split({"type": "gon", "masks": [ma, mb, mc]})

    # 2. stCL
    for tau in range(3):
        others = [l for l in range(3) if l != tau]
        l1, l2 = others[0], others[1]
        j_masks = list(active_tau[tau]) + [0]
        for k_deg in range(1, d0 + 1):
            s1 = [[]] + active_mult_e[(l1, k_deg)]
            s2 = [[]] + active_mult_e[(l2, k_deg)]
            for e1 in s1:
                for e2 in s2:
                    if not e1 and not e2:
                        continue
                    for jm in j_masks:
                        check_split({"type": "cl", "target": tau, "k": k_deg, "e1": e1, "e2": e2, "j_mask": jm})

    # 3. diffCL
    for tau in range(3):
        others = [l for l in range(3) if l != tau]
        l1, l2 = others[0], others[1]
        j_masks = [0] + active_div[tau]
        for h in range(1, d0 + 1):
            s1 = active_mult_e[(l1, h)]
            if not s1:
                continue
            for ell in range(1, d0 + 1):
                if ell == h:
                    continue
                s2 = active_mult_e[(l2, ell)]
                if not s2:
                    continue
                for e1 in s1:
                    for e2 in s2:
                        for jm in j_masks:
                            check_split(
                                {
                                    "type": "diffcl",
                                    "target": tau,
                                    "h": h,
                                    "ell": ell,
                                    "e1": e1,
                                    "e2": e2,
                                    "j_mask": jm,
                                    "thinned": True,
                                }
                            )

    # 4. qcoll
    qmasks_ip: Dict[Tuple[int, int], List[int]] = {}
    for i, let in enumerate(LETTERS):
        for p in primes:
            act = [
                h for h in range(2, d0 + 1)
                if h % p != 0 and point[idx[f"{let}{h}"]] != 0
            ]
            if point[idx[f"{let}r"]] != 0 or point[idx[f"W{let}"]] != 0:
                act.append(d0 + 1)
            ql = []
            for bits in range(1, 1 << len(act)):
                mk = 0
                for bi, g in enumerate(act):
                    if bits & (1 << bi):
                        mk |= 1 << (g - 1)
                ql.append(mk)
            qmasks_ip[(i, p)] = ql

    for i in range(3):
        for j in range(3):
            if j == i:
                continue
            k = 3 - i - j
            for p in primes:
                ql = [0] + qmasks_ip[(i, p)]
                for m in range(1, d0 + 1):
                    ekl = active_mult_e[(k, m)]
                    if not ekl:
                        continue
                    for e_k in ekl:
                        for qm in ql:
                            for var in ("ac", "ap"):
                                check_split(
                                    {
                                        "type": "qcoll",
                                        "variant": var,
                                        "i": i,
                                        "j": j,
                                        "k": k,
                                        "p": p,
                                        "q_mask": qm,
                                        "m": m,
                                        "e_k": e_k,
                                    }
                                )

    return checked


def verify_certificate(cert: Any, require_primal: bool = True) -> Dict[str, Any]:
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4000))
    require(isinstance(cert, dict), "Certificate must be a JSON object")
    require(cert.get("schema") == SCHEMA_NAME, f"Wrong schema: {cert.get('schema')!r}")

    cfg = cert.get("config")
    require(isinstance(cfg, dict), "Missing config object")
    required_cfg = {
        "d0", "alpha", "lam", "tier", "symmetry", "exact_bc_shell",
        *REQUIRED_TRUE_FLAGS, *REQUIRED_FALSE_FLAGS,
    }
    require(set(cfg) == required_cfg, f"Config keys mismatch: {set(cfg)}")
    d0 = cfg["d0"]
    require(type(d0) is int and d0 == 6, f"Pruned elementary 9/16 model requires d0=6, got {d0!r}")
    alpha = parse_rational(cfg["alpha"])
    lam = parse_rational(cfg["lam"])
    require(alpha == Q(1) and lam == Q(1), f"Expected (alpha, lam) = (1, 1), got ({alpha}, {lam})")
    require(cfg["tier"] == "elem", f"Expected tier='elem', got {cfg['tier']!r}")
    require(cfg["symmetry"] == "abc", f"Expected symmetry='abc', got {cfg['symmetry']!r}")
    require(cfg["exact_bc_shell"] is False, "exact_bc_shell must be False under symmetry='abc'")

    for tkey in REQUIRED_TRUE_FLAGS:
        require(cfg[tkey] is True, f"Required elementary flag {tkey} must be True")
    for fkey in REQUIRED_FALSE_FLAGS:
        require(cfg[fkey] is False, f"Pruned elementary 9/16 model strictly forbids {fkey}=True")

    names, idx = build_variable_layout(d0)
    nvar = len(names)
    require(cert.get("variables") == names, "Variable list does not match canonical layout")

    bound = parse_rational(cert.get("bound"))
    base_rows = reconstruct_base_rows(cfg, idx, nvar)
    require(
        cert.get("base_row_count") == len(base_rows),
        f"base_row_count mismatch: got {cert.get('base_row_count')}, expected {len(base_rows)}",
    )

    stats: Dict[str, Any] = {
        "d0": d0,
        "bound": str(bound),
        "base_rows": len(base_rows),
        "branches": 0,
        "dual_leaves": 0,
        "farkas_leaves": 0,
        "max_depth": 0,
        "split_types": {},
        "qcoll_variants": {},
        "max_leaf_l1": Q(0),
        "max_dual_rhs": None,
        "min_farkas_margin": None,
        "primal_verified": False,
        "primal_disjunctions_checked": 0,
    }

    def check_node(node: Any, rows: List[Tuple[List[Q], Q]], depth: int) -> None:
        require(isinstance(node, dict), "Proof node must be an object")
        if depth > stats["max_depth"]:
            stats["max_depth"] = depth

        if set(node) == {"split", "children"}:
            branches = reconstruct_split_branches(node["split"], cfg, idx, nvar)
            children = node["children"]
            require(
                isinstance(children, list) and len(children) == len(branches),
                f"Split of type {node['split'].get('type')!r} requires {len(branches)} children, "
                f"got {len(children) if isinstance(children, list) else type(children).__name__}",
            )
            st = node["split"]["type"]
            stats["branches"] += 1
            stats["split_types"][st] = stats["split_types"].get(st, 0) + 1
            if st == "qcoll":
                qv = node["split"]["variant"]
                stats["qcoll_variants"][qv] = stats["qcoll_variants"].get(qv, 0) + 1
            for ch, br in zip(children, branches):
                rows.append(br)
                check_node(ch, rows, depth + 1)
                rows.pop()
            return

        require(set(node) in ({"dual"}, {"farkas"}), f"Unknown node keys: {set(node)}")
        kind = next(iter(node))
        entries = node[kind]
        require(isinstance(entries, list), f"{kind} must be a list of [index, weight] pairs")
        total = [Q(0)] * nvar
        rhs = Q(0)
        l1 = Q(0)
        seen = set()
        for entry in entries:
            require(isinstance(entry, list) and len(entry) == 2, "Malformed multiplier entry")
            r_idx, w_raw = entry
            require(type(r_idx) is int and 0 <= r_idx < len(rows), f"Invalid row index {r_idx!r}")
            require(r_idx not in seen, f"Duplicate multiplier row index {r_idx}")
            seen.add(r_idx)
            w = parse_rational(w_raw)
            require(w >= 0, f"Negative multiplier {w}")
            l1 += w
            coeffs, r_rhs = rows[r_idx]
            rhs += w * r_rhs
            for j in range(nvar):
                if coeffs[j] != 0:
                    total[j] += w * coeffs[j]

        if l1 > stats["max_leaf_l1"]:
            stats["max_leaf_l1"] = l1

        if kind == "dual":
            d_pos = idx["D"]
            for j in range(nvar):
                req_val = Q(1) if j == d_pos else Q(0)
                require(
                    total[j] >= req_val,
                    f"Dual fails coordinate {names[j]}: {total[j]} < {req_val}",
                )
            require(rhs <= bound, f"Dual RHS {rhs} exceeds claimed bound {bound}")
            if stats["max_dual_rhs"] is None or rhs > stats["max_dual_rhs"]:
                stats["max_dual_rhs"] = rhs
            stats["dual_leaves"] += 1
        else:
            for j in range(nvar):
                require(total[j] >= 0, f"Farkas fails coordinate {names[j]}: {total[j]} < 0")
            require(rhs < 0, f"Farkas RHS {rhs} is not strictly negative")
            margin = -rhs
            if stats["min_farkas_margin"] is None or margin < stats["min_farkas_margin"]:
                stats["min_farkas_margin"] = margin
            stats["farkas_leaves"] += 1

    active_rows = list(base_rows)
    check_node(cert.get("tree"), active_rows, 0)

    if "primal" in cert:
        primal = cert["primal"]
        require(isinstance(primal, dict) and set(primal) <= set(names), "Malformed primal dict")
        point = [parse_rational(primal.get(nm, 0)) for nm in names]
        require(all(v >= 0 for v in point), "Primal has negative coordinate")
        require(point[idx["D"]] == bound, f"Primal D={point[idx['D']]} != bound {bound}")
        f_canon = canonical_f_values(point, d0, idx)
        for l_idx, fnm in enumerate(("A", "B", "C")):
            require(
                point[idx[fnm]] == f_canon[l_idx],
                f"Primal {fnm}={point[idx[fnm]]} is not canonical F_canon={f_canon[l_idx]}",
            )
        for r_i, row in enumerate(base_rows):
            require(satisfies(row, point), f"Primal violates base row {r_i}")
        stats["primal_disjunctions_checked"] = verify_primal_disjunctions(point, cfg, idx, nvar)
        stats["primal_verified"] = True
    elif require_primal:
        raise InvalidCertificate("Certificate requires a verified primal witness")

    stats["max_leaf_l1"] = str(stats["max_leaf_l1"])
    if stats["max_dual_rhs"] is not None:
        stats["max_dual_rhs"] = str(stats["max_dual_rhs"])
    if stats["min_farkas_margin"] is not None:
        stats["min_farkas_margin"] = str(stats["min_farkas_margin"])
    return stats


def verify_symmetric_witness(cfg: Dict[str, Any]) -> int:
    """Also verify the symmetric zero-tail witness (a1,a5)=(1/16,3/16), (b1,b4)=(c1,c4)=(3/16,3/16)."""
    names, idx = build_variable_layout(cfg["d0"])
    nvar = len(names)
    sym_primal = {
        "a1": "1/16", "a5": "3/16",
        "b1": "3/16", "b4": "3/16",
        "c1": "3/16", "c4": "3/16",
        "aV": "1/4", "bV": "3/8", "cV": "3/8",
        "A": "3/16", "B": "3/16", "C": "3/16",
        "D": "9/16",
    }
    point = [parse_rational(sym_primal.get(nm, 0)) for nm in names]
    base_rows = reconstruct_base_rows(cfg, idx, nvar)
    for r_i, row in enumerate(base_rows):
        require(satisfies(row, point), f"Symmetric 9/16 witness violates base row {r_i}")
    return verify_primal_disjunctions(point, cfg, idx, nvar)


def build_de_bruijn_leaf_fixture(template_cfg: Dict[str, Any]) -> Dict[str, Any]:
    """Construct a valid 1-leaf upper-bound fixture certifying D <= 2/3 via pair inequalities."""
    d0 = template_cfg["d0"]
    names, idx = build_variable_layout(d0)
    base_rows = reconstruct_base_rows(template_cfg, idx, len(names))
    pair_indices = [
        i for i, (vec, rhs) in enumerate(base_rows)
        if vec[idx["D"]] == Q(1) and rhs == Q(0) and sum(abs(c) for c in vec) == Q(3)
    ]
    require(len(pair_indices) == 3, "Expected 3 pair-bound base rows")
    dual_entries = [[0, "2/3"]] + [[pi, "1/3"] for pi in pair_indices]
    return {
        "schema": SCHEMA_NAME,
        "config": copy.deepcopy(template_cfg),
        "variables": names,
        "base_row_count": len(base_rows),
        "bound": "2/3",
        "tree": {"dual": dual_entries},
    }


def run_corruption_self_test(branch_cert: Dict[str, Any]) -> Tuple[int, int]:
    """Run positive controls on all 4 retained families and adversarial corruption rejection checks."""
    leaf_cert = build_de_bruijn_leaf_fixture(branch_cert["config"])
    verify_certificate(leaf_cert, require_primal=False)
    valid_leaf = copy.deepcopy(leaf_cert["tree"])
    d0 = leaf_cert["config"]["d0"]

    positive_splits = [
        ({"type": "gon", "masks": [1, 1, 1]}, 2),
        ({"type": "cl", "target": 1, "k": 2, "e1": [2], "e2": [2], "j_mask": 0}, 2),
        ({"type": "cl", "target": 2, "k": 2, "e1": [2], "e2": [2], "j_mask": 1 << d0}, 2),
        ({"type": "diffcl", "target": 2, "h": 1, "ell": 2, "e1": [1], "e2": [2], "j_mask": 0, "thinned": True}, 3),
        ({"type": "diffcl", "target": 0, "h": 2, "ell": 3, "e1": [2], "e2": [3], "j_mask": 0, "thinned": True}, 2),
        ({"type": "qcoll", "variant": "ap", "i": 0, "j": 1, "k": 2, "p": 2, "q_mask": 4, "m": 3, "e_k": [3]}, 3),
        ({"type": "qcoll", "variant": "ac", "i": 0, "j": 1, "k": 2, "p": 2, "q_mask": 4, "m": 3, "e_k": [3]}, 3),
    ]
    for sp, n_ch in positive_splits:
        ctrl = copy.deepcopy(leaf_cert)
        ctrl["tree"] = {"split": sp, "children": [copy.deepcopy(valid_leaf) for _ in range(n_ch)]}
        verify_certificate(ctrl, require_primal=False)

    cases: List[Tuple[str, Dict[str, Any], str, bool]] = []

    def graft(sp: Dict[str, Any], n_ch: int) -> Dict[str, Any]:
        c = copy.deepcopy(leaf_cert)
        c["tree"] = {"split": sp, "children": [copy.deepcopy(valid_leaf) for _ in range(n_ch)]}
        return c

    # 1. Dropped branch
    c = copy.deepcopy(branch_cert)
    c["tree"]["children"] = c["tree"]["children"][:1]
    cases.append(("dropped_branch", c, "children, got 1", True))

    # 2. Extra branch
    cases.append(("extra_branch", graft({"type": "gon", "masks": [1, 1, 1]}, 3), "requires 2 children, got 3", False))

    # 3-10. Every pruned / Tier-2 split type MUST be rejected
    for forbidden_type, n_ch in (
        ("hua", 1),
        ("modcoll", 3),
        ("modcoll3", 7),
        ("cop_elem", 3),
        ("coll_p", 2),
        ("st_qcoll", 4),
        ("cbp1", 7),
        ("salb_f", 4),
    ):
        cases.append((
            f"forbidden_split_{forbidden_type}",
            graft({"type": forbidden_type}, n_ch),
            "Forbidden or unsupported split type",
            False,
        ))

    # 11-18. Every pruned / Tier-2 config flag MUST be rejected if enabled
    for fkey in REQUIRED_FALSE_FLAGS:
        c = copy.deepcopy(leaf_cert)
        c["config"][fkey] = True
        cases.append((f"forbidden_flag_{fkey}", c, f"strictly forbids {fkey}=True", False))

    # 19. qcoll q_mask overlapping multiple of p
    cases.append((
        "qcoll_qmask_hits_p",
        graft({"type": "qcoll", "variant": "ap", "i": 0, "j": 1, "k": 2, "p": 3, "q_mask": 32, "m": 2, "e_k": [2]}, 3),
        "overlaps p=3",
        False,
    ))

    # 20. qcoll invalid variant
    cases.append((
        "qcoll_bad_variant",
        graft({"type": "qcoll", "variant": "xx", "i": 0, "j": 1, "k": 2, "p": 2, "q_mask": 4, "m": 2, "e_k": [2]}, 3),
        "Invalid qcoll variant",
        False,
    ))

    # 21. diffcl with h == ell
    cases.append((
        "diffcl_h_eq_ell",
        graft({"type": "diffcl", "target": 2, "h": 2, "ell": 2, "e1": [2], "e2": [2], "j_mask": 0, "thinned": True}, 2),
        "Invalid diffcl degrees",
        False,
    ))

    # 22. CL remainder group 0 with k=2
    cases.append((
        "cl_rem_with_k2",
        graft({"type": "cl", "target": 1, "k": 2, "e1": [0], "e2": [2], "j_mask": 1}, 2),
        "Remainder group 0",
        False,
    ))

    # 23. CL non-divisible multiplicity
    cases.append((
        "cl_nondivisible_mult",
        graft({"type": "cl", "target": 2, "k": 3, "e1": [2], "e2": [3], "j_mask": 1}, 2),
        "Invalid multiplicity 2 for degree 3",
        False,
    ))

    # 24. GoN mask missing group 1
    cases.append((
        "gon_missing_group1",
        graft({"type": "gon", "masks": [2, 1, 1]}, 2),
        "Invalid GoN mask",
        False,
    ))

    # 25. Empty dual leaf
    c = copy.deepcopy(leaf_cert)
    c["tree"] = {"dual": []}
    cases.append(("empty_leaf_dual", c, "Dual fails coordinate D", False))

    # 26. Negative multiplier
    c = copy.deepcopy(leaf_cert)
    c["tree"]["dual"][0][1] = "-1/100"
    cases.append(("negative_multiplier", c, "Negative multiplier", False))

    # 27. Out-of-range row index
    c = copy.deepcopy(leaf_cert)
    c["tree"]["dual"][0][0] = 999999
    cases.append(("invalid_row_index", c, "Invalid row index", False))

    # 28. Duplicate row index
    c = copy.deepcopy(leaf_cert)
    c["tree"]["dual"].append(list(c["tree"]["dual"][0]))
    cases.append(("duplicate_row_index", c, "Duplicate multiplier row index", False))

    # 29. Float multiplier rejected
    c = copy.deepcopy(leaf_cert)
    c["tree"]["dual"][0][1] = 0.5
    cases.append(("float_multiplier", c, "Unsupported rational type", False))

    # 30. Tightened false bound on real 9/16 tree
    c = copy.deepcopy(branch_cert)
    c["bound"] = str(parse_rational(c["bound"]) - Q(1, 10000))
    cases.append(("tightened_false_bound", c, "exceeds claimed bound", True))

    # 31. Inflated primal D on real 9/16 certificate
    c = copy.deepcopy(branch_cert)
    c["primal"]["D"] = "3/4"
    cases.append(("inflated_primal_D", c, "Primal D=", True))

    # 32. Non-canonical inflated primal A on real 9/16 certificate
    c = copy.deepcopy(branch_cert)
    c["primal"]["A"] = "1/4"
    cases.append(("non_canonical_primal_A", c, "is not canonical F_canon", True))

    # 33. Missing primal rejected when require_primal=True
    cases.append(("missing_primal_rejected", copy.deepcopy(leaf_cert), "requires a verified primal witness", True))

    for label, damaged, expected_msg, req_prim in cases:
        try:
            verify_certificate(damaged, require_primal=req_prim)
        except InvalidCertificate as exc:
            require(
                expected_msg in str(exc),
                f"Self-test '{label}' failed for wrong reason: got {exc!r}, expected substring {expected_msg!r}",
            )
            continue
        raise InvalidCertificate(f"Self-test FAILED: corruption '{label}' was wrongly accepted!")
    return len(positive_splits), len(cases)


def verify_manifest(cert_dir: Path, cert_name: str) -> str:
    manifest = cert_dir / "MANIFEST.sha256"
    require(manifest.exists(), f"Missing manifest: {manifest}")
    lines = [ln.strip() for ln in manifest.read_text().splitlines() if ln.strip() and not ln.strip().startswith("#")]
    require(len(lines) == 1, f"Expected 1 manifest entry, got {len(lines)}")
    parts = lines[0].split()
    require(len(parts) == 2 and parts[1] == cert_name, f"Malformed manifest line: {lines[0]!r}")
    expected_hex = parts[0]
    actual_hex = hashlib.sha256((cert_dir / cert_name).read_bytes()).hexdigest()
    require(actual_hex == expected_hex, f"SHA-256 mismatch: {actual_hex} != {expected_hex}")
    return actual_hex


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path)
    parser.add_argument("--self-test", action="store_true", help="Run positive controls and adversarial corruption tests")
    args = parser.parse_args()

    elem_root = Path(__file__).resolve().parent.parent
    cert_dir = elem_root / "certificates"
    cert_path = args.certificate if args.certificate is not None else (cert_dir / EXPECTED_CERT_FILE)
    require(cert_path.exists(), f"Certificate file not found: {cert_path}")

    cert = json.loads(cert_path.read_text())
    stats = verify_certificate(cert, require_primal=True)
    require(parse_rational(stats["bound"]) == EXPECTED_BOUND, f"Expected bound 9/16, got {stats['bound']}")
    require(parse_rational(stats["max_dual_rhs"]) == EXPECTED_BOUND, f"Expected max dual RHS 9/16, got {stats['max_dual_rhs']}")

    sym_checked = verify_symmetric_witness(cert["config"])

    print(
        f"PASS {cert_path.name} | D={stats['bound']} (max_dual_rhs={stats['max_dual_rhs']}) "
        f"| br={stats['branches']} dual={stats['dual_leaves']} fk={stats['farkas_leaves']} "
        f"depth={stats['max_depth']} max_L1={stats['max_leaf_l1']} "
        f"| splits={stats['split_types']} qcoll_vars={stats['qcoll_variants']} "
        f"| primal_checks={stats['primal_disjunctions_checked']} sym_checks={sym_checked}"
    )

    if args.certificate is None:
        digest = verify_manifest(cert_dir, EXPECTED_CERT_FILE)
        print(f"PASS MANIFEST.sha256: verified {digest[:16]}...  {EXPECTED_CERT_FILE}")
        summary_path = elem_root / "results" / "summary_9_16_pruned.json"
        if summary_path.exists():
            sdata = json.loads(summary_path.read_text())
            require(sdata["sha256"] == digest, "Summary sha256 mismatch")
            require(parse_rational(sdata["bound"]) == EXPECTED_BOUND, "Summary bound mismatch")
            require(sdata["branches"] == stats["branches"], "Summary branches mismatch")
            require(sdata["dual_leaves"] == stats["dual_leaves"], "Summary dual_leaves mismatch")
            require(sdata["farkas_leaves"] == stats["farkas_leaves"], "Summary farkas_leaves mismatch")
            require(sdata["max_depth"] == stats["max_depth"], "Summary max_depth mismatch")
            require(sdata["split_types"] == stats["split_types"], "Summary split_types mismatch")
            print(f"PASS {summary_path.name}: verified exact tree metadata + {len(sdata.get('ablations', []))} ablation rows")

    if args.self_test:
        n_pos, n_adv = run_corruption_self_test(cert)
        print(f"PASS corruption self-test: {n_pos} positive controls + {n_adv}/{n_adv} adversarial corruptions rejected")


if __name__ == "__main__":
    main()
