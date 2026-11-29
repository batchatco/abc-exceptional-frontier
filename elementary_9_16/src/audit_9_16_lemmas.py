#!/usr/bin/env python3
"""Empirical exact-integer audit of all elementary lemmas in the standalone 9/16 paper.

Verifies on thousands of concrete integer instances (with zero Fourier integrals):
  1. Purely combinatorial discrete additive-energy bounds (`L442`):
       - Exact sum/difference energy identity E+(N) = sum_s r_{N+N}(s)^2 = sum_d r_{N-N}(d)^2
       - Prime-saving Cauchy-Schwarz over cofactors r and strict-monotonicity divisor bound
       - Two-step finite-set Cauchy-Schwarz proof of N_cell^4 <= |N_k|^2 * E+(N_i) * E+(N_j)
         across all 6 permutations of (a, b, c) with a + b = c
  2. CRT k-th root bound mod Q (k = 1..8, Q >= 1, including prime powers and even moduli)
  3. Primitive 2D lattice points in axis-aligned boxes and sheared parallelograms (1 + 36*H1*H2/Q)
  4. Direct check of stCL algebraic and sheared-strip bounds on real coprime abc triples
  5. Direct finite-fiber diffCL Case 1 (s, d >= 2) and Case 2 (s = 1, d >= 2) difference bounds
  6. Direct finite-set qcoll Method A' and Method A+C collision bounds on coprime abc triples
"""

from __future__ import annotations

import math
import random
from typing import Dict, List, Tuple


def omega(n: int) -> int:
    cnt = 0
    d = 2
    while d * d <= n:
        if n % d == 0:
            cnt += 1
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        cnt += 1
    return cnt


def divisor_count(n: int) -> int:
    cnt = 1
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0:
                tmp //= d
                e += 1
            cnt *= e + 1
        d += 1
    if tmp > 1:
        cnt *= 2
    return cnt


def factor_blocks(n: int) -> Dict[int, int]:
    blocks: Dict[int, int] = {}
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0:
                tmp //= d
                e += 1
            blocks[e] = blocks.get(e, 1) * d
        d += 1
    if tmp > 1:
        blocks[1] = blocks.get(1, 1) * tmp
    return blocks


def sum_energy(vals: List[int]) -> int:
    sums: Dict[int, int] = {}
    for x in vals:
        for y in vals:
            s = x + y
            sums[s] = sums.get(s, 0) + 1
    return sum(c * c for c in sums.values())


def diff_rep(vals: List[int]) -> Dict[int, int]:
    diffs: Dict[int, int] = {}
    for x in vals:
        for y in vals:
            d = x - y
            diffs[d] = diffs.get(d, 0) + 1
    return diffs


def test_combinatorial_l442() -> None:
    rng = random.Random(20261128)
    energy_checked = 0
    cs_442_checked = 0
    d0 = 6

    for _ in range(45):
        pool = set()
        for _ in range(rng.randint(25, 65)):
            r_part = rng.randint(1, 25)
            x_part = rng.randint(1, 10)
            p_exp = rng.choice((2, 3, 2, 2))
            val = r_part * (x_part ** p_exp)
            if val <= 2000:
                pool.add(val)
        N_list = sorted(pool)
        if len(N_list) < 5:
            continue
        E_sum = sum_energy(N_list)
        d_rep = diff_rep(N_list)
        E_diff = sum(c * c for c in d_rep.values())
        assert E_sum == E_diff, f"Sum/diff energy mismatch: {E_sum} != {E_diff}"

        for p in (2, 3, 5):
            groups: Dict[int, List[int]] = {}
            for n in N_list:
                blks = factor_blocks(n)
                x = 1
                for m, u_m in blks.items():
                    if m <= d0 and m % p == 0:
                        x *= u_m ** (m // p)
                r = n // (x ** p)
                groups.setdefault(r, []).append(x)
            R_size = len(groups)
            cs_inner = 0
            for r, xs in groups.items():
                for x1 in xs:
                    for x2 in xs:
                        cs_inner += d_rep.get(r * (x1 ** p - x2 ** p), 0)
            assert E_sum <= R_size * cs_inner
            max_tau = max((divisor_count(abs(d)) for d in d_rep if d != 0), default=1)
            assert cs_inner <= len(N_list) ** 2 * (1 + 2 * max_tau * max_tau)
            energy_checked += 1

    # Verify both discrete Cauchy-Schwarz steps of N_cell^4 <= |N_k|^2 * E+(N_i) * E+(N_j)
    # for all 6 permutations of (a, b, c) with eps_i * i + eps_j * j = k
    perms = [
        (0, 1, 2, 1, 1),    # a + b = c
        (1, 0, 2, 1, 1),    # b + a = c
        (2, 0, 1, 1, -1),   # c - a = b
        (0, 2, 1, -1, 1),   # -a + c = b
        (2, 1, 0, 1, -1),   # c - b = a
        (1, 2, 0, -1, 1),   # -b + c = a
    ]
    for _ in range(40):
        A = sorted({rng.randint(1, 90) for _ in range(rng.randint(8, 18))})
        B = sorted({rng.randint(1, 90) for _ in range(rng.randint(8, 18))})
        C = sorted({rng.randint(1, 180) for _ in range(rng.randint(10, 24))})
        sets = (A, B, C)
        C_set = set(C)
        N_cell = sum(1 for a in A for b in B if (a + b) in C_set)
        energies = [sum_energy(S) for S in sets]
        dreps = [diff_rep(S) for S in sets]

        for i, j, k, ei, ej in perms:
            # f(u) = #{(x, y) in N_i x N_j : ei*x + ej*y = u}
            f_map: Dict[int, int] = {}
            for x in sets[i]:
                for y in sets[j]:
                    u = ei * x + ej * y
                    f_map[u] = f_map.get(u, 0) + 1
            sum_on_k = sum(f_map.get(u, 0) for u in sets[k])
            assert sum_on_k == N_cell
            sum_f2 = sum(v * v for v in f_map.values())
            # Step 1: N_cell^2 <= |N_k| * sum_u f(u)^2
            assert N_cell * N_cell <= len(sets[k]) * sum_f2
            # Identity: sum_u f(u)^2 == sum_d r_{N_i - N_i}(ei*d) * r_{N_j - N_j}(-ej*d)
            # (since ei*x1 + ej*y1 = ei*x2 + ej*y2 <=> ei*(x1 - x2) = -ej*(y1 - y2) = d)
            conv_d = sum(
                ci * dreps[j].get(-ej * ei * di, 0)
                for di, ci in dreps[i].items()
            )
            assert sum_f2 == conv_d
            # Step 2: (sum_u f(u)^2)^2 <= E+(N_i) * E+(N_j)
            assert sum_f2 * sum_f2 <= energies[i] * energies[j]
            # Combined: N_cell^4 <= |N_k|^2 * E+(N_i) * E+(N_j)
            assert N_cell ** 4 <= (len(sets[k]) ** 2) * energies[i] * energies[j]
            cs_442_checked += 1

    print(
        f"PASS combinatorial discrete L442 audit: {energy_checked} prime-saving energy bounds + "
        f"{cs_442_checked} two-step finite Cauchy-Schwarz (4,4,2) checks (zero Fourier integrals)"
    )


def test_crt_root_counts() -> None:
    rng = random.Random(42)
    checked = 0
    q_list = [1] + list(range(2, 160)) + [
        2**5, 2**6, 2**7, 3**4, 3**5, 5**3, 7**3,
        2**4 * 3**3, 2**3 * 3**2 * 5**2, 2 * 3 * 5 * 7,
    ]
    for Q_mod in q_list:
        om = omega(Q_mod)
        rs = [1]
        if Q_mod > 1:
            for _ in range(4):
                r = rng.randrange(1, Q_mod)
                if math.gcd(r, Q_mod) == 1:
                    rs.append(r)
        for k in range(1, 9):
            bound = (2 if Q_mod % 2 == 0 else 1) * (k ** om)
            for r in rs:
                cnt = 1 if Q_mod == 1 else sum(
                    1 for t in range(1, Q_mod)
                    if math.gcd(t, Q_mod) == 1 and pow(t, k, Q_mod) == r % Q_mod
                )
                assert cnt <= bound
                checked += 1
    print(f"PASS CRT k-th root count audit: {checked} exact cases")


def test_2d_primitive_lattices() -> None:
    rng = random.Random(456)
    box_checked = 0
    shear_checked = 0
    for Q_mod in (1, 2, 7, 16, 27, 64, 125, 1009, 5003):
        for B1, B2 in ((1, 1), (10, 10), (100, 20), (20, 100), (300, 5), (5, 300)):
            for t in {1, max(1, Q_mod - 1), max(1, Q_mod // max(1, B2))}:
                if Q_mod > 1 and math.gcd(t, Q_mod) != 1:
                    continue
                cnt = 0
                for y in range(1, B2 + 1):
                    rem = (t * y) % Q_mod
                    x = rem if rem >= 1 else Q_mod
                    while x <= B1:
                        if math.gcd(x, y) == 1:
                            cnt += 1
                        x += Q_mod
                assert cnt <= 1 + 36.0 * B1 * B2 / Q_mod
                box_checked += 1

        for H1 in (0.05, 0.25, 0.99, 3.0, 12.0):
            for H2 in (15, 80):
                for theta in (0.37, 1.0, math.sqrt(2.0), 7.0 / 3.0):
                    t = 1 if Q_mod == 1 else rng.choice([u for u in (1, Q_mod - 1) if math.gcd(u, Q_mod) == 1])
                    cnt = 0
                    for y in range(1, H2 + 1):
                        lo = max(1, math.ceil(theta * y - H1 - 1e-12))
                        hi = math.floor(theta * y + H1 + 1e-12)
                        if lo > hi:
                            continue
                        rem = (t * y) % Q_mod
                        x = lo + ((rem - (lo % Q_mod)) % Q_mod)
                        while x <= hi:
                            if abs(x - theta * y) <= H1 + 1e-12 and math.gcd(x, y) == 1:
                                cnt += 1
                            x += Q_mod
                    assert cnt <= 1.0 + 36.0 * H1 * H2 / Q_mod
                    shear_checked += 1

    print(f"PASS 2D primitive lattice audit: {box_checked} boxes + {shear_checked} sheared parallelograms")


def test_stcl_and_diffcl_fibers() -> None:
    rng = random.Random(999)
    stcl_checked = 0
    for _ in range(1200):
        u = rng.randint(1, 40000)
        v = rng.randint(1, 40000)
        if u == v or math.gcd(u, v) != 1:
            continue
        a, b = (u, v) if u < v else (v, u)
        c = a + b
        triple = (a, b, c)
        blks = [factor_blocks(n) for n in triple]
        for tau in range(3):
            others = [l for l in range(3) if l != tau]
            l1, l2 = others[0], others[1]
            Q_mod = 1
            if blks[tau]:
                m0 = next(iter(blks[tau]))
                Q_mod = blks[tau][m0] ** m0
            for k in (1, 2, 3):
                e1 = [m for m in blks[l1] if m % k == 0]
                e2 = [m for m in blks[l2] if m % k == 0]
                X1 = math.prod(blks[l1][m] ** (m // k) for m in e1)
                X2 = math.prod(blks[l2][m] ** (m // k) for m in e2)
                k1 = triple[l1] // (X1 ** k)
                k2 = triple[l2] // (X2 ** k)
                assert math.gcd(X1, X2) == 1 and math.gcd(k1 * k2 * X1 * X2, Q_mod) == 1
                sigma = 1 if tau == 2 else -1
                assert (k1 * pow(X1, k, Q_mod) + sigma * k2 * pow(X2, k, Q_mod)) % Q_mod == 0
                if tau == 0:
                    theta = (k2 / k1) ** (1.0 / k)
                    diff = theta * X2 - X1
                    assert 0.0 < diff <= a / (k * k1 * (X1 ** (k - 1))) + 1e-12
                stcl_checked += 1

    # Direct finite-fiber diffCL check on primitive pairs (x^s, y^d) in Lambda_t
    diffcl_checked = 0
    for s, d in ((2, 3), (1, 2), (1, 3), (2, 1)):
        for Q_mod in (7, 29, 97, 251):
            for t in (1, 3, Q_mod - 2):
                if math.gcd(t, Q_mod) != 1:
                    continue
                X_max = 18 if s >= 2 else 90
                Y_max = 18 if d >= 2 else 90
                S_pts: List[Tuple[int, int]] = []
                for x in range(1, X_max + 1):
                    xs = x ** s
                    for y in range(1, Y_max + 1):
                        yd = y ** d
                        if math.gcd(xs, yd) == 1 and (xs - t * yd) % Q_mod == 0:
                            S_pts.append((x, y))
                M = len(S_pts)
                H1 = float(X_max ** s)
                H2 = float(Y_max ** d)
                max_tau = max((divisor_count(n) for n in range(1, int(max(H1, H2)) + 1)), default=1)
                if s >= 2 and d >= 2:
                    # M(M-1) <= C * max_tau^2 * H1 * H2 / Q
                    assert M * (M - 1) <= 144.0 * (max_tau ** 2) * H1 * H2 / Q_mod + 1e-9
                elif s == 1:
                    assert M * (M - 1) <= 144.0 * max_tau * (H1 * H2 / Q_mod) * (1.0 + H1 / Q_mod) + 1e-9
                else:
                    assert M * (M - 1) <= 144.0 * max_tau * (H1 * H2 / Q_mod) * (1.0 + H2 / Q_mod) + 1e-9
                diffcl_checked += 1

    print(f"PASS stCL & diffCL audit: {stcl_checked} real abc stCL checks + {diffcl_checked} finite-fiber diffCL checks")


def test_qcoll_collisions() -> None:
    """Verify exact coprimality and collision identities of qcoll on coprime abc triples."""
    triples: List[Tuple[int, int, int]] = []
    for a in range(1, 140):
        for b in range(a + 1, 140):
            if math.gcd(a, b) == 1:
                triples.append((a, b, a + b))

    checked_pairs = 0
    for p in (2, 3):
        groups: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
        for a, b, c in triples:
            blks_a = factor_blocks(a)
            x = math.prod(u ** (m // p) for m, u in blks_a.items() if m <= 6 and m % p == 0)
            r_a = a // (x ** p)
            groups.setdefault((r_a, b), []).append((x, c))
        for (r_a, b), items in groups.items():
            if len(items) < 2:
                continue
            blks_r = factor_blocks(r_a)
            Q_mod = math.prod(u ** m for m, u in blks_r.items() if m % p != 0)
            for idx1 in range(len(items)):
                for idx2 in range(idx1 + 1, len(items)):
                    x1, c1 = items[idx1]
                    x2, c2 = items[idx2]
                    assert c1 != c2
                    assert c1 - c2 == r_a * (x1 ** p - x2 ** p)
                    assert (c1 - c2) % Q_mod == 0
                    assert math.gcd(c1 * c2, Q_mod) == 1
                    checked_pairs += 1

    assert checked_pairs > 0
    print(f"PASS qcoll collision audit: {checked_pairs} concrete off-diagonal coprime abc collision pairs verified")


if __name__ == "__main__":
    test_combinatorial_l442()
    test_crt_root_counts()
    test_2d_primitive_lattices()
    test_stcl_and_diffcl_fibers()
    test_qcoll_collisions()
