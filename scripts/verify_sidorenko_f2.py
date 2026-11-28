#!/usr/bin/env python3
r"""Standalone verification of the counterexample to Frederickson-Yepremyan Conjecture 1.12
(arXiv:2308.13489v1 / Quart. J. Math. 76(1) (2025), 77-94; restated in arXiv:2610.02177v1):
"Every affine configuration over F_2 is Sidorenko."

Uses only the Python standard library and exact integer / rational arithmetic:
  1. Reconstructs affine relations (even-size subsets summing to 0) and rank_aff directly from
     the paper's definitions and verifies rank_aff(B_7) = 4 for B_7 = F_2^3 \ {(1,1,1)}.
  2. Verifies on all 16 subsets of F_2^2 and 40 random subsets of F_2^3 that the literal
     homomorphism count equals the 4-tuple count (and the 3-equation XOR count of arXiv:2610.02177).
  3. Evaluates the 120-point elliptic quadric Q in F_2^8 exactly:
       |Q| = 120,  hom_aff(B_7, Q) = 20,920,320 < 120^7 / 2^24 = 21,357,421.875.
  4. Verifies the closed form N^4 * 2^{-7} * (1 + 8e + 35e^2 + 56e^3 + 28e^4) with e = -2^{-m}
     against exact enumeration for m = 1, 2, 3, 4 and checks strict violation for m = 4..40.
"""
from __future__ import annotations

import itertools
import random
from fractions import Fraction


def xor_all(vals) -> int:
    acc = 0
    for v in vals:
        acc ^= v
    return acc


B7 = [p for p in range(8) if p != 0b111]


def affine_relations(B: list[int]) -> list[tuple[int, ...]]:
    rels = []
    for k in range(2, len(B) + 1, 2):
        for idx in itertools.combinations(range(len(B)), k):
            if xor_all(B[i] for i in idx) == 0:
                rels.append(idx)
    return rels


def rank_aff(B: list[int]) -> int:
    best = 0
    for k in range(len(B) + 1):
        for sub in itertools.combinations(B, k):
            if not affine_relations(list(sub)):
                best = max(best, k)
    return best


def hom_literal(A: list[int], rels: list[tuple[int, ...]]) -> int:
    A_sorted = sorted(A)
    cnt = 0
    for phi in itertools.product(A_sorted, repeat=len(B7)):
        if all(xor_all(phi[i] for i in rel) == 0 for rel in rels):
            cnt += 1
    return cnt


def hom_fast(A: list[int], n: int) -> int:
    """Exact count of 4-tuples (y0, y1, y2, y3) in A^4 with y0^y1^y2, y0^y1^y3, y0^y2^y3 in A."""
    N = 1 << n
    mask_A = 0
    for x in A:
        mask_A |= 1 << x
    shifted = []
    for t in range(N):
        m = 0
        for x in A:
            if (mask_A >> (x ^ t)) & 1:
                m |= 1 << x
        shifted.append(m)
    total = 0
    for y0 in A:
        for y1 in A:
            c_mask = shifted[y0 ^ y1]
            cm = c_mask
            while cm:
                lsb = cm & -cm
                y2 = lsb.bit_length() - 1
                total += (c_mask & shifted[y0 ^ y2]).bit_count()
                cm ^= lsb
    return total


def elliptic_quadric_zero_set(m: int) -> list[int]:
    """Q_m = {x in F_2^{2m} : x0 + x1 + x0*x1 + sum_{i=1}^{m-1} x_{2i}*x_{2i+1} = 0}."""
    pts = []
    for x in range(1 << (2 * m)):
        b0 = x & 1
        b1 = (x >> 1) & 1
        val = b0 ^ b1 ^ (b0 & b1)
        for i in range(1, m):
            val ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        if val == 0:
            pts.append(x)
    return pts


def closed_form(m: int) -> int:
    N = 1 << (2 * m)
    e = Fraction(-1, 1 << m)
    val = Fraction(N**4, 128) * (1 + 8 * e + 35 * e**2 + 56 * e**3 + 28 * e**4)
    assert val.denominator == 1
    return int(val)


def main() -> None:
    rels = affine_relations(B7)
    assert len(rels) == 7 and all(len(r) == 4 for r in rels)
    assert rank_aff(B7) == 4
    print("[OK] |B_7| = 7, rank_aff(B_7) = 4, 7 four-point plane relations verified.")

    for mask in range(16):
        A = [x for x in range(4) if (mask >> x) & 1]
        assert hom_literal(A, rels) == hom_fast(A, 2)
    rng = random.Random(20261128)
    for _ in range(40):
        A = rng.sample(range(8), rng.randint(1, 5))
        assert hom_literal(A, rels) == hom_fast(A, 3)
    print("[OK] Literal affine-homomorphism count matches fast 4-tuple count across 56 test hosts.")

    for m in (1, 2, 3, 4):
        Q = elliptic_quadric_zero_set(m)
        N = 1 << (2 * m)
        h = hom_fast(Q, 2 * m)
        cf = closed_form(m)
        assert h == cf, (m, h, cf)
        lhs = len(Q) ** 7 * (N**4)
        rhs = h * (N**7)
        ratio = h / ((len(Q) / N) ** 7 * (N**4))
        print(f"  m={m} (n={2*m}, |Q|={len(Q)}): hom_aff={h:,}, ratio={ratio:.6f}, violates={lhs > rhs}")
        if m <= 3:
            assert lhs <= rhs
        else:
            assert len(Q) == 120 and h == 20_920_320 and lhs > rhs

    for m in range(4, 41):
        e = Fraction(-1, 1 << m)
        poly = 1 + 8 * e + 35 * e**2 + 56 * e**3 + 28 * e**4
        bound = (1 + e) ** 7
        assert poly < bound, m
    print("[OK] Closed form matches m=1..4 exactly and strictly violates Sidorenko for all m >= 4.")


if __name__ == "__main__":
    main()
