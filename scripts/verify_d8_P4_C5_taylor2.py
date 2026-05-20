#!/usr/bin/env python3
"""
CAS verification for the d=8 P_4_C_5 second-order Taylor specialization.

Mirrors the d=7 P_3_C_5 Phase-3 work (`septic_d7_P3_C5_lin_poly_eq_lin_diff`,
`septic_d7_P3_C5_residual_eq_taylor2`, `norm_septic_d7_P3_C5_residual_le`),
one degree higher and with V_4 instead of V_3.

Checks, with x = ½a + b, V_4 = bch_quartic_term(½a, b), y = ½a:

  1. septic_d8_P4_poly(a, b) = bch_quintic_term_lin_diff(x, V_4, y)
       — the specialization identity. Both sides are deg-8 polys in {a, b}.

  2. bch_quintic_term(x + V_4, y) - bch_quintic_term(x, y) - septic_d8_P4_poly
       = bch_quintic_term_taylor2_remainder(x, V_4, y)
       — the residual identity.

  3. bch_quintic_term_taylor2_remainder(x, V_4, y) has only terms of
     degree ≥ 11 (V_4 has degree 4; each of the ≥2 V's adds degree 4,
     replacing a degree-1 z-letter: k=2 -> 11, k=3 -> 14, k=4 -> 17).
     Hence the residual is O(s^11) ⊂ O(s^9).
"""

import sympy as sp
from collections import defaultdict
from itertools import combinations
import sys


def ncpoly_zero(): return defaultdict(lambda: sp.Integer(0))
def ncpoly_from_scalar(c):
    r = ncpoly_zero(); c = sp.sympify(c)
    if c != 0: r[()] = c
    return r
def ncpoly_a(): r = ncpoly_zero(); r[(0,)] = sp.Integer(1); return r
def ncpoly_b(): r = ncpoly_zero(); r[(1,)] = sp.Integer(1); return r
def ncpoly_add(p, q):
    r = ncpoly_zero()
    for w, c in p.items(): r[w] = r[w] + c
    for w, c in q.items(): r[w] = r[w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in r.items() if c != 0})
def ncpoly_scale(p, c):
    c = sp.sympify(c)
    if c == 0: return ncpoly_zero()
    return defaultdict(lambda: sp.Integer(0), {w: c * v for w, v in p.items()})
def ncpoly_sub(p, q): return ncpoly_add(p, ncpoly_scale(q, -1))
def ncpoly_mul(p, q):
    r = ncpoly_zero()
    for wp, cp in p.items():
        for wq, cq in q.items():
            r[wp + wq] = r[wp + wq] + cp * cq
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in r.items() if c != 0})
def ncpoly_truncate(p, mx):
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in p.items() if len(w) <= mx})
def ncpoly_exp(x, mx):
    r = ncpoly_from_scalar(1); xp = ncpoly_from_scalar(1)
    for k in range(1, mx+1):
        xp = ncpoly_truncate(ncpoly_mul(xp, x), mx)
        r = ncpoly_add(r, ncpoly_scale(xp, sp.Rational(1, sp.factorial(k))))
    return r
def ncpoly_log_one_plus(x, mx):
    r = ncpoly_zero(); xp = ncpoly_from_scalar(1)
    for k in range(1, mx+1):
        xp = ncpoly_truncate(ncpoly_mul(xp, x), mx)
        sign = sp.Integer(1) if k % 2 == 1 else sp.Integer(-1)
        r = ncpoly_add(r, ncpoly_scale(xp, sign / sp.Integer(k)))
    return r
def extract_degree(p, k):
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in p.items() if len(w) == k})
def bch_series(x, y, mx):
    ex = ncpoly_exp(x, mx); ey = ncpoly_exp(y, mx)
    pd = ncpoly_truncate(ncpoly_mul(ex, ey), mx)
    m1 = defaultdict(lambda: sp.Integer(0), {w: c for w, c in pd.items() if w != ()})
    return ncpoly_log_one_plus(m1, mx)


# ---- Phase-1 lin_diff / taylor2_remainder generators (atoms 0=x,1=V,2=y) ----

def substitute_at(w, positions, replacement_atom):
    result = list(w)
    for i in positions:
        result[i] = replacement_atom
    return tuple(result)

def word_in_xVy(w_in_zy):
    """Map abstract bch first-arg atom 0(z) -> x(0), second-arg atom 1(y) -> y(2)."""
    return tuple(0 if a == 0 else 2 for a in w_in_zy)

def lin_diff_poly(bch_poly):
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        x_positions = [i for i, a in enumerate(w) if a == 0]
        for i in x_positions:
            new_w = substitute_at(w_xVy, [i], 1)
            result[new_w] = result[new_w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})

def taylor2_remainder_poly(bch_poly):
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        x_positions = [i for i, a in enumerate(w) if a == 0]
        for k in range(2, len(x_positions) + 1):
            for S in combinations(x_positions, k):
                new_w = substitute_at(w_xVy, S, 1)
                result[new_w] = result[new_w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})


def substitute3(p, subs):
    """Substitute a poly in atoms {0,1,2} given subs[atom] -> {a,b}-poly."""
    result = ncpoly_zero()
    for word, coef in p.items():
        prod = ncpoly_from_scalar(1)
        for atom in word:
            prod = ncpoly_mul(prod, subs[atom])
        result = ncpoly_add(result, ncpoly_scale(prod, coef))
    return result

def substitute2(p, sub_a, sub_b):
    return substitute3(p, {0: sub_a, 1: sub_b})


def ncpoly_diff(p, q):
    r = ncpoly_zero()
    for w in set(p.keys()) | set(q.keys()):
        d = sp.nsimplify(p.get(w, 0) - q.get(w, 0))
        if d != 0:
            r[w] = d
    return r

def summarize(p, label):
    nz = [(w, c) for w, c in p.items() if c != 0]
    if not nz:
        print(f"  {label}: 0 non-zero terms", file=sys.stderr)
        return
    LCM = 1
    for _, c in nz:
        LCM = sp.lcm(LCM, sp.denom(sp.nsimplify(c)))
    LCM = int(LCM)
    sum_abs = sum(abs(int(sp.nsimplify(c * LCM))) for _, c in nz)
    degs = sorted(set(len(w) for w, _ in nz))
    print(f"  {label}: {len(nz)} terms, LCM = {LCM}, Σ|num| = {sum_abs}, "
          f"Σ|num|/LCM ≈ {sum_abs/LCM:.4f}, degs = {degs}", file=sys.stderr)


def main():
    a, b = ncpoly_a(), ncpoly_b()
    half = sp.Rational(1, 2)
    half_a = ncpoly_scale(a, half)
    x = ncpoly_add(half_a, b)          # x = ½a + b
    y = half_a                          # y = ½a

    # V_4 = bch_quartic_term(½a, b)
    V4 = extract_degree(bch_series(half_a, b, 4), 4)
    summarize(V4, "V_4 = bch_quartic_term(½a, b)")

    # Abstract bch_quintic_term in (z, y) = atoms (0, 1).
    bch5 = extract_degree(bch_series(a, b, 5), 5)
    summarize(bch5, "bch_quintic_term abstract (z, y)")

    lin = lin_diff_poly(bch5)
    sec = taylor2_remainder_poly(bch5)
    summarize(lin, "bch_quintic_term_lin_diff abstract (x, V, y)")
    summarize(sec, "bch_quintic_term_taylor2_remainder abstract (x, V, y)")

    subs = {0: x, 1: V4, 2: y}
    lin_at = substitute3(lin, subs)
    sec_at = substitute3(sec, subs)
    summarize(lin_at, "lin_diff(x, V_4, y)")
    summarize(sec_at, "taylor2_remainder(x, V_4, y)")

    # septic_d8_P4_poly = deg-8 part of bch_quintic_term(x+V_4, y) - bch_quintic_term(x, y).
    diff = ncpoly_sub(substitute2(bch5, ncpoly_add(x, V4), y),
                      substitute2(bch5, x, y))
    summarize(diff, "bch_quintic_term(x+V_4, y) - bch_quintic_term(x, y) (FULL)")
    P4 = extract_degree(diff, 8)
    summarize(P4, "septic_d8_P4_poly (deg-8 part of diff)")

    ok = True

    # Check 1: specialization identity.
    c1 = ncpoly_diff(P4, lin_at)
    if sum(1 for c in c1.values() if c != 0) == 0:
        print("  ✓ Check 1: septic_d8_P4_poly = bch_quintic_term_lin_diff(x, V_4, y)",
              file=sys.stderr)
    else:
        ok = False
        print(f"  ✗ Check 1 FAILED: mismatch by "
              f"{sum(1 for c in c1.values() if c != 0)} terms", file=sys.stderr)

    # Check 2: residual identity.
    residual = ncpoly_sub(diff, P4)
    c2 = ncpoly_diff(residual, sec_at)
    if sum(1 for c in c2.values() if c != 0) == 0:
        print("  ✓ Check 2: (full diff − septic_d8_P4_poly) = "
              "taylor2_remainder(x, V_4, y)", file=sys.stderr)
    else:
        ok = False
        print(f"  ✗ Check 2 FAILED: mismatch by "
              f"{sum(1 for c in c2.values() if c != 0)} terms", file=sys.stderr)

    # Check 3: residual degrees.
    degs = sorted(set(len(w) for w, c in sec_at.items() if c != 0))
    if degs and min(degs) >= 11:
        print(f"  ✓ Check 3: residual lives at degrees {degs} (all ≥ 11, "
              f"so O(s^11) ⊂ O(s^9))", file=sys.stderr)
    else:
        ok = False
        print(f"  ✗ Check 3 FAILED: residual degrees {degs}", file=sys.stderr)

    print(f"\n  {'✓ ALL CHECKS PASSED' if ok else '✗ FAILURE'}", file=sys.stderr)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
