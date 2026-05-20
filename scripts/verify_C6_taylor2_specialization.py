#!/usr/bin/env python3
"""
CAS verification for the k=6 Phase-3 specializations (C_6 single-V pieces).

Checks, with x = ½a + b, y = ½a:

  1. septic_d8_P3_C6_lin_poly(a, b) = bch_sextic_term_lin_diff(x, V_3, y)
     where V_3 = bch_cubic_term(½a, b)  [degree 3].

  2. septic_d7_P2_C6_lin_poly(a, b) = bch_sextic_term_lin_diff(x, V_2, y)
     where V_2 = ¼(a·b − b·a)            [degree 2, the deg-2 BCH coeff of
     bch(½a, b) = ½·[½a, b]].

The two Lean defs are parsed directly out of BCH/SymmetricQuintic.lean so
the check pins the identity to the exact Lean polynomials. Also reports
the residual degrees of bch_sextic_term_taylor2_remainder at each
specialization.
"""

import sys, re
sys.path.insert(0, '.')
from gen_bch_sextic_term_taylor2 import (
    ncpoly_zero, ncpoly_a, ncpoly_b, ncpoly_add, ncpoly_scale,
    ncpoly_mul, ncpoly_from_scalar, extract_degree, bch_series,
    lin_diff_poly, taylor2_remainder_poly,
)
import sympy as sp
from collections import defaultdict


def ncpoly_sub(p, q):
    return ncpoly_add(p, ncpoly_scale(q, -1))


def parse_lean_def(path, def_name):
    """Parse a `noncomputable def <name> ... := <terms>` body into an
    {a,b}-poly (atoms 0=a, 1=b)."""
    with open(path) as f:
        lines = f.readlines()
    start = None
    for i, ln in enumerate(lines):
        if re.match(rf'\s*noncomputable def {re.escape(def_name)}\b', ln):
            start = i
            break
    if start is None:
        raise RuntimeError(f"def {def_name} not found")
    # body begins after the `... :=` line
    j = start
    while ':=' not in lines[j]:
        j += 1
    j += 1
    term_re = re.compile(r'\(\s*(-?\d+)\s*/\s*(\d+)\s*:\s*𝕂\s*\)\s*•\s*\(([^)]*)\)')
    poly = ncpoly_zero()
    for ln in lines[j:]:
        m = term_re.search(ln)
        if not m:
            if ln.strip() == '' or ln.startswith('/-') or 'theorem' in ln \
               or 'noncomputable def' in ln or ln.startswith('omit') \
               or ln.startswith('set_option'):
                break
            continue
        num, den, letters = int(m.group(1)), int(m.group(2)), m.group(3)
        word = tuple(0 if t.strip() == 'a' else 1 for t in letters.split('*'))
        poly[word] = poly[word] + sp.Rational(num, den)
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in poly.items() if c != 0})


def substitute3(p, subs):
    """Substitute an {x=0,V=1,y=2}-poly given subs[atom] -> {a,b}-poly."""
    r = ncpoly_zero()
    for word, coef in p.items():
        prod = ncpoly_from_scalar(1)
        for atom in word:
            prod = ncpoly_mul(prod, subs[atom])
        r = ncpoly_add(r, ncpoly_scale(prod, coef))
    return r


def ncpoly_diff(p, q):
    r = ncpoly_zero()
    for w in set(p) | set(q):
        d = sp.nsimplify(p.get(w, 0) - q.get(w, 0))
        if d != 0:
            r[w] = d
    return r


def degs(p):
    return sorted(set(len(w) for w, c in p.items() if c != 0))


def main():
    LEAN = 'BCH/SymmetricQuintic.lean' if __import__('os').path.exists(
        'BCH/SymmetricQuintic.lean') else '../BCH/SymmetricQuintic.lean'

    a, b = ncpoly_a(), ncpoly_b()
    half = sp.Rational(1, 2)
    half_a = ncpoly_scale(a, half)
    x = ncpoly_add(half_a, b)            # x = ½a + b
    y = half_a                            # y = ½a

    bch6 = extract_degree(bch_series(a, b, 6), 6)
    lin = lin_diff_poly(bch6)             # bch_sextic_term_lin_diff, atoms {0,1,2}
    sec = taylor2_remainder_poly(bch6)

    ok = True

    # ---- d=8 P_3 C_6: V_3 = bch_cubic_term(½a, b) ----
    V3 = extract_degree(bch_series(half_a, b, 3), 3)
    lin_at_V3 = substitute3(lin, {0: x, 1: V3, 2: y})
    d8 = parse_lean_def(LEAN, 'septic_d8_P3_C6_lin_poly')
    print(f"  septic_d8_P3_C6_lin_poly: parsed {sum(1 for c in d8.values() if c!=0)} terms")
    c8 = ncpoly_diff(d8, lin_at_V3)
    if sum(1 for c in c8.values() if c != 0) == 0:
        print("  ✓ d=8 P_3 C_6: septic_d8_P3_C6_lin_poly = "
              "bch_sextic_term_lin_diff(½a+b, V_3, ½a)")
    else:
        ok = False
        nz = sum(1 for c in c8.values() if c != 0)
        print(f"  ✗ d=8 P_3 C_6 FAILED: mismatch by {nz} terms")
    sec_at_V3 = substitute3(sec, {0: x, 1: V3, 2: y})
    print(f"    residual taylor2_remainder(x,V_3,y) degrees: {degs(sec_at_V3)}")

    # ---- d=7 P_2 C_6: V_2 = ¼(a·b − b·a) ----
    V2 = ncpoly_scale(ncpoly_sub(ncpoly_mul(a, b), ncpoly_mul(b, a)),
                      sp.Rational(1, 4))
    lin_at_V2 = substitute3(lin, {0: x, 1: V2, 2: y})
    d7 = parse_lean_def(LEAN, 'septic_d7_P2_C6_lin_poly')
    print(f"  septic_d7_P2_C6_lin_poly: parsed {sum(1 for c in d7.values() if c!=0)} terms")
    c7 = ncpoly_diff(d7, lin_at_V2)
    if sum(1 for c in c7.values() if c != 0) == 0:
        print("  ✓ d=7 P_2 C_6: septic_d7_P2_C6_lin_poly = "
              "bch_sextic_term_lin_diff(½a+b, V_2, ½a)")
    else:
        ok = False
        nz = sum(1 for c in c7.values() if c != 0)
        print(f"  ✗ d=7 P_2 C_6 FAILED: mismatch by {nz} terms")
    sec_at_V2 = substitute3(sec, {0: x, 1: V2, 2: y})
    print(f"    residual taylor2_remainder(x,V_2,y) degrees: {degs(sec_at_V2)}")

    print(f"\n  {'✓ ALL CHECKS PASSED' if ok else '✗ FAILURE'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
