#!/usr/bin/env python3
"""
CAS exploration for the d=8 Cross V₂·V₃ C_5 bilinear piece.

`septic_d8_cross_V2_V3_poly` is the bilinear V₂·V₃ part of the mixed
second difference of `bch_quintic_term` (= C_5):

    Cross(V₂,V₃) := bch_5(x+V₂+V₃, y) − bch_5(x+V₂, y)
                  − bch_5(x+V₃, y) + bch_5(x, y)

at x = ½a+b, y = ½a, V₂ = ¼(a·b−b·a) [deg 2], V₃ = bch_cubic_term(½a,b)
[deg 3]. The deg-8 part is exactly the bilinear (one V₂, one V₃) term.

This script:
  1. builds `bch_quintic_term_bilin_diff` — the part of bch_quintic_term
     with exactly one V and one W placed at two distinct first-arg
     positions, summed over all ordered pairs (the custom infrastructure
     the Cross piece needs, analogous to `lin_diff` for single-V);
  2. specializes it at (x, V, W, y) = (½a+b, V₂, V₃, ½a);
  3. parses `septic_d8_cross_V2_V3_poly` from SymmetricQuintic.lean;
  4. checks the two degree-8 {a,b}-polynomials are identical;
  5. confirms the bilin part = deg-8 part of the mixed second difference,
     i.e. the Cross residual (mixed diff − bilin) is genuinely deg ≥ 9.
"""

import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_bch_quintic_term_taylor2 import (
    ncpoly_zero, ncpoly_a, ncpoly_b, ncpoly_add, ncpoly_scale, ncpoly_mul,
    ncpoly_from_scalar, extract_degree, bch_series,
)
import sympy as sp
from collections import defaultdict


def ncpoly_sub(p, q):
    return ncpoly_add(p, ncpoly_scale(q, -1))


def bilin_diff_poly(bch_poly):
    """Part of bch_poly with exactly one V and one W, at two distinct
    first-arg positions, summed over ordered pairs. Atoms of the result:
    0 = x, 1 = V, 2 = W, 3 = y."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0:
            continue
        base = tuple(0 if a == 0 else 3 for a in w)   # first→x, second→y
        xpos = [i for i, a in enumerate(w) if a == 0]
        for i in xpos:
            for j in xpos:
                if i == j:
                    continue
                nw = list(base)
                nw[i] = 1   # V
                nw[j] = 2   # W
                result[tuple(nw)] = result[tuple(nw)] + c
    return defaultdict(lambda: sp.Integer(0),
                       {w: c for w, c in result.items() if c != 0})


def substitute(p, subs):
    """Substitute a poly given subs[atom] -> {a,b}-poly."""
    r = ncpoly_zero()
    for word, coef in p.items():
        prod = ncpoly_from_scalar(1)
        for atom in word:
            prod = ncpoly_mul(prod, subs[atom])
        r = ncpoly_add(r, ncpoly_scale(prod, coef))
    return r


def parse_lean_def(path, name):
    with open(path) as f:
        lines = f.readlines()
    i = next(k for k, l in enumerate(lines)
             if re.match(rf'\s*noncomputable def {re.escape(name)}\b', l))
    while ':=' not in lines[i]:
        i += 1
    i += 1
    term_re = re.compile(r'\(\s*(-?\d+)\s*/\s*(\d+)\s*:\s*𝕂\s*\)\s*•\s*\(([^)]*)\)')
    poly = ncpoly_zero()
    for l in lines[i:]:
        m = term_re.search(l)
        if not m:
            if (l.strip() == '' or l.startswith('/-') or 'theorem' in l
                    or 'noncomputable def' in l or l.startswith('omit')
                    or l.startswith('set_option')):
                break
            continue
        num, den, letters = int(m.group(1)), int(m.group(2)), m.group(3)
        word = tuple(0 if t.strip() == 'a' else 1 for t in letters.split('*'))
        poly[word] = poly[word] + sp.Rational(num, den)
    return defaultdict(lambda: sp.Integer(0),
                       {w: c for w, c in poly.items() if c != 0})


def ncpoly_diff(p, q):
    r = ncpoly_zero()
    for w in set(p) | set(q):
        d = sp.nsimplify(p.get(w, 0) - q.get(w, 0))
        if d != 0:
            r[w] = d
    return r


def degs(p):
    return sorted(set(len(w) for w, c in p.items() if c != 0))


def nterms(p):
    return sum(1 for c in p.values() if c != 0)


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    # septic_d8_cross_V2_V3_poly moved here by the session-65 4-way split of
    # SymmetricQuintic.lean (was BCH/SymmetricQuintic.lean).
    LEAN = os.path.join(root, 'BCH', 'SymmetricSepticPieces.lean')

    a, b = ncpoly_a(), ncpoly_b()
    half = sp.Rational(1, 2)
    half_a = ncpoly_scale(a, half)
    x = ncpoly_add(half_a, b)                       # x = ½a + b
    y = half_a                                       # y = ½a
    V2 = ncpoly_scale(ncpoly_sub(ncpoly_mul(a, b), ncpoly_mul(b, a)),
                      sp.Rational(1, 4))             # V₂ = ¼(ab − ba)
    V3 = extract_degree(bch_series(half_a, b, 3), 3) # V₃ = bch_cubic_term(½a,b)

    bch5 = extract_degree(bch_series(a, b, 5), 5)
    bilin = bilin_diff_poly(bch5)
    print(f"  bch_quintic_term: {nterms(bch5)} words")
    print(f"  bch_quintic_term_bilin_diff: {nterms(bilin)} terms "
          f"(atoms x,V,W,y)")

    bilin_at = substitute(bilin, {0: x, 1: V2, 2: V3, 3: y})
    print(f"  bilin_diff(½a+b, V₂, V₃, ½a): {nterms(bilin_at)} terms, "
          f"degrees {degs(bilin_at)}")

    cross = parse_lean_def(LEAN, 'septic_d8_cross_V2_V3_poly')
    print(f"  septic_d8_cross_V2_V3_poly (parsed): {nterms(cross)} terms, "
          f"degrees {degs(cross)}")

    ok = True
    c1 = ncpoly_diff(bilin_at, cross)
    if nterms(c1) == 0:
        print("  ✓ Check 1: septic_d8_cross_V2_V3_poly = "
              "bch_quintic_term_bilin_diff(½a+b, V₂, V₃, ½a)")
    else:
        ok = False
        print(f"  ✗ Check 1 FAILED: mismatch by {nterms(c1)} terms")
        for w, c in list(c1.items())[:6]:
            print(f"      {w}: {c}")

    # Mixed second difference, full, and its deg-8 part.
    def sub2(p, sa, sb):
        return substitute(p, {0: sa, 1: sb})
    bch5_xV2V3 = sub2(bch5, ncpoly_add(ncpoly_add(x, V2), V3), y)
    bch5_xV2 = sub2(bch5, ncpoly_add(x, V2), y)
    bch5_xV3 = sub2(bch5, ncpoly_add(x, V3), y)
    bch5_x = sub2(bch5, x, y)
    mixed = ncpoly_add(ncpoly_sub(bch5_xV2V3, bch5_xV2),
                       ncpoly_sub(ncpoly_scale(bch5_xV3, -1), ncpoly_scale(bch5_x, -1)))
    mixed_d8 = extract_degree(mixed, 8)
    print(f"  mixed 2nd difference: {nterms(mixed)} terms, degrees {degs(mixed)}")

    c2 = ncpoly_diff(mixed_d8, cross)
    if nterms(c2) == 0:
        print("  ✓ Check 2: deg-8 part of the mixed 2nd difference = "
              "septic_d8_cross_V2_V3_poly")
    else:
        ok = False
        print(f"  ✗ Check 2 FAILED: mismatch by {nterms(c2)} terms")

    residual = ncpoly_sub(mixed, cross)
    rd = degs(residual)
    if rd and min(rd) >= 9:
        print(f"  ✓ Check 3: Cross residual (mixed − cross piece) "
              f"lives at degrees {rd} (all ≥ 9)")
    else:
        ok = False
        print(f"  ✗ Check 3: Cross residual degrees {rd}")

    print(f"\n  {'✓ ALL CHECKS PASSED' if ok else '✗ FAILURE'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
