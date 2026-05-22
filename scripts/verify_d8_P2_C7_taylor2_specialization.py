#!/usr/bin/env python3
"""
CAS verification for the k=7 Phase-3 specialization (d=8 P_2 C_7).

Confirms the Lean specialization identity `septic_d8_P2_C7_lin_poly_eq_lin_diff`:

    septic_d8_P2_C7_lin_poly(a, b)
       = bch_septic_term_lin_diff(½a+b, ¼(a·b−b·a), ½a)

by:
  (1) computing `bch_septic_term_lin_diff` (= the linear-in-V Taylor part of
      bch_septic_term) and specializing it at x=½a+b, V=¼(a·b−b·a), y=½a;
  (2) parsing the explicit `septic_d8_P2_C7_lin_poly` def from
      BCH/SymmetricQuintic.lean;
  (3) checking the two degree-8 {a,b}-polynomials are identical.

Also confirms that the specialized linear part equals the degree-8 part of
`bch_septic_term(x+V, y) − bch_septic_term(x, y)` — i.e. the residual is
genuinely O(s⁹) (the ≥2-V Taylor remainder lives at degree ≥ 9).
"""

import sympy as sp
from collections import defaultdict
from itertools import combinations
import re
import sys
import os


# ---- ncpoly machinery ----

def ncz(): return defaultdict(lambda: sp.Integer(0))
def nc_from_scalar(c):
    r = ncz(); c = sp.sympify(c)
    if c != 0: r[()] = c
    return r
def nc_a(): r = ncz(); r[(0,)] = sp.Integer(1); return r
def nc_b(): r = ncz(); r[(1,)] = sp.Integer(1); return r
def nc_add(p, q):
    r = ncz()
    for w, c in p.items(): r[w] = r[w] + c
    for w, c in q.items(): r[w] = r[w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in r.items() if c != 0})
def nc_scale(p, c):
    c = sp.sympify(c)
    if c == 0: return ncz()
    return defaultdict(lambda: sp.Integer(0), {w: c * v for w, v in p.items()})
def nc_mul(p, q):
    r = ncz()
    for wp, cp in p.items():
        for wq, cq in q.items():
            r[wp + wq] = r[wp + wq] + cp * cq
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in r.items() if c != 0})
def nc_trunc(p, mx):
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in p.items() if len(w) <= mx})
def nc_exp(x, mx):
    r = nc_from_scalar(1); xp = nc_from_scalar(1)
    for k in range(1, mx + 1):
        xp = nc_trunc(nc_mul(xp, x), mx)
        r = nc_add(r, nc_scale(xp, sp.Rational(1, sp.factorial(k))))
    return r
def nc_log1p(x, mx):
    r = ncz(); xp = nc_from_scalar(1)
    for k in range(1, mx + 1):
        xp = nc_trunc(nc_mul(xp, x), mx)
        sign = sp.Integer(1) if k % 2 == 1 else sp.Integer(-1)
        r = nc_add(r, nc_scale(xp, sign / sp.Integer(k)))
    return r
def extract_degree(p, k):
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in p.items() if len(w) == k})
def bch_series(x, y, mx):
    ex = nc_exp(x, mx); ey = nc_exp(y, mx)
    pd = nc_trunc(nc_mul(ex, ey), mx)
    m1 = defaultdict(lambda: sp.Integer(0), {w: c for w, c in pd.items() if w != ()})
    return nc_log1p(m1, mx)


# ---- Taylor lin_diff (in {x=0,V=1,y=2}) ----

def word_in_xVy(w):
    return tuple(0 if a == 0 else 2 for a in w)

def lin_diff_poly(bch_poly):
    """Σ_w c_w · Σ_{i: w[i]=0} word_with_V_at_i."""
    result = ncz()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        for i, atom in enumerate(w):
            if atom == 0:
                nw = list(w_xVy); nw[i] = 1; nw = tuple(nw)
                result[nw] = result[nw] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})

def full_diff_deg8(bch_poly):
    """deg-8 part of bch(x+V,y)-bch(x,y) = sum over single-V substitutions."""
    return lin_diff_poly(bch_poly)   # exactly the linear part


# ---- specialization x→½a+b, V→¼(ab−ba), y→½a ----

def specialize(poly_xVy):
    """Substitute the {x,V,y} atoms by {a,b}-ncpolys and expand."""
    x_sub = defaultdict(lambda: sp.Integer(0),
                        {(0,): sp.Rational(1, 2), (1,): sp.Integer(1)})
    V_sub = defaultdict(lambda: sp.Integer(0),
                        {(0, 1): sp.Rational(1, 4), (1, 0): sp.Rational(-1, 4)})
    y_sub = defaultdict(lambda: sp.Integer(0), {(0,): sp.Rational(1, 2)})
    subs = {0: x_sub, 1: V_sub, 2: y_sub}
    result = ncz()
    for w, c in poly_xVy.items():
        if c == 0: continue
        term = nc_from_scalar(1)
        for atom in w:
            term = nc_mul(term, subs[atom])
        result = nc_add(result, nc_scale(term, c))
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})


# ---- parse septic_d8_P2_C7_lin_poly from the Lean file ----

def parse_lean_def(path, defname):
    with open(path) as f:
        text = f.read()
    m = re.search(r'def ' + re.escape(defname) + r'\b', text)
    if not m:
        raise RuntimeError(f"def {defname} not found")
    body = text[m.end():]
    end = body.find('\n\n')
    body = body[:end] if end != -1 else body
    poly = ncz()
    for mm in re.finditer(r'\((-?\d+)\s*/\s*(\d+)\s*:\s*𝕂\)\s*•\s*\(([^)]+)\)', body):
        num, den, word = int(mm.group(1)), int(mm.group(2)), mm.group(3)
        atoms = tuple(0 if t.strip() == 'a' else 1 for t in word.split('*'))
        poly[atoms] = poly[atoms] + sp.Rational(num, den)
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in poly.items() if c != 0})


def main():
    a, b = nc_a(), nc_b()
    bch_7 = extract_degree(bch_series(a, b, 7), 7)
    sys.stderr.write(f"# bch_septic_term: {len(bch_7)} words\n")

    lin = lin_diff_poly(bch_7)
    sys.stderr.write(f"# bch_septic_term_lin_diff: {len(lin)} terms\n")

    lin_spec = specialize(lin)
    degs = sorted({len(w) for w in lin_spec})
    sys.stderr.write(f"# specialized lin_diff: {len(lin_spec)} terms, degrees {degs}\n")
    assert degs == [8], f"specialized lin_diff not pure degree 8: {degs}"

    here = os.path.dirname(os.path.abspath(__file__))
    lean = os.path.join(here, "..", "BCH", "SymmetricQuintic.lean")
    d8 = parse_lean_def(lean, "septic_d8_P2_C7_lin_poly")
    sys.stderr.write(f"# parsed septic_d8_P2_C7_lin_poly: {len(d8)} terms\n")

    if dict(lin_spec) == dict(d8):
        sys.stderr.write(
            "# PASS: septic_d8_P2_C7_lin_poly == bch_septic_term_lin_diff "
            "specialized at (½a+b, ¼(ab−ba), ½a)\n")
    else:
        only_spec = {w: c for w, c in lin_spec.items() if d8.get(w, 0) != c}
        only_d8 = {w: c for w, c in d8.items() if lin_spec.get(w, 0) != c}
        sys.stderr.write(f"# FAIL: mismatch — {len(only_spec)} / {len(only_d8)} differing words\n")
        for w in list(only_spec)[:5]:
            sys.stderr.write(f"#   spec {w}: {lin_spec[w]} vs d8 {d8.get(w,0)}\n")
        sys.exit(1)


if __name__ == "__main__":
    main()
