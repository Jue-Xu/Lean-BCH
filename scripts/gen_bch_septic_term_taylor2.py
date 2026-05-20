#!/usr/bin/env python3
"""
Generate Lean code for the second-order Taylor expansion of bch_septic_term
(the k=6 analog of `gen_bch_quintic_term_taylor2.py`):

    bch_septic_term(x + V, y) - bch_septic_term(x, y)
       = bch_septic_term_lin_diff(x, V, y) + bch_septic_term_taylor2_remainder(x, V, y)

where:
* lin_diff(x, V, y) = Σ_w c_w · Σ_{i ∈ x-positions of w} word_with_V_at_i(x, V, y, w)
  — the directional derivative (one V per term).
* taylor2_remainder(x, V, y) = sum of all terms with ≥ 2 V's after the
  substitution (broken down by k = #V-substitutions).

These match identities support discharging the τ⁷ axiom via second-order
Taylor remainder bounds at specialized (x, V, y) = (½a+b, V_j, ½a)
instances — here for the C_6 pieces (P_3 C_6 lin, P_2 C_6).
"""

import sympy as sp
from collections import defaultdict
from itertools import combinations
import sys


# ---- BCH computation in {a, b} polynomial ring ----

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


# ---- Taylor expansion in {x=0, V=1, y=2} alphabet ----

def substitute_at(w, positions, replacement_atom):
    result = list(w)
    for i in positions:
        result[i] = replacement_atom
    return tuple(result)

def word_in_xVy(w_in_xy):
    """Map atom 0(x) -> 0, atom 1(y) -> 2."""
    return tuple(0 if a == 0 else 2 for a in w_in_xy)

def lin_diff_poly(bch_poly):
    """Σ_w c_w · Σ_{i: w[i]=0} word_with_V_at_i (one V per term)."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        x_positions = [i for i, a in enumerate(w) if a == 0]
        for i in x_positions:
            new_w = substitute_at(w_xVy, [i], 1)
            result[new_w] = result[new_w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})

def taylor2_remainder_poly(bch_poly, k_only=None):
    """For each word, sum substituting V at each subset of x-positions of size ≥ 2.
    If k_only is given, restrict to subsets of exactly that size."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        x_positions = [i for i, a in enumerate(w) if a == 0]
        ks = [k_only] if k_only is not None else range(2, len(x_positions) + 1)
        for k in ks:
            if k is None or k > len(x_positions):
                continue
            for S in combinations(x_positions, k):
                new_w = substitute_at(w_xVy, S, 1)
                result[new_w] = result[new_w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})


# ---- Lean emission ----

def word_lean(w):
    """Map atom 0(x)→'x', 1(V)→'V', 2(y)→'y' to Lean letter symbols."""
    return ' * '.join(['x', 'V', 'y'][a] for a in w)

def lcm_of(p):
    nz = [(w, c) for w, c in p.items() if c != 0]
    if not nz: return 1
    L = 1
    for _, c in nz: L = sp.lcm(L, sp.denom(sp.nsimplify(c)))
    return int(L)

def emit_def(name, items, lcm, doc):
    print("set_option maxHeartbeats 1600000 in")
    print(f"/-- {doc} -/")
    print(f"noncomputable def {name} (𝕂 : Type*) [RCLike 𝕂]")
    print(f"    {{𝔸 : Type*}} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V y : 𝔸) : 𝔸 :=")
    first = True
    for w, c in sorted(items, key=lambda kv: kv[0]):
        n = int(sp.nsimplify(c * lcm))
        prefix = "    " if first else "  + "
        print(f"{prefix}({n} / {lcm} : 𝕂) • ({word_lean(w)})")
        first = False
    print()


def main():
    a, b = ncpoly_a(), ncpoly_b()
    bch_7 = extract_degree(bch_series(a, b, 7), 7)
    sys.stderr.write(f"# bch_septic_term: {len(bch_7)} words, LCM = {lcm_of(bch_7)}\n")

    lin = lin_diff_poly(bch_7)
    sec = taylor2_remainder_poly(bch_7)

    lin_items = sorted([(w, c) for w, c in lin.items() if c != 0])
    sec_items = sorted([(w, c) for w, c in sec.items() if c != 0])
    lin_lcm = lcm_of(lin)
    sec_lcm = lcm_of(sec)

    # per-k breakdown
    kbreak = {}
    for k in range(2, 7):
        sk = taylor2_remainder_poly(bch_7, k_only=k)
        nk = sum(1 for c in sk.values() if c != 0)
        if nk:
            kbreak[k] = nk
    sys.stderr.write(f"# lin_diff: {len(lin_items)} terms, LCM = {lin_lcm}\n")
    sys.stderr.write(f"# taylor2_remainder: {len(sec_items)} terms, LCM = {sec_lcm}, "
                     f"per-k = {kbreak}\n")

    emit_def(
        "bch_septic_term_lin_diff",
        lin_items, lin_lcm,
        "First-order directional difference of `bch_septic_term` in its first "
        "argument: Σ_w c_w · Σ_{i ∈ x-positions of w} word_with_V_at_i. "
        f"{len(lin_items)} terms in {{x, V, y}}."
    )

    emit_def(
        "bch_septic_term_taylor2_remainder",
        sec_items, sec_lcm,
        "Second-order Taylor remainder of `bch_septic_term` in its first argument: "
        "sum over each word in bch_septic_term of substitutions placing V at ≥ 2 "
        f"of the word's x-positions. {len(sec_items)} terms in {{x, V, y}} "
        f"(per-k: {kbreak})."
    )

    # The decomp's `match_scalars <;> ring` produces a tactic infotree so
    # deep that the unreachable-tactic / seq-focus linters overflow the
    # native stack (Lean exit 134). Bare (unconditional) `set_option`
    # disables them; restored to the default `true` after the theorem.
    print("-- The decomp's `match_scalars <;> ring` produces a tactic infotree so deep")
    print("-- that the unreachable-tactic / seq-focus linters overflow the native stack")
    print("-- (Lean exit 134). Bare (unconditional) `set_option` disables them around")
    print("-- this declaration; restored to the default `true` immediately after.")
    print("set_option linter.unreachableTactic false")
    print("set_option linter.unnecessarySeqFocus false")
    print()
    print("set_option maxHeartbeats 4096000000 in")
    print("/-- **Second-order Taylor matching identity for `bch_septic_term`**:")
    print()
    print("    bch_septic_term(x + V, y) - bch_septic_term(x, y)")
    print("       = bch_septic_term_lin_diff(x, V, y)")
    print("         + bch_septic_term_taylor2_remainder(x, V, y).")
    print()
    print("The decomposition isolates the linear-in-V part (`lin_diff`, sum over")
    print("single-V substitutions at each x-position of each bch_septic_term word)")
    print("from the higher-order-in-V remainder (`taylor2_remainder`, sum over")
    print("multi-V substitutions). Every term of `taylor2_remainder` has at least")
    print("2 factors of V, enabling a `‖.‖ ≤ K·M⁵·‖V‖²` bound. -/")
    print("theorem bch_septic_term_taylor2_decomp (𝕂 : Type*) [RCLike 𝕂]")
    print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V y : 𝔸) :")
    print("    bch_septic_term 𝕂 (x + V) y - bch_septic_term 𝕂 x y =")
    print("      bch_septic_term_lin_diff 𝕂 x V y +")
    print("      bch_septic_term_taylor2_remainder 𝕂 x V y := by")
    print("  unfold bch_septic_term bch_septic_term_lin_diff bch_septic_term_taylor2_remainder")
    print("  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,")
    print("             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,")
    print("             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]")
    print("  match_scalars <;> ring")
    print()
    print("set_option linter.unreachableTactic true")
    print("set_option linter.unnecessarySeqFocus true")


if __name__ == "__main__":
    main()
