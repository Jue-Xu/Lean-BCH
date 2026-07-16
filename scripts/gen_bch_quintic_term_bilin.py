#!/usr/bin/env python3
"""
Generate Lean code for the BILINEAR (mixed second-difference) expansion of
bch_quintic_term — the custom infrastructure the d=8 Cross V₂·V₃ C_5 piece
needs, the two-variable analog of the single-V `lin_diff`/`taylor2_remainder`
framework in `gen_bch_quintic_term_taylor2.py`.

Mixed second difference:

    Mixed(x, V, W, y)
      := bch_quintic_term(x+V+W, y) − bch_quintic_term(x+V, y)
         − bch_quintic_term(x+W, y) + bch_quintic_term(x, y)

By inclusion–exclusion over the {x, V, W} choices at each first-argument
position, `Mixed` is *exactly* the sum of every monomial carrying ≥1 V AND
≥1 W. Split that by the total number of substituted letters:

    Mixed(x, V, W, y)
      = bch_quintic_term_bilin_diff(x, V, W, y)          (exactly 1 V + 1 W)
      + bch_quintic_term_mixed2_remainder(x, V, W, y)     (≥1 V, ≥1 W, ≥3 total)

* `bilin_diff` = Σ_w c_w · Σ_{i≠j ∈ x-positions} word_with_V_at_i_W_at_j.
  This is the piece that, specialized at (x,V,W,y)=(½a+b, V₂, V₃, ½a), equals
  `septic_d8_cross_V2_V3_poly` (CAS Check 1 in verify_d8_cross_V2_V3_bilin.py).
* `mixed2_remainder` = every monomial of `Mixed` with ≥3 substituted letters.
  Each such monomial has ≥1 V, ≥1 W, and ≥1 further V-or-W letter, enabling a
  `‖·‖ ≤ K · ‖V‖·‖W‖·(‖V‖+‖W‖) · M²` bound (M = ‖x‖+‖V‖+‖W‖+‖y‖) — the honest
  O(s⁹) order of the Cross residual (CAS Check 3), the bilinear analog of the
  single-V `‖V‖²·M³`.

Atom convention (matches verify_d8_cross_V2_V3_bilin.py): 0=x, 1=V, 2=W, 3=y.

Usage:  python3 gen_bch_quintic_term_bilin.py            # emit Lean to stdout
        python3 gen_bch_quintic_term_bilin.py --check    # CAS self-check only
"""

import sys
from collections import defaultdict
from itertools import combinations, permutations
import sympy as sp

from gen_bch_quintic_term_taylor2 import (
    ncpoly_zero, ncpoly_a, ncpoly_b, ncpoly_add, ncpoly_scale, ncpoly_mul,
    ncpoly_from_scalar, extract_degree, bch_series,
)


# ---- bilinear alphabet {x=0, V=1, W=2, y=3} ----

def word_in_xy_to_xVWy(w):
    """Map a bch_quintic_term word (atoms 0=x, 1=y) into the {x,V,W,y}=  {0,1,2,3}
    alphabet with x→0, y→3 (V/W get placed by the substitution routines)."""
    return tuple(0 if a == 0 else 3 for a in w)


def place(w, assignment):
    """Return w with atom overrides given by assignment {pos: atom}."""
    out = list(w)
    for i, atom in assignment.items():
        out[i] = atom
    return tuple(out)


def bilin_diff_poly(bch_poly):
    """Exactly one V and one W, at two distinct x-positions, over ordered pairs."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0:
            continue
        base = word_in_xy_to_xVWy(w)
        xpos = [i for i, a in enumerate(w) if a == 0]
        for i, j in permutations(xpos, 2):
            nw = place(base, {i: 1, j: 2})
            result[nw] = result[nw] + c
    return defaultdict(lambda: sp.Integer(0),
                       {w: c for w, c in result.items() if c != 0})


def mixed2_remainder_poly(bch_poly):
    """Every monomial of the mixed 2nd difference with ≥3 substituted letters
    (≥1 V, ≥1 W).  For each word: choose a subset S of x-positions with |S|≥3,
    then 2-colour S into V/W positions with both colours used."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0:
            continue
        base = word_in_xy_to_xVWy(w)
        xpos = [i for i, a in enumerate(w) if a == 0]
        for k in range(3, len(xpos) + 1):
            for S in combinations(xpos, k):
                # 2-colour S: assign each position V(1) or W(2); both used.
                for mask in range(1, (1 << k) - 1):  # exclude all-V and all-W
                    assign = {S[t]: (1 if (mask >> t) & 1 else 2)
                              for t in range(k)}
                    nw = place(base, assign)
                    result[nw] = result[nw] + c
    return defaultdict(lambda: sp.Integer(0),
                       {w: c for w, c in result.items() if c != 0})


def mixed_diff_poly(bch5):
    """The full mixed 2nd difference, as a {x,V,W,y}-substitution poly, built
    directly by inclusion–exclusion (the CAS ground truth to check against)."""
    result = ncpoly_zero()
    for w, c in bch5.items():
        if c == 0:
            continue
        base = word_in_xy_to_xVWy(w)
        xpos = [i for i, a in enumerate(w) if a == 0]
        # each x-position independently → x(0), V(1), or W(2); keep terms with
        # ≥1 V and ≥1 W (inclusion–exclusion coefficient 1, else 0).
        for choices in _product_choices(len(xpos)):
            if 1 not in choices or 2 not in choices:
                continue
            assign = {xpos[t]: choices[t] for t in range(len(xpos))
                      if choices[t] != 0}
            nw = place(base, assign)
            result[nw] = result[nw] + c
    return defaultdict(lambda: sp.Integer(0),
                       {w: c for w, c in result.items() if c != 0})


def _product_choices(n):
    if n == 0:
        yield ()
        return
    for head in (0, 1, 2):
        for tail in _product_choices(n - 1):
            yield (head,) + tail


# ---- Lean emission ----

def word_lean(w):
    return ' * '.join(['x', 'V', 'W', 'y'][a] for a in w)


def lcm_of(p):
    L = 1
    for _, c in p.items():
        if c != 0:
            L = sp.lcm(L, sp.denom(sp.nsimplify(c)))
    return int(L)


def emit_def(name, poly, doc):
    items = sorted(((w, c) for w, c in poly.items() if c != 0),
                   key=lambda kv: kv[0])
    lcm = lcm_of(poly)
    print(f"/-- {doc} -/")
    print(f"noncomputable def {name} (𝕂 : Type*) [RCLike 𝕂]")
    print(f"    {{𝔸 : Type*}} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] "
          f"(x V W y : 𝔸) : 𝔸 :=")
    first = True
    for w, c in items:
        n = int(sp.nsimplify(c * lcm))
        prefix = "    " if first else "  + "
        print(f"{prefix}({n} / {lcm} : 𝕂) • ({word_lean(w)})")
        first = False
    print()
    return len(items), lcm


def ncpoly_diff(p, q):
    r = ncpoly_zero()
    for w in set(p) | set(q):
        d = sp.nsimplify(p.get(w, 0) - q.get(w, 0))
        if d != 0:
            r[w] = d
    return r


def run_checks(bch5, bilin, mixed2, mixed):
    ok = True
    partition = ncpoly_add(bilin, mixed2)
    d = ncpoly_diff(partition, mixed)
    if sum(1 for c in d.values() if c != 0) == 0:
        sys.stderr.write("# ✓ Check A: bilin_diff + mixed2_remainder = mixed 2nd difference\n")
    else:
        ok = False
        sys.stderr.write(f"# ✗ Check A FAILED: differ by {sum(1 for c in d.values() if c!=0)} terms\n")
        for w, c in list(d.items())[:6]:
            sys.stderr.write(f"#     {w}: {c}\n")
    # structural: every mixed2 word has ≥1 V, ≥1 W, ≥3 total {V,W}
    bad = [w for w in mixed2 if not (list(w).count(1) >= 1 and list(w).count(2) >= 1
                                     and list(w).count(1) + list(w).count(2) >= 3)]
    if not bad:
        sys.stderr.write("# ✓ Check B: every mixed2_remainder word has ≥1 V, ≥1 W, ≥3 total\n")
    else:
        ok = False
        sys.stderr.write(f"# ✗ Check B FAILED: {len(bad)} malformed words\n")
    # every bilin word has exactly 1 V, 1 W
    bad2 = [w for w in bilin if not (list(w).count(1) == 1 and list(w).count(2) == 1)]
    if not bad2:
        sys.stderr.write("# ✓ Check C: every bilin_diff word has exactly 1 V, 1 W\n")
    else:
        ok = False
        sys.stderr.write(f"# ✗ Check C FAILED: {len(bad2)} malformed words\n")
    return ok


def main():
    check_only = '--check' in sys.argv
    a, b = ncpoly_a(), ncpoly_b()
    bch5 = extract_degree(bch_series(a, b, 5), 5)

    bilin = bilin_diff_poly(bch5)
    mixed2 = mixed2_remainder_poly(bch5)
    mixed = mixed_diff_poly(bch5)

    sys.stderr.write(f"# bch_quintic_term: {sum(1 for c in bch5.values() if c!=0)} words\n")
    sys.stderr.write(f"# bilin_diff:        {sum(1 for c in bilin.values() if c!=0)} terms, LCM {lcm_of(bilin)}\n")
    sys.stderr.write(f"# mixed2_remainder:  {sum(1 for c in mixed2.values() if c!=0)} terms, LCM {lcm_of(mixed2)}\n")
    sys.stderr.write(f"# mixed 2nd diff:    {sum(1 for c in mixed.values() if c!=0)} terms\n")

    ok = run_checks(bch5, bilin, mixed2, mixed)
    if not ok:
        sys.stderr.write("# ✗ CAS SELF-CHECK FAILED — not emitting Lean\n")
        return 1
    sys.stderr.write("# ✓ ALL CAS CHECKS PASSED\n")
    if check_only:
        return 0

    emit_def(
        "bch_quintic_term_bilin_diff", bilin,
        "Bilinear (one-V, one-W) part of the mixed second difference of "
        "`bch_quintic_term` in its first argument: Σ_w c_w · Σ_{i≠j ∈ x-positions} "
        "word_with_V_at_i_W_at_j. Specialized at (½a+b, V₂, V₃, ½a) it equals "
        "`septic_d8_cross_V2_V3_poly`.")
    emit_def(
        "bch_quintic_term_mixed2_remainder", mixed2,
        "Higher-order part of the mixed second difference of `bch_quintic_term`: "
        "every monomial with ≥1 V, ≥1 W and ≥3 substituted letters. Enables a "
        "`‖·‖ ≤ K·‖V‖·‖W‖·(‖V‖+‖W‖)·M²` bound (M = ‖x‖+‖V‖+‖W‖+‖y‖).")

    print("set_option maxHeartbeats 4000000000 in")
    print("set_option maxRecDepth 4000 in")
    print("/-- **Mixed second-difference (bilinear) matching identity for "
          "`bch_quintic_term`**:")
    print()
    print("    bch_quintic_term(x+V+W, y) - bch_quintic_term(x+V, y)")
    print("      - bch_quintic_term(x+W, y) + bch_quintic_term(x, y)")
    print("        = bch_quintic_term_bilin_diff(x, V, W, y)")
    print("          + bch_quintic_term_mixed2_remainder(x, V, W, y).")
    print()
    print("By inclusion–exclusion the LHS is exactly the sum of monomials with")
    print("≥1 V and ≥1 W; `bilin_diff` collects the exactly-one-each terms and")
    print("`mixed2_remainder` the rest (≥3 substituted letters). -/")
    print("theorem bch_quintic_term_bilin_decomp (𝕂 : Type*) [RCLike 𝕂]")
    print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V W y : 𝔸) :")
    print("    bch_quintic_term 𝕂 (x + V + W) y - bch_quintic_term 𝕂 (x + V) y -")
    print("      bch_quintic_term 𝕂 (x + W) y + bch_quintic_term 𝕂 x y =")
    print("      bch_quintic_term_bilin_diff 𝕂 x V W y +")
    print("      bch_quintic_term_mixed2_remainder 𝕂 x V W y := by")
    print("  unfold bch_quintic_term bch_quintic_term_bilin_diff "
          "bch_quintic_term_mixed2_remainder")
    print("  unfold bch_quintic_group_1 bch_quintic_group_4 bch_quintic_group_6 "
          "bch_quintic_group_24")
    print("  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,")
    print("             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,")
    print("             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]")
    print("  match_scalars <;> ring")
    return 0


if __name__ == "__main__":
    sys.exit(main())
