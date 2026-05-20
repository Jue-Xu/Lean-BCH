#!/usr/bin/env python3
"""
Generate Lean code for the second-order Taylor expansion of bch_septic_term
(the k=7 analog of `gen_bch_sextic_term_taylor2.py`):

    bch_septic_term(x + V, y) - bch_septic_term(x, y)
       = bch_septic_term_lin_diff(x, V, y) + bch_septic_term_taylor2_remainder(x, V, y)

where:
* lin_diff(x, V, y) = Σ_w c_w · Σ_{i ∈ x-positions of w} word_with_V_at_i
  — the directional derivative (one V per term).
* taylor2_remainder(x, V, y) = sum of all terms with ≥ 2 V's after the
  substitution (broken down by k = #V-substitutions).

**CHUNKED DECOMP** (the k=7 fix, session 62):

The naive single-shot decomp `match_scalars <;> ring` over the full
~2058-monomial identity crashes the Batteries `unreachableTactic` linter
with a native stack overflow (Lean exit 134; see memory
`match-scalars-linter-stack-overflow`). The fix: chunk `bch_septic_term`
into NCHUNKS word-aligned sub-defs `bch_septic_term_part{i}`, give each a
matching `lin_diff` / `taylor2_remainder` chunk sub-def, prove the decomp
per-chunk (a small `match_scalars`, ≤ ~350 monomials), then combine the
chunk identities with `linear_combination (norm := abel)`.

These match identities support discharging the τ⁷ axiom via second-order
Taylor remainder bounds at specialized (x, V, y) = (½a+b, V_j, ½a)
instances — here for the d=8 P_2 C_7 piece.
"""

import sympy as sp
from collections import defaultdict
from itertools import combinations
import sys

NCHUNKS = 6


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

def full_expand_poly(bch_poly):
    """bch_poly(x+V, y): sum over ALL subsets of x-positions (k = 0..)."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        x_positions = [i for i, a in enumerate(w) if a == 0]
        for k in range(0, len(x_positions) + 1):
            for S in combinations(x_positions, k):
                new_w = substitute_at(w_xVy, S, 1)
                result[new_w] = result[new_w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})

def base_poly(bch_poly):
    """bch_poly(x, y): the {x,V,y}-image with no V substitution."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0: continue
        result[word_in_xVy(w)] = result[word_in_xVy(w)] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})


# ---- Lean emission ----

def word_lean_xVy(w):
    """Map atom 0(x)→'x', 1(V)→'V', 2(y)→'y' to Lean letter symbols."""
    return ' * '.join(['x', 'V', 'y'][a] for a in w)

def word_lean_ab(w):
    """Map atom 0(a), 1(b) to Lean letter symbols."""
    return ' * '.join(['a', 'b'][a] for a in w)

def lcm_of(p):
    nz = [(w, c) for w, c in p.items() if c != 0]
    if not nz: return 1
    L = 1
    for _, c in nz: L = sp.lcm(L, sp.denom(sp.nsimplify(c)))
    return int(L)

def emit_def(name, items, lcm, args, word_fn, doc, heartbeats=1600000):
    print(f"set_option maxHeartbeats {heartbeats} in")
    print(f"/-- {doc} -/")
    print(f"noncomputable def {name} (𝕂 : Type*) [RCLike 𝕂]")
    print(f"    {{𝔸 : Type*}} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] ({args} : 𝔸) : 𝔸 :=")
    first = True
    for w, c in sorted(items, key=lambda kv: kv[0]):
        n = int(sp.nsimplify(c * lcm))
        prefix = "    " if first else "  + "
        print(f"{prefix}({n} / {lcm} : 𝕂) • ({word_fn(w)})")
        first = False
    print()


def balanced_chunks(items, n):
    """Greedy bin-pack words into n chunks balanced by Taylor-remainder weight
    (number of ≥2-subsets of x-positions = 2^p - p - 1, the dominant
    monomial-count contributor of a word to its chunk's decomp goal). This
    keeps every per-chunk `match_scalars` uniformly small."""
    def weight(w_c):
        w, _ = w_c
        p = sum(1 for atom in w if atom == 0)
        return 2 ** p - p - 1
    order = sorted(items, key=lambda wc: -weight(wc))
    bins = [[] for _ in range(n)]
    loads = [0] * n
    for wc in order:
        j = min(range(n), key=lambda k: loads[k])
        bins[j].append(wc)
        loads[j] += weight(wc)
    return [sorted(b, key=lambda wc: wc[0]) for b in bins]


def main():
    a, b = ncpoly_a(), ncpoly_b()
    bch_7 = extract_degree(bch_series(a, b, 7), 7)
    bch_7_items = sorted([(w, c) for w, c in bch_7.items() if c != 0])
    sys.stderr.write(f"# bch_septic_term: {len(bch_7_items)} words, LCM = {lcm_of(bch_7)}\n")

    # ---- chunk partition (word-aligned, balanced by Taylor weight) ----
    chunk_word_lists = balanced_chunks(bch_7_items, NCHUNKS)
    chunk_dicts = [defaultdict(lambda: sp.Integer(0), dict(cw)) for cw in chunk_word_lists]

    # full lin_diff / taylor2 (for cross-check)
    lin = lin_diff_poly(bch_7)
    sec = taylor2_remainder_poly(bch_7)

    # per-chunk lin_diff / taylor2 / base / full-expand
    chunk_lin = [lin_diff_poly(cd) for cd in chunk_dicts]
    chunk_sec = [taylor2_remainder_poly(cd) for cd in chunk_dicts]
    chunk_base = [base_poly(cd) for cd in chunk_dicts]
    chunk_full = [full_expand_poly(cd) for cd in chunk_dicts]

    # ---- CAS self-checks ----
    # (1) chunks partition bch_septic_term
    recombined = ncpoly_zero()
    for cd in chunk_dicts:
        recombined = ncpoly_add(recombined, cd)
    assert dict(recombined) == dict(bch_7), "chunk partition != bch_septic_term"
    # (2) Σ chunk_lin == lin, Σ chunk_sec == sec
    rl = ncpoly_zero()
    for cl in chunk_lin: rl = ncpoly_add(rl, cl)
    assert dict(rl) == dict(lin), "Σ chunk_lin != lin_diff"
    rs = ncpoly_zero()
    for cs in chunk_sec: rs = ncpoly_add(rs, cs)
    assert dict(rs) == dict(sec), "Σ chunk_sec != taylor2_remainder"
    # (3) per-chunk decomp identity: chunk(x+V,y) = base + lin + sec
    for i in range(NCHUNKS):
        lhs = chunk_full[i]
        rhs = ncpoly_add(ncpoly_add(chunk_base[i], chunk_lin[i]), chunk_sec[i])
        assert dict(lhs) == dict(rhs), f"chunk {i+1} decomp identity fails"
    sys.stderr.write("# CAS self-checks PASSED: partition, Σ-lin, Σ-sec, per-chunk decomp\n")

    lin_items = sorted([(w, c) for w, c in lin.items() if c != 0])
    sec_items = sorted([(w, c) for w, c in sec.items() if c != 0])
    kbreak = {}
    for k in range(2, 8):
        sk = taylor2_remainder_poly(bch_7, k_only=k)
        nk = sum(1 for c in sk.values() if c != 0)
        if nk:
            kbreak[k] = nk
    sys.stderr.write(f"# lin_diff: {len(lin_items)} terms, LCM = {lcm_of(lin)}\n")
    sys.stderr.write(f"# taylor2_remainder: {len(sec_items)} terms, LCM = {lcm_of(sec)}, "
                     f"per-k = {kbreak}\n")
    for i in range(NCHUNKS):
        sys.stderr.write(
            f"#   chunk {i+1}: {len(chunk_word_lists[i])} words, "
            f"lin {sum(1 for c in chunk_lin[i].values() if c != 0)}, "
            f"sec {sum(1 for c in chunk_sec[i].values() if c != 0)}\n")

    # ============================================================
    # Lean emission
    # ============================================================
    print("/-! ### Second-order Taylor expansion of `bch_septic_term` (k=7 Phase 1)")
    print()
    print("The k=7 analog of the `bch_sextic_term` second-order Taylor framework.")
    print("Splits `bch_septic_term(x + V, y) - bch_septic_term(x, y)` into the")
    print("linear-in-V directional difference (`bch_septic_term_lin_diff`) and the")
    print("≥2-V remainder (`bch_septic_term_taylor2_remainder`). Supports discharging")
    print("the τ⁷ d=8 P_2 C_7 piece at the specialized")
    print("`(x, V, y) = (½a+b, V_2, ½a)` instance.")
    print()
    print(f"The full decomp identity has ~{len(bch_7_items)}+{len(lin_items)}+{len(sec_items)}")
    print("monomials; a single `match_scalars <;> ring` over it overflows the")
    print("Batteries `unreachableTactic` linter (Lean exit 134). The fix is to")
    print(f"chunk `bch_septic_term` into {NCHUNKS} word-aligned sub-defs")
    print("`bch_septic_term_part{i}`, prove the decomp per-chunk (a small")
    print("`match_scalars`), and combine via `linear_combination (norm := abel)`.")
    print("CAS-generated via `scripts/gen_bch_septic_term_taylor2.py`. -/")
    print()

    # --- chunk base sub-defs ---
    for i in range(NCHUNKS):
        items = chunk_word_lists[i]
        emit_def(
            f"bch_septic_term_part{i+1}",
            items, 30240, "a b", word_lean_ab,
            f"Chunk {i+1}/{NCHUNKS} of `bch_septic_term` ({len(items)} of "
            f"{len(bch_7_items)} words), as a standalone sub-def with the same "
            "signature. Used to split the second-order Taylor matching identity "
            "into tractable pieces.",
            heartbeats=1600000)

    # --- chunk_eq ---
    parts = ' +\n      '.join(f"bch_septic_term_part{i+1} 𝕂 a b" for i in range(NCHUNKS))
    print("set_option maxHeartbeats 1600000 in")
    print(f"/-- **Chunk identity for `bch_septic_term`**: the {NCHUNKS} word-aligned")
    print("sub-defs sum to `bch_septic_term`. -/")
    print("theorem bch_septic_term_chunk_eq (𝕂 : Type*) [RCLike 𝕂]")
    print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) :")
    print("    bch_septic_term 𝕂 a b =")
    print(f"      {parts} := by")
    print("  unfold bch_septic_term " +
          ' '.join(f"bch_septic_term_part{i+1}" for i in range(NCHUNKS)))
    print("  match_scalars <;> ring")
    print()

    # --- chunk lin_diff sub-defs ---
    lin_lcm = lcm_of(lin)
    for i in range(NCHUNKS):
        items = sorted([(w, c) for w, c in chunk_lin[i].items() if c != 0])
        emit_def(
            f"bch_septic_term_lin_diff_part{i+1}",
            items, lin_lcm, "x V y", word_lean_xVy,
            f"Chunk {i+1}/{NCHUNKS} of `bch_septic_term_lin_diff`: the "
            f"first-order directional difference restricted to the words of "
            f"`bch_septic_term_part{i+1}`. {len(items)} terms in {{x, V, y}}.",
            heartbeats=1600000)

    # --- composite lin_diff ---
    parts = ' +\n    '.join(f"bch_septic_term_lin_diff_part{i+1} 𝕂 x V y" for i in range(NCHUNKS))
    print("/-- First-order directional difference of `bch_septic_term` in its first")
    print(f"argument, assembled from the {NCHUNKS} chunk sub-defs: "
          f"Σ_w c_w · Σ_{{i ∈ x-positions of w}} word_with_V_at_i. "
          f"{len(lin_items)} terms in {{x, V, y}}. -/")
    print("noncomputable def bch_septic_term_lin_diff (𝕂 : Type*) [RCLike 𝕂]")
    print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V y : 𝔸) : 𝔸 :=")
    print(f"    {parts}")
    print()

    # --- chunk taylor2 sub-defs ---
    sec_lcm = lcm_of(sec)
    for i in range(NCHUNKS):
        items = sorted([(w, c) for w, c in chunk_sec[i].items() if c != 0])
        emit_def(
            f"bch_septic_term_taylor2_remainder_part{i+1}",
            items, sec_lcm, "x V y", word_lean_xVy,
            f"Chunk {i+1}/{NCHUNKS} of `bch_septic_term_taylor2_remainder`: the "
            f"≥2-V Taylor remainder restricted to the words of "
            f"`bch_septic_term_part{i+1}`. {len(items)} terms in {{x, V, y}}.",
            heartbeats=6400000)

    # --- composite taylor2 ---
    parts = ' +\n    '.join(
        f"bch_septic_term_taylor2_remainder_part{i+1} 𝕂 x V y" for i in range(NCHUNKS))
    print("/-- Second-order Taylor remainder of `bch_septic_term` in its first")
    print(f"argument, assembled from the {NCHUNKS} chunk sub-defs: sum over each")
    print("word of `bch_septic_term` of substitutions placing V at ≥ 2 of the")
    print(f"word's x-positions. {len(sec_items)} terms in {{x, V, y}} "
          f"(per-k: {kbreak}). -/")
    print("noncomputable def bch_septic_term_taylor2_remainder (𝕂 : Type*) [RCLike 𝕂]")
    print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V y : 𝔸) : 𝔸 :=")
    print(f"    {parts}")
    print()

    # --- per-chunk decomp theorems ---
    # NOTE: the 16-lemma distribution `simp only` set is deliberately uniform
    # across chunks; per chunk a few lemmas have nothing to fire on, which the
    # `unusedSimpArgs` linter flags. Do NOT silence it with
    # `set_option linter.unusedSimpArgs false in` — that switches `simp` to a
    # mode that overflows `maxRecDepth` on these ~342-monomial goals. The
    # warnings are harmless and left in place.
    for i in range(NCHUNKS):
        print("set_option maxHeartbeats 1024000000 in")
        print(f"/-- Chunk {i+1}/{NCHUNKS} of the second-order Taylor matching identity")
        print(f"for `bch_septic_term` (see `bch_septic_term_taylor2_decomp`). -/")
        print(f"theorem bch_septic_term_taylor2_decomp_part{i+1} (𝕂 : Type*) [RCLike 𝕂]")
        print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V y : 𝔸) :")
        print(f"    bch_septic_term_part{i+1} 𝕂 (x + V) y - bch_septic_term_part{i+1} 𝕂 x y =")
        print(f"      bch_septic_term_lin_diff_part{i+1} 𝕂 x V y +")
        print(f"      bch_septic_term_taylor2_remainder_part{i+1} 𝕂 x V y := by")
        print(f"  unfold bch_septic_term_part{i+1} bch_septic_term_lin_diff_part{i+1} "
              f"bch_septic_term_taylor2_remainder_part{i+1}")
        print("  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,")
        print("             smul_sub, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc,")
        print("             mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, sub_neg_eq_add]")
        print("  match_scalars <;> ring")
        print()

    # --- final combined decomp ---
    combo = ' +\n      '.join(
        f"bch_septic_term_taylor2_decomp_part{i+1} 𝕂 x V y" for i in range(NCHUNKS))
    print("set_option maxHeartbeats 1600000 in")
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
    print("2 factors of V, enabling a `‖.‖ ≤ K·M⁵·‖V‖²` bound.")
    print()
    print(f"Proved by combining the {NCHUNKS} per-chunk decomps")
    print("(`bch_septic_term_taylor2_decomp_part{i}`) — each a small")
    print("`match_scalars` — via `linear_combination (norm := abel)`, which keeps")
    print("every `match_scalars` invocation small enough to avoid the")
    print("`unreachableTactic` linter stack overflow. -/")
    print("theorem bch_septic_term_taylor2_decomp (𝕂 : Type*) [RCLike 𝕂]")
    print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V y : 𝔸) :")
    print("    bch_septic_term 𝕂 (x + V) y - bch_septic_term 𝕂 x y =")
    print("      bch_septic_term_lin_diff 𝕂 x V y +")
    print("      bch_septic_term_taylor2_remainder 𝕂 x V y := by")
    print("  simp only [bch_septic_term_chunk_eq]")
    print("  unfold bch_septic_term_lin_diff bch_septic_term_taylor2_remainder")
    print(f"  linear_combination (norm := abel)")
    print(f"    {combo}")


if __name__ == "__main__":
    main()
