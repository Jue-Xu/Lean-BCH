#!/usr/bin/env python3
"""
Generate Lean code for the norm bound on `bch_septic_term_taylor2_remainder`
(the k=7 analog of `gen_bch_sextic_term_taylor2_bound.py`):

    ‖bch_septic_term_taylor2_remainder(x, V, y)‖ ≤ K · M⁵ · ‖V‖²

where M = ‖x‖ + ‖V‖ + ‖y‖.

**CHUNKED design (the k=7 fix).** The 1491-term `taylor2_remainder` is far
too large for the k=6 per-k approach: each per-k piece would itself exceed
the ~126-term `_eq_sum` simp-recursion limit, and the per-k split identity
(1491 terms) would overflow the `unreachableTactic` linter. Instead this
generator reuses the **Phase-1 chunk structure**: `bch_septic_term` is split
into the same 6 word-aligned chunks as Phase 1 (`balanced_chunks`), so each
`bch_septic_term_taylor2_remainder_part{i}` (~248 terms) is already defined.
Each chunk is split into 3 sub-pieces `..._part{i}_s{j}` (~83 terms each,
under the simp-recursion limit); a per-chunk split identity (~248-term
`match_scalars`, well under the linter threshold) ties them together.

Per sub-piece: a `Fin N` Term family + `_eq_sum` rewrite + per-i uniform
bound. For every word (7 letters) with k V's (k = 2..6) we bound exactly 2
V-positions by `Vn = ‖V‖` and the remaining 5 positions (extra V's, x/y
letters) by `M` — the product is literally `Vn² · M⁵` for all k.

Emits, in order:
  [A]  18 sub-piece defs               `bch_septic_term_taylor2_remainder_part{i}_s{j}`
  [B]  6  chunk split identities       `..._part{i}_split`
  [C]  per chunk: Term families, per-piece bounds, per-chunk bound
  [D]  final combined bound            `norm_bch_septic_term_taylor2_remainder_le`
"""

import sympy as sp
from collections import defaultdict
from itertools import combinations
import sys

NCHUNKS = 6          # must match gen_bch_septic_term_taylor2.py
NSUB = 3             # sub-pieces per chunk
LCM = 30240
NLETTERS = 7
MPOW = 5             # M-power in the Vn²·M⁵ bound


# ---- BCH computation ----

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


# ---- chunking (identical to gen_bch_septic_term_taylor2.py) ----

def balanced_chunks(items, n):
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


def substitute_at(w, positions, atom):
    result = list(w)
    for i in positions: result[i] = atom
    return tuple(result)

def word_in_xVy(w_in_xy):
    return tuple(0 if a == 0 else 2 for a in w_in_xy)

def taylor2_remainder_poly(bch_poly):
    """Sum over each word of placing V at every ≥2-subset of x-positions."""
    result = ncpoly_zero()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        x_positions = [i for i, atom in enumerate(w) if atom == 0]
        for k in range(2, len(x_positions) + 1):
            for S in combinations(x_positions, k):
                new_w = substitute_at(w_xVy, S, 1)
                result[new_w] = result[new_w] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})


def split_n(lst, n):
    """Split lst into n contiguous near-equal parts."""
    q, r = divmod(len(lst), n)
    out, start = [], 0
    for i in range(n):
        size = q + (1 if i < r else 0)
        out.append(lst[start:start+size]); start += size
    return out


# ---- Lean emission ----

def word_lean(w):
    return ' * '.join(['x', 'V', 'y'][a] for a in w)

def cap_of(name):
    return ''.join(p[:1].upper() + p[1:] for p in name.split("_"))


def emit_piece_def(name, items):
    N = len(items)
    print("set_option maxHeartbeats 1600000 in")
    print(f"/-- Sub-piece of `bch_septic_term_taylor2_remainder` ({N} terms in")
    print("{x, V, y}); see `bch_septic_term_taylor2_remainder_part{i}_split`. -/")
    print(f"noncomputable def {name} (𝕂 : Type*) [RCLike 𝕂]")
    print(f"    {{𝔸 : Type*}} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (x V y : 𝔸) : 𝔸 :=")
    first = True
    for w, c in items:
        n = int(sp.nsimplify(c * LCM))
        prefix = "    " if first else "  + "
        print(f"{prefix}({n} / {LCM} : 𝕂) • ({word_lean(w)})")
        first = False
    print()


def emit_chunk_split(i, sub_names):
    print("set_option maxHeartbeats 64000000 in")
    print("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"/-- **Sub-piece split for chunk {i}**: the Phase-1 chunk")
    print(f"`bch_septic_term_taylor2_remainder_part{i}` decomposes additively into")
    print(f"its {NSUB} sub-pieces. -/")
    print(f"theorem bch_septic_term_taylor2_remainder_part{i}_split (x V y : 𝔸) :")
    print(f"    bch_septic_term_taylor2_remainder_part{i} 𝕂 x V y =")
    body = ' +\n      '.join(f"{nm} 𝕂 x V y" for nm in sub_names)
    print(f"      {body} := by")
    print(f"  unfold bch_septic_term_taylor2_remainder_part{i} " + ' '.join(sub_names))
    print("  match_scalars <;> ring")
    print()


def emit_piece_term_family(name, items):
    N = len(items)
    prefix = cap_of(name)
    print(f"-- Per-Nat-index family for `{name}`.")
    print("set_option maxHeartbeats 1600000 in")
    print(f"private noncomputable def {prefix}TermN (x V y : 𝔸) : Nat → 𝔸")
    for idx, (w, c) in enumerate(items):
        n = int(sp.nsimplify(c * LCM))
        print(f"  | {idx} => ({n} / {LCM} : 𝕂) • ({word_lean(w)})")
    print("  | _ => 0")
    print()

    print(f"/-- `Fin {N}`-indexed wrapper for `{prefix}TermN`. -/")
    print(f"private noncomputable def {prefix}Term (x V y : 𝔸) (i : Fin {N}) : 𝔸 :=")
    print(f"  {prefix}TermN (𝕂 := 𝕂) x V y i.val")
    print()

    print(f"-- The explicit `{name}` def equals the `Finset.sum` form.")
    print("set_option maxHeartbeats 16000000 in")
    print("set_option maxRecDepth 2000 in")
    print("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"private theorem {name}_eq_sum (x V y : 𝔸) :")
    print(f"    {name} 𝕂 x V y = ∑ i : Fin {N}, {prefix}Term (𝕂 := 𝕂) x V y i := by")
    print(f"  unfold {name} {prefix}Term")
    print(f"  rw [Fin.sum_univ_eq_sum_range (fun k => {prefix}TermN (𝕂 := 𝕂) x V y k)]")
    print("  simp only [Finset.sum_range_succ, Finset.sum_range_zero,")
    print(f"    {prefix}TermN, zero_add]")
    print()

    max_abs = max(abs(int(sp.nsimplify(c * LCM))) for _, c in items)
    print(f"-- Per-index uniform bound: ‖{prefix}Term x V y i‖ ≤ ({max_abs}/{LCM}) · Vn² · M⁵.")
    print("set_option maxHeartbeats 64000000 in")
    print("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"private lemma {prefix}Term_norm_le (x V y : 𝔸) (M Vn : ℝ)")
    print("    (hx_M : ‖x‖ ≤ M) (hV_Vn : ‖V‖ ≤ Vn) (hy_M : ‖y‖ ≤ M)")
    print("    (hV_M : ‖V‖ ≤ M)")
    print("    (hM_nn : 0 ≤ M) (hVn_nn : 0 ≤ Vn) :")
    print(f"    ∀ i : Fin {N}, ‖{prefix}Term (𝕂 := 𝕂) x V y i‖ "
          f"≤ ({max_abs} / {LCM} : ℝ) * Vn^2 * M^{MPOW} := fun i =>")
    print("  match i with")
    for idx, (w, c) in enumerate(items):
        n = int(sp.nsimplify(c * LCM))
        V_positions = [p for p, a in enumerate(w) if a == 1]
        chosen = set(V_positions[:2])
        bounds = []
        for pos in range(NLETTERS):
            if w[pos] == 1 and pos in chosen:
                bounds.append('Vn')
            else:
                bounds.append('M')
        bounds_str = ' * '.join(bounds)
        word_str = word_lean(w)
        word_args = ['x', 'V', 'y']
        norms = ' * '.join('‖' + word_args[a] + '‖' for a in w)
        print(f"  | ⟨{idx}, _⟩ =>")
        print(f"    show ‖({n} / {LCM} : 𝕂) • ({word_str})‖ ≤ "
              f"({max_abs} / {LCM} : ℝ) * Vn^2 * M^{MPOW} from by")
        print(f"      calc ‖({n} / {LCM} : 𝕂) • ({word_str})‖")
        print(f"          ≤ ‖({n} / {LCM} : 𝕂)‖ * ‖{word_str}‖ := norm_smul_le _ _")
        print(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ‖{word_str}‖ := by")
        print("            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)")
        print("            rw [norm_div]; simp [RCLike.norm_ofNat] <;> norm_num")
        print(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ({norms}) := by")
        print("            apply mul_le_mul_of_nonneg_left "
              "(norm_7prod_le _ _ _ _ _ _ _) (by positivity)")
        print(f"        _ ≤ ({max_abs} / {LCM} : ℝ) * ({bounds_str}) := by gcongr")
        print(f"        _ = ({max_abs} / {LCM} : ℝ) * Vn^2 * M^{MPOW} := by ring")
    print(f"  | ⟨_ + {N}, h⟩ => absurd h (by omega)")
    print()


def emit_piece_bound(name, items):
    N = len(items)
    prefix = cap_of(name)
    max_abs = max(abs(int(sp.nsimplify(c * LCM))) for _, c in items)
    coef = N * max_abs
    print("set_option maxHeartbeats 800000 in")
    print("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"/-- **Per-piece norm bound for `{name}`**:")
    print(f"`‖{name}(x, V, y)‖ ≤ ({coef}/{LCM}) · Vn² · M⁵`. -/")
    print(f"theorem norm_{name}_le (x V y : 𝔸) (M Vn : ℝ)")
    print("    (hx_M : ‖x‖ ≤ M) (hV_Vn : ‖V‖ ≤ Vn) (hy_M : ‖y‖ ≤ M)")
    print("    (hV_M : ‖V‖ ≤ M)")
    print("    (hM_nn : 0 ≤ M) (hVn_nn : 0 ≤ Vn) :")
    print(f"    ‖{name} 𝕂 x V y‖ ≤ ({coef} / {LCM} : ℝ) * Vn^2 * M^{MPOW} := by")
    print(f"  rw [{name}_eq_sum]")
    print(f"  calc ‖∑ i : Fin {N}, {prefix}Term (𝕂 := 𝕂) x V y i‖")
    print(f"      ≤ ∑ i : Fin {N}, ‖{prefix}Term (𝕂 := 𝕂) x V y i‖ := norm_sum_le _ _")
    print(f"    _ ≤ ∑ _i : Fin {N}, ({max_abs} / {LCM} : ℝ) * Vn^2 * M^{MPOW} :=")
    print(f"        Finset.sum_le_sum (fun i _ => "
          f"{prefix}Term_norm_le (𝕂 := 𝕂) x V y M Vn hx_M hV_Vn hy_M hV_M hM_nn hVn_nn i)")
    print(f"    _ = {N} * (({max_abs} / {LCM} : ℝ) * Vn^2 * M^{MPOW}) := by")
    print("        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring")
    print(f"    _ = ({coef} / {LCM} : ℝ) * Vn^2 * M^{MPOW} := by ring")
    print()


def emit_chunk_bound(i, sub_names, sub_items):
    coefs = [len(it) * max(abs(int(sp.nsimplify(c * LCM))) for _, c in it)
             for it in sub_items]
    K = sum(coefs)
    print("set_option maxHeartbeats 800000 in")
    print("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print(f"/-- **Per-chunk norm bound for `bch_septic_term_taylor2_remainder_part{i}`**:")
    print(f"`‖·(x, V, y)‖ ≤ ({K}/{LCM}) · Vn² · M⁵`. Sums the {NSUB} sub-piece bounds. -/")
    print(f"theorem norm_bch_septic_term_taylor2_remainder_part{i}_le "
          "(x V y : 𝔸) (M Vn : ℝ)")
    print("    (hx_M : ‖x‖ ≤ M) (hV_Vn : ‖V‖ ≤ Vn) (hy_M : ‖y‖ ≤ M)")
    print("    (hV_M : ‖V‖ ≤ M)")
    print("    (hM_nn : 0 ≤ M) (hVn_nn : 0 ≤ Vn) :")
    print(f"    ‖bch_septic_term_taylor2_remainder_part{i} 𝕂 x V y‖ ≤ "
          f"({K} / {LCM} : ℝ) * Vn^2 * M^{MPOW} := by")
    print(f"  rw [bch_septic_term_taylor2_remainder_part{i}_split]")
    for j, nm in enumerate(sub_names):
        print(f"  have h{j+1} := norm_{nm}_le "
              "(𝕂 := 𝕂) x V y M Vn hx_M hV_Vn hy_M hV_M hM_nn hVn_nn")
    s0, s1, s2 = sub_names
    print(f"  calc ‖{s0} 𝕂 x V y + {s1} 𝕂 x V y + {s2} 𝕂 x V y‖")
    print(f"      ≤ ‖{s0} 𝕂 x V y + {s1} 𝕂 x V y‖ + ‖{s2} 𝕂 x V y‖ := norm_add_le _ _")
    print(f"    _ ≤ ‖{s0} 𝕂 x V y‖ + ‖{s1} 𝕂 x V y‖ + ‖{s2} 𝕂 x V y‖ := by")
    print(f"        linarith [norm_add_le ({s0} 𝕂 x V y) ({s1} 𝕂 x V y)]")
    print("    _ ≤ _ := by linarith [h1, h2, h3]")
    print()


def emit_final(chunk_coefs):
    K = sum(chunk_coefs)
    print("set_option maxHeartbeats 800000 in")
    print("omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in")
    print("/-- **Norm bound for `bch_septic_term_taylor2_remainder`**:")
    print(f"`‖bch_septic_term_taylor2_remainder(x, V, y)‖ ≤ ({K}/{LCM}) · M⁵ · ‖V‖²`")
    print("where `M = ‖x‖ + ‖V‖ + ‖y‖`.")
    print()
    print("Every term of the remainder has ≥ 2 factors of V; bounding exactly 2")
    print("V-positions by `‖V‖` and the other 5 by `M` gives the `Vn²·M⁵` shape")
    print("uniformly. Combines the 6 per-chunk bounds via triangle inequality. -/")
    print("theorem norm_bch_septic_term_taylor2_remainder_le (x V y : 𝔸) :")
    print("    ‖bch_septic_term_taylor2_remainder 𝕂 x V y‖ ≤")
    print(f"      ({K} / {LCM} : ℝ) * (‖x‖ + ‖V‖ + ‖y‖)^{MPOW} * ‖V‖^2 := by")
    print("  set M := ‖x‖ + ‖V‖ + ‖y‖ with hM_def")
    print("  set Vn := ‖V‖ with hVn_def")
    print("  have hM_nn : 0 ≤ M := by positivity")
    print("  have hVn_nn : 0 ≤ Vn := norm_nonneg _")
    print("  have hx_M : ‖x‖ ≤ M := by")
    print("    rw [hM_def]; linarith [norm_nonneg V, norm_nonneg y]")
    print("  have hV_M : ‖V‖ ≤ M := by")
    print("    rw [hM_def]; linarith [norm_nonneg x, norm_nonneg y]")
    print("  have hy_M : ‖y‖ ≤ M := by")
    print("    rw [hM_def]; linarith [norm_nonneg x, norm_nonneg V]")
    print("  have hV_Vn : ‖V‖ ≤ Vn := le_refl _")
    print("  unfold bch_septic_term_taylor2_remainder")
    for i in range(1, NCHUNKS + 1):
        print(f"  have c{i} := norm_bch_septic_term_taylor2_remainder_part{i}_le "
              "(𝕂 := 𝕂) x V y M Vn hx_M hV_Vn hy_M hV_M hM_nn hVn_nn")
    P = [f"bch_septic_term_taylor2_remainder_part{i} 𝕂 x V y"
         for i in range(1, NCHUNKS + 1)]
    # nested triangle inequality, peeling the left-associated `+` chain
    for step in range(NCHUNKS - 1, 0, -1):
        lhs = ' + '.join(P[:step + 1])
        rhs = ' + '.join(P[:step]) if step > 1 else P[0]
        print(f"  have e{step} : ‖{lhs}‖ ≤ ‖{rhs}‖ + ‖{P[step]}‖ := norm_add_le _ _")
    es = ', '.join(f"e{j}" for j in range(1, NCHUNKS))
    cs = ', '.join(f"c{j}" for j in range(1, NCHUNKS + 1))
    print(f"  linarith [{es}, {cs}]")
    print()


def main():
    a, b = ncpoly_a(), ncpoly_b()
    bch_7 = extract_degree(bch_series(a, b, 7), 7)
    bch_7_items = sorted([(w, c) for w, c in bch_7.items() if c != 0])

    chunk_word_lists = balanced_chunks(bch_7_items, NCHUNKS)
    chunk_dicts = [defaultdict(lambda: sp.Integer(0), dict(cw)) for cw in chunk_word_lists]
    chunk_sec = [taylor2_remainder_poly(cd) for cd in chunk_dicts]

    # full taylor2_remainder for cross-check
    full_sec = taylor2_remainder_poly(bch_7)

    # split each chunk's taylor2 into NSUB sub-pieces
    all_sub = {}   # (i, j) -> sorted items
    recombined = ncpoly_zero()
    for i in range(NCHUNKS):
        sec_items = sorted([(w, c) for w, c in chunk_sec[i].items() if c != 0])
        subs = split_n(sec_items, NSUB)
        for j, sub in enumerate(subs):
            all_sub[(i, j)] = sub
            for w, c in sub:
                recombined[w] = recombined[w] + c
    assert dict(recombined) == dict(full_sec), "sub-pieces != taylor2_remainder"
    sys.stderr.write("# CAS self-check PASSED: 18 sub-pieces sum to taylor2_remainder\n")
    for i in range(NCHUNKS):
        sizes = [len(all_sub[(i, j)]) for j in range(NSUB)]
        sys.stderr.write(f"#   chunk {i+1}: sub-piece sizes {sizes}\n")

    def piece_name(i, j):
        return f"bch_septic_term_taylor2_remainder_part{i+1}_s{j+1}"

    # ---- [A] sub-piece defs ----
    print("/-! ### Norm bound for `bch_septic_term_taylor2_remainder` (k=7 Phase 2)")
    print()
    print("The k=7 analog of the `bch_sextic_term` Phase-2 norm bound. Bounds")
    print("`‖bch_septic_term_taylor2_remainder(x, V, y)‖ ≤ K · M⁵ · ‖V‖²` with")
    print("`M = ‖x‖ + ‖V‖ + ‖y‖`. The 1491-term remainder is handled by reusing")
    print("the Phase-1 chunk structure: each of the 6 Phase-1 chunks")
    print("`bch_septic_term_taylor2_remainder_part{i}` is split into 3 sub-pieces")
    print("(~83 terms each, under the simp-recursion limit), bounded via a `Fin N`")
    print("Term family, and recombined. CAS-generated via")
    print("`scripts/gen_bch_septic_term_taylor2_bound.py`. -/")
    print()
    print("-- [A] The 18 sub-piece definitions.")
    for i in range(NCHUNKS):
        for j in range(NSUB):
            emit_piece_def(piece_name(i, j), all_sub[(i, j)])

    # ---- [B] chunk split identities ----
    print("-- [B] The 6 per-chunk sub-piece split identities.")
    for i in range(NCHUNKS):
        emit_chunk_split(i + 1, [piece_name(i, j) for j in range(NSUB)])

    # ---- [C] per-chunk Term families + bounds ----
    chunk_coefs = []
    for i in range(NCHUNKS):
        print(f"-- [C{i+1}] Chunk {i+1}: Term families, per-piece bounds, per-chunk bound.")
        for j in range(NSUB):
            emit_piece_term_family(piece_name(i, j), all_sub[(i, j)])
            emit_piece_bound(piece_name(i, j), all_sub[(i, j)])
        sub_items = [all_sub[(i, j)] for j in range(NSUB)]
        emit_chunk_bound(i + 1, [piece_name(i, j) for j in range(NSUB)], sub_items)
        chunk_coefs.append(sum(
            len(it) * max(abs(int(sp.nsimplify(c * LCM))) for _, c in it)
            for it in sub_items))

    # ---- [D] final ----
    print("-- [D] Final combined bound.")
    emit_final(chunk_coefs)


if __name__ == "__main__":
    main()
