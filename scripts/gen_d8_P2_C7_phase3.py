#!/usr/bin/env python3
"""
Generate the k=7 Phase-3 specialization block (d=8 P_2 C_7) for
BCH/SymmetricQuintic.lean.

The naive one-shot specialization identity
`septic_d8_P2_C7_lin_poly = bch_septic_term_lin_diff(½a+b, ¼(ab−ba), ½a)`
makes `match_scalars` elaborate the whole 441-term `bch_septic_term_lin_diff`
specialized at once — which OOM-kills Lean (exit 137). The fix mirrors the
Phase-1/2 chunking: `bch_septic_term_lin_diff = Σᵢ bch_septic_term_lin_diff_partᵢ`
(6 chunks, ≤79 terms each — smaller than the proven-OK d=8 P_3 C_6 case), so
`septic_d8_P2_C7_lin_poly` is split into 6 matching sub-pieces
`septic_d8_P2_C7_lin_poly_s{i}` and the specialization is proved per-chunk.

Emits, after `norm_septic_d7_P2_C6_residual_le`:
  * 6 defs `septic_d8_P2_C7_lin_poly_s{i}` (chunk i of the lin poly).
  * `septic_d8_P2_C7_lin_poly_split`  — the 6-way additive identity.
  * 6 `septic_d8_P2_C7_lin_poly_s{i}_eq` — per-chunk specialization identities.
  * `septic_d8_P2_C7_lin_poly_eq_lin_diff` — the combined specialization.
  * `septic_d8_P2_C7_residual_eq_taylor2` — the residual identity.
  * `norm_septic_d8_P2_C7_residual_le`   — the residual norm bound (≤ 300·s⁹).
"""

import sympy as sp
from collections import defaultdict
import re
import sys
import os

NCHUNKS = 6
D8_LCM = 3870720   # denominator of septic_d8_P2_C7_lin_poly


def lcm_of(items):
    L = 1
    for _, c in items:
        L = sp.lcm(L, sp.denom(sp.nsimplify(c)))
    return int(L)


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


def word_in_xVy(w):
    return tuple(0 if a == 0 else 2 for a in w)

def lin_diff_poly(bch_poly):
    """Σ_w c_w · Σ_{i: w[i]=0} word_with_V_at_i (atoms x=0,V=1,y=2)."""
    result = ncz()
    for w, c in bch_poly.items():
        if c == 0: continue
        w_xVy = word_in_xVy(w)
        for i, atom in enumerate(w):
            if atom == 0:
                nw = list(w_xVy); nw[i] = 1; nw = tuple(nw)
                result[nw] = result[nw] + c
    return defaultdict(lambda: sp.Integer(0), {w: c for w, c in result.items() if c != 0})

def specialize(poly_xVy):
    """x→½a+b, V→¼(ab−ba), y→½a; expand to an {a,b}-ncpoly."""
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


def word_ab(w):
    return ' * '.join(['a', 'b'][a] for a in w)


# specialization spec strings (Lean)
SX = "(2 : 𝕂)⁻¹ • a + b"
SV = "(4 : 𝕂)⁻¹ • (a * b - b * a)"
SY = "(2 : 𝕂)⁻¹ • a"
SIMP_DISTR = ("smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm,\n"
              "    smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc,\n"
              "    neg_mul, mul_neg, neg_neg, sub_neg_eq_add, neg_smul")


def emit_s_def(i, items, lcm):
    print("set_option maxHeartbeats 1600000 in")
    print(f"/-- Chunk {i}/{NCHUNKS} of `septic_d8_P2_C7_lin_poly` ({len(items)} "
          "terms), aligned to")
    print(f"`bch_septic_term_lin_diff_part{i}` under the d=8 P_2 C_7 "
          "specialization. -/")
    print(f"noncomputable def septic_d8_P2_C7_lin_poly_s{i} (𝕂 : Type*) [RCLike 𝕂]")
    print("    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (a b : 𝔸) : 𝔸 :=")
    first = True
    for w, c in items:
        n = int(sp.nsimplify(c * lcm))
        prefix = "    " if first else "  + "
        print(f"{prefix}({n} / {lcm} : 𝕂) • ({word_ab(w)})")
        first = False
    print()


def emit_split():
    parts = ' +\n      '.join(f"septic_d8_P2_C7_lin_poly_s{i} 𝕂 a b"
                              for i in range(1, NCHUNKS + 1))
    print("set_option maxHeartbeats 1024000000 in")
    print("/-- **Chunk split for `septic_d8_P2_C7_lin_poly`**: the 6 sub-pieces")
    print("sum to `septic_d8_P2_C7_lin_poly`. -/")
    print("theorem septic_d8_P2_C7_lin_poly_split (a b : 𝔸) :")
    print("    septic_d8_P2_C7_lin_poly 𝕂 a b =")
    print(f"      {parts} := by")
    print("  unfold septic_d8_P2_C7_lin_poly " +
          ' '.join(f"septic_d8_P2_C7_lin_poly_s{i}" for i in range(1, NCHUNKS + 1)))
    print("  match_scalars <;> ring")
    print()


def emit_s_eq(i):
    print("set_option maxHeartbeats 4000000000 in")
    print(f"/-- Chunk {i}/{NCHUNKS} of the d=8 P_2 C_7 specialization identity:")
    print(f"`septic_d8_P2_C7_lin_poly_s{i}` equals `bch_septic_term_lin_diff_part{i}`")
    print("specialized at `(½a+b, ¼(a·b−b·a), ½a)`. -/")
    print(f"theorem septic_d8_P2_C7_lin_poly_s{i}_eq (a b : 𝔸) :")
    print(f"    septic_d8_P2_C7_lin_poly_s{i} 𝕂 a b =")
    print(f"      bch_septic_term_lin_diff_part{i} 𝕂 ({SX}) ({SV}) ({SY}) := by")
    print(f"  unfold septic_d8_P2_C7_lin_poly_s{i} bch_septic_term_lin_diff_part{i}")
    print(f"  simp only [{SIMP_DISTR}]")
    print("  match_scalars <;> ring")
    print()


def emit_eq_lin_diff():
    print("/-- **Specialization identity (d=8 P_2 C_7)**: `bch_septic_term_lin_diff`")
    print("evaluated at `(x = ½a+b, V = ¼(a·b − b·a), y = ½a)` equals")
    print("`septic_d8_P2_C7_lin_poly(a, b)`. V_2 = ¼(a·b − b·a) is the degree-2 BCH")
    print("coefficient of `bch(½a, b)`. Proved per-chunk (the one-shot 441-term")
    print("`match_scalars` OOM-kills Lean) via the 6 `..._s{i}_eq` identities and")
    print("the `..._split` decomposition. CAS-verified via")
    print("`scripts/verify_d8_P2_C7_taylor2_specialization.py`. -/")
    print("theorem septic_d8_P2_C7_lin_poly_eq_lin_diff (a b : 𝔸) :")
    print("    septic_d8_P2_C7_lin_poly 𝕂 a b =")
    print(f"      bch_septic_term_lin_diff 𝕂 ({SX}) ({SV}) ({SY}) := by")
    print("  rw [septic_d8_P2_C7_lin_poly_split]")
    print("  unfold bch_septic_term_lin_diff")
    print("  rw [" + ', '.join(f"septic_d8_P2_C7_lin_poly_s{i}_eq"
                                for i in range(1, NCHUNKS + 1)) + "]")
    print()


def emit_residual_eq_taylor2():
    print("set_option maxHeartbeats 16000000 in")
    print("/-- **Residual identity (d=8 P_2 C_7)**: after subtracting the leading")
    print("`septic_d8_P2_C7_lin_poly`, the residual equals the specialized")
    print("second-order Taylor remainder. -/")
    print("theorem septic_d8_P2_C7_residual_eq_taylor2 (a b : 𝔸) :")
    print(f"    bch_septic_term 𝕂 ({SX} + {SV})")
    print(f"                      ({SY}) -")
    print(f"    bch_septic_term 𝕂 ({SX}) ({SY}) -")
    print("    septic_d8_P2_C7_lin_poly 𝕂 a b =")
    print(f"      bch_septic_term_taylor2_remainder 𝕂 ({SX})")
    print(f"        ({SV}) ({SY}) := by")
    print("  have h_decomp := bch_septic_term_taylor2_decomp (𝕂 := 𝕂)")
    print(f"    ({SX}) ({SV}) ({SY})")
    print("  rw [septic_d8_P2_C7_lin_poly_eq_lin_diff]")
    print("  linear_combination (norm := abel) h_decomp")
    print()


def emit_norm_residual_le():
    print("set_option maxHeartbeats 16000000 in")
    print("/-- **d=8 P_2 C_7 residual norm bound** via second-order Taylor.")
    print()
    print("`‖residual‖ ≤ 300 · s⁹` for `s = ‖a‖+‖b‖ ≤ 1`. The residual is genuinely")
    print("O(s⁹): V_2 has degree 2, so the deg-7 BCH term with a degree-2 V gives a")
    print("second-order remainder living at degrees 9/12/15. Bound chain: Phase 2")
    print("(k=7, `norm_bch_septic_term_taylor2_remainder_le`) + ‖V_2‖ ≤ s²/2 +")
    print("M ≤ 3s. Actual `(141021/560)·s⁹ ≈ 251.8·s⁹`. This is the fifth and last")
    print("single-V piece of the τ⁷ joint-cancellation roadmap. -/")
    print("theorem norm_septic_d8_P2_C7_residual_le (a b : 𝔸)")
    print("    (hab : ‖a‖ + ‖b‖ ≤ 1) :")
    print(f"    ‖bch_septic_term 𝕂 ({SX} + {SV})")
    print(f"                       ({SY}) -")
    print(f"     bch_septic_term 𝕂 ({SX}) ({SY}) -")
    print("     septic_d8_P2_C7_lin_poly 𝕂 a b‖ ≤ 300 * (‖a‖ + ‖b‖) ^ 9 := by")
    print("  set s := ‖a‖ + ‖b‖ with hs_def")
    print("  have hs_nn : 0 ≤ s := by positivity")
    print("  have ha : ‖a‖ ≤ s := by linarith [norm_nonneg b]")
    print("  have hb : ‖b‖ ≤ s := by linarith [norm_nonneg a]")
    print("  have hs1 : s ≤ 1 := hab")
    print("  rw [septic_d8_P2_C7_residual_eq_taylor2]")
    print(f"  set x : 𝔸 := {SX} with hx_def")
    print(f"  set V2 : 𝔸 := {SV} with hV2_def")
    print(f"  set y : 𝔸 := {SY} with hy_def")
    print("  have h_half_norm : ‖(2 : 𝕂)⁻¹‖ = (2 : ℝ)⁻¹ := by "
          "rw [norm_inv, RCLike.norm_ofNat]")
    print("  have h_quarter_norm : ‖(4 : 𝕂)⁻¹‖ = (4 : ℝ)⁻¹ := by")
    print("    rw [norm_inv, RCLike.norm_ofNat]")
    print("  have hhalf_a : ‖((2 : 𝕂)⁻¹ • a)‖ ≤ s / 2 := by")
    print("    calc ‖((2 : 𝕂)⁻¹ • a)‖ ≤ ‖(2 : 𝕂)⁻¹‖ * ‖a‖ := norm_smul_le _ _")
    print("      _ = (2 : ℝ)⁻¹ * ‖a‖ := by rw [h_half_norm]")
    print("      _ ≤ (2 : ℝ)⁻¹ * s := by gcongr")
    print("      _ = s / 2 := by ring")
    print("  have hy : ‖y‖ ≤ s / 2 := hhalf_a")
    print("  have hx : ‖x‖ ≤ 3 * s / 2 := by")
    print("    calc ‖x‖ = ‖(2 : 𝕂)⁻¹ • a + b‖ := by rw [hx_def]")
    print("      _ ≤ ‖((2 : 𝕂)⁻¹ • a)‖ + ‖b‖ := norm_add_le _ _")
    print("      _ ≤ s/2 + s := by linarith")
    print("      _ = 3 * s / 2 := by ring")
    print("  have hV2 : ‖V2‖ ≤ s^2 / 2 := by")
    print("    have h1 : ‖a * b‖ ≤ s * s := le_trans (norm_mul_le a b) (by gcongr)")
    print("    have h2 : ‖b * a‖ ≤ s * s := le_trans (norm_mul_le b a) (by gcongr)")
    print("    have hab_norm : ‖a * b - b * a‖ ≤ 2 * s^2 := by")
    print("      calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _")
    print("        _ ≤ s * s + s * s := by linarith")
    print("        _ = 2 * s^2 := by ring")
    print("    have hab_nn : 0 ≤ ‖a * b - b * a‖ := norm_nonneg _")
    print("    calc ‖V2‖ ≤ ‖(4 : 𝕂)⁻¹‖ * ‖a * b - b * a‖ := norm_smul_le _ _")
    print("      _ = (4 : ℝ)⁻¹ * ‖a * b - b * a‖ := by rw [h_quarter_norm]")
    print("      _ ≤ (4 : ℝ)⁻¹ * (2 * s^2) := by gcongr")
    print("      _ = s^2 / 2 := by ring")
    print("  have h_phase2 := norm_bch_septic_term_taylor2_remainder_le "
          "(𝕂 := 𝕂) x V2 y")
    print("  set M := ‖x‖ + ‖V2‖ + ‖y‖ with hM_def")
    print("  have hs2_le : s^2 ≤ s := by")
    print("    have h := pow_le_pow_of_le_one hs_nn hs1 (by norm_num : 1 ≤ 2)")
    print("    simpa using h")
    print("  have hVle' : ‖V2‖ ≤ s / 2 := by")
    print("    have h_step : s^2 / 2 ≤ s / 2 := by linarith [hs2_le]")
    print("    exact le_trans hV2 h_step")
    print("  have hM_le : M ≤ 3 * s := by")
    print("    rw [hM_def]; linarith [hx, hVle', hy]")
    print("  have hM_nn : 0 ≤ M := by rw [hM_def]; positivity")
    print("  have hM5 : M^5 ≤ 243 * s^5 := by")
    print("    calc M^5 ≤ (3 * s)^5 := pow_le_pow_left₀ hM_nn hM_le _")
    print("      _ = 243 * s^5 := by ring")
    print("  have hV2sq : ‖V2‖^2 ≤ (1 / 4 : ℝ) * s^4 := by")
    print("    have hV2_nn : 0 ≤ ‖V2‖ := norm_nonneg _")
    print("    calc ‖V2‖^2 ≤ (s^2 / 2)^2 := pow_le_pow_left₀ hV2_nn hV2 _")
    print("      _ = (1 / 4 : ℝ) * s^4 := by ring")
    print("  have hs9_nn : (0 : ℝ) ≤ s^9 := by positivity")
    print("  calc ‖bch_septic_term_taylor2_remainder 𝕂 x V2 y‖")
    print("      ≤ (125352 / 30240 : ℝ) * (‖x‖ + ‖V2‖ + ‖y‖)^5 * ‖V2‖^2 := h_phase2")
    print("    _ = (125352 / 30240 : ℝ) * M^5 * ‖V2‖^2 := by rw [hM_def]")
    print("    _ ≤ (125352 / 30240 : ℝ) * (243 * s^5) * ((1/4 : ℝ) * s^4) := by gcongr")
    print("    _ = (141021 / 560 : ℝ) * s^9 := by ring")
    print("    _ ≤ 300 * s^9 := by nlinarith [hs9_nn]")


def main():
    a, b = nc_a(), nc_b()
    bch_7 = extract_degree(bch_series(a, b, 7), 7)
    bch_7_items = sorted([(w, c) for w, c in bch_7.items() if c != 0])
    chunk_word_lists = balanced_chunks(bch_7_items, NCHUNKS)
    chunk_dicts = [defaultdict(lambda: sp.Integer(0), dict(cw)) for cw in chunk_word_lists]

    S = []
    recombined = ncz()
    for i in range(NCHUNKS):
        lin_i = lin_diff_poly(chunk_dicts[i])
        S_i = specialize(lin_i)
        items = sorted([(w, c) for w, c in S_i.items() if c != 0])
        S.append(items)
        for w, c in items:
            recombined[w] = recombined[w] + c

    # CAS checks
    here = os.path.dirname(os.path.abspath(__file__))
    lean = os.path.join(here, "..", "BCH", "SymmetricQuintic.lean")
    d8 = parse_lean_def(lean, "septic_d8_P2_C7_lin_poly")
    recombined = defaultdict(lambda: sp.Integer(0),
                             {w: c for w, c in recombined.items() if c != 0})
    assert dict(recombined) == dict(d8), "Σ S_i != septic_d8_P2_C7_lin_poly"
    chunk_lcms = [lcm_of(items) for items in S]
    sys.stderr.write("# CAS self-check PASSED: 6 chunks sum to septic_d8_P2_C7_lin_poly "
                     f"(LCM {D8_LCM})\n")
    for i, items in enumerate(S):
        sys.stderr.write(f"#   septic_d8_P2_C7_lin_poly_s{i+1}: {len(items)} terms, "
                         f"LCM {chunk_lcms[i]}\n")

    # ---- emit ----
    print("/-! ### d=8 P_2 C_7 specialization (k=7 Phase 3)")
    print()
    print("Discharges the d=8 P_2 C_7 single-V residual — the fifth and last")
    print("single-V piece of the τ⁷ joint-cancellation roadmap — via the k=7")
    print("second-order Taylor framework. `septic_d8_P2_C7_lin_poly` is split into")
    print("6 sub-pieces aligned to the `bch_septic_term_lin_diff_part{i}` chunks so")
    print("the specialization identity is provable per-chunk (the one-shot")
    print("441-term `match_scalars` OOM-kills Lean). CAS-generated via")
    print("`scripts/gen_d8_P2_C7_phase3.py`. -/")
    print()
    print("-- The 6 per-chunk specialization proofs below are memory-heavy")
    print("-- (each a `match_scalars` over a degree-8 specialized polynomial).")
    print("-- `Elab.async false` serializes their elaboration so peak memory is")
    print("-- one proof at a time, not six in parallel — the latter exhausts RAM.")
    print("set_option Elab.async false")
    print()
    for i in range(NCHUNKS):
        emit_s_def(i + 1, S[i], chunk_lcms[i])
    emit_split()
    for i in range(NCHUNKS):
        emit_s_eq(i + 1)
    emit_eq_lin_diff()
    emit_residual_eq_taylor2()
    emit_norm_residual_le()
    print()
    print("set_option Elab.async true")


if __name__ == "__main__":
    main()
