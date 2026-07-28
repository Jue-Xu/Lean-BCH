# Changelog — Lean-BCH Formalization

Lab notes: completed tasks, failed approaches, and key decisions.

---

## 2026-07-28: Zero-axiom release documentation and downstream audit

**Author:** OpenAI Codex

**What:** Rewrote the active `README.md`, `CLAUDE.md`, and `TODO.md`
documentation around the completed zero-project-axiom milestone. The new
release-facing documentation distinguishes project axioms from Lean's
standard foundations, records the through-degree-eight BCH, symmetric
septic, and Suzuki \(R_5/R_7\) results, describes all 17 Lean modules, and
replaces the obsolete proof-discharge roadmap with integration, release, and
build-performance work.

The build notes now distinguish the macOS-only memory watchdog from Linux
workflows, document the `RSS_CAP_GB` interaction with `LEAN_NUM_THREADS`,
identify the approximately 4 h 13 min measurement as an incremental
`BCH.Suzuki5Quintic` rebuild with dependencies cached, and state the sibling
Lean-Trotter checkout required by the two \(R_7\) scripts. An independent
documentation review checked theorem names, constants, hypotheses, module
ownership, and import edges.

**Lean-Trotter integration:** In an isolated worktree based on
`origin/s4-total-error-convergence` at `c583524`, updated the Lean-BCH pin
from `d455ff0` to `05e8c52` while retaining the direct Mathlib pin
`06a46dae`. The public septic bridge type is unchanged, so no downstream
proof body required modification.

On the 384-CPU, approximately 1.48-TiB server:

- `lake build LieTrotter.Suzuki4ViaBCH` completed 3,371 jobs with zero
  errors; its first cache-populating run took about 6 h 11 min, including
  about 4 h 12 min in `BCH.Suzuki5Quintic`.
- After syncing the final source hashes, the exact target rerun completed in
  about 14 seconds.
- A complete `lake build` completed 3,386 jobs with zero errors in about
  38 seconds.
- `#print axioms` on the upstream septic bridge,
  `norm_suzuki4_level3_bch`, `norm_suzuki4_childs_form_via_level3`,
  `bch_uniform_integrated`, and `norm_suzuki4_level4_uniform` reported only
  `propext`, `Classical.choice`, and `Quot.sound`.

The original Lean-Trotter checkout has substantial uncommitted Lean and
manuscript changes, including an overlapping `Suzuki4ViaBCH.lean` edit. It
was not modified; reconciliation remains a separate, explicit step after
that work is preserved.

**Verification:** `git diff --check` passes. The symmetric-quintic generator
and \(R_7\) certificate generator pass `--check`; the independent verifier
finds zero non-zero words after Suzuki reduction across all 126 degree-seven
words. Source scans find no actual `axiom`, `sorry`, or `admit` declaration.

**Signed:** OpenAI Codex

## 2026-07-28: Final septic matching axiom discharged

**Author:** OpenAI Codex

**What:** Completed the final project-specific axiom discharge in
`BCH/Suzuki5Quintic.lean`. Added reusable cubic/quintic perturbation bounds,
the generated quintic Taylor-word module, an explicit 126-word `R₇`
polynomial, and generated per-word quotient certificates modulo the Suzuki
cubic relation. The exact theorem `suzuki5_R7_matching` now connects the four
degree-seven symmetric-BCH contributions to `suzuki5_R7`.

The explicit `suzuki5_R7` polynomial is connected by a proved private lemma
to the original `Fin 126` family used by its norm bound.  This separates the
large exact coefficient proof from dependent-index sum normalization.

The former `norm_septic_match_residual_le_axiom` is replaced by the proved
private theorem `norm_septic_match_residual_le`. It decomposes the residual
into cubic-linear, cubic-quadratic, cubic-tail, quintic-Taylor, and septic
pieces and bounds every piece at ninth order. The public Stage-3 bound and
uniform septic bridge therefore have no project-specific axiom dependency.

**Verification:** Both generators pass their `--check` modes, and
`scripts/verify_tau7_matching_identity.py` independently expands all 126
degree-seven words and obtains an identically zero difference. On the remote
384-CPU, approximately 1.48-TiB server, the accelerated diagnostic and the
authoritative `lake build BCH.Suzuki5Quintic` both exit successfully; the
authoritative build completes 3,350 jobs under Lean 4.29.0-rc8. `#print
axioms` for both `norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le` and
`suzuki5_log_product_septic_at_suzukiP` reports only `propext`,
`Classical.choice`, and `Quot.sound`. The project now has zero sorries and
zero project-specific axioms.

**Signed:** OpenAI Codex

## 2026-07-22: Symmetric-septic BCH axiom discharged

**Author:** OpenAI Codex

**What:** Completed the joint `C₃`–`C₅` cancellation, assembled it with the
already-proved `C₆` and `C₇` blocks, and replaced the scoped
`symmetric_bch_septic_sub_poly_axiom` with a Lean proof of
`norm_symmetric_bch_septic_sub_poly_le`.

The new `BCH/QuinticMixed.lean` module proves the bilinear norm estimate
needed by the `C₅` mixed second difference.  The `C₃` and `C₄` blocks are
rewritten into compact linear/quadratic operator templates and bounded by
`2·10⁸·s⁹` and `5·10⁷·s⁹`; together with `C₅`–`C₇`, this gives
`‖CDEF‖ ≤ 3·10⁸·s⁹`.  The existing direct block bound
`‖AB‖ ≤ 3·10¹¹·s⁹` then proves the public `10¹²·s⁹` theorem.

**Verification:** `scripts/verify_C345_joint_residual_decomp.py` independently
checks the free-associative-algebra identities and confirms that every
surviving word has weighted degree at least nine.  `lake build
BCH.QuinticMixed`, `lake build BCH.SymmetricSepticAssembly`, and the complete
downstream chain through `BCH.Suzuki5Quintic` pass locally via
`scripts/build_safe.sh`.
The project now has zero sorries and one remaining scoped private axiom,
`norm_septic_match_residual_le_axiom` in `BCH/Suzuki5Quintic.lean`.

**Signed:** OpenAI Codex

## 2026-07-22: Symmetric-septic discharge: budget and joint cancellation

**Author:** OpenAI Codex

**What:** Tightened the outer BCH nonic remainder estimate used by the first
five pieces of `symmetric_bch_septic_extended_hdecomp`.  Regrouping the two
half-`a` terms gives the radius bound
`‖bch(a/2,b)‖ + ‖a/2‖ ≤ s + (48/11)s² ≤ (23/11)s`, instead of the previous
`(57/22)s`.  A sixth-order exponential estimate then gives denominator lower
bound `2 - exp(23/44) ≥ 5/16`.

**Result:** `norm_bch_outer_nonic_remainder_le` improves from
`7·10¹²·s⁹` to `2.5·10¹¹·s⁹`, and `norm_septic_group_AB_le` improves from
`8·10¹²·s⁹` to `3·10¹¹·s⁹`.  This repairs the constant-budget obstruction:
the final symmetric-septic theorem retains `7·10¹¹·s⁹` for the joint
C+D+E+F cancellation bound while preserving its public `10¹²·s⁹` statement.

**Joint-cancellation milestone:** Regrouped both perturbation polynomials by
their BCH homogeneous origins (`C₃`–`C₆` in degree 7 and `C₃`–`C₇` in
degree 8), and proved the exact `septic_group_CDEF_eq_joint_residuals`
identity.  It replaces the former 15-term Group C+D+E+F expression by three
residual blocks, each starting in degree 9.  The `C₇` block is discharged
analytically by `norm_septic_C7_joint_residual_le`, combining the existing
single-`V₂` Taylor theorem with the cubic BCH remainder estimate.

The `C₆` block is also discharged analytically by
`norm_septic_C6_joint_residual_le` (`≤ 12,000,000·s⁹`).  The new generated
module `BCH/SexticMixed.lean` expands the change of
`bch_sextic_term_lin_diff` under a second perturbation into 348 terms, splits
them into three 116-term chunks, and proves the mixed bound
`(8352/1440)·‖V‖·‖W‖·M⁴`.  Combining this at `(V,W)=(V₂,V₃)` with the
existing sextic Taylor remainder and the proved single-`V₂`/single-`V₃`
residuals gives the required ninth-order estimate.  The generator is
`scripts/gen_bch_sextic_term_lin_diff_shift.py`.

**Verification:** Both regroupings pass their independent CAS checkers
(`verify_d7_C_k_diff_matching.py` and `verify_d8_C_k_diff_matching.py`).
`lake build BCH.RemainderBounds`, `lake build BCH.SexticMixed`, and the full
downstream `lake build BCH.SymmetricSepticAssembly` all pass locally.  XPS
was not run because its git-sync workflow requires an explicitly authorized
push.  Neither scoped septic axiom is claimed discharged by this intermediate
commit: the remaining symmetric-side gap is now the first joint residual
block (the `C₃`–`C₅` cancellation).

## 2026-04-22: Symmetric BCH quintic — algebraic core complete

**What:** Closed the algebraic core of `norm_symmetric_bch_cubic_sub_poly_le`,
the symmetric BCH quintic remainder theorem. All ring identities and the
decomposition equality are proven; only a constant-bound bookkeeping step
remains (the stated constant `4000` is mathematically too small).

**Closed this session:**

1. **`symmetric_bch_quartic_identity`** — the four degree-4 contributions
   to `sym_bch_cubic - sym_E₃` sum to zero as a ring identity:
   `½[C₃(a',b),a'] + C₄(a',b) + (-(1/96)·[b,DC_a]) + C₄(a'+b,a') = 0`.
   Proved via 192-scaling + scalar clearing (5-level deep) + `noncomm_ring`.
   Mathematical content: `[DC_b, a] = [b, DC_a]` (both expand to
   `b²a² - 2baba + 2abab - a²b²` in any associative algebra).

2. **`symmetric_bch_cubic_poly_alt_form`** — closed-form and alt-form
   representations of `sym_E₃` agree:
   `-(1/24)[a,[a,b]] + (1/12)[b,[b,a]] = C₃(½a,b) + C₃(½a+b,½a) - (1/16)·DC_a`.
   Proved via 48-scaling + 3-level scalar clearing + `ofNat_smul_eq_nsmul`
   + `noncomm_ring`.

3. **`symmetric_bch_cubic_poly`** + **`symmetric_bch_cubic_poly_smul`** —
   the explicit cubic-poly definition of sym_E₃ and its c³-homogeneity.

4. **Decomposition equality** (inside `norm_symmetric_bch_cubic_sub_poly_le`):
   ```
   sym_bch_cubic - sym_E₃ = R₁ + R₂ + ½[R₁,a'] + ½[C₄(a',b),a']
                          + (C₃(z,a') - C₃(a'+b,a') + (96)⁻¹·[b,DC_a])
                          + (C₄(z,a') - C₄(a'+b,a'))
   ```
   Proved by combining (A) R₂-def substitution, (B) R₁-def substitution,
   (C) the quartic identity, (D) the alt-form identity. Final step uses
   `linear_combination (norm := abel)` with the witness
   `(2:𝕂)⁻¹•a + (2:𝕂)⁻¹•a = a` to bridge a mixed ℕ-smul/𝕂-smul gap that
   `smul_smul` couldn't close directly.

5. **`norm_symmetric_bch_cubic_sub_smul_le`** (main user-facing theorem) is
   now sorry-free — both large-s (crude bound) and small-s (helper-based)
   cases closed, contingent on the helper bound holding.

**Open issue:** the helper's stated constant `4000·s⁵` is mathematically
incorrect for s near 1/4 — `R₂` alone yields `~400000·s⁵` because
`s₂ = ‖z‖+‖a'‖ ≈ 0.523 ≫ s` near the boundary. To close the remaining
triangle-inequality sorry, the helper bound needs either a larger constant
(~10⁶) or a denominator `(2-exp(2s))` analogous to `norm_bch_quintic_remainder_le`.

**Build:** Clean: 26:41.90; Cached: 23:43.32; Incremental BCH module: ~10s.

**Commit count this session:** 13 commits totaling significant Lean code
(several hundred lines), 1 sorry remaining (constant-bound bookkeeping).

---

## 2026-04-21: Quintic BCH sorry-free — `quintic_pure_identity` closed

**What:** Closed the last sorry in `norm_bch_quintic_remainder_le` by closing
the `quintic_pure_identity` ring identity (line 2260). The fifth-order BCH
theorem is now fully proved.

**Problem:** Prior attempt converted against `quintic_pure_identity_cleared`
(a scalar-free version) via `convert ... using 2`, leaving residual nsmul
instance-equality goals from the `NormedAlgebra 𝕂` vs `NormedRing` nsmul
diamond — couldn't be closed by `rfl`.

**Solution:** Dropped the convert detour entirely. Two fixes make direct
`noncomm_ring` work after scalar clearing:

1. **Pre-expand powers:** Added `simp only [pow_succ, pow_zero, one_mul]`
   before the main distribution pass. This unfolds `P₂^2`, `(a+b)^4`, etc.
   into explicit products so that the `(2:𝕂)⁻¹ •` smuls hiding inside
   `P₂ = ab + ½a² + ½b²` participate in scalar clearing.

2. **Intermediate cancellation rules:** Added
   `(12:𝕂) * (2:𝕂)⁻¹ = 6`, `(6:𝕂) * (2:𝕂)⁻¹ = 3`, `(4:𝕂) * (2:𝕂)⁻¹ = 2`,
   `(8:𝕂) * (2:𝕂)⁻¹ = 4`, `(12:𝕂) * ((2:𝕂)⁻¹ * (2:𝕂)⁻¹) = 3` to handle
   the partial-cancellation forms that simp produces when scalars combine
   in different orders (e.g. after `(24:𝕂) * (2:𝕂)⁻¹ = 12` fires, the
   remaining `(12:𝕂) * (2:𝕂)⁻¹` needed its own rule).

After clearing, the goal is a pure ring/nsmul identity and `noncomm_ring`
handles it directly — no dependency on `quintic_pure_identity_cleared`.

**Status:** `norm_bch_quintic_remainder_le` is sorry-free. One sorry
remains (small-s case of `norm_symmetric_bch_cubic_sub_smul_le`, line 3624)
— requires a new *symmetric* BCH quintic remainder theorem to bridge from
the regular BCH quintic to the symmetric composition.

---

## 2026-04-02: M1 + documentation — Lie bracket bridge, README, CLAUDE.md

**What:** Added Lie bracket notation wrappers (`norm_bch_sub_add_sub_lie_le`, etc.)
via `import Mathlib.Algebra.Lie.OfAssociative`. Updated README with full results table,
relation to [Lean-Trotter](https://github.com/Jue-Xu/Lean-Trotter) project, and file structure.
Created CLAUDE.md with project constraints and key techniques.

**Lean-Trotter connection:**
- Lean-Trotter proves first-order Lie–Trotter and second-order Strang via direct exp bounds
- Lean-BCH H2 gives an alternative BCH-based proof that Strang is second-order
- Lean-BCH H1 provides the commutator extraction needed for fourth-order Suzuki S₄ (future)

---

## 2026-04-02: H2 complete — Symmetric BCH (Strang splitting), 0 sorry's

**What:** Proved `norm_symmetric_bch_sub_add_le`: the cubic remainder bound
`‖bch(bch(a/2,b),a/2) - (a+b)‖ ≤ 300·s³` for `s = ‖a‖+‖b‖ < 1/4`.

This shows the Strang splitting `exp(a/2)·exp(b)·exp(a/2) = exp(a+b+O(s³))` — the
commutator `[a/2,b]` from the two BCH applications cancels, leaving only cubic error.

**Proof strategy:**
1. Apply H1 twice: `z = bch(a/2,b) = a/2+b+½[a/2,b]+R₃'` and `bch(z,a/2) = z+a/2+½[z,a/2]+R₃''`
2. Ring identity: `[z,a'] + [a',b] = [z-a'-b, a']` (commutator cancellation)
3. Since `‖z-a'-b‖ = O(s²)`, the bracket `[z-a'-b, a']` is `O(s³)`
4. Remaining terms `R₃'`, `R₃''` are cubic by H1

**Key challenge:** Verifying `‖z‖+‖a/2‖ < ln 2` for the second BCH application,
using `‖bch(a',b)-(a'+b)‖ ≤ 3s₁²/(2-exp s₁)` and `s < 1/4`.

---

## 2026-04-02: H1 complete — Commutator extraction, 0 sorry's

**What:** Proved `norm_bch_sub_add_sub_bracket_le`: the cubic remainder bound
`‖bch(a,b) - (a+b) - ½(ab-ba)‖ ≤ 10s³/(2-eˢ)` where `s = ‖a‖+‖b‖ < ln 2`.

**New lemmas (LogSeries.lean):**
- `logSeriesTerm_one`: `logSeriesTerm x 1 = -(2⁻¹ • x²)`
- `summable_logSeriesTerm_shift2`: double-shifted summability
- `logOnePlus_sub_sub_eq_tsum`: `logOnePlus(x) - x + ½x² = ∑' logSeriesTerm(x, n+2)`
- `norm_logOnePlus_sub_sub_le`: `‖logOnePlus(x) - x + ½x²‖ ≤ ‖x‖³/(1-‖x‖)`

**New lemmas (Basic.lean):**
- `norm_exp_sub_one_sub_sub_le`: third-order exp remainder `‖exp(x)-1-x-½x²‖ ≤ exp(‖x‖)-1-‖x‖-‖x‖²/2`
- `real_exp_third_order_le_div`: `exp(s)-1-s-s²/2 ≤ s³/(6(1-s))` for `0 ≤ s < 1`
- `real_exp_third_order_le_cube`: `exp(s)-1-s-s²/2 ≤ s³` for `0 ≤ s < 5/6`
- `norm_bch_sub_add_sub_bracket_le`: the main theorem

**Proof strategy:**
1. Decompose `bch - (a+b) - [a,b]/2` into piece A (cubic log tail) + piece B (algebraic)
2. Piece A: `logOnePlus(y) - y + ½y²` bounded by `(eˢ-1)³/(2-eˢ)` via `norm_logOnePlus_sub_sub_le`
3. Piece B: Use the identity `W = 2(E₁+E₂+aD₂+D₁b+D₁D₂) - (a+b)P - P(a+b) - P²`
   proved by multiplying through by 2 (avoiding ½ scalar issues) then `noncomm_ring`
4. Bound each component, combine with `nlinarith` using Taylor bound `exp(s) ≤ 1+s+s²`

**Key technique for the algebraic identity:**
The scalar `(2:𝕂)⁻¹ •` doesn't interact with `noncomm_ring` or `abel`. Solution: multiply
both sides by `(2:𝕂)`, clear the scalar via `smul_smul` + `inv_mul_cancel₀` + `one_smul`,
then use `noncomm_ring` on the resulting scalar-free identity. The injectivity of `(2:𝕂) • ·`
recovers the original.

**Cleanup:** Deleted the commented-out old proof attempt for `norm_bch_sub_add_le` (TODO item M3).

---

## 2026-03-31: Phase 2 complete — 0 sorry's, full build passes

**What:** Filled the two remaining sorry's. The BCH structural layer is now fully proved.

**`logOnePlus_exp_sub_one` — log inverts exp:**
- Statement: `logOnePlus(exp(a) - 1) = a` for `‖a‖ < ln 2`
- Proof strategy: **chain-of-neighborhoods** (avoids computing derivatives of `logOnePlus(exp(ta)-1)`)
  1. Define `h(t) = logOnePlus(exp(ta)-1) - ta` on `[0,1]`
  2. Show `h(0) = 0` and `exp(h(t)) = 1` algebraically (via `exp_logOnePlus` + commutativity)
  3. Prove `logOnePlus` is continuous on closed balls (`continuousOn_logOnePlus` via `continuousOn_tsum`)
  4. By uniform continuity on compact `[0,1]`, find `δ > 0`
  5. Induction with step `1/N < δ`: each step uses `exp_eq_one_of_norm_lt`
  6. Conclude `h(1) = 0`

**`norm_bch_sub_add_le` — BCH remainder bound:**
- **Bound corrected** from `2s²·exp(s)` to `3s²/(2-exp(s))`.
  The original bound was provably wrong (fails at `s ≈ 0.4` — the decomposition bound
  `(exp(s)-1)/(2-exp(s)) - s` diverges as `s → ln 2`, so no fixed `C·s²·exp(s)` works).
- The corrected bound `3s²/(2-exp(s))` is tight near `s = 0` (leading term `3s²/2`)
  and correctly diverges at `s = ln 2`.
- Key inequality: `exp(s)(1+s) ≤ 1+2s+3s²` for `s < ln 2`, proved via
  `Real.norm_exp_sub_one_sub_id_le` (gives `exp(s) ≤ 1+s+s²`) and `s³ ≤ s²`.

**New helper lemmas:**
- `continuous_logSeriesTerm`: each `y ↦ logSeriesTerm y n` is continuous
- `continuousOn_logOnePlus`: `logOnePlus` is continuous on `closedBall 0 r` for `r < 1`

**Failed approaches for `logOnePlus_exp_sub_one`:**
- Direct norm bound `‖L-a‖ < ln 2`: diverges for `‖a‖ > 0.44`, only works for small norms
- ODE/derivative approach on `logOnePlus(exp(ta)-1)`: requires chain rule for `logOnePlus`
  as a function of its Banach algebra argument — would need term-by-term differentiation
  of `∑ cₙ(exp(ta)-1)^{n+1}`, too heavy
- Linear parameterization `logOnePlus(t·(exp(a)-1))`: its derivative is NOT `a`
  (it's `(1+t·y)⁻¹·y` where `y = exp(a)-1`), so ODE constancy doesn't apply

**Lessons learned:**
- The chain-of-neighborhoods argument is simpler than the ODE approach when you only need
  the function VALUE (not its derivative). Uniform continuity + local injectivity replaces
  the entire derivative computation.
- `continuousOn_tsum` (Weierstrass M-test) is the right tool for continuity of power series
  on closed balls. Works cleanly with `ContinuousOn.comp` for compositions.
- Always check bounds numerically before attempting a Lean proof. The `2s²·exp(s)` bound
  would have wasted days if we'd tried to prove it.

---

## 2026-03-31: Phase 2 infrastructure — helper lemmas (`e56f49f`)

**What:** Added building blocks for the two remaining sorry's.

**New proved lemmas:**
- `norm_exp_sub_one_sub_le`: B4 bound `‖exp(x)-1-x‖ ≤ exp(‖x‖)-1-‖x‖`
- `exp_eq_one_of_norm_lt`: local injectivity `exp(z)=1 ∧ ‖z‖<ln2 → z=0`
- `commute_logOnePlus_of_commute`: `Commute x a → Commute (logOnePlus x) a`

**Two sorry's remain:**
1. `logOnePlus_exp_sub_one` — strategy: connectedness on [0,1], blocked on `restrictScalars` typeclass
2. `norm_bch_sub_add_le` — strategy: decompose + B4, may need to adjust constant

---

## 2026-03-31: Phase 2 core — `exp(bch a b) = exp a * exp b` (`1672886`)

**What:** The structural BCH theorem. For `‖a‖+‖b‖ < ln 2`:
- Defined `bch(a,b) = logOnePlus(exp(a)*exp(b) - 1)`
- Proved `exp(bch a b) = exp a * exp b` via `exp_logOnePlus`
- Proved smallness condition `‖exp(a)exp(b)-1‖ < 1`
- Proved `norm_exp_le` and `norm_exp_sub_one_le` for general Banach algebras

---

## 2026-03-31: Phase 1 complete — `exp(logOnePlus x) = 1+x` (`18a2f85`)

**What:** The hardest lemma in the project, fully proved.

**Proof (ODE argument):**
1. Define `Q(t) = exp(-logOnePlus(tx)) · (1+tx)`
2. Show `Q(0) = 1`
3. Show `Q` differentiable via `hasDerivAt_tsum` for the log series
4. Show `Q'(t) = 0`: L'(t) = (1+tx)⁻¹·x (Neumann series), cancellation in product rule
5. Conclude `Q ≡ 1` by `is_const_of_deriv_eq_zero`

**Key insight:** Commutativity in the x-algebra ensures the exp chain rule applies.

**Failed approaches:**
- `variable (𝕂) in` with doc comments — parser issues (same as Trotter)
- Direct power series composition — too heavy, Mathlib's `FormalMultilinearSeries.comp` is unwieldy
- Real case extension — proved `exp_logOnePlus_real` and `exp_logOnePlus_complex` but couldn't extend to general 𝔸 without the ODE argument

---

## 2026-03-30: Phase 1 partial — log series + ℝ/ℂ cases (`f9a62d9`)

**What:** Log series infrastructure + exp∘log identity for ℝ and ℂ.

**Proved:**
- `logOnePlus` definition via alternating power series
- 9 lemmas: summability, norm bounds, shifted series
- `logOnePlus_real_eq`: log series = `Real.log(1+t)` via `Real.hasSum_pow_mul_geometric`
- `exp_logOnePlus_real`: exp∘log = id for ℝ via `Real.exp_log`
- `hasSum_logSeriesTerm_complex`: log series = `Complex.log(1+z)` via `Complex.hasSum_taylorSeries_log`
- `exp_logOnePlus_complex`: exp∘log = id for ℂ

---

## 2026-03-30: Initial commit (`e710047`)

**What:** Project scaffold with Lean 4.29.0-rc8 + Mathlib dependency. Stub files.

**Repository:** https://github.com/Jue-Xu/Lean-BCH (private)
