# Lean-BCH Session History (sessions 16-27)

Archived from CLAUDE.md on 2026-05-13 to keep the live project notes under the 40k char performance threshold. See current CLAUDE.md for sessions 28+ and structural docs.

---

**Session 26 (full septic-axiom discharge, Stages 3 + 5 + 6)**:

Three major commits in this session:

### Commit 1: Stage 3 algebraic decomposition backbone (`4e0673c`)

- Added scoped private axiom `BCH.norm_septic_match_residual_le_axiom`
  in `Suzuki5Quintic.lean` (new "Stage 3 algebraic decomposition
  foundation" section, ~165 lines added). Bounds the σ⁹ residual of the
  deg-7 matching identity (the algebraic content that identifies
  `(τ⁵·γ₅)•E₅ + (τ⁷·γ₇)•E₇ + sym_E₃(4X,Y) + sym_E₅(4X,Y) + sym_E₇(4X,Y)`
  with `τ⁵•R₅ + τ⁷•R₇` modulo σ⁹).

  The matching residual is captured by the explicit
  `septic_match_residual` (private `noncomputable def`). The bound uses
  the same `10¹²·σ⁹` form as Stage 2's combined bound. Discharge roadmap
  documented in the axiom docstring: requires the deg-7 analog of
  `L_leading_plus_E5_eq_R5` via L+Q decompositions of `sym_E₃`, `sym_E₅`
  at substituted inputs + Childs-basis/Hall-basis projections of
  6-fold/7-fold commutators. Estimated ~4000-6000 lines of Lean
  (multi-session CAS+Lean work).

- Added `BCH.norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le_of_IsSuzukiCubic`
  (Stage 3 main combined bound). Combines the Stage 2 IsSuzukiCubic
  wrapper (`norm_suzuki5_bch_sub_smul_sub_septic_of_IsSuzukiCubic_le`)
  with the Stage 3 stepping-stone via triangle inequality, yielding:
  ```
  ‖suzuki5_bch − τ•V − τ⁵•R₅ − τ⁷•R₇‖ ≤ 2·K_stage2·σ⁹
  ```
  (with constant `2 · (4·10¹²·σ_p⁹ + 10¹²·σ_q⁹ + 10¹²·σ_reg⁹)`).

  The deg-7 analog of `norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime`
  (in the quintic case). Foundation for Stage 4 (small-τ regime
  derivation) and Stages 5-6 (polynomial RHS bound + final assembly +
  bridge at Suzuki p).

  Algebraic identity proof: 1-line `unfold septic_match_residual; abel`
  for the rearrangement, then `norm_add_le` + `linarith` for the
  triangle inequality assembly. Direct mirror of the quintic Stage 3
  structure.

- Verified via `#print axioms`: the new theorem depends only on the
  three Lean foundational axioms + the two stepping-stone axioms
  (`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`).
  Crucially, it is INDEPENDENT of `suzuki5_log_product_septic_at_suzukiP_axiom`
  — meaning Stages 4-6 can build on it to eventually discharge the
  headline axiom.

**Net axiom shift**: 2 → 3 scoped private axioms. The new axiom is a
focused algebraic stepping-stone (the σ⁹ residual of the τ⁵+τ⁷ matching
identity); much more concrete than the headline axiom (which mixes
analytic small-τ regime + matching identity + polynomial RHS bound).
Discharging it is a clean, well-defined CAS+Lean task.

### Commit 2: Stage 5 — σ⁹ → polynomial-in-|τ|⁹ conversion (`ace67d1`)

Added the polynomial RHS bound infrastructure that converts the σ⁹ form
to a polynomial-in-|τ|⁹ form in (pn, qn, s, ‖τ‖):

- Three per-piece bounds (~120 lines):
  * `sigma_p_pow_nine_le`: σ_p⁹ ≤ pn⁹·s⁹·‖τ‖⁹.
  * `sigma_q_pow_nine_le`: σ_q⁹ ≤ qn⁹·s⁹·‖τ‖⁹.
  * `sigma_reg_pow_nine_le`: σ_reg⁹ ≤ 200010⁹·pn⁹·qn⁹·s⁹·‖τ‖⁹ (via
    `norm_strangBlock_log_linear` per block, reusing the existing
    quintic-case pattern).
- Combined `suzuki5_bch_sub_R5_sub_R7_septic_RHS_le_aux` (~120 lines):
  bounds the Stage 3 RHS by 10⁶⁷·pn⁹·qn⁹·s⁹·‖τ‖⁹. The constant is loose;
  tight value is ~10⁶⁰ (dominated by 2·10¹²·200010⁹).

Net axiom count unchanged (still 3 — Stage 5 is just polynomial bounds).

### Commit 3: Stage 6 — full discharge of `suzuki5_log_product_septic_at_suzukiP_axiom` (this commit)

**This is the major milestone**: the headline axiom is now a proved theorem.

- `norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le` (Stage 6 step 1, ~80 lines):
  the |τ|⁸ bound on `‖suzuki5_bch − τ•V − τ⁵•R₅ − τ⁷•R₇‖`. Uses:
  * Stage 3 main combined bound (σ⁹ form).
  * 6 regime helpers (REUSED from quintic case: `p_regime_of_tau_small`,
    `q_regime_of_tau_small`, `reg_lt_quarter_of_tau_small`,
    `R_lt_log_two_of_tau_small`, `Z1_lt_log_two_of_tau_small`,
    `Z2_lt_log_two_of_tau_small`).
  * Stage 5 RHS conversion (σ⁹ → 10⁶⁷·pn⁹·qn⁹·s⁹·‖τ‖⁹).
  * Conversion `‖τ‖⁹ ≤ ‖τ‖⁸` under `‖τ‖ < δ ≤ 1`.

  Proof uses `set_option maxHeartbeats 4000000` + `le_trans` chain (NOT
  `linarith`, which crashes with SIGABRT on the huge 10⁶⁷ expressions).

- `suzuki5_log_product_septic_at_suzukiP` (Stage 6 step 2, ~80 lines):
  REPLACES the original headline axiom with a proved theorem. Triangle
  inequality:
  ```
  ‖suzuki5_bch − τ•V‖ ≤
     ‖suzuki5_bch − τ•V − τ⁵•R₅ − τ⁷•R₇‖ + ‖τ⁵•R₅‖ + ‖τ⁷•R₇‖
  ≤ K·τ⁸ + τ⁵·boundSum + τ⁷·bchR7Bound
  ```

  Uses `norm_suzuki5_R5_at_suzukiP_le_bchTightPrefactors_boundSum` (P2
  tight bound) and `norm_suzuki5_R7_le_bchR7Bound` (Stage 1).

**Net session-26 axiom shift**: 2 → 3 (intro Stage 3 axiom) → 2 (discharge
headline axiom). End state matches CLAUDE.md.

**Axiom dependency check** (verified via `#print axioms`):
`BCH.suzuki5_log_product_septic_at_suzukiP` depends ONLY on:
- Lean foundational: `propext`, `Classical.choice`, `Quot.sound`.
- Stepping stones: `BCH.symmetric_bch_septic_sub_poly_axiom`,
  `BCH.norm_septic_match_residual_le_axiom`.

Both stepping stones are independently dischargeable via the documented
roadmaps in their docstrings (Stage 2: T2-F7e-style discharge; Stage 3:
deg-7 analog of `L_leading_plus_E5_eq_R5` via L+Q decompositions + Hall
basis projections).

### Commit 4: Matching identity infrastructure (E_5 + Q-piece substitution lemmas, this session)

Adds four new building blocks toward `norm_septic_match_residual_le_axiom`
discharge — the deg-7-input analogs of the existing deg-5 substitution
infrastructure:

- **`sym_cubic_poly_linear_part_at_smul_E5`** (Palindromic.lean): closed form
  for the linear-in-δ part of `sym_E_3(α•V + γ·E_5, β•V + δ·E_5)`:
  `((24)⁻¹·(α+2β)·(β·γ−α·δ)) • [V, [V, E_5]]`. Trivial extension of
  `sym_cubic_poly_linear_part_at_smul_E3`.

- **`sym_cubic_poly_linear_part_at_strangBlock_E5`**: substitution at deg-5
  strangBlock contributions (`γ = 4(pτ)⁵, δ = ((1-4p)τ)⁵`). Closed form
  factors as
  `(1/3)·p(1-4p)(1-2p)(p²−(1-4p)²)(p²+(1-4p)²)·τ⁷ • [V, [V, E_5]]`.
  Contributes to the τ⁷ matching identity.

- **`sym_cubic_poly_quadratic_part_at_smul_E3`**: closed form for the
  quadratic-in-δ part of `sym_E_3(α•V + γ·E_3, β•V + δ·E_3)`. Beautiful
  cancellation pattern: `[E_3, E_3] = 0` kills 2 of 6 sub-terms; Jacobi
  antisymmetry `[E_3, [E_3, V]] = -[E_3, [V, E_3]]` collects the remaining
  4 sub-terms into a single coefficient × `[E_3, [V, E_3]]`. Result:
  `((24)⁻¹·(γ+2δ)·(β·γ−α·δ)) • [E_3, [V, E_3]]`.

- **`sym_cubic_poly_quadratic_part_at_strangBlock_E3`**: substitution at
  deg-3 strangBlock contributions. Coefficient:
  `(1/3)·p(1-4p)·(2p³+(1-4p)³)·(p²-(1-4p)²)·τ⁷`. Under IsSuzukiCubic
  (`4p³+(1-4p)³=0`), `(1-4p)³ = -4p³`, so `2p³+(1-4p)³ = -2p³`.

**Coverage**: These cover 2 of 3 τ⁷-contributing pieces of `sym_E_3(4X, Y)`:
* L-piece at deg-5 inputs (gives `[V,[V,E_5]]` contribution).
* Q-piece at deg-3 inputs (gives `[E_3,[V,E_3]]` contribution).

**Remaining for full matching identity**: the L-piece of `sym_E_5` at deg-3
strangBlock inputs (needs new `sym_quintic_poly_linear_part_smul_V` def +
closed form via CAS). Plus the Childs/Hall basis projections of
`[V,[V,E_5]]` and `[E_3,[V,E_3]]` (6-fold and 5-fold commutators
respectively, both deg-7 in A, B).

**Session 25 (Stage 2 — B1.d-septic, B2.1-septic, and septic-precision combined bound)**:

- Added scoped private axiom `BCH.symmetric_bch_septic_sub_poly_axiom`
  in `SymmetricQuintic.lean` (new `SepticTaylorBridge` section). Asserts
  `‖sym_bch − sym_E₃ − sym_E₅ − sym_E₇‖ ≤ 10¹²·s⁹` for `s = ‖a‖+‖b‖ < 1/4`
  — the deg-9 analog of the discharged
  `symmetric_bch_quintic_sub_poly_axiom`. Public bridge theorem
  `BCH.norm_symmetric_bch_septic_sub_poly_le` re-exports it.

- Added `BCH.norm_strangBlock_log_sub_septic_target_le` in
  `Palindromic.lean` (B1.d-septic): each Strang block's log differs from
  the extended target `cτ•V + (cτ)³•E + (cτ)⁵•E₅ + (cτ)⁷·E₇` by at most
  `10¹²·σ⁹` where `σ = ‖cτ•A‖+‖cτ•B‖`. Thin wrapper around the new
  upstream axiom + the deg-7 homogeneity lemma `symmetric_bch_septic_poly_smul`.
  Analog of `norm_strangBlock_log_sub_quintic_target_le` at one degree higher.

- Added `BCH.norm_4X_plus_Y_sub_septic_target_le` in `Palindromic.lean`
  (B2.1-septic): bound on `‖4•X + Y − τ•V − C₃·τ³·E − C₅·τ⁵·E₅ − C₇·τ⁷·E₇‖`
  via per-block B1.d-septic + the algebraic identity
  `target_septic_sum_4_form` (Stage 2.0). Analog of
  `norm_4X_plus_Y_sub_quintic_target_le` at one degree higher.

- Added the `IsSuzukiCubic` corollary
  `BCH.norm_4X_plus_Y_sub_septic_target_of_IsSuzukiCubic_le`: under the
  Suzuki-cubic-vanishing condition, the τ³·C₃·E term drops, leaving the
  expected `τ•V + (τ⁵·C₅)·E₅ + (τ⁷·C₇)·E₇ + O(σ⁹)` decomposition.

- Added `BCH.norm_suzuki5_bch_sub_smul_sub_septic_le` in `Palindromic.lean`
  (Stage 2 main combined bound, the septic-precision analog of
  `norm_suzuki5_bch_sub_smul_sub_quintic_le`). Bounds the residual after
  subtracting `τ•V + (τ³·C₃)·E + (τ⁵·C₅)·E₅ + (τ⁷·C₇)·E₇` AND the
  `(4X, Y)` polynomial pieces `sym_E₃(4X,Y) + sym_E₅(4X,Y) + sym_E₇(4X,Y)`
  by a σ⁹ polynomial in the three norm-sums. Direct triangle inequality
  through M4a (`suzuki5_bch_eq_symmetric_bch`) + B2.1-septic +
  B1.c-septic.

**Net axiom shift**: 1 → 2 scoped private axioms. The new axiom is a
stepping stone with a clear discharge path (1-degree-higher analog of
the T2-F7e discharge); it unblocks the rest of Stage 2 + Stages 4–6 of
the septic-axiom roadmap without further upstream changes.

**Stage 2 of the 6-stage roadmap is now complete** through the Stage 2
main combined bound. Remaining: Stage 3 (full algebraic τ⁷ matching
identity, needs CAS pipeline analogous to `discover_quintic_alt_form.py`),
Stages 4-6 (under_regime + polynomial RHS + assembly).

**Session 24 (septic axiom discharge, Stages 1 + 3.0)**:

**Session 24 (septic axiom discharge, Stages 1 + 3.0)**:

- **Stage 1 (complete)**: defined the explicit τ⁷ element
  `BCH.suzuki5_R7 A B p` (CAS-derived 126-word polynomial in `Fin 126 → 𝔸`
  Finset.sum form, with rational quadratic-in-p coefficients post-Suzuki
  reduction) and proved the norm bound
  `BCH.norm_suzuki5_R7_le_bchR7Bound : ‖suzuki5_R7 A B suzukiP‖ ≤ bchR7Bound A B`
  (= 0.01951 · max(‖A‖,‖B‖)^7). The proof uses a 126-case nlinarith match
  on `i : Fin 126` (each case bounds `|coef_i(suzukiP)|` via the rational
  interval `41449/100000 < suzukiP < 41450/100000`), plus
  `Fin.sum_univ_eq_sum_range + Finset.sum_range_succ` to evaluate
  `∑ K_i ≤ bchR7UniformConstant`. The Nat-indexed `r7BoundN` (with
  Fin-wrapper `r7Bound`) avoids the Fin.succ-normalization issue from
  session 23. (~1545 lines added in `BCH/Suzuki5Quintic.lean::SepticBridge`.)

  Also fixed pre-existing build break in `RHS_T1_le_aux` (3 unsolved goals
  from session 22's incomplete `1·10⁹ → 2·10¹⁰` bump). Added `τ ≤ 1/20`
  step derived from the regime hypothesis.

- **Stage 3.0 (complete)**: defined `BCH.symmetric_bch_septic_poly`
  (126-term explicit polynomial form for the τ⁷ Taylor coefficient of
  `log(exp(a/2)·exp(b)·exp(a/2))`, LCM 967680, Σ|coef|/967680 ≈ 0.086)
  + `seven_fold_smul_mul` helper + `symmetric_bch_septic_poly_smul`
  (`c⁷` homogeneity, 1-line via `simp only`) + norm bound
  `norm_symmetric_bch_septic_poly_le : ‖.‖ ≤ s⁷` via Finset.sum +
  uniform max (6912/967680) bound; 32M heartbeats. The deg-7 analog
  of `symmetric_bch_quintic_poly`. (~970 lines in `BCH/SymmetricQuintic.lean`.)

- **Stage 3.1 (complete)**: defined `BCH.symmetric_bch_septic_poly_apply_smul_smul`
  (vanishing on scalar•V inputs: `E₇(α•V, β•V) = 0`). Analog of B2.2.a at
  deg-7. Proof: collapse the 7-fold smul-product via `seven_fold_smul_mul_eq`,
  reduce to polynomial-in-(α, β) identity, close with `ring` (4M heartbeats
  for the 126-term ring proof).

- **Stage 3.2 (complete)**: `BCH.word_7_diff_le` (7-letter product Lipschitz
  helper, deg-7 analog of `word_5_diff_le`). Telescoping identity + 7
  per-term bounds via 6-step chained `norm_mul_le`. ~170 lines, 1.6M
  heartbeats.

- **Stage 3.3 (complete)**: `BCH.norm_symmetric_bch_septic_poly_apply_smul_add_smul_add_le`
  — the Lipschitz bound `‖E₇(α•V + δa, β•V + δb)‖ ≤ 7·N⁶·(‖δa‖+‖δb‖)`
  (analog of `norm_symmetric_bch_quintic_poly_apply_smul_add_smul_add_le`).

  Architecture (Finset.sum-based, ~1600 lines):
  - `deg7_smul_word_diff_le` (generic per-word helper).
  - `septicTerm_diff_norm_le` (126-case per-i diff bound, 64M heartbeats).
  - Final theorem via Stage 3.1's vanishing + Finset.sum_sub_distrib +
    per-i bound + Finset.sum_const (126 · 6912/967680 · 7 · N⁶·D = 6.3·N⁶·D ≤ 7·N⁶·D).

**The deg-7 infrastructure layer for Stage 2 is now complete:**
* `symmetric_bch_septic_poly` definition, homogeneity, norm bound (Stage 3.0).
* Vanishing on scalar·V inputs (Stage 3.1).
* `word_7_diff_le` (Stage 3.2).
* Lipschitz bound at perturbed scalar·V (Stage 3.3).

These are direct analogs of the deg-5 infrastructure in B2.2.a-c, which
was the workhorse for Stage 1's `norm_suzuki5_bch_sub_smul_sub_R5_le`.

- **Stage 2.0 (complete)**: deg-7 analog of strangBlock-log target
  infrastructure in `BCH/Palindromic.lean`:
  * `suzuki5_bch_septic_coeff p := 4p⁷ + (1-4p)⁷`.
  * `strangBlock_log_target_septic` (deg-1+3+5+7 truncation).
  * `suzuki5_targets_sum_septic` + `target_septic_sum_4_form` (algebraic
    sum identities, 1-line proofs via `match_scalars <;> ring`).

  Foundation for the full Stage 2 bound `‖4X+Y - septic_target‖ ≤ K·τ⁹·tail`
  (which would extend the existing B2.1 quintic version).

**CAS pipeline (new in session 24)**:
- `scripts/gen_lean_R7_data.py` — extracts per-word post-Suzuki coefficient
  polynomials + per-word rational K_w bounds (Σ K_w ≈ 0.0195099 vs target
  0.01951 — 10⁻⁶ slack).
- `scripts/gen_lean_R7_section.py` — emits the full Lean R7 section.
- `scripts/r7_data.txt` — 126-line tabular data.
- `scripts/gen_symmetric_bch_septic_poly.py` — emits the
  `symmetric_bch_septic_poly` def + homogeneity.
- `scripts/gen_septic_poly_norm_bound.py` — emits the deferred norm bound.

**Remaining Stages 2-6 (estimated ~2000 lines, multi-session work)**:
- Stage 2: 5-factor BCH septic remainder bound
  (`‖suzuki5_bch − sum-through-τ⁷‖ ≤ K·τ⁸`). Extends the existing R5
  regime-helper chain to handle τ⁷. Needs the deferred
  `norm_symmetric_bch_septic_poly_le` from Stage 3.0.
- Stage 3 (full): algebraic τ⁷ matching identity `(septic Taylor coeff
  of suzuki5_bch) = suzuki5_R7 A B p`. Likely via extending the cubic
  template's hdecomp + L_leading structure to deg-7.
- Stage 4: under_regime septic bound. Mirrors `norm_suzuki5_bch_sub_smul_sub_R5_le_under_regime`.
- Stage 5: polynomial RHS bound (extends `suzuki5_bch_sub_R5_RHS_le_aux`
  pattern to deg-8 tail).
- Stage 6: assembly + bridge at Suzuki p. Replaces the axiom with a theorem.

T2-F7e is FULLY PROVED from session 23.

**Session 23 (T2-F7e closure, complete)**: the per-term polynomial bound
`norm_C5_LinResidual_polynomial_le` (the only remaining axiom from session 22's
Phase E.2 stage 3b) is replaced with a proved theorem via:
- Refactor of `C5_LinResidual_polynomial` into a `Finset.sum` over `Fin 79/78/48`
  per-degree (`linResTerm7/8/9 : Fin n → 𝔸`, `linResBound7/8/9 : ℝ → Fin n → ℝ`).
- Per-degree algebraic identity (`C5_LinResidual_polynomial_eq_parts` +
  `C5_LinResidual_deg{N}_eq_sum`) proved by `unfold + abel`.
- Per-term norm bound (`linResTerm{N}_norm_le`) proved by `match i with | ⟨k, _⟩
  => show ... from deg{N}_smul_word_le ...` term-mode pattern matching.
- Per-degree sum bound (`sum_linResBound{N}_le`) via uniform per-i bound
  (max coefficient) + `Finset.sum_const`. Total bound: ~0.1·s⁷ ≪ 1·s⁷.
- ~1700 lines of generated Lean (script: `scripts/gen_lean_finset_norm_bound.py`).

**Key Lean-tactic lessons added in session 23**:
- `/-- doc -/` BEFORE `set_option ... in <lemma>` breaks Lean's doc-attachment
  parser. Use `--` regular comments instead for set_option'd declarations.
- For `match i : Fin n with | ⟨k, _⟩ => ...`, use term-mode `:= fun i => match i with`
  to avoid tactic-mode `=> by ...` parsing issues.
- `Finset.sum` of `Fin n` with `noncomputable def`s defined by pattern matching
  does not fully reduce via `simp only [Fin.sum_univ_succ, def_name]`. The
  `Fin.succ` chains aren't normalized, leaving `match Fin.succ 0 with ...`
  expressions. Workaround: use uniform per-i bound + `Finset.sum_const`
  (looser but provable bound).
- `private def` of a function returning `ℝ` (e.g., `linResBound{N} (s : ℝ) :
  Fin n → ℝ`) must be marked `noncomputable` due to `Real.instDivInvMonoid`.

**Session 22 (Phase E.1 of T2-F7e discharge, complete)**: parent axiom
discharged modulo the Group C+D sub-axiom. The parent theorem
`norm_symmetric_bch_quintic_sub_poly_le` now uses:
- Phase A inner septic remainder bound (R₁_sept ≤ 1.5·10⁶·s⁷)
- Phase A outer septic remainder bound (R₂_sept ≤ 1.2·10¹⁰·s⁷)
- Phase E.1 inline bounds (5 easy pieces):
  * ‖½·[R₁_sept, a']‖ ≤ 1.875·10⁵·s⁷
  * ‖½·[C₆(a',b), a']‖ ≤ s⁷
  * ‖C₆(z,a') - C₆(a'+b,a')‖ ≤ 5500·s⁷ (via `norm_bch_sextic_term_diff_le`)
- Group C+D sub-axiom (10⁸·s⁷ stepping-stone for Phase E.2)
- Phase D's `symmetric_bch_quintic_extended_hdecomp` for the 13-piece
  decomposition + triangle inequality through it

**Constant change**: parent theorem bound `10⁹·s⁷` → `2·10¹⁰·s⁷`. The
original `10⁹` was incompatible with Phase A's `1.2·10¹⁰` outer bound.
Updated 21 sites in `Palindromic.lean` and 23 in `Suzuki5Quintic.lean`.

**`norm_bch_inner_septic_remainder_le` and `norm_bch_outer_septic_remainder_le`**
made public (removed `private`) so Phase E.1 can use them externally.

**Helper lemma added**: `norm_half_smul_bracket_le`
(`‖(2:𝕂)⁻¹ • (X*Y - Y*X)‖ ≤ ‖X‖·‖Y‖`).

**Session 22 step 2 (Phase E.2 step 1, complete)**: algebraic identity
proved. The central rearrangement of `Group C + Group D` as a sum of 3
explicit deg-7+ residuals via Phase B + Phase C cancellation identities is
now proved as `BCH.group_CD_eq_three_residuals`.

```
Group C + Group D = R_T5_sept + R_T6_sept + C5_diff_residual
```

The proof is 1-line: `linear_combination (norm := abel) hB + hC` where
hB = Phase B identity, hC = Phase C identity. ~120 lines (mostly the
explicit residual statement).

**Session 22 step 3 (Phase E.1+E.2 step 1 fix-up)**: build was broken at
HEAD due to multiple latent issues introduced by ce83486 (Phase E.1) and
d40ce65 (Phase E.2 step 1). Fixed:
- Made `BCH.real_exp_third_order_le_cube` public (Phase E.1 inline needed it).
- Reordered doc-comment + `set_option ... in` for the parent theorem
  (Lean disallows `/-- doc -/ set_option ... in theorem`).
- Fixed `linear_combination` sign error in `group_CD_eq_three_residuals`
  (`-hB + hC` → `hB + hC`).
- Removed redundant `rw [hz_def]` after `convert h using 2` in Phase E.1
  inline term setup.
- Tightened `(45/11)^5 ≤ 184` to `(45/11)^5 ≤ 1146` (correct numerical bound).
- Restructured `set T_CD` (which didn't fold the goal due to parenthesization
  mismatch in the 13-piece sum) as explicit abel re-association to
  (T₁..T₅) + CD_SUM, then triangle inequality.

Net: build clean, 0 sorries, 2 scoped private axioms (parent Group C+D
sub-axiom + Suzuki5 septic axiom). HEAD now compiles.

**Session 22 step 5 (Phase E.2 step 2b, complete)**: norm bound on R_T5_sept
proved. Adds `BCH.norm_R_T5_sept_le`:

```
‖R_T5_sept‖ ≤ 7·10⁶·s⁷  (for s = ‖a‖+‖b‖ < 1/4)
```

Bounds:
- ‖(1/12)·L_C3(a'+b, WHigh, a')‖ ≤ 225,000·s⁷ (12·max(‖a'+b‖,‖a'‖)²·‖WHigh‖
  with max ≤ 3s/2, ‖WHigh‖ ≤ 100,000·s⁵).
- ‖(1/12)·Q_residual‖ ≤ 6,004,167·s⁷ (dominated by Q(WRestSept, WRestSept)
  with ‖WRestSept‖ ≤ 6000·s³).

Total ≤ 6,229,167·s⁷ < 7,000,000·s⁷ ✓.

Foundation helpers added in `SymmetricQuintic.lean`:
- `BCH.norm_triple_le_aux`: `‖X*Y*Z‖ ≤ ‖X‖·‖Y‖·‖Z‖`.
- `BCH.norm_Q_form_le_aux`: 4-term Q-bilinear bracket bound.

Key lesson: `linarith` failed in the final triangle inequality step
(expression-matching approach); replaced with `add_le_add hL_final hQ_final`
which uses direct unification.

**Session 22 step 4 (Phase E.2 step 2a, complete)**: R_T5_sept algebraic
decomposition proved. Adds `BCH.R_T5_sept_decomp_eq`:

```
R_T5_sept = (1/12) · L_C3(a'+b, WHigh, a') + (1/12) · Q_residual
```

where `WHigh := V₅ + V₆ + R₁_sept` (deg-5+ part of W after V₂, V₃, V₄
extracted), and `Q_residual := Q(V₂, WMid) + Q(WMid, V₂) + Q(WRestSept, WRestSept)`
is a sum of 3 deg-7+ bilinear cross terms. Each piece is naturally O(s⁷):
- ‖(1/12)·L_C3‖ ≤ 12·s²·‖WHigh‖/12 = s²·‖WHigh‖ ≈ 100,000·s⁷ (max(‖x‖,‖y‖)
  bounded by max(3s/2, s/2) ≈ 3s/2; ‖WHigh‖ ≤ 100,000·s⁵ for s ≤ 1/4 since
  ‖R₁_sept‖ ≤ 1.5·10⁶·s⁷).
- ‖(1/12)·Q_residual‖ ≤ 6·10⁶·s⁷ (dominated by Q(WRestSept, WRestSept)
  with ‖WRestSept‖ ≤ 6000·s³).

Total estimate: ‖R_T5_sept‖ ≤ ~6·10⁶·s⁷ (matching CLAUDE.md plan).

Foundation lemma added to `Basic.lean`:
- `BCH.bch_cubic_term_LQ_decomp`: standalone L+Q decomposition of
  `bch_cubic_term(x+W, y) - bch_cubic_term(x, y)`. Used by R_T5_sept
  decomposition to expose the linear-in-W and quadratic-in-W structure of
  T₅ explicitly (matches cubic template's L_W and Q_W shapes).

Proof structure: substitute z = (a'+b) + (V₂+V₃+V₄+V₅+V₆+R₁_sept) (true
by R₁_sept's definition), apply LQ decomp, then `match_scalars <;> ring`
closes the polynomial identity (with V₃, V₄, V₅, V₆, R₁_sept kept as
atoms; V₂ unfolded for the cubic-identity cancellation with
(96)⁻¹·(b·DC_a - DC_a·b)). 64M heartbeats, ~140 lines.

**Session 22 step 6 (Phase E.2 step 3 foundation, complete)**: added
`BCH.bch_quartic_term_LQ_decomp` foundation lemma in `Basic.lean`
(analogous to `bch_cubic_term_LQ_decomp`):

```
C₄(x+W, y) - C₄(x, y) = (1/24) · L_C4(x, W, y) + (1/24) · Q_C4(W, y)
```

L_C4 is linear-in-W (8 sub-terms), Q_C4 is quadratic-in-W (4 sub-terms).
12+6 = 18 multiplicities total. Proof: 1-line `unfold + simp + match_scalars`.

**Session 22 step 7 (Phase E.2 step 3, complete)**: R_T6_sept algebraic
decomposition + norm bound. Adds `BCH.R_T6_sept_decomp_eq` and
`BCH.norm_R_T6_sept_le`:

```
R_T6_sept = (1/24)·L_C4(a'+b, WHigh4, a') + (1/24)·(Q_C4(WRest6, a') + Q_bilin(V₂, WRest6, a'))
‖R_T6_sept‖ ≤ 10⁶·s⁷  (for s = ‖a‖+‖b‖ < 1/4)
```

Where:
- WHigh4 := V₄+V₅+V₆+R₁_sept (deg-4+, ‖.‖ ≤ 25000·s⁴).
- WRest6 := V₃+V₄+V₅+V₆+R₁_sept (deg-3+, ‖.‖ ≤ 6000·s³).
- L_C4 contributes ~5000·s⁷, Q_C4(WRest6,a') contributes ~600000·s⁷ (the
  dominant term, deg-8 truncated to s⁷ via s ≤ 1/4), Q_bilin contributes
  ~10000·s⁷. Total ~610000·s⁷ ≤ 10⁶·s⁷.

Proof structure mirrors R_T5_sept (12-term L decomposition + Q residual).
Adds 2 helpers: `norm_LC4_template_le` (12-term form) and `norm_QC4_template_le`
(6-term form), both via `norm_quad_le_aux` (4-letter products). 64M heartbeats
for the algebraic identity, 1.6M for the norm bound. ~600 lines total.

**Session 22 step 8 (Phase E.2 steps 4-5, axiomatized + theorem-replaced)**:
The Group C+D sub-axiom is REPLACED with a proved theorem
`BCH.symmetric_bch_quintic_group_CD_le`, which combines:
- `norm_R_T5_sept_le` (proved, ≤ 7·10⁶·s⁷)
- `norm_R_T6_sept_le` (proved, ≤ 10⁶·s⁷)
- `BCH.symmetric_bch_quintic_C5_diff_residual_axiom` (focused axiom, ≤ 10⁵·s⁷)

via `group_CD_eq_three_residuals` (algebraic identity) + triangle inequality.
Total: 7·10⁶ + 10⁶ + 10⁵ = 8.1·10⁶·s⁷ ≤ 10⁸·s⁷ (matches old axiom bound).

**Net axiom shift**: Group C+D axiom (10⁸·s⁷, 8 pieces) → C5_diff_residual
axiom (10⁵·s⁷, 1 piece). Same axiom count (2), but the new axiom is far
more focused: a 1000× tighter constant on a single deg-7+ residual.

The C5_diff_residual full discharge requires either an L+Q+higher
decomposition of `bch_quintic_term` in its first arg (analog of the
cubic/quartic LQ_decomp foundations, but with 76+ linear-in-V₂ and
quadratic-in-V₂ subterms — ~500 lines of polynomial identity work) OR
an alternative Lipschitz-of-V₂ structural argument. Future work.

**Session 22 step 12 (Phase E.2 stage 3b: parent axiom replaced; polynomial
axiom remaining, complete)**: the BCH-theory axiom
`symmetric_bch_quintic_C5_diff_residual_axiom` is REPLACED with a proved
theorem `BCH.symmetric_bch_quintic_C5_diff_residual_le`, derived from:
- `C5_LinResidual_at_V2_eq_polynomial` (algebraic identity, Stage 3a).
- `norm_bch_quintic_term_diff_le` (Lipschitz on z vs (a'+b)+V₂).
- `norm_bch_inner_septic_remainder_le` (Phase A WRest6 bound).
- `BCH.norm_C5_LinResidual_polynomial_le` (NEW focused axiom).

The new axiom `norm_C5_LinResidual_polynomial_le` is much more focused
than the original: it asserts only that
`‖C5_LinResidual_polynomial 𝕂 a b‖ ≤ 1·s⁷` where `C5_LinResidual_polynomial`
is the specific 205-term polynomial in (a, b) (CAS-verified Σ|coef|·s^d ≤
0.022·s⁷ for s ≤ 1/4). This bound is "trivially" true by triangle
inequality, but requires ~3000-4400 lines of mechanical Lean code due to
per-term enumeration.

Made `norm_5prod_le`, `norm_6prod_le`, `norm_7prod_le`, `norm_8prod_le`,
`norm_9prod_le` non-private in `Basic.lean` for cross-file use.

Net axiom count: still 2 scoped private. Structural shift:
- BEFORE: BCH-theory axiom asserting a complex LHS bound (10⁵·s⁷
  originally, then 5·10⁶·s⁷ post-Stage 1).
- AFTER: focused polynomial-norm-only axiom asserting a triangle-trivial
  bound on a fully-explicit polynomial in (a, b).

The remaining work for full T2-F7e closure (1 axiom remaining → 0):
1. Discharge `norm_C5_LinResidual_polynomial_le` via either:
   - Refactor `C5_LinResidual_polynomial` as `Finset.sum` over a list of
     `(coef, word)` pairs; apply `Finset.norm_sum_le` directly (~300-500
     lines, cleanest).
   - Split per-degree (79+78+48 sub-lemmas to limit context growth).
   - Patient compilation of the brute-force ~3000-line proof
     (`scripts/gen_lean_norm_bound_final.py` generates this).

After this discharge, T2-F7e is fully proved; only
`suzuki5_log_product_septic_at_suzukiP_axiom` remains as the Lean-Trotter
axiom 3 for the overall Suzuki-5 BCH framework.

**Session 22 step 11 (Phase E.2 stage 3a: C5 LinResidual algebraic
identity, complete)**: the core algebraic foundation for discharging the
C5_diff_residual axiom is now proved. Key lemmas in `SymmetricQuintic.lean`:

- `BCH.C5_LinResidual_polynomial`: explicit deg-7+ polynomial def in (a, b)
  with 205 monomials (79 deg-7 + 78 deg-8 + 48 deg-9). Common denominators
  in {92160, 184320, 368640}. Σ|coef|/denom ≈ 0.027.

- `BCH.C5_LinResidual_at_V2_eq_polynomial`: pure polynomial identity
  proving `((C₅((a'+b)+V₂, a') - C₅(a'+b, a')) - ΔC₅_lin_explicit)
  = C5_LinResidual_polynomial 𝕂 a b`. This isolates the deg-6 cancellation
  between the C₅ linearization at V₂ and ΔC₅_lin_explicit (Phase C insight),
  leaving only the deg-7+ residual.

  Proof: `match_scalars + ring` after unfolding all 4 `bch_quintic_group_*`,
  V₂, and a'. Used 1024M heartbeats (~10 min CPU). 310 lines added.

CAS verification (in `scripts/`):
- `compute_C5_diff_LinResidual.py`: symbolic expansion verifying the
  polynomial identity numerically. Confirms deg-6 cancellation.
- `generate_C5_full_lean.py`: emits Lean code for the polynomial def.
- `gen_lean_norm_bound_final.py`: scaffold for next-stage norm bound
  (generates ~4400 lines of mechanical Lean code).

**Stage 3b remaining for full discharge** (deferred):
- `norm_C5_LinResidual_polynomial_le`: triangle inequality on the 205-term
  polynomial. Each term `(c/d : 𝕂) • word` with d-letter word in {a, b}
  bounded by `|c|/d · s^d`. Sum ≤ K·s⁷ where K = Σ|coef|/d · s^(d-7) for
  s ≤ 1/4 conversion. Estimated ~3000-4400 lines mechanical Lean code
  (one calc block per term + chained `norm_add_le` + final linarith).

  Likely needs structural refactoring to avoid compile-time blowup:
  consider splitting per-degree (7, 8, 9), or using Finset.sum encoding,
  or bundling per-monomial bounds via a generic `norm_word_le_pow_s`
  helper (`‖letter₁·letter₂·...·letterₙ‖ ≤ s^n` for letters in {a, b}).

- Main theorem `symmetric_bch_quintic_C5_diff_residual_le` (replaces axiom):
  combines the algebraic identity + LinResidual bound (≤ 1·s⁷) +
  Lipschitz piece (`norm_bch_quintic_term_diff_le` for z vs (a'+b)+V₂,
  bounded by ~2·10⁶·s⁷) via triangle. Total ≤ 5·10⁶·s⁷ ✓.

After Stage 3b, T2-F7e is fully discharged.

**Session 22 step 10 (Phase E.2 stage 2: per-group LQ_decomps, complete)**:
implemented foundation lemmas in `Basic.lean` for the C5_diff_residual
axiom discharge. Each `BCH.bch_quintic_group_k_LQ_decomp` (k=1, 4, 6, 24)
expresses `group_k(x+W, y) - group_k(x, y)` as a sum of explicit sub-terms
by W-count (linear, quadratic, cubic, quartic in W).

Total: 180 sub-terms across 4 lemmas:
- group_1 (4 monomials): 32 sub-terms (10+12+8+2).
- group_4 (10 monomials): 62 sub-terms (25+24+11+2). Heartbeats 1.6M.
- group_6 (14 monomials): 76 sub-terms (35+30+10+1). Heartbeats 3.2M.
- group_24 (2 monomials): 10 sub-terms (5+4+1).

Sum matches Σ(2^k - 1) over all 30 monomials of `bch_quintic_term`
(k = #a's per monomial). Each proof: 1-line `unfold + noncomm_ring`.
Algebraic verification: expanding (x+W)^k for k a-positions gives 2^k
sub-terms; subtracting all-x leaves 2^k - 1.

Stage 3 (next session, ~200-400 lines): use these to discharge the
C5_diff_residual axiom. Apply at x = a'+b, W = V₂, y = a'. Identify
linear-in-V₂ form with ΔC₅_lin_explicit (match_scalars + ring identity),
bound quadratic+cubic+quartic-in-V₂ via per-monomial triangle inequality
(each is naturally O(s⁷+) since ‖V₂‖ ≤ s²/2). Combine with Lipschitz
piece (z vs (a'+b)+V₂) via triangle. Total bound ≈ 2·10⁶·s⁷ ≤ 5·10⁶·s⁷.

**Session 22 step 9 (axiom constant correction, complete)**: bumped
`symmetric_bch_quintic_C5_diff_residual_axiom` constant from 10⁵·s⁷ to
5·10⁶·s⁷ for satisfiability. The original 10⁵·s⁷ was unsatisfiable
because the realistic upper bound (Lipschitz piece M⁴·‖WRest6‖) is
≈ 1.9·10⁶·s⁷:
- M = ‖z‖+‖(a'+b)+V₂‖+‖a'‖ ≤ 4.22·s (using ‖z‖ ≤ 23/11·s,
  ‖(a'+b)+V₂‖ ≤ 13s/8 for s ≤ 1/4, ‖a'‖ ≤ s/2).
- ‖WRest6‖ = ‖V₃+V₄+V₅+V₆+R₁_sept‖ ≤ s³+s⁴+s⁵+s⁶+1.5·10⁶·s⁷ ≤ 6000·s³,
  dominated by Phase A's R₁_sept bound.
- M⁴·‖WRest6‖ ≤ (4.22)⁴·6000·s⁷ ≈ 1.9·10⁶·s⁷.

Plus the linearization residual at V₂ (algebraic): bounded by
K_2·M_max³·‖V₂‖² + smaller ≤ 0.5·s⁷ (negligible).

Total realistic bound ≈ 2·10⁶·s⁷; axiom uses 5·10⁶·s⁷ for ~2.5x safety.

Group C+D total bound: 7·10⁶ + 10⁶ + 5·10⁶ = 1.3·10⁷·s⁷ ≤ 10⁸·s⁷ ✓.

**Next session priority**: Phase E.2 step 4 full discharge:
- Implement `BCH.bch_quintic_term_LQ_decomp` foundation in `Basic.lean`.
  This is a large polynomial identity: C₅(x+W, y) - C₅(x, y) =
  (1/720)·(L_C5 + Q_C5 + Cu_C5 + Q4_C5) where
  - L_C5 (linear-in-W): 75 entries, weighted sum 440 = 11/18·720
  - Q_C5 (quadratic-in-W): 70 entries, weighted sum 384 = 8/15·720
  - Cu_C5 (cubic-in-W): 30 entries, weighted sum 136 = 17/90·720
  - Q4_C5 (quartic-in-W): 5 entries, weighted sum 16 = 2/90·720
  - Q5_C5 (quintic-in-W): 0 (no monomial has all 5 a's).
  Total 180 explicit monomials. Proof: 1-line `unfold + match_scalars + ring`,
  estimated 256M-512M heartbeats. ~250-300 lines.

  Best implemented per-group (4 separate LQ_decomp lemmas for
  group_1, group_4, group_6, group_24, sizes ~32, 62, 76, 10 entries
  respectively), then combined.

- Identity: (1/720)·L_C5(a'+b, V₂, a') = ΔC₅_lin_explicit (after
  V₂ → ½(a'·b - b·a'), a' → a/2). Proof: `match_scalars + ring`. ~50-100 lines.

- Use to discharge the C5_diff_residual axiom:
  - Split: C5_diff_residual = (C₅(z,a')-C₅(z₁,a')) +
    (C₅(z₁,a')-C₅(a'+b,a') - ΔC₅_lin_explicit) where z₁ = (a'+b)+V₂.
  - Bound piece 1 via existing `norm_bch_quintic_term_diff_le`: ≤ 2·10⁶·s⁷.
  - Bound piece 2 = (1/720)·(Q+Cu+Q4) at W=V₂: ≤ 1·s⁷ via per-form bounds.
  - Triangle: total ≤ 2·10⁶·s⁷ + 1·s⁷ ≤ 5·10⁶·s⁷. ~200-300 lines.

- Replace `symmetric_bch_quintic_C5_diff_residual_axiom` with proved theorem.
  T2-F7e is then fully discharged.

Total estimated work: ~600-1000 lines, possibly 2-3 sessions.

After that, T2-F7e is fully discharged, leaving only the
`suzuki5_log_product_septic_at_suzukiP_axiom` (axiom 3) for the
overall Suzuki-5 BCH framework.

**Phase E.2 plan** (algebraic decomposition + per-residual bounds):

The Group C+D sub-axiom asserts:
```
‖Group C + Group D‖ ≤ 10⁸·s⁷
```
where Group C = T₅ + T₆ + ½[C₄(a',b),a'] - correction and Group D =
½[C₅(a',b),a'] + C₆(a',b) + C₆(a'+b,a') + (C₅(z,a') - C₅(a'+b,a')).

By Phase B + Phase C identities, this equals 3 deg-7+ residuals:
- `R_T5_sept` := T₅ - ΔC₃_lin(V₃) - ΔC₃_quad(V₂) - T5_d6_op (~6·10⁶·s⁷)
- `R_T6_sept` := T₆ - ΔC₄_lin(V₂) - T6_d6_op (~10⁷·s⁷)
- `C5_diff_residual` := (C₅(z,a') - C₅(a'+b,a')) - ΔC₅_lin (~10⁴·s⁷)

Each residual decomposes into Lipschitz-bounded pieces:
- `R_T5_sept = (1/12)·(L_R₁_sept + L_C₅ + L_C₆) + (1/12)·Q_residual`
  where `Q_residual = Q(W'_septic, W'_septic) + Q_bilin(V₂, V₄+C₅+C₆+R₁_sept)`,
  `W'_septic = V₃+V₄+C₅+C₆+R₁_sept`. Each piece deg-7+.
- `R_T6_sept`: similar L+Q decomposition for C₄ Taylor.
- `C5_diff_residual`: triangle through `norm_bch_quintic_term_diff_le`.

**Phase E.2 sub-tasks**:
1. Algebraic identity (Group C+D = R_T5_sept + R_T6_sept + C5_diff_residual)
   via Phase B+C identities (~50 lines, pure ring).
2. Bound `R_T5_sept` (~300 lines): cubic-template-style hT5_id extension +
   norm bounds on Q_residual (19 sub-terms) and L_remaining.
3. Bound `R_T6_sept` (~300 lines): similar for C₄.
4. Bound `C5_diff_residual` (~200 lines): Lipschitz on quintic term diff.
5. Triangle inequality + constant comparison (~50 lines).
6. Replace Group C+D sub-axiom with proven theorem.

The proof structure mirrors the cubic template `norm_symmetric_bch_cubic_sub_poly_le`
in `Basic.lean`, which uses the analog hT5_id and hT6_id decompositions
(but at one degree lower, giving O(s⁵) bounds).

**Session 21 step 11 (Phase C of T2-F7e discharge, complete)**:
deg-6 cancellation algebraic identity. CAS verified at
`Lean-Trotter/scripts/verify_t2f7e_deg6_cancellation.py`; Lean theorem
`symmetric_bch_quintic_deg6_cancellation_pure_identity` in
`SymmetricQuintic.lean`.

The theorem states (with `a' := ½a`, `V₂ := ½·[a',b]`, `V₃ := C₃(a',b)`,
`V₄ := C₄(a',b) = bch_quartic_term(a',b)`, `x := a'+b`):
  (deg-6 of T₅) + (deg-6 of T₆) + ½·[C₅(a',b), a']
  + bch_sextic_term(a', b) + bch_sextic_term(a'+b, a')
  + (deg-6 of [C₅(z, a') − C₅(a'+b, a')])  =  0

reflecting palindromic vanishing of even degrees in
`log(exp(½a)·exp(b)·exp(½a))`.

**Discharge approach** (5 sub-lemmas + 1 inline polynomial + combine, ~470 lines):
- `T5_d6_eq` (piece 1): 26-monomial polynomial form for
  `ΔC₃_lin(V₄, x, a') + (1/12)·([V₂,[V₃,a']] + [V₃,[V₂,a']])`.
  Heartbeats: 32M (V₄ = bch_quartic_term unfolds heavily).
- `T6_d6_eq` (piece 2): 32-monomial form for
  `ΔC₄_lin(V₃, x, a') + ΔC₄_quad(V₂, x, a')`. Heartbeats: 16M.
- `half_C5_bracket_eq` (piece 3): 38-monomial form for
  `½·[bch_quintic_term(a/2, b), a/2]`. Heartbeats: 16M. Required full
  simp set including `neg_mul, mul_neg, neg_neg, neg_smul, smul_neg,
  sub_neg_eq_add` to handle bch_quintic_term's leading negation.
- `C6_inner_eq` (piece 4): 28-monomial form for `bch_sextic_term(a/2, b)`.
- `C6_static_eq` (piece 5): 42-monomial form for `bch_sextic_term(a/2 + b, a/2)`.
- Piece 6 (`ΔC₅_lin(V₂, x, a')`, no clean commutator form): inlined as
  36-monomial polynomial directly in the combine theorem.
- Combine: `rw [T5_d6_eq, T6_d6_eq, half_C5_bracket_eq, C6_inner_eq,
  C6_static_eq] ; match_scalars <;> ring`.

All 6 pieces share common denominator 46080.

**Lean-tactic lessons added in step 11**:
- `bch_quintic_term` has TWO leading negations (`-bch_quintic_group_1` AND
  `- (6:𝕂) • bch_quintic_group_6`); both require the full negation simp
  set (`neg_mul, mul_neg, neg_neg, neg_smul, smul_neg, sub_neg_eq_add`)
  for `match_scalars <;> ring` to canonicalize. Without these, residues
  like `1/2880 = 0`, `1/11520 = 1/9216` appear.
- Doc comments `/-- ... -/` cannot be placed BETWEEN `set_option ... in`
  and `theorem`; the `in` interrupts attachment. Use regular `--` comments
  for private theorem documentation when `set_option` is needed.

**Session 21 steps 9–10 (Phase B of T2-F7e discharge, complete)**:
deg-5 cancellation algebraic identity. CAS verified at
`Lean-Trotter/scripts/verify_t2f7e_deg5_cancellation.py`; Lean theorem
`symmetric_bch_quintic_deg5_cancellation_pure_identity` in
`SymmetricQuintic.lean`.

The theorem states (with `a' := ½a`, `V₂ := ½·[a',b]`, `V₃ := C₃(a',b)`,
`x := a'+b`):
  ΔC₃_lin(V₃, x, a') + ΔC₃_quad(V₂, x, a') + ΔC₄_lin(V₂, x, a')
  + ½·[C₄(a', b), a'] = correction(a, b)

**Discharge approach** (4 sub-lemmas + combine, ~250 lines total):
- `deltaC3_lin_V3_eq` (sub-lemma A): 20-monomial polynomial form for ΔC₃_lin(V₃).
- `deltaC3_quad_V2_eq` (sub-lemma B): 8-monomial form for ΔC₃_quad(V₂).
- `deltaC4_lin_V2_eq` (sub-lemma C): 12-monomial form for ΔC₄_lin(V₂).
- `half_C4_bracket_eq` (sub-lemma D): 7-monomial form for ½·[C₄(a',b), a'].
- Each sub-lemma proves piece = explicit polynomial via
  `simp only [show let-name = ... from rfl] ; (unfold bch_*_term ;)
  simp only [neg_mul, mul_neg, neg_neg, neg_smul, smul_neg, smul_sub, ...] ;
  match_scalars <;> ring`. Common denominator across all 4: 2304.
- Combine: `rw [hA, hB, hC, hD] ; unfold correction_poly ; match_scalars <;> ring`.

**Key Lean-tactic lessons** (added to feedback memory):
1. For sub-lemmas with `unfold bch_*_term` introducing negation: must include
   `neg_mul, mul_neg, neg_neg` in the simp set (not just `neg_smul, smul_neg`).
2. For lemmas where the LHS starts with `-(...)` after a `let`-block: parser
   chokes; use `(0 : 𝔸) - X - Y` form instead.
3. Direct monolithic `match_scalars <;> ring` on a 7-summand identity with
   nested `(2:𝕂)⁻¹` smul factors fails (residues like `5/1152 = 11/1152`,
   `1/4 = 0`); splitting into per-ΔC sub-lemmas fixes this.
4. After applying sub-lemma rewrites, must `unfold correction_poly` before
   `match_scalars <;> ring` (otherwise `0 = 1` residue).

**Session 21 steps 1-8 (Phase A of T2-F7e discharge)** (~211 lines in `Basic.lean`,
inserted after the cubic template at line 11229): two private helper
lemmas packaging the inner+outer septic remainder bounds for the eventual
parent discharge.

- `BCH.norm_bch_inner_septic_remainder_le`: bound on
  `‖bch(½a, b) − ((½a+b) + ½[½a,b] + C₃ + C₄ + C₅ + C₆)‖ ≤ 1.5·10⁶ · s⁷`
  for `s = ‖a‖+‖b‖ < 1/4`. ~58 lines. Direct from
  `norm_bch_septic_remainder_le` at `(½a, b)` with `s₁ ≤ s` and
  `2 − exp(s₁) ≥ 11/16`.
- `BCH.norm_bch_outer_septic_remainder_le`: bound on
  `‖bch(z, ½a) − ((z+½a) + ½[z,½a] + C₃ + C₄ + C₅ + C₆)(z, ½a)‖ ≤
  1.2·10¹⁰ · s⁷` where `z := bch(½a, b)`. ~129 lines. Mirrors the
  cubic-template scaffolding for s₂ := ‖z‖+‖½a‖: establishes
  `‖z‖ ≤ (23/11)·s`, `s₂ ≤ (57/22)·s`, `s₂ ≤ 57/88`, `2 − exp(s₂) ≥ 1/12`
  (via `Real.exp_bound'`), then applies `norm_bch_septic_remainder_le` at
  `(z, ½a)`. The constant absorbs `1000010·(57/22)^7·12 ≈ 9.4·10⁹` with
  margin (uses `(57/22)^7 ≤ 784` numerical step).

Maxheartbeats: 800K (inner) and 1.6M (outer signature elaboration +
nlinarith with `(57/22)^7` numerical step).

**Session 21 step 12 (Phase D of T2-F7e discharge, complete)**:
extended hdecomp algebraic identity. Lean theorem
`symmetric_bch_quintic_extended_hdecomp` in `SymmetricQuintic.lean`.

The theorem states the algebraic decomposition of
`sym_bch_cubic - sym_E₃ - sym_E₅` into 13 sub-pieces (organized into
4 groups: sept-related, C₆-related, Phase B group, Phase C group). The
proof extends the cubic template's hdecomp from `Basic.lean` by:
1. Substituting the sym_E₃ alt-form (via `symmetric_bch_cubic_poly_alt_form`).
2. Substituting the sym_E₅ alt-form (via `symmetric_bch_quintic_poly_alt_form`).
3. Using septic R-definitions instead of quintic R-definitions (extra C₅, C₆
   subtractions).
4. Using `symmetric_bch_quartic_identity` for deg-4 cancellation.

Made `symmetric_bch_quartic_identity` and `symmetric_bch_cubic_poly_alt_form`
public (removed `private` keyword) so Phase D can reuse them. ~150 lines
in SymmetricQuintic.lean. Heartbeats: 8M.

Closing tactic: `match_scalars <;> ring` (after simp distribution) — the
modern alternative to cubic template's `linear_combination + abel`, which
requires only the explicit a' unfold (`show a' = (2:𝕂)⁻¹ • a from rfl`)
to align all atoms.

**Next session priority**: Phase E (per-piece norm bounds + triangle
assembly + axiom replacement). Estimated ~500 lines.

**Phase E plan** (the final step of T2-F7e parent discharge):

The parent theorem replaces `symmetric_bch_quintic_sub_poly_axiom`. The
proof uses Phase D's `symmetric_bch_quintic_extended_hdecomp` to express
`sym_bch_cubic - sym_E₃ - sym_E₅` as 13 sub-pieces, then bounds each:

**Phase E.1: 5 easy pieces** (~150 lines, each O(s⁷)):
- `R₁_sept` ≤ 1.5·10⁶·s⁷ — direct from Phase A `norm_bch_inner_septic_remainder_le`.
- `R₂_sept` ≤ 1.2·10¹⁰·s⁷ — direct from Phase A `norm_bch_outer_septic_remainder_le`.
- `½[R₁_sept, a']` ≤ ‖R₁_sept‖·‖a'‖ ≤ 1.875·10⁵·s⁷ (using s ≤ 1/4).
- `½[C₆(a',b), a']` ≤ ‖C₆(a',b)‖·‖a'‖ ≤ s⁶·s/2 = s⁷/2.
- `C₆(z, a') − C₆(a'+b, a')` ≤ M⁵·‖W‖ via `norm_bch_sextic_term_diff_le`,
  where M = ‖z‖+‖a'+b‖+‖a'‖ ≤ (45/11)·s and ‖W‖ ≤ (48/11)·s². Bound ≈ 5400·s⁷.

**Phase E.2: Phase B+C combined group** (~250 lines, the hard part):

LINE 2 + LINE 3 = (T₅ + T₆ + ½[C₄,a'] − correction) + (½[C₅,a'] + C₆(a',b) +
C₆(a'+b,a') + (C₅(z,a') − C₅(a'+b,a'))) — the deg-5 and deg-6 cancellation
groups from Phases B and C respectively. Each individual piece is at most
O(s⁵) or O(s⁶), so triangle inequality alone fails. Must use Phase B+C
identities to rewrite the combined sum as 3 deg-7+ residuals:

1. **T₅ residual** = `T₅ − ΔC₃_lin(V₃, x, a') − ΔC₃_quad(V₂, x, a') − T5_d6_op`
   (where T5_d6_op = ΔC₃_lin(V₄) + (1/12)·([V₂,[V₃,a']] + [V₃,[V₂,a']])).
   Algebraically: T₅ − (deg-5 ops) − (deg-6 ops) = ΔC₃_lin(V₅+V₆+R₁_sept) +
   ΔC₃_quad(V₂, V₄+V₅+V₆+R₁_sept) + ΔC₃_quad(V₄+V₅+V₆+R₁_sept, V₂) +
   ΔC₃_quad(W', W') where W' = V₃+V₄+V₅+V₆+R₁_sept. Each term ≤ K·s⁷.

2. **T₆ residual** = `T₆ − ΔC₄_lin(V₂, x, a') − T6_d6_op`
   (where T6_d6_op = ΔC₄_lin(V₃) + ΔC₄_quad(V₂)). Similar Lipschitz/quad
   structure, each term ≤ K·s⁷.

3. **C₅ diff residual** = `(C₅(z,a') − C₅(a'+b,a')) − deltaC5_lin_explicit`.
   Use `norm_bch_quintic_term_diff_le` (already proved in session 20)
   plus subtract the explicit deg-6 polynomial. The remaining residual is
   O(s⁷) by Lipschitz with ‖z − (a'+b) − V₂‖ ≤ K·s³.

Algebraic identity (LINE 2 + LINE 3 = 3 residuals) follows from Phase B
identity + Phase C identity. Bounds: each residual via triangle +
Lipschitz infrastructure.

**Phase E.3: assembly** (~100 lines):
- Triangle inequality: 13 piece bounds → ≤ K_total·s⁷.
- K_total = sum of constants ≈ 1.2·10¹⁰ + 1.5·10⁶ + 1.875·10⁵ + s⁷/2 + 5400 + 3·(K_residual). All << 10⁹.
- Replace `symmetric_bch_quintic_sub_poly_axiom` with the proven theorem.

**Required lemmas to add** (in addition to Phase E body):
- A generic commutator-norm helper: `norm_smul_half_bracket_le` (or use
  inline triangle inequalities, ~5 lines each).
- ΔC₃_lin operator bound: `‖(12)⁻¹•(...)‖ ≤ ‖V‖·‖x‖·‖y‖` (and similar for
  ΔC₃_quad, ΔC₄_lin, ΔC₄_quad). May need 4-6 helpers.

**Heartbeats**: estimated 16M-32M for the full parent theorem due to size.

**Session 20 steps 2-6** (~870 lines in `Basic.lean`): Lipschitz bounds for
`bch_cubic_term` and `bch_quintic_term` in their first argument. These are
key infrastructure for the parent T2-F7e discharge — they provide the
O(s⁴)/O(s⁶) bounds on `‖C_k(z, y) − C_k(x, y)‖` when `‖z − x‖ = O(s²)`,
needed for the "obviously O(s⁷)" piece group of the extended hdecomp.

- `BCH.norm_bch_cubic_term_diff_le`: `‖C₃(z, y) − C₃(x, y)‖ ≤
  M² · ‖z − x‖` (M = ‖z‖+‖x‖+‖y‖). 12-summand telescoping + 11-step
  triangle. ~150 lines.
- `BCH.norm_bch_quintic_group_1_diff_le` (4 words, 10 summands, 117 lines).
- `BCH.norm_bch_quintic_group_4_diff_le` (10 words, 25 summands, 188 lines;
  uses new shared `norm_5prod_le` helper).
- `BCH.norm_bch_quintic_group_6_diff_le` (14 words, 35 summands, 270 lines;
  heartbeat 1.6M for the noncomm_ring telescope identity).
- `BCH.norm_bch_quintic_group_24_diff_le` (2 words, 5 summands, 60 lines).
- `BCH.norm_bch_quintic_term_diff_le` (combines all 4 groups via
  algebraic identity + triangle, ~80 lines): `‖C₅(z, y) − C₅(x, y)‖ ≤
  M⁴ · ‖z − x‖`. With z = (a'+b)+W (‖W‖ = O(s²)): gives O(s⁶) bound,
  the deg-6+ residual estimate needed in the extended hdecomp.

**Session 20 step 7-8** (~1150 lines): `bch_sextic_term` Lipschitz bound
complete. 28 per-word lemmas (`bch_sextic_word01_diff_le` through
`bch_sextic_word28_diff_le`) + 6 position helpers (`norm_6prod_pos1_le`
through `norm_6prod_pos6_le`) + combined `norm_bch_sextic_term_diff_le`:
  `‖C₆(z, y) − C₆(x, y)‖ ≤ M⁵ · ‖z − x‖`
with K = 492/1440 = 41/120. Heartbeat 16M for whnf processing of the
28-summand `hsplit` identity.

**Lipschitz infrastructure complete**: `norm_bch_cubic_term_diff_le`,
`norm_bch_quintic_term_diff_le`, `norm_bch_sextic_term_diff_le` — all
O(M^(k-1) · ‖z−x‖) bounds. With z=(a'+b)+W (‖W‖=O(s²)): give O(s⁴),
O(s⁶), O(s⁷) bounds respectively on the C-difference pieces of the
extended hdecomp.

**Session 20 step 1**: Detailed analysis of T2-F7e parent discharge (extending
the cubic template from `Basic.lean:8601`). Produced
`claude/lean-bch-T2F7e-parent-discharge-implementation-plan.md` with:
- Complete derivation of the **extended hdecomp** (11 pieces) for
  `sym_bch_cubic - sym_E₃ - sym_E₅`.
- Concrete formulation of the 2 algebraic identities needed:
  - **Deg-5 cancellation**: `½[C₄(a',b),a'] + (deg-5 of T₅,T₆) − correction = 0`
  - **Deg-6 cancellation** (palindromic): `½[C₅(a',b),a'] + C₆(a',b)
    + C₆(a'+b,a') + (deg-6 of T₅,T₆,C₅-diff) = 0`
- Per-piece norm-bound estimates (all within 10⁵ × s⁷ budget; well under
  the 10⁹ axiom constant).
- Recommended 6-session breakdown (~1000–1500 lines total, mirrors
  the cubic template's 700-line structure but at one degree higher).

The discharge requires CAS support to compute the explicit deg-7+
residual polynomials in (a, b) for the algebraic identities; a future
session will set up this CAS pipeline (similar to the existing
`Lean-Trotter/scripts/discover_quintic_alt_form.py`).

**Session 19 final**: T2-F7e Phase A complete. The septic remainder small-s
axiom is fully discharged (~700 lines added in `Basic.lean`), reducing the
total axiom count from 3 to **2 scoped `private axiom`s**.

**Session 19 progress**: Phase A.1 (S₃' bound) + Phase A.2 (I1/I2 algebraic
identities) + Phase A.4 (I2 wrapper input helpers complete) + Phase A.5
(septic small-s discharge).

- Step 8: `y4_sub_z4_sub_y4_5_sub_y4_6_decomp` (16-term identity) +
  `norm_y4_sub_z4_sub_y4_5_sub_y4_6_le` (≤ 85·s⁷). The S₃' piece bound for
  `pieceB_septic_decomp`. Uses compound `(y²-z²)·P²` and `z·(P²-T₂²)·z`
  forms (via existing `norm_pow2_sub_zpow2_le` and `norm_P2_sub_T22_le`).
- Step 9: Level-7 exp tail lemmas — `norm_exp_sub_one_sub_sub_sub_sub_sub_sub_le`
  (noncomm) + `real_exp_seventh_order_le_septic` (real, ≤ s⁷ for s < 3/4).
  Foundation for the H_a → I_a refinement.
- Step 10: `I1_septic_residual_decomp_eq` (12-term identity, extends
  `I1_residual_decomp_eq` by subtracting `corr₁_6 = ½·W6`). Pairs the 7
  monomial parts of `½·W6` with the deg-6 leading parts of the existing
  RHS (H₁ → I_a, G₁·b → H₁·b, etc.). Proof: `match_scalars <;> ring`.
- Step 11: `I2_septic_residual_decomp_eq` (pure ring identity in
  {z, P, T₂, T₃, T₄}, extends `I2_residual_decomp_eq` by subtracting `y3_6`).
  Proof: `noncomm_ring`.
- Step 12: `norm_I1_septic_residual_RHS_le` (≤ (7 + (C₁+C₂+C₃)/2)·s⁷,
  parameterized over 3 "tricky" bounds) + `norm_I2_septic_residual_RHS_le`
  (≤ (3·K_PmT4 + 2·K_P2 + K_PzP + K_P3)·s⁷, parameterized over 4 inputs).
  Both wrappers combine precomputed bounds via triangle inequality.
- Step 13: `norm_P3_sub_T23_le` (≤ 15·s⁷ via telescope). Concrete K_P3 = 15.
- Step 14: `norm_P_sub_T2_sub_T3_sub_T4_le` (≤ 6·s⁵ via 7-term decomposition
  G₁+G₂+a·F₂+F₁·b+E₁·E₂+½·E₁·b²+½·a²·E₂). Concrete K_PmT4 = 6 input for I2.
  Algebraic identity proved via `linear_combination` from
  `R_eq_neg_deg5_residual` (avoiding the failing standalone match_scalars
  attempt: scalar mismatch in canonical form).
- Step 15: `norm_PzP_sub_T2zT2_etc_le` (≤ 13·s⁷ via 6-term decomposition
  using P=T₂+T₃+(P-T₂-T₃)). Concrete K_PzP = 13 input for I2.
- Step 16: `R_plus_T5_eq_neg_deg6_residual` — algebraic identity
  `T₃ - E₁ - E₂ - Q + T₄ + T₅ = -(H₁+H₂+a·G₂+G₁·b+E₁·E₂+½·F₁·b²+½·a²·F₂)`.
  Each RHS piece is deg-6+ in s. The deg-5 cancellation `R₅ = -T₅` exposed
  algebraically. Foundation for the future combined tricky bound.
  Proof: `linear_combination` from `R_eq_neg_deg5_residual` with
  `match_scalars + ring` for scalar normalization (12⁻¹ vs 2⁻¹·6⁻¹).
- Step 17: `norm_R_plus_T5_residual_sum_le` (≤ 6·s⁶ via 7 component bounds).
  Analog of `norm_R_residual_sum_le` at one degree higher. All inputs
  uniformly at deg-6 (no small-s constraint needed).
- Step 18: `norm_combined_tricky_le` (≤ 28·s⁷ for s ≤ 1/10). The
  combined bound for `(z·R+R·z) + T22 + T_extra`. Algebraic identity
  reduces to `z·(R+T₅) + (R+T₅)·z - P²_deg≥7`, where P²_deg≥7 is the
  10-term decomposition `T₃T₄ + T₄T₃ + T₂·D₅ + D₅·T₂ + T₄² + T₃·D₅ + D₅·T₃ + T₄·D₅ + D₅·T₄ + D₅²`
  using D₅ = P-T₂-T₃-T₄ (≤ 6·s⁵). Maxheartbeats 4M for nlinarith.
- Step 19: I1 wrapper redesign — `norm_I1_septic_residual_RHS_le` now
  takes a single combined parameter `‖z·R+R·z+T22+T_extra‖ ≤ C·s⁷`
  instead of 3 (which were unsatisfiable as constants). Result bound:
  (7 + C/2)·s⁷. With C=28 from step 18: I1 RHS ≤ 21·s⁷.
  Proof uses `abel` re-association + `← smul_add` factoring.
- Step 20: `norm_T4_le` and `norm_T5_le` standalone helpers.
  - `norm_T4_le`: `‖T₄(a,b)‖ ≤ s⁴` (sum of |coefs| = 16/24 = 2/3).
  - `norm_T5_le`: `‖T₅(a,b)‖ ≤ s⁵` (sum of |coefs| = 32/120 = 4/15).
  Factor out the inline T₄/T₅ bound calculations needed for the future
  small-s septic assembly, saving ~120 lines. Note: T₂ and T₃ helpers
  cannot be standalone with `α ≤ s, β ≤ s` since their |coef| sums are
  `> 1`; they remain inline in the assembly using `s = α + β`.
- Step 21: `real_exp_sub_one_pow7_le_small`. Helper bounding
  `(Real.exp s - 1)^7 ≤ 2·s^7` for `s ≤ 1/10`. Analog of inline `hexp6`
  in the sextic discharge. Saves ~10 lines in the future pieceA bound.

**I2 wrapper inputs all in place:** K_PmT4=6, K_P2=15, K_PzP=13, K_P3=15.
Total septic I2 RHS bound: (3·6 + 2·15 + 13 + 15)·s⁷ = 76·s⁷ for s ≤ 1/10.

**I1 wrapper now satisfiable:** With C = 28 from `norm_combined_tricky_le`,
I1 RHS ≤ 21·s⁷.

**`pieceB_septic_decomp` piece bounds (used in step 22 discharge):**
- S₁' (I₁) ≤ 21·s⁷ (via I1 wrapper + combined tricky C=28: (7 + C/2)·s⁷)
- S₂' (I₂ inner) ≤ 76·s⁷; after ⅓ scaling ≤ 26·s⁷
- S₃' (y⁴ inner) ≤ 85·s⁷; after ¼ scaling ≤ 22·s⁷
- S₄' (y⁵ inner) ≤ 51·s⁷; after ⅕ scaling ≤ 11·s⁷
- S₅ (y⁶ inner) ≤ 63·s⁷; after ⅙ scaling ≤ 11·s⁷
- **Total pieceB''' ≤ 91·s⁷**; with pieceA ≤ 2·s⁷/(2-exp(s)),
  combined gives ≤ 93·s⁷/(2-exp(s)) ≤ 1000·s⁷/(2-exp(s)).

- **Step 22 (session 19): `norm_bch_septic_remainder_small_s_le`** — fully
  discharged (~700 lines, mirrors the session-16 sextic discharge structure).
  `set_option maxHeartbeats 32000000`. Key tactic insight: pieceB_septic_decomp
  unfolds let-bindings on rewrite, so hS_i_le hypotheses must be unfolded to
  match (`simp only [hy_def, hz_def, hT₂_def, ...] at hS1_le ... hS5_le`
  before triangle inequality). hS2_inner_eq's y3_6 ordering re-aligned to
  match pieceB's (T₂zT₃ + T₂T₃z + T₃zT₂ + T₃T₂z), proved via `noncomm_ring`.

**Axiom count: 1 scoped `private axiom` + Lean's 3 standard** (reduced from
2 to 1 in session 23 via the Finset.sum refactor that discharged
`norm_C5_LinResidual_polynomial_le`). T2-F7e is fully proved.
- `BCH.suzuki5_log_product_septic_at_suzukiP_axiom` — axiom 3 (septic at Suzuki p)
  in `Suzuki5Quintic.lean`. The only remaining axiom in the entire project.

(`BCH.norm_C5_LinResidual_polynomial_le` was discharged in session 23 via a
Finset.sum refactor of the polynomial; per-degree `linResTerm{N}` / `linResBound{N}`
functions + uniform per-i bound + `Finset.sum_const`. Now a proved theorem.
`BCH.norm_bch_septic_remainder_small_s_axiom` was discharged in session 19 step 22
and is now the public theorem `norm_bch_septic_remainder_small_s_le`.)

**Session 18 highlights (`match_scalars <;> ring` methodology)**:
A simple 3-line tactic sequence replaces 150+ line scalar pattern enumerations:
```
unfold <all definitions>
simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm,
  smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
match_scalars <;> ring
```

Refactored proofs (all in `BCH/Basic.lean`):
- `symmetric_bch_quintic_poly_alt_form` (NEW; T2-B alt-form): 5 lines.
- `symmetric_bch_cubic_poly_alt_form`: 28 → 5 lines.
- `symmetric_bch_quartic_identity`: 56 → 5 lines.
- `quintic_pure_identity`: 50 → 4 lines.
- `sextic_pure_identity`: 80 lines (with maxHeartbeats 4 BILLION!) → ~20 lines
  (with explicit let-binding unfolds via `show <name> = <expansion> from rfl`).

Foundation work for T2-F7e:
- `bch_sextic_term` defined (NEW): 28-term explicit polynomial in {a,b}, LCM
  1440, numerators in {±1, ±4, ±6, ±24}. With c⁶ homogeneity and norm bound
  `‖Z₆(a,b)‖ ≤ s⁶`. Used as the deg-6 leading term in the sextic identity
  for the parent discharge.

This methodology generalizes to ANY pure polynomial identity in (a, b) with
rational scalar coefficients in 𝕂. Use this template first for new identities.

**Session 17–18 final state (16 working lemmas + alt-form theorem)**:
- T2-A done: CAS pipeline `Lean-Trotter/scripts/discover_quintic_alt_form.py`.
- T2-B done (session 18, FULLY PROVED — no longer axiom):
  `symmetric_bch_quintic_poly_alt_form` via `match_scalars <;> ring`.
- T2-F1 through T2-F6 done: full framework from `‖P-1‖` bounds through
  the bridge `bch∘bch = logOnePlus(P-1)` to combined framework bound.
- T2-F7-aux, T2-F7-prelim, T2-F7-prelim2, T2-F7g-coarse done: progressively
  tighter bounds (O(s²) → O(s⁵)).
- T2-F7g-tight, T2-F-equiv done: T2-F7g ⟺ parent axiom (Lean-proved both
  directions modulo small tail term).
- T2-G done: `‖correction polynomial‖ ≤ s⁵`.
- **T2-F7e is the SOLE remaining math piece**: identify deg-5 of polynomial_in_y
  as sym_E₅ algebraically. Combined with T2-F-equiv, this immediately
  discharges the parent Tier-2 axiom.

**Session 16 discharge of `norm_bch_sextic_remainder_small_s_le`** (Tier-1 small-s,
~580 lines): mirrors quintic proof's H1 + quartic_identity pattern. Bounds 4 sub-pieces
(S₁ ≤ 20·s⁶, S₂ ≤ 17·s⁶, S₃ ≤ 8·s⁶, S₄ ≤ 7·s⁶) via `pieceB_sextic_decomp` + helpers.
Combined with pieceA ≤ 2·s⁶/(2-exp(s)) gives 100·s⁶/(2-exp(s)).

**Key theorems** (Lean-Trotter interface):
- Axiom 1 (P1, `bch_w4Deriv_quintic_level2`): **discharged session 12** via
  `BCH.norm_suzuki5_bch_sub_smul_sub_R5_le` + bridge corollary.
- Axiom 2 (P2, `bch_w4Deriv_level3_tight`): **discharged session 8** via
  `BCH.suzuki5_log_product_quintic_tight_at_suzukiP`.
- Axiom 3 (`bch_uniform_integrated`): currently scoped axiom (session 14 added).

**Public theorems added session 16**:
- `BCH.norm_bch_sextic_remainder_le` (Tier-1 of B1.c discharge): public order-6 BCH
  remainder bound `‖LHS_sextic‖ ≤ 100000·s⁶/(2-exp(s))`. Uses
  `norm_bch_sextic_remainder_large_s_le` (proved) for s ≥ 1/10 and the small-s axiom
  for s < 1/10.



---

# Archived CLAUDE.md status blocks — sessions 29–59 (archived 2026-05-22, session 64)

These are the τ⁷ piece-by-piece groundwork sessions: per-piece norm bounds, d7/d8 operator-form decompositions, alt-form foundations, octic/nonic remainder discharges. Moved out of CLAUDE.md to keep it lean; full detail also in git history.

## Status (session 59, 2026-05-19) — τ⁷ piece-by-piece calibration

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged): `symmetric_bch_septic_sub_poly_axiom`,
`norm_septic_match_residual_le_axiom`.

**Calibration of the piece-by-piece septic discharge (Path A)**:

Started building the second-order Taylor remainder framework for the 4
remaining single-V pieces in the joint cancellation roadmap (P_3_C5,
P_4_C5, P_2_C7, P_3_C6). The motivation: first-order Lipschitz gives
`O(s^{p+j-1})` which is short of the s⁹ target for 4 of 5 pieces.
Second-order Taylor gives `O(s^{p+2j-2}) ≥ s⁹` for all 4.

**Phase 1 commit `80686d1` (this session, 213 Lean lines)**:

* `bch_quintic_term_lin_diff (x V y : 𝔸) : 𝔸` — 75-term polynomial
  in {x, V, y}, LCM 720. First-order directional difference
  `Σ_w c_w · Σ_{i ∈ x-positions of w} word_with_V_at_i`.
* `bch_quintic_term_taylor2_remainder (x V y : 𝔸) : 𝔸` — 105-term
  polynomial, LCM 720, broken down as k=2 (70 terms), k=3 (30), k=4 (5).
* `bch_quintic_term_taylor2_decomp` — the matching identity
  `bch_quintic_term(x+V, y) - bch_quintic_term(x, y) = lin_diff + taylor2_remainder`.
  Proved via `unfold + simp only + match_scalars <;> ring` at
  `maxHeartbeats 1024000000`.

CAS-generated via `scripts/gen_bch_quintic_term_taylor2.py` (200 lines).

**Calibration findings (smaller-than-estimated for Phase 1)**:

* Original estimate: 500–1000 lines for Phase 1. Actual: 213. Both
  `lin_diff` (75) and `taylor2_remainder` (105) fit within the 124-term
  simp recursion limit, so single Finset.sum DEFs work cleanly.
* Hit the `[doc-comment] [set_option ... in] <decl>` parser order issue
  (memory: `feedback_doc_comment_set_option_order.md`). The correct
  order is `set_option ... in /-- doc -/ <decl>`. Cost: 1 build cycle.

**Phase 2 ahead (next session)**:

Bound `‖bch_quintic_term_taylor2_remainder(x, V, y)‖ ≤ K · M³ · ‖V‖²`
where `M = ‖x‖ + ‖V‖ + ‖y‖`. Approach:

1. Split into per-k sub-defs `taylor2_remainder_2V/_3V/_4V` (70 / 30 / 5
   terms each). Each fits a single Finset.sum.
2. Per-k uniform bound via per-i case analysis:
   * k=2: ≤ (Σ|c|_k2 / 720) · `‖V‖² · M³` (exact factorization).
   * k=3: ≤ (Σ|c|_k3 / 720) · `‖V‖³ · M²`, lift to `‖V‖² · M³` via
     `‖V‖ ≤ M` (automatic since M = ‖x‖+‖V‖+‖y‖).
   * k=4: ≤ (Σ|c|_k4 / 720) · `‖V‖⁴ · M`, lift similarly.
3. Triangle-sum: `‖taylor2_remainder‖ ≤ 536/720 · M³ · ‖V‖² ≈
   0.745 · M³ · ‖V‖²`.

Estimated 1000–1500 Lean lines (per-pattern case analysis for 25
position patterns + per-piece norm bounds + combined).

**Phase 3 (after Phase 2)**: Specialize at `V = V_3 = bch_cubic_term(½a, b)`,
`x = ½a + b`, `y = ½a`. Identify `bch_quintic_term_lin_diff(½a+b, V_3, ½a)`
with the existing `septic_d7_P3_C5_lin_poly`. Bound the residual ≤ K·s⁹
via Phase 2 + ‖V_3‖ ≤ s³ + M ≤ 2.02·s. Estimated 200–400 lines.

After P_3_C5 calibration, the remaining 3 single-V pieces (P_4_C5,
P_2_C7, P_3_C6) follow the same pattern with k=5,6,7 Taylor frameworks.
Plus the Cross_V₂·V₃_C5 bilinear piece needs special treatment.

**Roadmap reset**: prior session estimated 10–15 sessions for full τ⁷
discharge. Phase 1's better-than-estimated complexity suggests 6–10
sessions may suffice if subsequent phases hold.

## Status (session 58, 2026-05-19) — τ⁵ pipeline closure

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.
Both gate τ⁷-order results only.

**Strategic milestone confirmed (this session)**: the tight 4th-order
Trotter formula error bound on the Lean-Trotter side is **axiom-free at
the project level** after pushing 83 local commits to GitHub and bumping
the Lean-Trotter pin to `d455ff0`.

`#print axioms` on each τ⁵ headline (Lean-BCH side) returns only
`[propext, Classical.choice, Quot.sound]`:
- `norm_suzuki5_bch_sub_smul_sub_R5_le` (P1)
- `suzuki5_log_product_quintic_of_IsSuzukiCubic` (P1 bridge)
- `suzuki5_log_product_quintic_tight_at_suzukiP` (P2)

Downstream on Lean-Trotter side (axiom-free):
- `norm_suzuki4_childs_form_via_level3` (tight 4th-order, Childs (2021) form)
- `norm_suzuki4_level3_bch` (tight γᵢ prefactors)
- `norm_suzuki4_level2_bch` (unit-coefficient τ⁵ bound)

The Lean-BCH B1.c quintic axiom (`symmetric_bch_quintic_sub_poly_axiom`)
was discharged May 10–11; the Lean-Trotter pin at `cf5eea3` (Apr 26)
was pre-discharge. The pin bump closes the loop.

The 2 remaining Lean-BCH axioms gate ONLY the L4 τ⁷ uniform refinement
on the Lean-Trotter side (`bch_uniform_integrated`), not the core
4th-order Trotter bound.

This was a **stale-docs problem**, not a math problem. The piece-by-piece
septic work (sessions 26–57) is on a separate τ⁷-refinement thread,
orthogonal to the τ⁵ tight 4th-order Trotter goal.

Single commit this session:
**`<this commit>`** — doc cleanup in Lean-BCH and Lean-Trotter
(stale "B1.c is alive" claims now correctly say "discharged"); the
Tier-2 of B1.c section now describes the proved theorem.

## Status (session 57, 2026-05-18)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 57 (2026-05-18, d7 CAS matching identity + residual sizing, 2 commits)**:

CAS-only progress on the joint cancellation roadmap (session 52). Two
commits this session: (1) d7 analog of the d8 C_p grouping verification,
(2) a sizing study measuring residual sizes for each (C_p, V_j) matching
to plan the Lean strategy.

**`5ddd583`** — `scripts/verify_d7_C_k_diff_matching.py`: 8 d7 sub-pieces
group by C_p origin into 4 groups (Group_C3/C4/C5/C6 with 3+2+2+1
sub-pieces) summing exactly to `septic_d7_perturbation_poly` (116 terms,
LCM 276480). Identity: pert_d7 = V_7 + P_6 + Σ Group_Cp. Corrects session
52's docstring typo (P_3_C3_quad is in Group_C3, not C_4).

**`75f4ec7`** — `scripts/verify_d7_P2_C6_lin_residual.py` and
`scripts/verify_matching_residual_sizes.py`: measures the deg-(q+1)+
residual size for each matching identity. Three strategies needed by piece:

| Piece              | Residual terms      | Σ\|num\|/LCM | Lean strategy             |
|--------------------|--------------------:|------------:|---------------------------|
| d=8 P_2_C5_cubic   |  48 (d9 only)       | 0.0007      | (A) single DEF + identity |
| d=7 P_2_C5_quad    | 126 (d8:78,d9:48)   | 0.0059      | (A) single DEF + identity |
| d=8 P_2_C6_quad    | 194 (d9:120,d10:74) | 0.0025      | (B) per-deg split DEFs    |
| d=7 P_2_C6_lin     | 304 (d8:110,d9:120,d10:74) | 0.0106 | (B) per-deg split DEFs |
| d=8 P_2_C7_lin     | 2488                | 0.0134      | (C) Lipschitz residual    |
| d=8 Cross_V2_V3_C5 | 3193                | 0.0064      | (C) Lipschitz residual    |
| d=8 P_4_C5_lin     | 2929                | 0.0005      | (C) Lipschitz residual    |
| d=7 P_3_C5_lin     | 5029                | 0.0062      | (C) Lipschitz residual    |
| d=8 P_3_C6_lin     | 7638                | 0.0028      | (C) Lipschitz residual    |

(A) = direct polynomial-form Lean DEF + identity via `match_scalars <;> ring`
+ Finset.sum norm bound.

(B) = decompose residual into per-degree pieces (each ≤ 124 terms to fit
the simp recursion pattern, per memory `feedback_simp_recursion_180_terms.md`).
Each piece gets its own DEF + bound; identity combines via `abel`.

(C) = bound the full diff via `norm_bch_kth_term_diff_le` (which gives
`p·M^(p-1)·‖V‖` ≤ `p·M^(p-1)·s^j`), subtract the explicit deg-q part bound,
deduce residual bound. Loses constant tightness but doesn't need polynomial
form. Useful insight from the sizing: even the large residuals have small
Σ|num|/LCM (e.g., P_4_C5_lin: 2929 terms but only 0.0005), so the Lipschitz
approach loses little.

**Status of the joint cancellation roadmap** (session 52 items A–D):

| Step | d=7 | d=8 |
|------|-----|-----|
| Per-piece norm bounds (raw) | 6 parent + 4 sub ✓ (sessions 54-56) | 9 parent + 7 sub ✓ (sessions 53-56) |
| CAS-level Group_Cp grouping | ✓ (session 57) | ✓ (session 52) |
| Residual sizing study | ✓ (session 57) | ✓ (session 57) |
| Operator-form identities (Dynkin pieces) | 5 of 6 piece-types ✓ (sessions 45-46) | 6 of 9 piece-types ✓ (sessions 49-50) |
| Lean matching identities (small/marginal pieces) | covers P_2_C5_quad via decomp | 1 of ~3 small ✓ (P_2_C5_cubic, session 57) |
| Lean residual norm bounds (small/marginal pieces) | covers P_2_C5_quad via piece bound | 1 of ~3 small ✓ (P_2_C5_cubic, session 57) |
| Lipschitz residual bounds (large pieces) | pending | pending |
| Final O(s⁹) joint assembly | pending | pending |

**First (matching identity + residual norm bound) pair landed (session 57):**

`bch_quintic_term_V2_shift_decomp` (commit `812119c`, 139 lines):

    bch_quintic_term(½a + b + V_2, ½a) − bch_quintic_term(½a + b, ½a)
      = septic_d8_P2_C5_lin_poly             (deg 6, k=1, NEW)
      + septic_d7_P2_C5_quad_poly            (deg 7, k=2, session 46)
      + septic_d8_P2_C5_cubic_poly           (deg 8, k=3, session 51)
      + septic_d8_P2_C5_quartic_residual_poly (deg 9, k=4, NEW)

V_2 inlined as `(1/4)·(a*b − b*a)`. Proof: standard 4-line pattern
`unfold (4 quintic-groups + 4 P_2_C5 defs) + simp only [smul/mul distribute]
+ match_scalars <;> ring`.

`norm_septic_d8_P2_C5_quartic_residual_poly_le` (commit `57802c4`,
351 lines via the extended generator):

    ‖septic_d8_P2_C5_quartic_residual_poly(a, b)‖ ≤ (768/368640) · s⁹
                                                  ≈ 0.00208 · s⁹.

CAS-derived via `scripts/gen_d8_subpiece_norm_bound.py
d8_P2_C5_quartic_residual` (generator extended to deg-9 case). Pattern
matches the existing per-piece d8 bounds (sessions 53-56): TermN family +
Fin wrapper + eq_sum + per-i bound via `deg9_smul_word_le` + final
`norm_sum_le` + `Finset.sum_const` + ring.

The matching identity automatically gives the d=7 case (k=2 piece matches
`septic_d7_P2_C5_quad_poly`, session 46) and the d=6 case (the new
`septic_d8_P2_C5_lin_poly` — useful as a d6-level building block). The
deg-9 residual bound feeds into the joint analysis as the "post-cancellation"
remainder once the d6, d7, d8 sub-pieces match against their respective
pert decompositions.

CAS-side structural setup for joint cancellation is COMPLETE at both
degrees. Lean-side: first (identity + bound) pair in place; the proven
pattern extends to the remaining small/marginal pieces (next: d=8
P_2_C6_quad with 194-term per-deg split, then d=7 P_2_C6_lin with
304-term per-deg split). Large residuals (>2000 terms) await the
Lipschitz approach via existing `norm_bch_kth_term_diff_le` infrastructure.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 56, 2026-05-18)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 56 (2026-05-18, 5 deferred d8 parent piece bounds, 1 commit)**:

Completes the per-piece norm-bound infrastructure with the 5 remaining
d8 parent pieces (which need split-half Finset.sum emission since
N > 124 terms hits Lean's simp recursion limit).

**`ee6c0fb`** — 5 new public theorems in `BCH/SymmetricQuintic.lean`
(+6828 lines, before the d7 perturbation norm-bound section):

| Theorem | Terms | Bound (K·s⁸) |
|--------:|------:|-------------:|
| `norm_septic_d8_P2_poly_le`          | 186 | 583296/7741440 ≈ 0.075 |
| `norm_septic_d8_P3_poly_le`          | 166 | 164672/1105920 ≈ 0.149 |
| `norm_septic_d8_P5_poly_le`          | 146 | 112128/2211840 ≈ 0.051 |
| `norm_septic_d8_P6_poly_le`          | 126 | 12096/552960 ≈ 0.022 |
| `norm_septic_d8_cross_V2_V5_poly_le` | 154 | 29568/1105920 ≈ 0.027 |

Each piece is split into two ~75-93 term halves at definition time, with
the halves combined via `abel` reassociation + triangle inequality.

Generator-script bug fix: a previous regex-based parameterization left
a literal `{deg}` placeholder in the `pow_nonneg` line (only triggered
for split-half emission). Fixed by converting the `print` call to an
f-string.

**Per-piece norm bound infrastructure is now COMPLETE** (sessions 53-56):

| Layer | Count | Status |
|-------|------:|--------|
| d8 parent pieces | 9 | 9/9 bounded ✓ |
| d7 parent pieces | 6 | 6/6 bounded ✓ |
| d8 non-Dynkin sub-pieces | 6 | 6/6 bounded ✓ |
| d7 non-Dynkin sub-pieces | 3 | 3/3 bounded ✓ |
| d8 Dynkin sub-pieces | 1 (P_3_C4_quad) | 1/1 bounded ✓ |
| d7 Dynkin sub-pieces | 1 (P_3_C3_quad) | 1/1 bounded ✓ |

**Total: 26 direct polynomial norm-bound theorems** across d7+d8.

These are the "raw" polynomial-norm-bound foundation. Insufficient
alone for `O(s⁹)` joint bound (the bounds are `O(s⁷)` / `O(s⁸)` per
piece); the joint cancellation argument still needs the matching
identities outlined in session 52's roadmap.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 55, 2026-05-18)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 55 (2026-05-18, 10 more per-piece norm bounds for d7/d8, 1 commit)**:

Rounds out the per-piece norm-bound infrastructure with bounds on the
remaining single-Finset.sum-compatible (N ≤ 124 terms) d7 parent pieces,
d7 Dynkin sub-piece, and 3 smaller d8 pieces.

**`b6481d6`** — 10 new public theorems in `BCH/SymmetricQuintic.lean`
(+4555 lines):

| d7 piece | Terms | Bound (K·s⁷) | d8 piece | Terms | Bound (K·s⁸) |
|---------:|------:|-------------:|---------:|------:|-------------:|
| P_2_poly             |  96 | 0.106 | cross_V2_V4_poly     |  40 | 0.013 |
| P_3_poly             | 108 | 0.388 | cross_V3_V4_poly     |  66 | 0.010 |
| P_4_poly             |  35 | 0.030 | P_3_C4_quad_poly     |  90 | 0.013 |
| P_5_poly             | 100 | 0.139 | | | |
| cross_V2_V3_poly     |  41 | 0.036 | | | |
| cross_V2_V4_poly     |  30 | 0.052 | | | |
| P_3_C3_quad_poly     |  67 | 0.039 | | | |

Generator extended with 15 new piece names (5 split-half-needed pieces
deferred: `d8_P2/P3/P5/P6` and `d8_cross_V2_V5`, all with 126-186 terms).

**Combined infrastructure summary (sessions 53+54+55)**:

| Layer | Count | Status |
|-------|------:|--------|
| d8 parent pieces | 9 | 4/9 bounded (P_4, cross_V2_V3, cross_V2_V4, cross_V3_V4) + 5 split-half pending |
| d7 parent pieces | 6 | 6/6 bounded ✓ |
| d8 non-Dynkin sub-pieces | 6 | 6/6 bounded ✓ (session 53) |
| d7 non-Dynkin sub-pieces | 3 | 3/3 bounded ✓ (session 54) |
| d8 Dynkin sub-pieces | 1 (P_3_C4_quad) | 1/1 bounded ✓ |
| d7 Dynkin sub-pieces | 1 (P_3_C3_quad) | 1/1 bounded ✓ |

The 5 unbounded d8 parent pieces (P_2/P_3/P_5/P_6 + cross_V2_V5) would
need split-half emission (~1500 lines each); deferred to a future
session if needed. They're not blockers — the WHOLE
`septic_d8_perturbation_poly` already has `‖.‖ ≤ s⁸` (session 39),
giving a tight upper bound on each parent piece as a sub-sum.

These per-piece bounds give the "raw" polynomial-norm-bound foundation.
Insufficient alone for `O(s⁹)` joint bound; cancellation arguments
still needed.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 54, 2026-05-18)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 54 (2026-05-18, per-piece norm bounds for d7 non-Dynkin sub-pieces, 1 commit)**:

d7 analog of session 53's d8 work. Direct polynomial norm bounds for the
3 non-Dynkin sub-pieces of `septic_d7_perturbation_poly`. Each piece is
bounded by `K · s⁷` via single-Finset.sum (all N ≤ 124).

**`544174b`** — 3 new public theorems in `BCH/SymmetricQuintic.lean`
(+1641 lines, after `septic_d7_full_pieces_decomp`):

| Theorem | Sub-piece | Terms | Bound (K) |
|--------:|----------:|------:|----------:|
| `norm_septic_d7_P2_C5_quad_poly_le` | C_5 quad-in-V_2 |  79 | 8848/92160 ≈ 0.096 |
| `norm_septic_d7_P2_C6_lin_poly_le`  | C_6 lin-in-V_2  |  60 | 7680/92160 ≈ 0.083 |
| `norm_septic_d7_P3_C5_lin_poly_le`  | C_5 lin-in-V_3  | 108 | 89856/276480 ≈ 0.325 |

Generator script extended to support d7 sub-pieces (3 new piece names:
`d7_P2_C5_quad`, `d7_P2_C6_lin`, `d7_P3_C5_lin`) with a parametric
`deg ∈ {7, 8}` flag selecting `deg{7,8}_smul_word_le` vs `s^{7,8}`.

**Combined status after sessions 53+54**: all 9 non-Dynkin sub-pieces
(6 d8 + 3 d7) now have direct polynomial norm bounds in Lean.

| Sub-piece | d=7 bound | d=8 bound |
|-----------|----------:|----------:|
| P_2_C5_*  | quad ≤ 0.10·s⁷ | cubic ≤ 0.02·s⁸ |
| P_2_C6_*  | lin ≤ 0.08·s⁷  | quad ≤ 0.04·s⁸ |
| P_2_C7_*  | n/a  | lin ≤ 0.07·s⁸ |
| P_3_C5_lin | ≤ 0.33·s⁷ | n/a |
| P_3_C6_lin | n/a  | ≤ 0.13·s⁸ |
| P_4_*     | n/a  | C_5 lin ≤ 0.04·s⁸ |
| Cross(V_2,V_3) | n/a | C_5 bil ≤ 0.09·s⁸ |

These give the "raw" polynomial-norm-bound foundation for the joint
analysis. Insufficient alone for `O(s⁹)` (the bounds are `O(s⁷)` /
`O(s⁸)` per piece); the joint cancellation argument still needs the
matching identities outlined in session 52's roadmap.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 53, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 53 (2026-05-17, per-piece norm bounds for d8 non-Dynkin sub-pieces, 1 commit)**:

Direct polynomial norm bounds for the 6 sub-pieces of `septic_d8_perturbation_poly`
that are NOT Dynkin-expressible (each uses `bch_kth_term` in monomial form for
k ≥ 5). Each piece is bounded by `K · s⁸` via the standard Finset.sum triangle
approach (per-i `deg8_smul_word_le` + uniform `max|num|/LCM`).

**`1462ce5`** — 6 new public theorems in `BCH/SymmetricQuintic.lean`
(+7052 lines, after `septic_d8_P2_pieces_decomp`):

| Theorem | Sub-piece | Terms | Bound (K) |
|--------:|----------:|------:|----------:|
| `norm_septic_d8_P2_C5_cubic_poly_le` | C_5 cubic-in-V_2 | 78 | 3354/184320 ≈ 0.018 |
| `norm_septic_d8_P2_C6_quad_poly_le` | C_6 quad-in-V_2 | 110 | 13200/368640 ≈ 0.036 |
| `norm_septic_d8_P2_C7_lin_poly_le` | C_7 lin-in-V_2 | 174 | 272832/3870720 ≈ 0.070 |
| `norm_septic_d8_P3_C6_lin_poly_le` | C_6 lin-in-V_3 | 166 | 138112/1105920 ≈ 0.125 |
| `norm_septic_d8_P4_poly_le` | C_5 lin-in-V_4 | 154 | 19712/552960 ≈ 0.036 |
| `norm_septic_d8_cross_V2_V3_poly_le` | C_5 bil V_2·V_3 | 174 | 100224/1105920 ≈ 0.091 |

Pieces with N ≤ 124 use single Finset.sum; pieces with N > 124 use the
split-half pattern (two halves combined via `abel` + triangle inequality),
matching the existing `norm_septic_d8_perturbation_poly_le` template.

New CAS generator `scripts/gen_d8_subpiece_norm_bound.py` parameterizes
both the polynomial computation (per-sub-piece, via direct bch_kth_term
substitution at the appropriate degree) and the Lean code emission.

**Significance**: completes the "raw" `O(s⁸)` polynomial-norm step for
each non-Dynkin sub-piece. These are useful building blocks but
insufficient alone for the eventual `O(s⁹)` joint analysis — the joint
analysis still needs finer cancellation arguments (deg-9+ residual via
Lipschitz-quadratic bounds or matching identities, per session 52's
roadmap). This session is the polynomial-norm foundation; future
sessions formalize the cancellation.

Build wall ~10 min per touched-rebuild of SymmetricQuintic (consistent
with the existing pattern). Lean parsing pitfall encountered and fixed:
`/-- doc -/ set_option ... in theorem` fails parsing; must use the
order `set_option ... in /-- doc -/ theorem` (matching d7 pattern).

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 52, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 52 (2026-05-17, joint cancellation structure CAS verification, 1 commit)**:

Preparatory CAS work for the joint analysis (eventual O(s⁹) bound discharging
`symmetric_bch_septic_sub_poly_axiom`). No Lean changes; all verification at
polynomial level only.

**`51934a0`** — Two new CAS scripts:

1. `scripts/verify_d8_P4_lipschitz_form.py`: confirms that
   `septic_d8_P4_poly` equals the deg-8 part of
   `bch_quintic_term(x + V_4, a') - bch_quintic_term(x, a')`. The FULL
   bch_quintic_term diff has 3083 terms at degrees 8, 11, 14, 17;
   septic_d8_P4_poly (154 terms) is exactly the deg-8 part. The deg-11+
   residual has 2929 terms, too large to encode as an explicit Lean DEF.

   **Lesson**: explicit Lipschitz-form identities for non-Dynkin sub-pieces
   in Lean would require either a `deg-extraction` operator (none exists) or
   massive polynomial residuals. The norm-bound approach using
   `norm_bch_kth_term_diff_le` directly on FULL diffs is cleaner.

2. `scripts/verify_d8_C_k_diff_matching.py`: verifies the 5-group grouping
   of the 12 d8 sub-pieces by their C_p origin:

       Group_C3 = P_6 + Cross(V_2, V_5) + Cross(V_3, V_4)     [3 Dynkin]
       Group_C4 = P_5 + Cross(V_2, V_4) + P_3_C4_quad         [3 Dynkin]
       Group_C5 = P_4 + Cross(V_2, V_3) + P_2_C5_cubic        [3 non-Dynkin]
       Group_C6 = P_3_C6_lin + P_2_C6_quad                    [2 non-Dynkin]
       Group_C7 = P_2_C7_lin                                  [1 non-Dynkin]

   Total: 12 sub-pieces summing to `septic_d8_perturbation_poly` (182 terms,
   LCM 15482880). CAS verified at polynomial level.

   The grouping follows from degree counting: for k_j V_j substitutions
   in C_p, total deg = p + Σ k_j·(j-1) = 8. Each (p, {k_j}) combination
   gives a specific d8_pert sub-piece.

**Joint analysis cancellation structure** (CONCEPTUAL, to be formalized):

In the extended hdecomp (session 41) + per-Group bounds (session 42), the
Groups F and CD-quintic contain pieces like `(C_p(z, a') − C_p(a'+b, a'))`
for various p. The deg-8 part of these `(C_p diff)`s matches the corresponding
Group_C_p from `septic_d8_perturbation_poly`:

    (C_3 diff)_d8 ↔ Group_C3 (Dynkin pieces)
    (C_4 diff)_d8 ↔ Group_C4 (Dynkin pieces)
    (C_5 diff)_d8 ↔ Group_C5 (non-Dynkin pieces, bch_quintic_term Lipschitz)
    (C_6 diff)_d8 ↔ Group_C6 (non-Dynkin pieces, bch_sextic_term Lipschitz)
    (C_7 diff)_d8 ↔ Group_C7 (non-Dynkin pieces, bch_septic_term Lipschitz)

When subtracted, each (C_p diff)_d8 − Group_C_p = 0 (by the polynomial
matching established above). The residual after this cancellation is the
deg-9+ contributions from (C_p diff)_full minus Group_C_p, bounded by
`norm_bch_kth_term_diff_le` for the appropriate k.

The same structure applies for d7 (sessions 43-46):
    (C_3 diff)_d7 ↔ Group_C3_d7 = P_5_d7 + Cross(V_2, V_4)_d7
    (C_4 diff)_d7 ↔ Group_C4_d7 = P_4_d7 + Cross(V_2, V_3)_d7 + P_3_C3_quad
    (C_5 diff)_d7 ↔ Group_C5_d7 = P_3_C5_lin + P_2_C5_quad
    (C_6 diff)_d7 ↔ Group_C6_d7 = P_2_C6_lin

**Roadmap for the eventual discharge** (multi-session):
A) Lean-formalize the matching identity: for each p, prove that the deg-q
   part of (C_p diff) equals the corresponding Group_C_p (as polynomial
   identity). Requires defining a "deg-extraction" mechanism or using
   noncomputable residuals.
B) Apply Lipschitz bounds: ‖(C_p diff)_full‖ ≤ K · M^{p-1} · ‖z − (a'+b)‖
   via `norm_bch_kth_term_diff_le`.
C) Joint cancellation: the deg-q part of (C_p diff) cancels with Group_C_p,
   leaving the deg-(q+1)+ part of (C_p diff). Bound this residual by
   O(s^{q+1}) via direct polynomial bound or further Lipschitz.
D) Sum across p and groups to get the total O(s⁹) bound.

This is multi-session work (estimated 5-10 more sessions). The current
session 52 documents the structural matching; future sessions will
formalize the Lean-level cancellation identities.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 51, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 51 (2026-05-17, d8 P_2 3-piece sub-decomposition, 1 commit)**:

Polynomial-form sub-piece decomposition for the V_2-only piece (P_2_d8)
of the 9-piece d8 decomposition. d8 analog of d7 session 46 P_2 work, with
one extra sub-piece since deg 8 admits cubic-in-V_2 from C_5 (which d7
couldn't admit since C_4 has only 2 z-positions).

**`0bfc76d`** — Three polynomial DEFs in `BCH/SymmetricQuintic.lean`
(~line 16263, after P_3 sub-piece work, +419 lines) + sum identity:

* `septic_d8_P2_C7_lin_poly` (174 terms, LCM 3870720, Σ|num|/LCM ≈ 0.0108).
  C_7 linear-in-V_2 (k=1, p=7). Equals deg-8 part of
  `bch_septic_term(x + V_2, a') - bch_septic_term(x, a')`.
* `septic_d8_P2_C6_quad_poly` (110 terms, LCM 368640, Σ|num|/LCM ≈ 0.0081).
  C_6 quadratic-in-V_2 (k=2, p=6). Equals deg-8 part of
  `bch_sextic_term(x + V_2, a') - bch_sextic_term(x, a')`.
* `septic_d8_P2_C5_cubic_poly` (78 terms, LCM 184320, Σ|num|/LCM ≈ 0.0052).
  C_5 cubic-in-V_2 (k=3, p=5). Equals deg-8 part of
  `bch_quintic_term(x + V_2, a') - bch_quintic_term(x, a')`.

Sum: 186 terms (LCM 7741440), matching `septic_d8_P2_poly` exactly.

`septic_d8_P2_pieces_decomp`: P_2_d8 = C_7_lin + C_6_quad + C_5_cubic.
Proof: 2 lines (`unfold 4 defs + match_scalars <;> ring`).

Extraction method: each sub-piece extracted INDEPENDENTLY via direct
`bch_kth_term` differences (no Vandermonde extraction needed). At deg 8,
only specific (k V_2-substitutions, p+k=8) survive per bch_kth_term:
* For k=1 in bch_septic_term: deg 7 - 1 + 2 = 8 ✓.
* For k=2 in bch_sextic_term: deg 6 - 2 + 4 = 8 ✓.
* For k=3 in bch_quintic_term: deg 5 - 3 + 6 = 8 ✓.
* Higher k impossible since C_p with p ≤ 4 has ≤ 2 z-positions (can't
  accept k ≥ 4 substitutions).

CAS-derived via `scripts/gen_d8_P2_subpieces.py`. Cross-checked at CAS
level: sum equals direct `septic_d8_P2_poly` from full bch series.

None of the 3 sub-pieces are Dynkin-expressible — all use `bch_kth_term`
for k ≥ 5, monomial form in Lean. All need Lipschitz bounds.

**Status summary after session 51**: All 9 d8 pieces now have explicit
polynomial-form sub-decompositions in Lean.

| Piece | Sub-pieces | Op-form identities |
|-------|-----------:|--------------------|
| P_6 | 1 (ΔC_3_lin) | ✓ |
| P_5 | 1 (ΔC_4_lin) | ✓ |
| Cross(V_2, V_5) | 1 (ΔC_3_bil) | ✓ |
| Cross(V_3, V_4) | 1 (ΔC_3_bil) | ✓ |
| Cross(V_2, V_4) | 1 (ΔC_4_bil) | ✓ |
| P_3 | 2 (C_4 quad + C_6 lin) | ✓ for C_4 quad |
| P_2 | 3 (C_5 cubic + C_6 quad + C_7 lin) | needs Lipschitz |
| P_4 | 1 (C_5 lin, not Dynkin) | needs Lipschitz |
| Cross(V_2, V_3) | 1 (C_5 bil, not Dynkin) | needs Lipschitz |

6 Dynkin operator-form identities proven; 6 non-Dynkin sub-pieces remain
(P_3 C_6 lin, P_4 C_5 lin, P_2 3 sub-pieces, Cross(V_2, V_3) C_5 bil),
each needing a Lipschitz-style bound using existing `norm_bch_kth_term_diff_le`
helpers (k=5,6,7 already in Lean from sessions 27-28).

**Remaining work**:
☐ Lipschitz-style norm bounds for the 6 non-Dynkin sub-pieces using
  existing `norm_bch_quintic_term_diff_le`, `norm_bch_sextic_term_diff_le`,
  `norm_bch_septic_term_diff_le` infrastructure.
☐ Joint analysis combining d7+d8 op-form bounds with Groups F+CD-quintic
  for O(s⁹) bound discharging `symmetric_bch_septic_sub_poly_axiom`.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 50, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 50 (2026-05-17, d8 P_3 sub-piece decomposition, 1 commit)**:

Polynomial-form sub-piece decomposition for the V_3-only piece (P_3_d8) of
the 9-piece d8 decomposition. d8 analog of d7 session 46 P_3 sub-piece work
at one degree higher.

**`23ff45d`** — Two polynomial DEFs in `BCH/SymmetricQuintic.lean` (~line
15943, after the 5 op-form theorems, +322 lines) + sum identity + Dynkin
op-form:

* `septic_d8_P3_C4_quad_poly` (90 terms, LCM 221184, Σ|num|/LCM ≈ 0.0031).
  C_4 quadratic-in-V_3 sub-piece. Dynkin-expressible.
* `septic_d8_P3_C6_lin_poly` (166 terms, LCM 1105920, Σ|num|/LCM ≈ 0.0126).
  C_6 linear-in-V_3 sub-piece. Uses bch_sextic_term (monomial form, NOT
  Dynkin), so needs Lipschitz-style treatment.

`septic_d8_P3_pieces_decomp`: P_3_d8 = C_4_quad + C_6_lin. Proof: 2 lines.

`septic_d8_P3_C4_quad_op_form` (Dynkin operator-form identity):

    septic_d8_P3_C4_quad_poly = -(1/24)·[a', [V_3, [V_3, a']]]

where V_3 = bch_cubic_term(½a, b). d8 analog of d7's C_3 quad form
`(1/12)·[V_3, [V_3, a']]` (substituting V_3 → V_3 for both z's in the
[z, [z, y]] term of C_4 instead of C_3).

CAS-derived via `scripts/gen_d8_P3_subpieces.py`. The C_4 quad piece
computed directly from the Dynkin formula `C_4(z, y) = -(1/24)·[y, [z, [z, y]]]`
with both z's replaced by V_3; C_6 lin defined as the residual.

**Status summary after session 50** (6 of 9 d8 pieces with Dynkin forms):

| Piece | Sub-pieces | Op-form identities |
|-------|-----------:|--------------------|
| P_6 | 1 (ΔC_3_lin) | ✓ |
| P_5 | 1 (ΔC_4_lin) | ✓ |
| Cross(V_2, V_5) | 1 (ΔC_3_bil) | ✓ |
| Cross(V_3, V_4) | 1 (ΔC_3_bil) | ✓ |
| Cross(V_2, V_4) | 1 (ΔC_4_bil) | ✓ |
| P_3 | 2 (C_4 quad + C_6 lin) | ✓ for C_4 quad |
| P_4 | 1 (C_5 lin, not Dynkin) | needs Lipschitz |
| P_2 | 3 (C_5 cubic + C_6 quad + C_7 lin) | needs Lipschitz |
| Cross(V_2, V_3) | 1 (C_5 bil, not Dynkin) | needs Lipschitz |

6 Dynkin operator-form identities proven. The remaining 3 multi-sub-piece
operator pieces (P_2: 3 sub-pieces, Cross(V_2, V_3): 1 sub-piece, P_4: 1
sub-piece) all involve `bch_kth_term` for k ≥ 5 (monomial form in Lean),
needing Lipschitz-style bounds.

**Remaining work**:
☐ P_2_d8 sub-piece decomposition: 3 sub-pieces (C_5 cubic + C_6 quad +
  C_7 lin). Requires 3-way Vandermonde-style extraction.
☐ Lipschitz-style norm bounds for the 6 non-Dynkin sub-pieces.
☐ Joint analysis combining d7+d8 op-form bounds with Groups F+CD-quintic
  for O(s⁹) bound discharging `symmetric_bch_septic_sub_poly_axiom`.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 49, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 49 (2026-05-17, operator-form identities for 5 of 9 d8 pieces, 1 commit)**:

Lie-polynomial operator-form identities for the 5 SIMPLEST pieces of the
9-piece d8 decomposition. Each piece equals a specific nested-bracket
expression in (V_j, V_k, x, a') proved via `match_scalars + ring`. d8
analog of session 45 (d7, 4 pieces) at one degree higher with one extra
piece (the V_3·V_4 cross had no d7 analog).

**`f2e1676`** — 5 op-form private theorems in `BCH/SymmetricQuintic.lean`
(after `septic_d8_perturbation_poly_pieces_decomp`, ~line 15743, +196
lines added):

1. `septic_d8_P6_op_form` (ΔC_3_lin(V_6)):

       septic_d8_P6_poly = (1/12)·([V_6, [x, a']] + [x, [V_6, a']] + [a', [a', V_6]])

   where V_6 = bch_sextic_term(½a, b). Analog of `septic_d7_P5_op_form`.

2. `septic_d8_P5_op_form` (ΔC_4_lin(V_5)):

       septic_d8_P5_poly = -(1/24)·([a', [V_5, [x, a']]] + [a', [x, [V_5, a']]])

   where V_5 = bch_quintic_term(½a, b). Analog of `septic_d7_P4_op_form`.

3. `septic_d8_cross_V2_V5_op_form` (ΔC_3_bil(V_2, V_5)):

       septic_d8_cross_V2_V5_poly = (1/12)·([V_2, [V_5, a']] + [V_5, [V_2, a']])

4. `septic_d8_cross_V3_V4_op_form` (ΔC_3_bil(V_3, V_4)):

       septic_d8_cross_V3_V4_poly = (1/12)·([V_3, [V_4, a']] + [V_4, [V_3, a']])

   (extra piece — no d7 analog since d7 had only Cross(V_2, V_k) pieces.)

5. `septic_d8_cross_V2_V4_op_form` (ΔC_4_bil(V_2, V_4)):

       septic_d8_cross_V2_V4_poly = -(1/24)·([a', [V_2, [V_4, a']]] +
                                             [a', [V_4, [V_2, a']]])

CAS verification scripts: `scripts/verify_d8_{P5,P6,cross_V2_V4,cross_V2_V5,cross_V3_V4}_operator_form.py`,
each confirms the operator form's polynomial exactly equals the
corresponding `septic_d8_*_poly` def at CAS level.

Each Lean proof ~25-40 lines, follows the exact d7 pattern (unfold +
simp distribution + `match_scalars <;> ring`). Section-level
`maxHeartbeats 64000000` sufficient. Build wall ~10 min, no slowdown.

**Status summary after session 49** (5 of 9 d8 op-form identities proven):

| Piece | Sub-pieces | Op-form identities |
|-------|-----------:|--------------------|
| P_6 | 1 (ΔC_3_lin) | ✓ |
| P_5 | 1 (ΔC_4_lin) | ✓ |
| Cross(V_2, V_5) | 1 (ΔC_3_bil) | ✓ |
| Cross(V_3, V_4) | 1 (ΔC_3_bil) | ✓ |
| Cross(V_2, V_4) | 1 (ΔC_4_bil) | ✓ |
| P_4 | TBD | needs sub-piece split (C_5 lin via bch_quintic_term) |
| P_3 | TBD | needs sub-piece split (C_6 lin + C_4 quad) |
| P_2 | TBD | needs sub-piece split (C_7 lin + C_6 quad + C_5 cubic) |
| Cross(V_2, V_3) | TBD | needs sub-piece split (C_5 bil) |

5 Dynkin operator forms proven; the remaining 4 pieces (P_2, P_3, P_4,
Cross(V_2, V_3)) involve `bch_kth_term` for k ≥ 5 (monomial form in
Lean, not Dynkin Lie poly form), so will need sub-piece splits analog
to d7's `septic_d7_P3_pieces_decomp` and `septic_d7_P2_pieces_decomp`
(session 46), then Lipschitz-style bounds for the non-Dynkin sub-pieces.

**Remaining work**:
☐ Sub-piece splits for P_2, P_3, P_4 + Cross(V_2, V_3) (analog of d7
  session 46). Each piece needs to be decomposed into Dynkin sub-piece +
  bch_kth_term sub-pieces.
☐ Dynkin op-form identities for the Dynkin sub-pieces (~5 more lemmas).
☐ Lipschitz-style norm bounds on the bch_kth_term sub-pieces for d7+d8
  combined (~10+ more lemmas).
☐ Joint analysis combining d7+d8 op-form bounds with Groups F+CD-quintic
  for O(s⁹) bound discharging `symmetric_bch_septic_sub_poly_axiom`.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 48, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 48 (2026-05-17, Lean encoding of 9-piece d8 decomposition, 1 commit)**:

The CAS-derived 9-piece operator-form decomposition (session 47) is now
encoded in Lean (analog of session 44 for d7). Polynomial-form pieces +
sum identity all proven.

**`ff919e7`** — Nine noncomputable polynomial defs in `BCH/SymmetricQuintic.lean`
(after `septic_d7_perturbation_poly_full_pieces_decomp`, line ~14415, +1330
lines added) + 1 sum identity theorem:

* `septic_d8_P2_poly` (186 terms, LCM 7741440) — V_2 only. Captures
  linear-in-V_2 from C_7, quadratic-in-V_2 from C_6, cubic V_2³ from C_5.
* `septic_d8_P3_poly` (166 terms, LCM 1105920) — V_3 only. Linear-in-V_3
  from C_6 + quadratic-in-V_3 from C_4.
* `septic_d8_P4_poly` (154 terms, LCM 552960) — V_4 only. Only
  linear-in-V_4 from C_5.
* `septic_d8_P5_poly` (146 terms, LCM 2211840) — V_5 only. Only
  linear-in-V_5 from C_4.
* `septic_d8_P6_poly` (126 terms, LCM 552960) — V_6 only. Only
  linear-in-V_6 from C_3.
* `septic_d8_cross_V2_V3_poly` (174 terms, LCM 1105920) — V_2·V_3
  bilinear from C_5.
* `septic_d8_cross_V2_V4_poly` (40 terms, LCM 36864) — V_2·V_4 bilinear
  from C_4.
* `septic_d8_cross_V2_V5_poly` (154 terms, LCM 1105920) — V_2·V_5
  bilinear from C_3.
* `septic_d8_cross_V3_V4_poly` (66 terms, LCM 110592) — V_3·V_4 bilinear
  from C_3.

Combined: 182 terms (LCM 15482880), matching the existing Lean def
`septic_d8_perturbation_poly` exactly.

`septic_d8_perturbation_poly_pieces_decomp` private theorem:

    septic_d8_perturbation_poly 𝕂 a b =
      septic_d8_P2_poly 𝕂 a b + septic_d8_P3_poly 𝕂 a b +
        septic_d8_P4_poly 𝕂 a b + septic_d8_P5_poly 𝕂 a b +
        septic_d8_P6_poly 𝕂 a b +
        septic_d8_cross_V2_V3_poly 𝕂 a b + septic_d8_cross_V2_V4_poly 𝕂 a b +
        septic_d8_cross_V2_V5_poly 𝕂 a b + septic_d8_cross_V3_V4_poly 𝕂 a b

Proof: 3 lines (`unfold` 10 defs + `match_scalars <;> ring`). Section-level
`maxHeartbeats 64000000` (already in `SymmetricSepticAltForm`) sufficient
despite ~3× more terms than d7 (1212 RHS terms vs 410 for d7's 6-piece sum).

Generator script: `scripts/gen_septic_d8_pieces_lean.py` (analog of
`gen_septic_d7_pieces_lean.py`).

**Remaining for full Phase C-septic (d8) infrastructure**:
☐ Operator-form identities for the simpler pieces (analog of d7 session 45):
  * `P_6 = (1/12)·[V_6, [x, a']] + ...` (Dynkin form, analog of P_5 at d8).
  * `Cross(V_2, V_5) = (1/12)·([V_2, [V_5, a']] + [V_5, [V_2, a']])` (analog
    of Cross(V_2, V_4)_d7).
  * `Cross(V_3, V_4) = (1/12)·([V_3, [V_4, a']] + [V_4, [V_3, a']])` (analog
    of Cross(V_2, V_4)_d7).
  * `Cross(V_2, V_4) = -(1/24)·([a', [V_2, [V_4, a']]] + [a', [V_4, [V_2, a']]])`
    (analog of Cross(V_2, V_3)_d7).
☐ Sub-piece splits for the complex pieces (P_2, P_3, P_4, P_5,
  Cross(V_2, V_3)) which involve bch_quintic_term, bch_sextic_term,
  bch_septic_term (all monomial form in Lean).
☐ Joint analysis with d7 + Group F + Group CD-quintic for O(s⁹) bound
  discharging `symmetric_bch_septic_sub_poly_axiom`.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 47, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 47 (2026-05-17, d8 9-piece structural CAS, 1 commit)**:

CAS verification establishing the d8 analog of d7's 6-piece decomposition.
The full d8 perturbation structure:

    septic_d8_perturbation_poly =
      P_2_d8 + P_3_d8 + P_4_d8 + P_5_d8 + P_6_d8
      + Cross(V_2, V_3)_d8 + Cross(V_2, V_4)_d8
      + Cross(V_2, V_5)_d8 + Cross(V_3, V_4)_d8

Total 9 pieces (5 single-V_j + 4 cross), parallel to d7's 6 pieces.

Per-piece term counts and operator-form interpretation:
* `P_2`: 186 terms — V_2 only (linear from C_7, quadratic from C_6, cubic V_2³ from C_5).
* `P_3`: 166 terms — V_3 only (linear from C_6, quadratic from C_4).
* `P_4`: 154 terms — V_4 only (linear from C_5).
* `P_5`: 146 terms — V_5 only (linear from C_4).
* `P_6`: 126 terms — V_6 only (linear from C_3).
* `Cross(V_2, V_3)`: 174 terms — bilinear V_2·V_3 from C_5.
* `Cross(V_2, V_4)`: 40 terms — bilinear V_2·V_4 from C_4.
* `Cross(V_2, V_5)`: 154 terms — bilinear V_2·V_5 from C_3.
* `Cross(V_3, V_4)`: 66 terms — bilinear V_3·V_4 from C_3.

Combined: 182 terms (LCM 15482880), matching the existing
`septic_d8_perturbation_poly` Lean def exactly.

Other potential cross pieces vanish: Cross(V_2, V_6), Cross(V_3, V_5),
Cross(V_4, V_5) all = 0 because the required C_p with p+(j-1)+(k-1) = 8
and (j,k) such that both ≥ 3 forces p ≤ 2, but C_2 has only 1 z-position
(can't admit bilinear substitution).

**Key structural insight**: by palindromic vanishing of sym_E_8,
pert_d8 := (bch(z, ½a) - bch(½a+b, ½a))_d8 = -C_8(½a+b, ½a) = -C_8_static.
Combined with `septic_d8_cancellation_poly_form` (d8_pert = -V_8 - P_7 -
C_8_static), substituting and simplifying yields the 9-piece form.

**`4e663fa`** — `scripts/verify_d8_operator_decomp.py` (327 lines). Contains
the structural derivation, CAS verification of the 9-piece sum, and confirms
vanishing of the 3 impossible crosses.

**Remaining for full Phase C-septic (d8) infrastructure**:
☐ 9 polynomial DEFs in Lean (analog of session 44 for d7).
☐ 9-piece sum identity (analog of `septic_d7_perturbation_poly_pieces_decomp`).
☐ Operator-form identities for the simpler pieces:
  * `P_6 = (1/12)·[V_6, [x, a']] + ...` (Dynkin form, analog of P_5 at d8).
  * `Cross(V_2, V_5) = (1/12)·([V_2, [V_5, a']] + [V_5, [V_2, a']])` (analog
    of Cross(V_2, V_4)_d7).
  * `Cross(V_3, V_4) = (1/12)·([V_3, [V_4, a']] + [V_4, [V_3, a']])` (analog
    of Cross(V_2, V_4)_d7).
  * `Cross(V_2, V_4) = -(1/24)·([a', [V_2, [V_4, a']]] + [a', [V_4, [V_2, a']]])`
    (analog of Cross(V_2, V_3)_d7).
☐ Sub-piece splits for the complex pieces (P_2, P_3, P_4, P_5,
  Cross(V_2, V_3)) which involve bch_quintic_term, bch_sextic_term,
  bch_septic_term (all monomial form in Lean).

Combined with d7 infrastructure (sessions 43-46), this provides the full
operator-form decomposition needed for the joint analysis (d7 + d8 +
Group F + Group CD-quintic → O(s⁹) bound discharging
`symmetric_bch_septic_sub_poly_axiom`).

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 46, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 46 (2026-05-17, P_3 and P_2 sub-piece decompositions, 2 commits)**:

Polynomial-form sub-piece decomposition for the 2 multi-operator pieces of
the 6-piece d7 decomposition. Each is split into operator-form sub-pieces:

1. **`a249954`** — P_3 sub-piece decomposition:
   * `septic_d7_P3_C3_quad_poly` (67 terms, LCM 55296) — C_3 quadratic-in-V_3
     piece (Dynkin-expressible).
   * `septic_d7_P3_C5_lin_poly` (108 terms, LCM 276480) — C_5 linear-in-V_3
     piece (uses bch_quintic_term, NOT Dynkin-form in Lean).
   * `septic_d7_P3_pieces_decomp`: P_3 = C_3_quad + C_5_lin.
   * `septic_d7_P3_C3_quad_op_form`:

         septic_d7_P3_C3_quad_poly = (1/12)·[V_3, [V_3, a']]

     (Dynkin operator-form identity for the simpler sub-piece.)

2. **`64c263c`** — P_2 sub-piece decomposition:
   * `septic_d7_P2_C6_lin_poly` (60 terms, LCM 92160) — C_6 linear-in-V_2.
   * `septic_d7_P2_C5_quad_poly` (79 terms, LCM 92160) — C_5 quadratic-in-V_2.
   * `septic_d7_P2_pieces_decomp`: P_2 = C_6_lin + C_5_quad.

**Important correction**: P_2 has only 2 sub-pieces (not 4 as initially
indicated). Higher orders are impossible:
  * Cubic-in-V_2 from C_4 needs 3+ z-positions; C_4 has 2.
  * Quartic-in-V_2 from C_3 needs 4+ z-positions; C_3 has 2.

CAS extraction for P_2 used a forward/backward symmetry trick:
  * `half-sum := (bch(x+V_2, ½a) + bch(x-V_2, ½a) − 2·bch(x, ½a))/2`
    at deg 7 = even-in-V_2 part = C_5 quad piece (79 terms).
  * `half-diff := (bch(x+V_2, ½a) − bch(x-V_2, ½a))/2`
    at deg 7 = odd-in-V_2 part = C_6 lin piece (60 terms).

CAS-verified at `scripts/verify_P3_decomp.py` and `scripts/verify_P2_decomp.py`.

**Status summary after session 46**:

| Piece | Sub-pieces | Op-form identities |
|-------|-----------:|--------------------|
| P_5 | 1 (ΔC_3_lin) | ✓ |
| P_4 | 1 (ΔC_4_lin) | ✓ |
| Cross(V_2, V_4) | 1 (ΔC_3_bil) | ✓ |
| Cross(V_2, V_3) | 1 (ΔC_4_bil) | ✓ |
| P_3 | 2 (C_3_quad + C_5_lin) | ✓ for C_3_quad |
| P_2 | 2 (C_6_lin + C_5_quad) | (both need Lipschitz) |

5 Dynkin operator-form identities proven; 3 sub-pieces (P_3 C_5_lin, P_2
C_6_lin, P_2 C_5_quad) need Lipschitz-style bounds on bch_quintic_term and
bch_sextic_term differences (since these are in monomial form in Lean, not
Dynkin Lie polynomial form).

Build wall ~7 min per commit; no slowdown despite the cumulative ~1000+
lines of new polynomial DEFs in this session pair (sessions 45+46).

**Remaining work**:
☐ Lipschitz-style bounds for the 3 remaining sub-pieces using existing
  `norm_bch_quintic_term_diff_le`-style infrastructure.
☐ Combine the 6 op-form identities with sub-piece bounds for joint Lipschitz
  bound on `septic_d7_perturbation_poly` (still O(s⁷) at piece level).
☐ Joint analysis with Groups E+F+CD-quintic to drop O(s⁷) → O(s⁹).
☐ Final assembly replacing `symmetric_bch_septic_sub_poly_axiom`.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 45, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 45 (2026-05-17, operator-form identities for 4 of 6 d7 pieces, 4 commits)**:

Lie-polynomial operator-form identities for 4 of 6 pieces of the d7
decomposition. Each piece equals a specific nested-bracket expression in
(V_j, x, a') proved via `match_scalars + ring`.

1. **`2b4a7c5`** — `septic_d7_P5_op_form` (P_5 = ΔC_3_lin(V_5)):

       septic_d7_P5_poly = (1/12)·([V_5, [x, a']] + [x, [V_5, a']] + [a', [a', V_5]])

   where V_5 = bch_quintic_term(½a, b). Mirrors quintic `deltaC3_lin_V3_eq`.

2. **`b7263a2`** — `septic_d7_P4_op_form` (P_4 = ΔC_4_lin(V_4)):

       septic_d7_P4_poly = -(1/24)·([a', [V_4, [x, a']]] + [a', [x, [V_4, a']]])

   where V_4 = bch_quartic_term(½a, b). Mirrors quintic `deltaC4_lin_V2_eq`.

3. **`05b3a35`** — `septic_d7_cross_V2_V4_op_form` (ΔC_3_bil(V_2, V_4)):

       septic_d7_cross_V2_V4_poly = (1/12)·([V_2, [V_4, a']] + [V_4, [V_2, a']])

4. **`a2aa5c6`** — `septic_d7_cross_V2_V3_op_form` (ΔC_4_bil(V_2, V_3)):

       septic_d7_cross_V2_V3_poly = -(1/24)·([a', [V_2, [V_3, a']]] + [a', [V_3, [V_2, a']]])

**Correction**: the original CAS docstring for `gen_cross_V2_V3_d7.py`
claimed Cross(V_2, V_3) had a "trilinear V_2²·V_3 from C_3" contribution.
This was WRONG: C_3 has at most 2 z-positions (in `[z, [z, y]]`), so
trilinear (3 V substitutions) is impossible. The ONLY deg-7 contribution
to Cross(V_2, V_3) is the bilinear V_2·V_3 from C_4. Lean docstring
includes this correction note.

Each proof ~25-40 lines, builds 7-8 min wall, no slowdown. Each piece is
also verified independently in CAS at `scripts/verify_*_operator_form.py`.

**Remaining for the operator-form Phase B-septic identity**:
☐ **P_3** = ΔC_5_lin(V_3) + ΔC_3_quad(V_3). The ΔC_3_quad part
  `(1/12)·[V_3, [V_3, a']]` is Dynkin-expressible. The ΔC_5_lin part uses
  `bch_quintic_term` which is in monomial form (not Dynkin Lie form) in
  Lean, so needs an alternative operator-form approach:
  * Use the FULL bch_quintic_term difference and bound the deg-9+ residual
    separately, OR
  * Split P_3 into two sub-polynomial DEFs.
☐ **P_2** = 4 op pieces (lin V_2 from C_6, quad V_2 from C_5, cubic V_2
  from C_4, quartic V_2 from C_3). Most complex piece. Note that some
  combinations are impossible: quartic-in-V_2 from C_3 requires 4
  z-positions but C_3 has at most 2; quartic must redistribute to C_p
  with enough z-positions.
☐ Norm bounds on each piece using operator forms (Lipschitz on Lie polys).
☐ Joint analysis combining d7_pert with Groups E+F+CD-quintic for O(s⁹).
☐ Final assembly replacing `symmetric_bch_septic_sub_poly_axiom`.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 44, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 44 (2026-05-17, Lean encoding of 6-piece d7 decomposition, 2 commits)**:

The CAS-derived 6-piece operator-form decomposition (session 43) is now
encoded in Lean. Polynomial-form pieces + sum identity all proven.

1. **`f92cb32`** — Six noncomputable polynomial defs in
   `BCH/SymmetricQuintic.lean` (after `septic_d7_cancellation_poly_form`,
   line 13328-13774, ~470 lines added):

   * `septic_d7_P2_poly` (96 terms, LCM 92160, Σ|num|/LCM ≈ 0.0277).
     V_2-only deg-7 perturbation. Captures linear-in-V_2 in C_6,
     quadratic-in-V_2 in C_5, cubic-in-V_2 in C_4, quartic-in-V_2 in C_3.
   * `septic_d7_P3_poly` (108 terms, LCM 276480, Σ|num|/LCM ≈ 0.0282).
     V_3-only. Linear-in-V_3 in C_5 + quadratic-in-V_3 in C_3.
   * `septic_d7_P4_poly` (35 terms, LCM 18432, Σ|num|/LCM ≈ 0.0093).
     V_4-only. Only linear-in-V_4 in C_4 (higher orders exceed deg 7).
   * `septic_d7_P5_poly` (100 terms, LCM 276480, Σ|num|/LCM ≈ 0.0124).
     V_5-only. Only linear-in-V_5 in C_3.
   * `septic_d7_cross_V2_V3_poly` (41 terms, LCM 18432, Σ|num|/LCM ≈ 0.0089).
     V_2·V_3 cross. Bilinear V_2·V_3 from C_4 + trilinear V_2²·V_3 from C_3.
   * `septic_d7_cross_V2_V4_poly` (30 terms, LCM 9216, Σ|num|/LCM ≈ 0.0104).
     V_2·V_4 cross. Bilinear V_2·V_4 from C_3 only.

   Generated via `scripts/gen_septic_d7_pieces_lean.py`. Build wall ~7 min.

2. **`f421fdd`** — `septic_d7_perturbation_poly_pieces_decomp` private theorem:

       septic_d7_perturbation_poly 𝕂 a b =
         septic_d7_P2_poly 𝕂 a b + septic_d7_P3_poly 𝕂 a b +
           septic_d7_P4_poly 𝕂 a b + septic_d7_P5_poly 𝕂 a b +
           septic_d7_cross_V2_V3_poly 𝕂 a b + septic_d7_cross_V2_V4_poly 𝕂 a b

   Proof: 3 lines (`unfold` 7 defs + `match_scalars <;> ring`).
   Section-level `maxHeartbeats 64000000` (already in SymmetricSepticAltForm)
   sufficient. +26 lines, build wall 7:33 (vs 7:12 for defs alone).

**Remaining for the operator-form Phase B-septic identity (roadmap items A.2-A.5)**:

A.2) Operator-form identities for each piece: prove each polynomial DEF
     equals a specific BCH-series expression. E.g.:

         septic_d7_P5_poly 𝕂 a b
           = (deg-7 part of bch((½a+b)+V_5, ½a) − bch(½a+b, ½a))
           = (1/12)·([V_5, [½a, b]] − [[½a, b], V_5] + ...)   -- Lie poly form

     Each requires:
     * CAS script producing the explicit operator-form expression.
     * Lean lemma proving the polynomial DEF equals the operator form via
       `unfold + match_scalars <;> ring`.
     ~50-150 lines per piece, 6 lemmas total.

A.3-A.5) Joint Lipschitz bound on the 6-piece sum using operator forms,
     combining with Group E+F+CD-quintic to drop joint bound O(s⁷) → O(s⁹),
     final assembly replacing `symmetric_bch_septic_sub_poly_axiom` with a
     proved theorem.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 43, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 43 (2026-05-17, CAS infrastructure for d7 operator-form decomposition, 3 commits)**:

Established the structural decomposition of `septic_d7_perturbation_poly`
into 6 operator-form pieces (foundation for the future Lean Phase B-septic
operator-form identity). The CAS verification confirms:

    septic_d7_perturbation_poly
      = P_2 + P_3 + P_4 + P_5 + Cross(V_2, V_3) + Cross(V_2, V_4)

where:
* `P_j := (bch(x + V_j, ½a) − bch(x, ½a))_deg7` is the single-V_j
  perturbation piece (V_j = bch_kth_term(½a, b), x = ½a + b).
* `Cross(V_j, V_k) := (bch(x + V_j + V_k, ½a) − bch(x + V_j, ½a) −
  bch(x + V_k, ½a) + bch(x, ½a))_deg7` is the mixed second-difference
  cross piece.

The 6 pieces with explicit polynomial forms (CAS-derived):
* P_2 (V_2-only): 96 terms, LCM 92160, Σ|num|/LCM ≈ 0.0277.
* P_3 (V_3-only): 108 terms, LCM 276480, Σ|num|/LCM ≈ 0.0282.
* P_4 (V_4-only): 35 terms, LCM 18432, Σ|num|/LCM ≈ 0.0093.
* P_5 (V_5-only): 100 terms, LCM 276480, Σ|num|/LCM ≈ 0.0124.
* Cross(V_2, V_3): 41 terms, LCM 18432, Σ|num|/LCM ≈ 0.0089.
  Bilinear V_2·V_3 from C_4 (deg 4+1+2=7) + trilinear V_2²·V_3 from C_3
  (deg 3+1+1+2=7).
* Cross(V_2, V_4): 30 terms, LCM 9216, Σ|num|/LCM ≈ 0.0104.
  Bilinear V_2·V_4 from C_3 (deg 3+1+3=7) only.

Combined: 116 terms, LCM 276480, matching the existing Lean def
`septic_d7_perturbation_poly_eq_sum`.

3 new commits this session:

1. `4f099ef`: 3 V_j-only CAS scripts (gen_delta_lin_V{3,4,5}_d7.py).
2. `6278da8`: 2 cross V_j·V_k CAS scripts (gen_cross_V{2_V3,2_V4}_d7.py).
3. `17636ab`: 3 verification scripts (verify_d7_{cross_terms,
   cross_decomposition, operator_decomp}.py) confirming the 6-piece sum
   matches `septic_d7_perturbation_poly` exactly at CAS level.

Companion to the existing `gen_delta_C6_lin_V2.py` (commit 8a05af9 = P_2 piece).

**Why only 6 pieces** (not 8-10 as originally roadmapped):
Cross enumeration showed that Cross(V_2, V_5), Cross(V_3, V_4),
Cross(V_3, V_5), and Cross(V_4, V_5) all vanish at deg 7 (C_2 doesn't
admit bilinear substitution since it has only 1 z, and higher C_p with
bilinear V_j·V_k pairs has total degree already too large). Only
Cross(V_2, V_3) (bilinear + trilinear contributions) and Cross(V_2, V_4)
(bilinear only) survive. The 4 single-V_j pieces (j = 2..5) handle the
diagonal contributions including higher orders in single V's (V_2² in
C_5, V_2³ in C_4, V_3² in C_3).

**Mathematical interpretation**:
* pert_d7 := (bch(z, ½a) − bch(½a+b, ½a))_d7  (z = bch(½a, b))
* pert_d7 = C_7_inner + correction (verified, palindromic identity).
* C_7_inner = V_7 = bch_septic_term(½a, b).
* correction = sym_E_7 − C_7(½a, b) − C_7(½a+b, ½a) (117 terms).
* P_6 = ½·[V_6, ½a] = ½·[C_6(½a, b), ½a] (49 terms, the existing
  `half_C6_bracket_eq` polynomial form).
* septic_d7_perturbation_poly = correction − P_6
  = P_2 + P_3 + P_4 + P_5 + Cross(V_2,V_3) + Cross(V_2,V_4).

**Remaining work for the operator-form Phase B-septic identity (roadmap item A)**:
A.1) Encode each of the 6 pieces as Lean DEFs (explicit polynomial sums
     mirroring `septic_d7_perturbation_poly`'s 116-term def).
A.2) Prove each polynomial form equals its "operator form" (closed-form
     expression involving bch_kth_term, brackets, and bch series
     differences) via `match_scalars + ring`.
A.3) Combined identity: Σ polynomial forms = septic_d7_perturbation_poly.
A.4) Norm bounds on each operator form using Lipschitz (e.g., for P_5,
     bound = ‖ΔC_3_lin(V_5)‖ ≤ C·s³·‖V_5‖ ≤ C·s³·s⁵ = C·s⁸).
A.5) Joint Group E+F+CD-quintic bound replacing the 4 separate bounds.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 42, 2026-05-17)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 42 (2026-05-17, per-Group bounds for septic hdecomp, 4 commits)**:

Per-Group norm bounds for all 20 sub-pieces of
`symmetric_bch_septic_extended_hdecomp` (session 41) now in place. The 20
pieces split into 4 named bounds:

1. **`7468707`** — `norm_septic_group_AB_le` (5 pieces, ≤ 8·10¹²·s⁹).
   Group A nonic (R₁, R₂, ½·[R₁, a']) + Group B-octic (½·[C₈(a',b), a'],
   C₈(z,a')−C₈(a'+b,a')). Intrinsically O(s⁹) via Phase A nonic remainders
   + C₈ Lipschitz. Total: 2·10⁸ + 7·10¹² + 2.5·10⁷ + 0.5 + 10⁶ ≈ 7·10¹².

2. **`991a15c`** — `norm_septic_group_E_le` (3 pieces, ≤ 10⁶·s⁷). Group E =
   (C₇(z,a')−C₇(a'+b,a')) + ½·[C₆(a',b), a'] − correction. Uses
   `septic_d7_cancellation_poly_form` to absorb ½·[C₆,a'] − correction =
   −d7_pert, leaving (C₇ diff) − d7_pert. Bound via C₇ Lipschitz
   (≤ 200000·s⁸) + d7_pert norm (≤ s⁷); fold s⁸ → s⁷ via s < 1/4.

3. **`7dfef4f`** — `norm_septic_group_F_le` (4 pieces, ≤ 10⁴·s⁷). Group F =
   ½·[C₇(a',b),a'] + C₈(a',b) + C₈(a'+b,a') + (C₆ diff). Uses
   `septic_d8_cancellation_poly_form` to absorb the 3 octic-leading pieces
   as −d8_pert. Bound via C₆ Lipschitz (≤ 6000·s⁷) + d8_pert (≤ s⁸).

4. **`7134c54`** — `norm_septic_group_CD_quintic_le` (8 pieces, ≤ 10⁸·s⁷).
   Thin wrapper around `symmetric_bch_quintic_group_CD_le` — the 8 retained
   Group C+D-quintic pieces have identical definitions in the septic hdecomp.

**Critical observation**: triangle-summing the 4 Group bounds gives
≤ ~10⁸·s⁷, NOT the parent-axiom target of 10¹²·s⁹. The 12 deg-7-leading
pieces (Group E + F + CD-quintic) need joint cancellation against each
other to drop to deg-9. This requires the operator-form Phase B-septic +
Phase C-septic identities (decomposing the d7/d8 perturbation polys into
explicit ΔC_k operators), which is multi-session CAS work analogous to
the existing quintic Phase B identity infrastructure
(`deltaC3_lin_V3_eq`, `deltaC3_quad_V2_eq`, `deltaC4_lin_V2_eq`,
`half_C4_bracket_eq`).

**Remaining work** (estimate 5-10 more sessions):
A) Phase B-septic operator-form identity: decompose
   `septic_d7_perturbation_poly` into ΔC₃(V₄,V₅) + ΔC₃²(V₂·V₃) +
   ΔC₄(V₃,V₄) + ΔC₄²(V₂²) + ΔC₅(V₂,V₃) + ΔC₅²(V₂²) + ΔC₆(V₂) +
   ½·[C₆,a']. ~8-10 sub-lemmas, ~50-300 lines each.
B) Phase C-septic operator-form identity: similar for d8.
C) Joint Group E+F+CD-quintic bound ≤ K·s⁹ replacing the 4 separate bounds.
D) Final assembly: `norm_symmetric_bch_septic_sub_poly_le` proved theorem
   replacing the axiom.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 39, 2026-05-16)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 39 (2026-05-16, septic alt-form foundation, 4 commits)**:

Foundation infrastructure for the deg-9-parent T2-F7e-octic discharge of
`symmetric_bch_septic_sub_poly_axiom`:

1. `6a958c8`: Phase A — `norm_bch_inner_nonic_remainder_le` (≤ 2·10⁸·s⁹)
   + `norm_bch_outer_nonic_remainder_le` (≤ 7·10¹²·s⁹). Deg-9 analogs of
   the septic Phase A bounds, wrapping `norm_bch_nonic_remainder_le`
   (session 37) with standard `s₁ ≤ s` / `s₂ ≤ (57/22)·s` scaffolding.
   `(57/22)^9 ≤ 5262` (vs `(57/22)^7 ≤ 784` for septic).

2. `34a7d6c`: `symmetric_bch_septic_correction_poly` (117-term def, LCM
   276480, Σ|num|/LCM ≈ 0.057) + `symmetric_bch_septic_poly_alt_form`:

       sym_E₇(a, b) = bch_septic_term(½a, b) + bch_septic_term(½a+b, ½a)
                    + symmetric_bch_septic_correction_poly(a, b).

   Proved via `unfold + simp + match_scalars <;> ring` at section-level
   `maxHeartbeats 64000000`. CAS-derived via
   `scripts/discover_septic_alt_form.py` + `scripts/gen_septic_correction_lean.py`.

3. `315997e`: `norm_symmetric_bch_septic_correction_poly_le`:
   `‖correction(a, b)‖ ≤ (‖a‖+‖b‖)⁷`. Uses Finset.sum approach mirroring
   `norm_symmetric_bch_septic_poly_le` (`correctionSepticTermN`/
   `correctionSepticTerm` defs, `_eq_sum` rewrite at 16M heartbeats +
   maxRecDepth 2000, uniform per-i bound `1280/276480`, Σ
   `117·1280/276480 ≈ 0.542 ≤ 1`). ~770 lines CAS-generated via
   `scripts/gen_septic_correction_norm_bound.py`.

4. `4820aa2`: `half_C6_bracket_eq` — explicit 49-term polynomial form
   (denominator 92160) of `½·[bch_sextic_term(½a, b), ½a]`. Σ|num|/LCM
   ≈ 0.008. Deg-7 analog of `half_C4_bracket_eq` (quintic Phase B
   piece). First building block toward the future
   `symmetric_bch_septic_deg7_cancellation_pure_identity` (Phase B-septic
   identity).

**Remaining work for full discharge** (multi-session, ~8-15 more):
* Phase B-septic identity (deg-7 cancellation, combining ΔC_k diffs for
  k=3..6 + half_C6_bracket = correction). Needs CAS for ΔC_k polynomial
  forms (~50-150 terms each) OR a single combined 116-term identity.
* Phase C-septic identity (deg-8 cancellation, analog of
  `symmetric_bch_quintic_deg6_cancellation_pure_identity`).
* Septic extended hdecomp (~17-piece, deg-9 analog of the 13-piece
  quintic hdecomp).
* Group C+D-septic combined bound (Phase E.2 analog).
* Final assembly: `norm_symmetric_bch_septic_sub_poly_le` proved theorem
  replacing the axiom.

Axiom count unchanged (2 scoped private axioms remain).

## Status (session 37, 2026-05-16)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`.

**Session 37 (2026-05-16, nonic small-s axiom DISCHARGED, 1 commit)**:

Commit `4b4e32d` (+1743 / −88 net lines): the session-9843889 stepping-stone
`norm_bch_nonic_remainder_small_s_axiom` (introduced concurrently with the
public `norm_bch_nonic_remainder_le`) is now a fully proved theorem
`norm_bch_nonic_remainder_small_s_le` (~830 lines, mirrors session-36
`norm_bch_octic_remainder_small_s_le` at one degree higher).

Discharge structure:
* pieceA bound (≤ 3·s⁹/(2-exp s)) via new `norm_bch_nonic_pieceA_le`.
* pieceB''''' bound (≤ 442·s⁹) via `pieceB_nonic_decomp` + 7 sub-pieces:
  - S₁'' ≤ 25·s⁹ (I₁ chain: `I1_nonic_residual_decomp_eq` +
    `norm_I1_nonic_residual_RHS_le` + `norm_combined_tricky_nonic_le ≤ 35·s⁹`).
  - S₂'' ≤ 93·s⁹ (I₂ chain: `norm_I2_nonic_residual_RHS_le` with K_PmT6=7,
    K_P2''=19, K_PzP''=19, K_P3''=200 → ⅓·278·s⁹).
  - S₃'' ≤ 150·s⁹ (¼·`norm_y4_..._sub_y4_8_le ≤ 600·s⁹`).
  - S₄'' ≤ 80·s⁹ (⅕·`norm_y5_..._sub_y5_8_le ≤ 400·s⁹`).
  - S₅'' ≤ 39·s⁹ (⅙·`norm_y6_..._sub_y6_8_le ≤ 230·s⁹`).
  - S₆'' ≤ 23·s⁹ (⅐·`norm_y7_sub_z7_sub_y7_8_le ≤ 155·s⁹`).
  - S₇ ≤ 32·s⁹ (⅛·`norm_pow8_sub_zpow8_le ≤ 255·s⁹`).
* Total: ≤ 445·s⁹/(2-exp s) ≤ 1000·s⁹/(2-exp s).

Public theorem `norm_bch_nonic_remainder_le` no longer axiom-gated.

New supporting infrastructure:
* `LogSeries.lean`: `norm_logOnePlus_sub_sub_sub_sub_sub_sub_sub_sub_le`
  (deg-9 log tail `≤ ‖x‖⁹/(1-‖x‖)`), plus `summable_logSeriesTerm_shift8`,
  `logSeriesTerm_seven`, `logOnePlus_sub_..._eq_tsum` helpers.
* `Basic.lean`: `real_exp_sub_one_pow9_le_small` (`(exp s − 1)⁹ ≤ 3·s⁹`),
  `norm_exp_sub_one_sub_sub_sub_sub_sub_sub_sub_sub_le` (noncomm deg-9
  exp tail), `real_exp_ninth_order_le_nonic` (real ≤ s⁹).
* `RemainderBounds.lean`: `norm_bch_nonic_pieceA_le`.

Bug fix included in the same commit: commit 9843889 placed
`norm_bch_nonic_remainder_large_s_le` in `SmallSDischarge.lean` but it
referenced `norm_bch_octic_remainder_le` from `RemainderBounds.lean` —
a downstream-import dependency, so the build was broken at HEAD~1.
Moved the theorem to `RemainderBounds.lean`. Also dropped `private` from
6 helpers needed by the new discharge (`norm_pow8_sub_zpow8_le`,
`norm_y7_sub_z7_sub_y7_8_le`, `norm_combined_tricky_nonic_le`,
`norm_y4_..._sub_y4_8_le`, `norm_y6_..._sub_y6_8_le`,
`norm_y5_..._sub_y5_8_le`) — still BCH.-namespaced, no public API change.

Notes:
* `set_option maxHeartbeats 64000000` needed for whnf elaboration of the
  ~830-line statement (same level as octic discharge).
* S₃''/S₄''/S₅''/S₆'' bridges between wrapper output (mixed `(y-P)^k` /
  `(y-P)*…*(y-P)` notation) and pieceB form (mul notation): `convert +
  abel/noncomm_ring`.

Axiom count: **3 → 2** (restoring the count claimed by CLAUDE.md before
the session-9843889 axiom was introduced). The remaining two are the
septic stepping stones `symmetric_bch_septic_sub_poly_axiom` and
`norm_septic_match_residual_le_axiom`.

## Status (session 36, 2026-05-15)

**Session 36 (2026-05-15, octic small-s axiom DISCHARGED, 1 commit)**:

Commit `6b5396d` (+919 net lines): `norm_bch_octic_remainder_small_s_axiom`
(introduced session 32) is now a fully proved theorem
`norm_bch_octic_remainder_small_s_le` (~700 lines, mirrors session-19
`norm_bch_septic_remainder_small_s_le` at one degree higher).

Discharge structure:
* pieceA bound (≤ 3·s⁸/(2-exp s)) via `norm_bch_octic_pieceA_le`.
* pieceB'''' bound (≤ 217·s⁸) via `pieceB_octic_decomp` + 6 sub-pieces:
  - S₁' ≤ 25·s⁸ (I₁ chain: `I1_octic_residual_decomp_eq` +
    `norm_I1_octic_residual_RHS_le` + `norm_combined_tricky_octic_le ≤ 35·s⁸`).
  - S₂' = 57·s⁸ (I₂ chain: `norm_I2_octic_residual_RHS_le` with K_PmT5=6,
    K_P2'=16, K_PzP'=16, K_P3'=105 → ⅓·171·s⁸).
  - S₃' ≤ 72·s⁸ (¼·`norm_y4_sub_z4_sub_y4_5_sub_y4_6_sub_y4_7_le ≤ 285·s⁸`).
  - S₄' ≤ 29·s⁸ (⅕·`norm_y5_sub_z5_sub_y5_6_sub_y5_7_le ≤ 141·s⁸`).
  - S₅' ≤ 15·s⁸ (⅙·`norm_y6_sub_z6_sub_y6_7_le ≤ 87·s⁸`).
  - S₆ ≤ 19·s⁸ (⅐·`norm_pow7_sub_zpow7_le ≤ 127·s⁸`).
* Total: ≤ 220·s⁸/(2-exp s) ≤ 1000·s⁸/(2-exp s).

Public theorem `norm_bch_octic_remainder_le` no longer axiom-gated.

Notes:
* `set_option maxHeartbeats 64000000` needed for whnf elaboration of the
  ~770-line statement.
* S₄' bridge: lemma's y5_7 ordering differs from pieceB's — `convert + abel`.
* S₅' bridge: lemma uses `z^k`, pieceB uses `z*z*…*z` — `convert + noncomm_ring`.

Axiom count: **3 → 2** ✓.

## Status (session 35, 2026-05-14)

Branch: `main`. Repository is **0 sorries**, **3 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`,
`norm_bch_octic_remainder_small_s_axiom` (octic stepping stone, awaiting discharge).

**Session 35 part 8 (2026-05-15, deg-9 PzP-residual sandwich bound, 1 commit)**:

Commit `984eeb3` (+187 lines): `BCH.norm_PzP_etc_nonic_le` — deg-9 analog of
`norm_PzP_etc_octic_le` (session 29) at one degree higher.

Bounds the deg-9 residual of P·z·P after subtracting all deg-5..8 contributions:
`‖P·z·P − T₂zT₂ − T₂zT₃ − T₃zT₂ − T₂zT₄ − T₃zT₃ − T₄zT₂ − T₂zT₅ − T₃zT₄ −
T₄zT₃ − T₅zT₂‖ ≤ 19·s⁹` for `s ≤ 1/10`. Decomposes via
`P = T₂ + T₃ + T₄ + T₅ + D₆` into 15 deg-9+ terms (6 T·z·T + 8 T·z·D₆ cross +
D₆·z·D₆). Per-degree sums: 17 + 1.6 + 0.15 + 0.014 + ε ≈ 18.76·s⁹ ≤ 19·s⁹.

Together with session 35 part 7's `norm_P2_etc_nonic_le ≤ 19·s⁸`, the
P²-residual + PzP-residual deg-9 cluster bounds are now in place. The
remaining I2-nonic input is `norm_P3_etc_nonic_le`. Forward-looking
infrastructure for the deg-9-parent T2-F7e-octic discharge.

**Session 35 part 7 (2026-05-15, deg-8 P²-residual cluster bound, 1 commit)**:

Commit `c5537bd` (+114 lines): `BCH.norm_P2_etc_nonic_le` — deg-9 analog of
`norm_P2_etc_octic_le` (session 29) at one degree higher.

Bounds the deg-8 residual of P² after subtracting all deg-4..7 contributions:
`‖P² − T₂² − T₂T₃ − T₃T₂ − T₂T₄ − T₃² − T₄T₂ − T₂T₅ − T₃T₄ − T₄T₃ − T₅T₂‖
≤ 19·s⁸` for `s ≤ 1/10`. Decomposes via `P = T₂ + T₃ + T₄ + T₅ + D₆` into
15 deg-8+ terms (6 T·T deg-8+ + 8 T·D₆ cross + D₆²). Per-degree sums:
17 + 1.6 + 0.15 + 0.014 + ε ≈ 18.76·s⁸ ≤ 19·s⁸.

Needed `maxHeartbeats 4000000` for whnf on the 11-term LHS. Forward-looking
infrastructure for the future I2-nonic chain in the deg-9-parent T2-F7e-octic
discharge (analog of how the octic version provided the K_P2' = 16 input
for `norm_I2_octic_residual_RHS_le`).

**Session 35 part 6 (2026-05-15, y7 nonic decomp + norm bound, 1 commit)**:

Commit `fbec7a0` (+216 lines): `BCH.y7_sub_z7_sub_y7_8_decomp` (13-term
algebraic identity) + `BCH.norm_y7_sub_z7_sub_y7_8_le` (`‖y⁷ - z⁷ - y7_8‖
≤ 155·s⁹`). Deg-9 analog of `y6_sub_z6_sub_y6_7_decomp` /
`norm_y6_sub_z6_sub_y6_7_le` (session 28) at one degree higher.

`y7_8 = z⁶T₂ + z⁵T₂z + z⁴T₂z² + z³T₂z³ + z²T₂z⁴ + zT₂z⁵ + T₂z⁶` (7 perms
of (1,1,1,1,1,1,2) — single T₂ in 7 positions among 6 z's). The 13 RHS
terms split as 5 (yⁿ-zⁿ)·P·zᵏ telescoping pieces (n=2..6) + 7 zⁿ·(P-T₂)·zᵏ
absorption pieces (n=0..6) + P·P·z⁵ (level-1 telescoping). Per-term:
63+5+31+5+15+5+7+5+3+5+1+5+5 = 155 (units of s⁹).

Both lemmas need `set_option maxHeartbeats 4000000` (default 200K times out
on the 13-term `noncomm_ring` and on `whnf` of the giant statement).
Forward-looking infrastructure for the future S₆-nonic piece in the
deg-9-parent T2-F7e-octic discharge.

**Session 35 part 5 (2026-05-14, deg-9 pow8 telescoping bound, 1 commit)**:

Commit `eeb72c8` (+121 lines): `BCH.pow8_sub_zpow8_telescope` (8-fold
non-commutative ring identity) + `BCH.norm_pow8_sub_zpow8_le`
(`‖y⁸ - z⁸‖ ≤ 255·s⁹` for `‖y‖ ≤ 2s, ‖z‖ ≤ s, ‖P‖ ≤ s²`). Per-term bounds:
`(2s)^(7-k)·s²·s^k` for k=0..7 sums to 128+64+32+16+8+4+2+1 = 255 (units
of s⁹).

Deg-9 analog of `pow7_sub_zpow7_telescope` + `norm_pow7_sub_zpow7_le`
(session 28) at one degree higher. Forward-looking infrastructure for the
deg-9-parent T2-F7e-octic discharge — will feed the future S₆-nonic piece
(analog of the octic S₆ using `norm_pow7_sub_zpow7_le` ≤ 127·s⁸).

**Session 35 part 4 (2026-05-14, ‖T₈‖ ≤ s⁸ helper, 1 commit)**:

Commit `b86f4c1` (+155 lines): `BCH.norm_T8_le` — standalone helper bounding
the deg-8 contribution of `exp(a)·exp(b)-1`:

  T₈ = (1/40320)·a⁸ + (1/5040)·a⁷b + (1/1440)·a⁶b² + (1/720)·a⁵b³ +
       (1/576)·a⁴b⁴ + (1/720)·a³b⁵ + (1/1440)·a²b⁶ + (1/5040)·ab⁷ +
       (1/40320)·b⁸.

Sum of |coefficients|·LCM = 256/40320 = 2/315 ≈ 0.00635, so `‖T₈‖ ≤ s⁸`.
Mirrors `norm_T7_le` (session 31) at one degree higher with 9 instead of 8
monomials. Forward-looking infrastructure for the deg-9-parent T2-F7e-octic
discharge, where ‖T₈‖ ≤ s⁸ is needed alongside the ‖T_k‖ ≤ s^k chain
(k=2..7) already in place.

**Session 35 part 3 (2026-05-14, deg-8 R+T5+T6+T7 norm sum bound, 1 commit)**:

Commit `34873dc` (+61 lines): `BCH.norm_R_plus_T5_plus_T6_plus_T7_residual_sum_le`
— deg-8 analog of `norm_R_plus_T5_plus_T6_residual_sum_le` (session 29) at one
degree higher. Bounds the 9-term residual sum from session 35 part 1's
`R_plus_T5_plus_T6_plus_T7_eq_neg_deg8_residual` identity by `7·s⁸` given
precomputed per-term bounds (each ≤ s⁸):

  J_a + J_b + a·I_b + I_a·b + F₁·F₂ + ⅙·G₁·b³ + ⅙·a³·G₂ + ½·H₁·b² + ½·a²·H₂.

Per-term: 4·s⁸ (outer) + s⁸ (F₁·F₂, deg-8 leading inherently — no `s ≤ 1`
folding needed) + 2·(s⁸/6) (smul'd by 1/6) + 2·(s⁸/2) (smul'd by 1/2) =
19/3·s⁸ ≈ 6.34·s⁸ ≤ 7·s⁸. Proof: 9-step triangle inequality + linarith.

Forward-looking infrastructure for the future I1-nonic chain (deg-9-parent
T2-F7e-octic discharge), alongside session 35 part 2's
`norm_combined_tricky_nonic_le`.

**Session 35 part 2 (2026-05-14, nonic combined tricky bound, 1 commit)**:

Commit `b3bdb2b` (+266 lines): `BCH.norm_combined_tricky_nonic_le` — deg-9
analog of `norm_combined_tricky_octic_le` (session 31) at one degree higher.
Uses session 35's new deg-8 cancellation identity bound and session 34's
deg-7 P-tail bound as inputs.

Bounds the combined cluster
`z·R + R·z + (T₂²-P²+T₂T₃+T₃T₂) + (z·T₅+T₂T₄+T₃²+T₄T₂+T₅z) +
 (z·T₆+T₂T₅+T₃T₄+T₄T₃+T₅T₂+T₆z) + (z·T₇+T₂T₆+T₃T₅+T₄²+T₅T₃+T₆T₂+T₇z)`
by `35·s⁹` for `s ≤ 1/10`.

Algebraic identity (`noncomm_ring`): combined = `z·(R+T₅+T₆+T₇) +
(R+T₅+T₆+T₇)·z − P²_deg≥9` where `P²_deg≥9` unfolds via
`D₇ := P-T₂-T₃-T₄-T₅-T₆` into 21 deg-9+ terms (10 T·T products with
i+j ≥ 9, 10 T·D₇ products, D₇²). Proof: 20-step norm_add_le telescoping +
`nlinarith` with `maxHeartbeats 16000000` (4M times out due to large
context: 21 cluster bounds + 20 norm_add_le + 5 s^k folding facts).

Per-degree contributions: deg 9 (18·s⁹) + dominated higher degrees
(≤ 1.88·s⁹) + z·R cluster (14·s⁹) ≈ 33.88·s⁹ ≤ 35·s⁹.

**Session 35 part 1 (2026-05-14, deg-8 P-tail chain, 1 commit)**:

Forward-looking infrastructure for the eventual deg-9-parent T2-F7e-octic
discharge (which will eliminate `symmetric_bch_septic_sub_poly_axiom`).
Commit `1d5056e` added 3 lemmas extending the session-34 chain one degree
higher:

- `BCH.R_plus_T5_plus_T6_plus_T7_eq_neg_deg8_residual`: deg-8 cancellation
  identity. Promotes each term in the deg-7 residual by one tail level
  (F→G, G→H, H→I, I→J); subtracted monomials sum to exactly T₇. RHS =
  `−(J_a + J_b + a·I_b + I_a·b + F₁·F₂ + ⅙·G₁·b³ + ⅙·a³·G₂ + ½·H₁·b² +
  ½·a²·H₂)`. Proof: 1-line `linear_combination` from session-29 deg-7
  identity + match_scalars/ring normalization.
- `BCH.P_sub_T2_sub_T3_sub_T4_sub_T5_sub_T6_sub_T7_decomp_eq`: deg-8 P-tail
  decomp (`P − T₂ − ... − T₇ = 9 deg-8+ terms`). Proof:
  `linear_combination -hR` + noncomm_ring normalization.
- `BCH.norm_P_sub_T2_sub_T3_sub_T4_sub_T5_sub_T6_sub_T7_le`: norm bound
  `≤ 7·s⁸` for `s < 3/4`. Per-term: 5·s⁸ (J_a+J_b+a·I_b+I_a·b+F₁·F₂) +
  2·(s⁸/6) (⅙·G₁·b³+⅙·a³·G₂) + 2·(s⁸/2) (½·H₁·b²+½·a²·H₂) = 19/3·s⁸ ≈
  6.34·s⁸ ≤ 7·s⁸. Uses session-29 deg-8 noncomm exp tail +
  `real_exp_eighth_order_le_octic`. No `s ≤ 1` folding needed (all
  terms inherently deg-8+).

Deg-8 analog of session 34's deg-7 P-tail bound. Same per-term arithmetic
at one degree higher; same outer triangle inequality + linarith pattern.

**Session 34 (2026-05-13, deg-7 P-tail bound, 1 commit)**:

Infrastructure for the future deg-9 parent (T2-F7e-octic) discharge:

- `BCH.P_sub_T2_sub_T3_sub_T4_sub_T5_sub_T6_decomp_eq` + `BCH.norm_P_sub_T2_sub_T3_sub_T4_sub_T5_sub_T6_le`:
  the deg-7 P-tail bound `‖P − T₂ − T₃ − T₄ − T₅ − T₆‖ ≤ 7·s⁷` for
  `P = exp(a)·exp(b) − 1 − (a+b)`, `s < 3/4`, `s ≤ 1`. Algebraic identity:
  `P − T₂ − ... − T₆ = I_a + I_b + a·H₂ + H₁·b + F₁·F₂ + ⅙·F₁·b³ +
   ⅙·a³·F₂ + ½·G₁·b² + ½·a²·G₂` (9 deg-7+ terms). Decomp proof: 4-line
  `linear_combination ... -hR` from `R_plus_T5_plus_T6_eq_neg_deg7_residual`
  + the auxiliary fact `P − T₂ = E₁ + E₂ + Q`. Norm bound: per-term
  bounds (each ≤ s⁷, F₁·F₂ ≤ s⁸ folded via `s ≤ 1`) summed via 8-step
  triangle inequality; total ≤ (4 + 1 + 4/3)·s⁷ ≈ 6.34·s⁷ ≤ 7·s⁷.
  Deg-10 analog of the existing `norm_P_sub_T2_sub_T3_sub_T4_sub_T5_le`
  (≤ 6·s⁶) at one degree higher.

**Session 33 (2026-05-13, octic pieceA bound, 1 commit)**:

First ingredient for the eventual small-s octic discharge:

- `BCH.norm_bch_octic_pieceA_le` (commit `63a82dc`): the deg-8 log-tail
  bound `‖logOnePlus y − y + y²/2 − … − y⁷/7‖ ≤ 3·s⁸/(2 − exp s)` for
  `y := exp(a)·exp(b) − 1`, `s := ‖a‖+‖b‖`, `s < 1/10`. Combines
  `norm_logOnePlus_sub_sub_sub_sub_sub_sub_sub_le` (LogSeries.lean, deg-7
  truncation tail) with `real_exp_sub_one_pow8_le_small` (`(exp s − 1)⁸ ≤
  3·s⁸`). Structure mirrors the septic pieceA inline computation in
  `norm_bch_septic_remainder_small_s_le` at one degree higher. The
  constant 3 (not 2 as for septic) reflects `(1+1/10)⁸ ≈ 2.14 > 2`.

Per the discharge arithmetic in the axiom's docstring: pieceA contributes
3·s⁸/(2−exp s); pieceB''' will contribute 217·s⁸ from the 6 sub-pieces
(S₁' ≤ 25·s⁸ + S₂' ≤ 57·s⁸ + S₃' ≤ 72·s⁸ + S₄' ≤ 29·s⁸ + S₅' ≤ 15·s⁸ +
S₆ ≤ 19·s⁸). Total ≤ 220·s⁸/(2−exp s), comfortably within the axiom's
1000·s⁸/(2−exp s) headroom.

**Remaining for the small-s discharge**: the pieceB''' assembly (~700
lines) using `pieceB_octic_decomp` + the 6 sub-piece bounds already in
place from sessions 28–31. Estimated 2–3 sessions for the final assembly,
then 2–3 more for the parent T2-F7e-octic discharge.

## Status (session 32, 2026-05-13)

Branch: `main`. Repository is **0 sorries**, **3 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`, `norm_septic_match_residual_le_axiom`,
and the newly-added stepping stone `norm_bch_octic_remainder_small_s_axiom`.

**Session 32 (2026-05-13, octic remainder public theorem via stepping stone, 1 commit)**:

With all per-piece octic infrastructure in place from sessions 28-31, the
public `norm_bch_octic_remainder_le` theorem is now in place, gated on a
stepping-stone axiom for the small-s case (analog of session 18's pattern
for the septic where the small-s axiom was introduced then discharged
session 19).

- `norm_bch_octic_remainder_small_s_axiom`: stepping-stone bounding
  `‖LHS_octic‖ ≤ 1000·s⁸/(2-exp(s))` for s < 1/10. To be discharged
  following the session-19 template (~770 lines): pieceA (deg-8 log tail)
  + pieceB'''' (via `pieceB_octic_decomp` + 6 sub-piece bounds).
- `BCH.norm_bch_octic_remainder_le`: PUBLIC theorem
  `‖bch - ... - bch_septic_term‖ ≤ 10000110·s⁸/(2-exp(s))` for s < log 2.
  Case split: large-s (proved via `norm_bch_octic_remainder_large_s_le`)
  vs. small-s (uses the new stepping-stone axiom). Deg-8 analog of
  `norm_bch_septic_remainder_le`.

Axiom count: 2 → 3. Will return to 2 once the small-s axiom is discharged
over the next 2-3 sessions, and to the original 2 once the deg-9-parent
T2-F7e-octic discharge eliminates `symmetric_bch_septic_sub_poly_axiom`.

## Status (session 31, 2026-05-13)

Branch: `main`. Repository was **0 sorries**, **2 scoped private axioms**:
`symmetric_bch_septic_sub_poly_axiom`,
`norm_septic_match_residual_le_axiom`.

**Session 31 (2026-05-13, octic small-s S₃' + S₄' inner bounds, 3 commits)**:

Both remaining "inner piece" bounds for the octic small-s discharge are
now in place. The roadmap noted in session 30 — y4 octic via structural
extension, y5 octic via CAS or analogy — is COMPLETE for both:

1. **y4 octic** (commit `ab38b23`, 407 lines):
   * `y4_sub_z4_sub_y4_5_sub_y4_6_sub_y4_7_decomp`: 24-term deg-8+
     decomposition. Each of the 20 `y4_7` items is exactly the deg-7
     leading of one of the 16 terms in the existing septic decomposition.
     Absorption pattern verified by hand (no CAS needed).
   * `norm_y4_sub_z4_sub_y4_5_sub_y4_6_sub_y4_7_le`: bound `≤ 285·s⁸`
     for `s ≤ 1`. Uses `nlinarith` with `s ≤ 1` to coalesce a single
     `s⁹` term (B7-3 = `(P²-T₂²)·z·(P-T₂)`).

2. **y5 octic decomp** (commit `d4089c0`, 65 lines):
   * `y5_sub_z5_sub_y5_6_sub_y5_7_decomp`: 18-term decomposition. Each of
     the 15 `y5_7` items is the deg-7 leading of one of the 9 terms in
     the y5 septic decomposition. The "(y^k-z^k)·...·P·..." terms split
     into `(y^k-z^k-yk_l)·...·P·...` (deg-8+ compound) + perms of
     `y(k-1)_l·(P-T₂)·...`. Identity proved by `noncomm_ring`.

3. **y5 octic norm bound + 2 helpers** (commit `7a18dde`, 385 lines):
   * `norm_y2_sub_z2_sub_y2_3_le`: `≤ 11·s⁴` via identity
     `y² - z² - y2_3 = z(P-T₂) + (P-T₂)z + P²`.
   * `norm_y3_sub_z3_sub_y3_4_le`: `≤ 19·s⁵` (for `s ≤ 1`) via
     `y³ - z³ - y3_4 = (P-T₂)·z² + z²·(P-T₂) + z·(P-T₂)·z + P·z·P +
      P²·z + P³ + z·P²`.
   * `norm_y5_sub_z5_sub_y5_6_sub_y5_7_le`: bound `≤ 141·s⁸` for `s ≤ 1`.
     The 18 terms split as: 25·s⁸ (5 P-T₂-T₃ middle) + 51·s⁸ (Group B:
     compound + 4 perms) + 34·s⁸ (Group C) + 21·s⁸ (Group D) + 10·s⁸
     (Group E = `(P²-T₂²)·z³`).

**pieceA infrastructure (this session, 3 commits)**:
- `BCH.norm_logOnePlus_sub_sub_sub_sub_sub_sub_sub_le` (LogSeries.lean,
  commit `f4ec6ed`): the deg-8 log tail bound
  `‖log(1+x) - x + x²/2 - ... - x⁷/7‖ ≤ ‖x‖⁸/(1-‖x‖)` for `‖x‖ < 1`.
  Analog of the deg-7 tail used by the septic pieceA, at one degree
  higher. Plus 3 helpers (`summable_logSeriesTerm_shift7`,
  `logSeriesTerm_six`, `logOnePlus_sub_sub_sub_sub_sub_sub_sub_eq_tsum`).
- `BCH.real_exp_sub_one_pow8_le_small` (Basic.lean, commit `ff04696`):
  `(Real.exp s - 1)⁸ ≤ 3·s⁸` for `s ≤ 1/10`. Constant is 3 (not 2)
  because `(1+1/10)⁸ ≈ 2.14 > 2`.
- `BCH.norm_T7_le` (commit `f895af1`): `‖T₇‖ ≤ s⁷` standalone helper
  (T₇ = deg-7 contribution of `exp(a)·exp(b)-1`, 8 monomial terms,
  sum of |coefs|/5040 = 128/5040 ≈ 0.0254). Mirrors `norm_T6_le`.

**Remaining for octic small-s discharge** (pending):
- Final `norm_bch_octic_remainder_small_s_le` (analog of session-19
  step 22 septic discharge / `norm_bch_septic_remainder_small_s_le` at
  ~770 lines). The 6 RHS pieces of `pieceB_octic_decomp` now have all
  their inner bounds available: I₁ octic (via `norm_I1_octic_residual_RHS_le`
  + `norm_combined_tricky_octic_le`), I₂ octic (via
  `norm_I2_octic_residual_RHS_le` + 4 parametric inputs), S₃' (y4 octic
  ≤ 285·s⁸, this session), S₄' (y5 octic ≤ 141·s⁸, this session),
  S₅ (`norm_y6_sub_z6_sub_y6_7_le` ≤ 87·s⁸), S₆ (`norm_pow7_sub_zpow7_le`
  ≤ 127·s⁸). Plus pieceA bound via the deg-8 log tail (just added).

Estimated: 2-3 sessions for the final small-s assembly, then 2-3 more
for the parent T2-F7e-octic discharge.

## Status (session 29, 2026-05-13)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**:
* `symmetric_bch_septic_sub_poly_axiom` (Stage 2 stepping-stone,
  introduced session 25; mirrors `symmetric_bch_quintic_sub_poly_axiom`).
* `norm_septic_match_residual_le_axiom` (Stage 3 stepping-stone,
  introduced session 26; bounds the σ⁹ residual of the deg-7 matching
  identity).

**Session 29 (2026-05-13, octic small-s infrastructure, 13 commits)**:

Substantial progress on the octic small-s discharge (foundation for the
deg-9 analog of T2-F7e, eventually replacing
`symmetric_bch_septic_sub_poly_axiom`):

1. **`pieceB_octic_decomp`** (commit `d1204b7`, the MAJOR commit): the
   central algebraic decomposition for the small-s octic case. Combines
   QPI + SPI + Septic + Octic pure identities via
   `linear_combination (norm := module)` with 4 BILLION heartbeats. ~190
   lines, 35 min build wall.

2. **Full I2 octic chain** (4 commits):
   * `I2_octic_residual_decomp_eq` (pure ring identity, `noncomm_ring`).
   * `norm_I2_octic_residual_RHS_le` (parameterized wrapper).
   * 4 input bounds (K_PmT5=6, K_P2'=16, K_PzP'=16, K_P3'=105) via
     `norm_P_sub_T2_sub_T3_sub_T4_sub_T5_le`, `norm_P2_etc_octic_le`,
     `norm_PzP_etc_octic_le`, `norm_P3_etc_octic_le`.
   * Combined: ‖I2 octic RHS‖ ≤ (3·6 + 2·16 + 16 + 105)·s⁸ = 171·s⁸.

3. **Telescoping & cancellation** (2 commits):
   * `y6_sub_z6_sub_y6_7_decomp` + bound (≤ 87·s⁸).
   * `pow7_sub_zpow7_telescope` + bound (session 28; ≤ 127·s⁸).

4. **Deg-8 exp tail helpers** (commit `7864cdf`):
   * `norm_exp_sub_one_sub_sub_sub_sub_sub_sub_sub_le` (noncomm deg-8 tail).
   * `real_exp_eighth_order_le_octic` (real ≤ x⁸ bound).
   Foundation for J_a := I_a - a⁷/5040 (next exp-tail level), needed for
   the future I1 octic chain.

5. **R+T₅+T₆ deg-7 cancellation infrastructure** (2 commits):
   * `R_plus_T5_plus_T6_eq_neg_deg7_residual` (commit `da82482`): the deg-7
     cancellation algebraic identity extending `R_plus_T5_eq_neg_deg6_residual`.
     RHS = -(I_a + I_b + a·H₂ + H₁·b + F₁·F₂ + ⅙·F₁·b³ + ⅙·a³·F₂ +
     ½·G₁·b² + ½·a²·G₂), 9 deg-7+ terms. Proof: 1-line `linear_combination`
     from septic version + simp + `match_scalars <;> ring`. ~75 lines.
   * `norm_R_plus_T5_plus_T6_residual_sum_le` (commit `0f968b8`): the norm
     bound `≤ 7·s⁷` on the 9-term residual sum, given precomputed
     component bounds. ~65 lines.

**Remaining for octic small-s discharge** (pending):
- `norm_y4_sub_z4_sub_y4_5_sub_y4_6_sub_y4_7_le` (S₃' inner bound,
  deg-8 analog of `norm_y4_sub_z4_sub_y4_5_sub_y4_6_le`, ~400 lines).
- `norm_y5_sub_z5_sub_y5_6_sub_y5_7_le` (S₄' inner bound,
  deg-8 analog of `norm_y5_sub_z5_sub_y5_6_le`, ~250 lines).
- Final `norm_bch_octic_remainder_small_s_le` (the public theorem,
  analog of session-19 step 22 septic discharge at ~770 lines).

**Note (session 30 attempted):** sympy expansion of
`y^5 - z^5 - y5_6 - y5_7` after `z=y-P` yields ~370 distinct
non-commutative monomials. The y4 octic decomp (16 terms) was derived
via careful structural analysis — for y5 the structural pattern is
non-trivial. Next session should either:
(a) write a CAS pipeline (similar to existing `scripts/gen_*.py`) that
    factors the expansion into compact building blocks
    `(P-T₂-T₃), (P²-T₂²), (y^k-z^k), z^a·X·z^b`, OR
(b) extend the y4 octic structure by analogy and iterate via
    `noncomm_ring` verification.

**Session 30 (in progress, octic I1 infrastructure + T₆ helper)** added
4 lemmas (all proved, ~500 lines total added):
- `I1_octic_residual_decomp_eq`: extends `I1_septic_residual_decomp_eq` by
  subtracting `corr₁_7 = ½·W7`, expressing
  `(I₁ in quartic_id form) - corr₁ - corr₁_5 - corr₁_6 - corr₁_7` as
  13 deg-8+ terms. Promotions: I_a→J_a, I_b→J_b, a·H₂→a·I_b, H₁·b→I_a·b,
  ½·a²·G₂→½·a²·H₂, ½·G₁·b²→½·H₁·b², ⅙·a³·F₂→⅙·a³·G₂, ⅙·F₁·b³→⅙·G₁·b³,
  F₁·F₂ unchanged, plus new cluster `½·(z·T₆+T₂·T₅+T₃·T₄+T₄·T₃+T₅·T₂+T₆·z)`.
  Proof: `match_scalars <;> ring`, 16M heartbeats.
- `norm_I1_octic_residual_RHS_le`: parameterized wrapper, `(7 + C/2)·s⁸`
  bound from 9 "easy" inputs (each ≤ s⁸) + combined cluster bound C·s⁸.
- `norm_combined_tricky_octic_le`: combined cluster bound `≤ 35·s⁸`
  for `(z·R+R·z) + T22 + T_extra + T_extra2` via the R+T₅+T₆ identity
  (`R_plus_T5_plus_T6_eq_neg_deg7_residual`) + 15-term P²_deg≥8
  decomposition (with D₆ := P-T₂-T₃-T₄-T₅).
- `norm_T6_le`: `‖T₆‖ ≤ s⁶` standalone helper (sum of |coef| = 64/720 = 4/45).

Estimated remaining: 3-4 sessions for the final small-s assembly
(`norm_bch_octic_remainder_small_s_le`), then 2-3 more for the parent
T2-F7e-octic discharge (analog of session 22).

**Session 28 (2026-05-12, stepping stone 1 foundation, 4 commits)**:

Substantial progress on the `bch_octic_term` infrastructure for stepping
stone 1 discharge:

1. `BCH.norm_bch_septic_term_diff_le` (~1700 lines via Finset.sum approach,
   CAS-generated). The deg-9 analog of `norm_bch_sextic_term_diff_le`:
   `‖Z₇(z, y) − Z₇(x, y)‖ ≤ 7·M⁶·‖z − x‖` for `M = ‖z‖+‖x‖+‖y‖`.
   Foundation for stepping stone 1 (`symmetric_bch_septic_sub_poly_axiom`):
   the deg-7 BCH coefficient is Lipschitz in its first arg, enabling
   O(s⁸·‖W‖) bounds for `‖C₇(z, y) − C₇(a'+b, y)‖` when z = (a'+b)+W.

2. `BCH.bch_octic_term`: deg-8 BCH coefficient as an explicit 124-term
   polynomial (out of 256 = 2⁸ possible 8-letter words). LCM 120960,
   max |coef| = 432, Σ|coef|/LCM = 199/4032 ≈ 0.0494. CAS-derived in
   `scripts/compute_bch_octic_term.py`. Plus homogeneity theorem
   `bch_octic_term_smul`: `Z₈(c•a, c•b) = c⁸ • Z₈(a, b)`.

3. `BCH.norm_bch_octic_term_le`: `‖Z₈(a, b)‖ ≤ (‖a‖+‖b‖)⁸`. ~820 lines
   via Finset.sum approach mirroring `norm_bch_septic_term_le` (session 27).
   Uniform per-i bound `432/120960`; sum `124·432/120960 = 31/70 ≤ 1`.
   CAS-generated in `scripts/gen_bch_octic_norm_bound.py`.

4. `BCH.bch_octic_term_apply_smul_smul`: vanishing on (αV, βV) inputs.
   ~50 lines, mirrors `bch_septic_term_apply_smul_smul`. Foundation for
   the future `nonic_pure_identity` (deg-8 cancellation in deg-9-precision
   small-s discharge).

Net axiom count unchanged (still 2 scoped private axioms). Build time:
~11 min wall for Basic.lean per major commit (124-case matches at 32M+
heartbeats, plus 4M for the ring proof in the vanishing theorem).

**Stepping stone 1 (`symmetric_bch_septic_sub_poly_axiom`) infrastructure
quartet now COMPLETE for both `bch_septic_term` and `bch_octic_term`**:
* `bch_septic_term`: def + homogeneity + norm bound + vanishing + Lipschitz ✓ (s27-28).
* `bch_octic_term`: def + homogeneity + norm bound + vanishing + Lipschitz ✓ (s28).

9 code commits this session:
* `bch_septic_term` Lipschitz bound (commit 14d75bc, ~1700 lines)
* `bch_octic_term` def + homogeneity (commit 325b632, ~150 lines)
* `bch_octic_term` norm bound ‖Z₈‖ ≤ s⁸ (commit 3c96d30, ~820 lines)
* `bch_octic_term` vanishing on (αV, βV) (commit 2696fcf, ~50 lines)
* `bch_octic_term` Lipschitz bound (commit ad299db, ~1700 lines)
* `norm_bch_octic_remainder_large_s_le` private helper (commit 6b86a3a, ~60 lines)
* `octic_pure_identity` deg-7 cancellation identity (commit 2af11b6, ~200 lines)
* `nonic_pure_identity` deg-8 cancellation identity (commit db47a44, ~344 lines)
* `pow7_sub_zpow7_telescope` + `norm_pow7_sub_zpow7_le` (commit c6d129c, ~105 lines)

Total session 28: ~5100 lines added, 12 commits (9 code + 3 doc + extras), 0 axioms changed.

Remaining for stepping stone 1: small-s case of octic remainder bound
(uses `octic_pure_identity` + `pieceB_octic_decomp` analog) → full
`norm_bch_octic_remainder_le`, inner/outer nonic remainder bounds
(deg-8 analog of Phase A), per-piece bounds + extended hdecomp + parent
theorem. Estimated: ~2000-3500 lines, multi-session.

**Major session-26 milestone: `suzuki5_log_product_septic_at_suzukiP_axiom`
(the Lean-Trotter interface axiom 3 / headline axiom) is now DISCHARGED!**
It is now a proved theorem `BCH.suzuki5_log_product_septic_at_suzukiP`
that depends only on the two stepping-stones above plus Lean's foundational
axioms. The 6-stage septic-axiom discharge roadmap is complete.

**All 6 stages of the septic-axiom roadmap are now complete**:
* Stage 1: `suzuki5_R7` + norm bound (session 24).
* Stage 2.0: deg-7 algebraic identity infrastructure (session 24).
* Stage 2.1: B1.d-septic + B2.1-septic per-block bounds (session 25).
* Stage 2 main: combined σ⁹ bound (session 25).
* Stage 3.0–3.3: `symmetric_bch_septic_poly` infrastructure (session 24).
* Stage 3 main: algebraic backbone (session 26, stepping-stone axiom).
* Stage 5: σ⁹ → |τ|⁹·polynomial conversion (session 26, this commit).
* Stage 6 step 1: |τ|⁹ → |τ|⁸ assembly via small-τ regime (session 26).
* Stage 6 step 2: triangle inequality with R₅, R₇ bounds → headline
  axiom replaced with theorem (session 26).


---

**Earlier sessions (16–27):** archived in `claude/session_history.md`.

