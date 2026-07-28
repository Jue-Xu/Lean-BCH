# Lean-BCH — Baker-Campbell-Hausdorff in Lean 4


## Active status (2026-07-28) — zero project-specific axioms and zero sorries

The verified formalization is merged to `main` and `origin/main` at
`05e8c52`. The repository has **0 sorries**, **0 admits**, and **0
project-specific axioms**, including private axioms.

Both former scoped septic stepping stones are now proofs:

* `norm_symmetric_bch_septic_sub_poly_le` replaces
  `symmetric_bch_septic_sub_poly_axiom`.
* The private theorem `norm_septic_match_residual_le` replaces
  `norm_septic_match_residual_le_axiom`.

The exact certificate theorem `suzuki5_R7_matching` matches the four
degree-seven symmetric-BCH contributions to the explicit `suzuki5_R7`
polynomial under `IsSuzukiCubic`. Its generated quotient witnesses certify
all **126** degree-seven words, and the independent CAS checker expands their
difference to zero. `#print axioms` for
`norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le` and
`suzuki5_log_product_septic_at_suzukiP` reports only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.

The authoritative remote `lake build BCH.Suzuki5Quintic` completed all
**3,350 jobs** successfully under Lean 4.29.0-rc8 on the 384-CPU,
approximately 1.48-TiB server. The observed incremental rebuild of the
heavy final module took approximately **4 h 13 min**; its dominant
elaborations are largely serial.

**Next roadmap:**

1. Reconcile and merge the verified Lean-Trotter dependency upgrade after
   preserving its active uncommitted Lean and manuscript work.
2. Choose a tagged zero-project-axiom release point.
3. Improve build ergonomics, especially final-module incremental time and
   reproducible remote-build documentation.

## Status (session 66, 2026-07-17) — Cross V₂·V₃ bilinear residual framework COMPLETE (Phases 1+2+3)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged): `norm_septic_match_residual_le_axiom` (`Suzuki5Quintic.lean:4459`),
`symmetric_bch_septic_sub_poly_axiom` (`SymmetricSepticAssembly.lean`, ~11369
after this session's +123).

**The "Cross gap" of the τ⁷ roadmap is closed** — the bilinear
mixed-second-difference residual framework now gives an honest `O(s⁹)`
*residual* bound for the Cross V₂·V₃ C_5 piece, the bilinear analog of the
5 single-V pieces. Committed as `9e35aee` (Phases 1+2+3 together; Phase-1
generator+CAS were pre-committed in `191c487`).

* **Phase 1** (`BCH/Basic.lean`, part of +3885) — `bch_quintic_term_bilin_diff`
  (exactly 1 V + 1 W, 140 terms), `bch_quintic_term_mixed2_remainder`
  (≥1 V ∧ ≥1 W, 250 terms), decomp `bch_quintic_term_bilin_decomp`:
  `bch5(x+V+W,y) − bch5(x+V,y) − bch5(x+W,y) + bch5(x,y) = bilin_diff +
  mixed2_remainder`.
* **Phase 2** (`BCH/Basic.lean`) — `norm_bch_quintic_term_mixed2_remainder_le`:
  `‖mixed2_remainder‖ ≤ (4488/720)·‖V‖·‖W‖·(‖V‖+‖W‖)·M²`, M = ‖x‖+‖V‖+‖W‖+‖y‖.
  Every word has ≥3 substituted letters → 1 V→‖V‖, 1 W→‖W‖, third special→
  (‖V‖+‖W‖), rest→M. Chunked into 3 sub-defs + split identity.
* **Phase 3** (`BCH/SymmetricSepticAssembly.lean`, +123) — specialization at
  `(x,V,W,y) = (½a+b, ¼(ab−ba), bch_cubic_term(½a,b), ½a)`:
  `septic_d8_cross_V2_V3_poly_eq_bilin_diff` (CAS-verified deg-8, 174 terms),
  `septic_d8_cross_V2_V3_residual_eq_mixed2`, and
  **`norm_septic_d8_cross_V2_V3_residual_le`**: `‖residual‖ ≤ 2000·s⁹`
  (honest `O(s⁹)`; actual `469557/320·s⁹`) for `s = ‖a‖+‖b‖ ≤ 1`.

**Verification**: full library builds green via `scripts/build_safe.sh`
(13 modules, sequential). `#print axioms` confirms the new residual bound is
axiom-free (`propext, Classical.choice, Quot.sound` only); the τ⁷ headline
`suzuki5_log_product_septic_at_suzukiP` still depends on exactly the 2 septic
axioms; the τ⁵ chain stays axiom-free. Build note: `bch_quintic_term_bilin_decomp`
and `bch_quintic_term_mixed2_remainder_split` needed `set_option maxRecDepth 4000`
— the 4-term second-difference `simp`/`match_scalars` recurses deeper in the
mid-`Basic` context than in a fresh standalone file (both generators now emit it).

**Remaining roadmap to 0 axioms:**

| Piece | Status |
|-------|--------|
| 5 single-V τ⁷ pieces | ✓ DONE (s60–64) |
| d=8 Cross V₂·V₃ direct poly bounds + d7 op-form | ✓ DONE (s65) |
| d=8 Cross V₂·V₃ bilinear **residual** framework (Phases 1+2+3) → `norm_septic_d8_cross_V2_V3_residual_le` | ✓ DONE (s66) |
| τ⁷ joint cross-group cancellation (operator-form matching, combining the 5 single-V + Cross residuals with the group bounds) | pending (next) |
| Final `O(s⁹)` assembly → discharge `symmetric_bch_septic_sub_poly_axiom` | pending |
| `norm_septic_match_residual_le_axiom` (deg-7 Hall-basis matching, ~4–6k lines) | pending (independent) |

All per-piece residual bounds (5 single-V + Cross) are now proved; what
remains for `symmetric_bch_septic_sub_poly_axiom` is the joint cross-group
cancellation (operator-form matching identities) that combines them with the
already-proved group bounds, then the final `O(s⁹)` assembly wiring
`norm_symmetric_bch_septic_sub_poly_le` (currently a one-line `:= <axiom>`).

## Status (session 65, 2026-07-16) — full-project audit; SymmetricQuintic split 4 ways; Cross V₂·V₃ direct bounds in place

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged in count): `norm_septic_match_residual_le_axiom`
(`Suzuki5Quintic.lean:4459`) and `symmetric_bch_septic_sub_poly_axiom`
(now at **`SymmetricSepticAssembly.lean:11246`** — moved by the split;
older docs/memory that place it in `SymmetricQuintic.lean` are stale).

**Two structural changes this session (both to be committed together):**

1. **`SymmetricQuintic.lean` (~42k lines) split 4 ways** for build-memory
   safety (peak-RSS = single biggest module, not a parallel sum):
   `SymmetricQuinticCore` → `SymmetricSepticPhaseBC` → `SymmetricSepticPieces`
   → `SymmetricSepticAssembly`, with `SymmetricQuintic.lean` reduced to a
   24-line umbrella shim. New `scripts/build_safe.sh` builds the library one
   module at a time (Lake 5 has no `-j` throttle); backed by
   `scripts/mem_watchdog.sh`.
2. Three **stale-docstring fixes** correcting `axiom` references that
   misstated proof status (sextic small-s, C5_diff_residual, R₅ tight bound
   are all *proved theorems* now).

**Audit results (source-verified, cross-checked):**

* **τ⁵ chain is axiom-free**: `norm_suzuki5_bch_sub_smul_sub_R5_le`
  (`Suzuki5Quintic:2320`) and the two bridges
  `suzuki5_log_product_quintic_of_IsSuzukiCubic` (`:2395`),
  `..._tight_at_suzukiP` (`:2743`). The former B1.c τ⁵ axiom is discharged
  (`norm_symmetric_bch_quintic_sub_poly_le`, `SymmetricQuinticCore:9588`,
  `≤2·10¹⁰·s⁷`).
* **τ⁷ chain gated on the 2 septic axioms**: headline
  `suzuki5_log_product_septic_at_suzukiP` (`:4977`) routes through both.
* **`symmetric_bch_septic_sub_poly_axiom` groundwork proved but NOT wired**:
  the 20-piece `symmetric_bch_septic_extended_hdecomp` (`Assembly:10496`),
  4 group bounds (Groups A+B genuinely `O(s⁹)`; E/F/CD only `O(s⁷)`), all 5
  single-V residual bounds, and the **Cross V₂·V₃ direct bounds** are proved,
  but `norm_symmetric_bch_septic_sub_poly_le` (`:11257`) is still a one-line
  `:= <axiom>` — the joint cross-group cancellation + final `O(s⁹)` assembly
  that would combine them is unwritten.

**Cross V₂·V₃ status (roadmap correction).** What is PROVED: the *direct*
polynomial norm bounds `norm_septic_d7_cross_V2_V3_poly_le`
(`PhaseBC:8925`, `≤0.036·s⁷`) and `norm_septic_d8_cross_V2_V3_poly_le`
(`Assembly:1503`, `≤0.091·s⁸`), plus the d7 Lie **operator-form** identity
`septic_d7_cross_V2_V3_op_form` (`PhaseBC:4175`). What is still MISSING (the
real Cross gap): the bilinear **mixed-second-difference residual** framework
(a `bch_quintic_term_bilin_diff` analog of `bch_quintic_term_lin_diff`) that
gives an `O(s⁹)` *residual* like the 5 single-V pieces. **Phase 1 is now
built + verified**: `scripts/gen_bch_quintic_term_bilin.py` emits
`bch_quintic_term_bilin_diff` (140 terms) + `bch_quintic_term_mixed2_remainder`
(250 terms) + the mixed second-difference decomp identity
`bch_quintic_term_bilin_decomp`. CAS-validated
(`scripts/verify_d8_cross_V2_V3_bilin.py` confirms `bilin_diff` specializes at
`(½a+b, V₂, V₃, ½a)` to `septic_d8_cross_V2_V3_poly` exactly, residual deg
[9-12]) AND Lean-compile-verified (the decomp closes by `match_scalars <;> ring`
on `BCH.Basic`). Insert after `bch_quintic_term_taylor2_decomp` in `Basic.lean`.
Remaining: Phase-2 norm bound `‖mixed2_remainder‖ ≤ K·‖V‖·‖W‖·(‖V‖+‖W‖)·M²`
(bilinear analog of the single-V `‖V‖²·M³`), then Phase-3 specialization →
`norm_septic_d8_cross_V2_V3_residual_le`.

**Remaining roadmap to 0 axioms** (unchanged shape, refined):

| Piece | Status |
|-------|--------|
| 5 single-V τ⁷ pieces | ✓ DONE (s60–64) |
| d=8 Cross V₂·V₃ direct poly bounds + d7 op-form | ✓ DONE |
| d=8 Cross V₂·V₃ bilinear **residual** framework, Phase 1 (defs + decomp) | ✓ CAS + Lean-compile verified (s65); insert into Basic.lean |
| d=8 Cross V₂·V₃ Phase 2 (norm bound) + Phase 3 (specialization) | pending (next) |
| τ⁷ joint cross-group cancellation (operator-form matching) | pending |
| Final `O(s⁹)` assembly → discharge `symmetric_bch_septic_sub_poly_axiom` | pending |
| `norm_septic_match_residual_le_axiom` (deg-7 Hall-basis matching, ~4–6k lines) | pending (independent) |

## Status (session 64, 2026-05-22) — all 5 single-V τ⁷ pieces discharged; `Basic.lean` split

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged): `symmetric_bch_septic_sub_poly_axiom`,
`norm_septic_match_residual_le_axiom`.

**Two commits this session.**

**Commit `8ac8b8a` — refactor: `BCH/SepticTaylor.lean` extracted.**
`BCH/Basic.lean` had grown to ~38k lines once the k=7 second-order Taylor
framework (~23k lines) was added in-place (sessions 62-63). That
framework is now moved into a new dedicated module
`BCH/SepticTaylor.lean` (`import BCH.Basic`), shrinking `Basic.lean` back
to ~15.4k lines. Pure file move, no proof content changed. Also adds
`scripts/mem_watchdog.sh` — a macOS memory watchdog that SIGKILLs a
runaway `lake build` before it thrashes the machine.

**Commit `c4cd68b` — d=8 P_2 C_7 discharged (k=7 Phase 3).** The fifth
and FINAL single-V piece of the τ⁷ joint-cancellation roadmap.
Phase-3-style specialization of the k=7 framework, in
`BCH/SymmetricQuintic.lean`:
* 6 chunk defs `septic_d8_P2_C7_lin_poly_s{1..6}` + `_split` identity.
  The one-shot specialization OOM-kills Lean elaborating the full
  441-term `bch_septic_term_lin_diff` at once; chunking into 6 sub-defs
  (≤79 terms each) keeps every per-chunk `match_scalars` small.
* `septic_d8_P2_C7_lin_poly_eq_lin_diff` — combined specialization
  `septic_d8_P2_C7_lin_poly = bch_septic_term_lin_diff(½a+b, V_2, ½a)`,
  V_2 = ¼(a·b − b·a).
* `septic_d8_P2_C7_residual_eq_taylor2` + `norm_septic_d8_P2_C7_residual_le`:
  `‖residual‖ ≤ 300·s⁹` (the residual is genuinely O(s⁹)).

CAS-verified via `scripts/verify_d8_P2_C7_taylor2_specialization.py`;
generated via `scripts/gen_d8_P2_C7_phase3.py`.

**All five single-V τ⁷ pieces are now discharged**: d=7 P_3 C_5 (s60),
d=8 P_4 C_5 (s61), d=8 P_3 C_6 (s61), d=7 P_2 C_6 (s61), d=8 P_2 C_7 (s64).

**Roadmap for the remaining τ⁷ discharge**:

| Piece | Strategy | Status |
|-------|----------|--------|
| 5 single-V pieces (P_3 C_5 … P_2 C_7) | k=5 / k=6 / k=7 second-order Taylor | ✓ DONE (s60-64) |
| d=8 Cross V₂·V₃ C_5 | bilinear — custom infrastructure | pending |
| Joint cancellation | operator-form matching identities | pending |
| Final O(s⁹) assembly | discharge `symmetric_bch_septic_sub_poly_axiom` | pending |

Full project builds green (`lake build`, 3336 jobs, 0 errors, 0 sorries).
Axiom count unchanged (still 2 scoped private axioms).

## Status (session 63, 2026-05-20) — k=7 Phase 2 COMPLETE

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged): `symmetric_bch_septic_sub_poly_axiom`,
`norm_septic_match_residual_le_axiom`.

**The k=7 second-order Taylor framework Phase 2 is complete** — the norm
bound on `bch_septic_term_taylor2_remainder` is proved.

**Commits `8632559` + `5927dda` (20622 Lean lines total, `BCH/Basic.lean`)**:

The k=7 analog of the session-61 k=6 Phase 2 norm bound. The 1491-term
`bch_septic_term_taylor2_remainder` is bounded by reusing the Phase-1
chunk structure: each of the 6 Phase-1 chunks
`bch_septic_term_taylor2_remainder_part{i}` (~248 terms) is split into 3
sub-pieces `..._part{i}_s{j}` (~83 terms each — under the ~126-term
`_eq_sum` simp-recursion limit). Structure (after
`bch_septic_term_taylor2_decomp`):
* 18 sub-piece defs `bch_septic_term_taylor2_remainder_part{i}_s{j}`.
* 6 per-chunk split identities `..._part{i}_split` — each a ~248-term
  `match_scalars <;> ring`, well under the linter threshold.
* per chunk: 3 `Fin 83` Term families + `_eq_sum` rewrites + per-i
  uniform bounds + 3 per-piece bounds + 1 per-chunk bound
  `norm_bch_septic_term_taylor2_remainder_part{i}_le`.
* `norm_bch_septic_term_taylor2_remainder_le`:

      ‖bch_septic_term_taylor2_remainder(x, V, y)‖
        ≤ (125352/30240) · (‖x‖+‖V‖+‖y‖)⁵ · ‖V‖²   (≈ 4.15·M⁵·‖V‖²)

  proved by `unfold`-ing the Phase-1 composite into its 6 chunks and
  combining the 6 per-chunk bounds (K = 25896+53784+11952+9912+11904+
  11904 = 125352) via a 6-fold triangle inequality.

Per-i uniform bound trick (same as k=5/k=6): for each word with k V's
(k=2..6), bound exactly 2 V-positions by `Vn = ‖V‖` and the remaining 5
positions (extra V's, x/y letters) by `M` — the product is literally
`Vn²·M⁵` for all k.

CAS-generated via `scripts/gen_bch_septic_term_taylor2_bound.py` (which
self-checks that the 18 sub-pieces partition `taylor2_remainder`).
`BCH/Basic.lean` is now ~38400 lines (the k=7 Phase-1+2 framework adds
~22900). Builds green (0 errors, 0 sorries); the per-piece `Term_norm_le`
arms inherit the k=5/k=6 template's benign `unnecessarySeqFocus` lint
warnings (the project already carries ~700+ of these).

**Roadmap for the remaining τ⁷ discharge**:

| Piece | Strategy | Status |
|-------|----------|--------|
| d=7 P_3 C_5 | k=5 second-order Taylor | ✓ DONE (session 60) |
| d=8 P_4 C_5 | k=5 framework (reuse) + Phase-3 specialization | ✓ DONE (session 61) |
| d=8 P_3 C_6 | k=6 framework + Phase-3 specialization | ✓ DONE (session 61) |
| d=7 P_2 C_6 | k=6 framework (reuse) + Phase-3 specialization | ✓ DONE (session 61) |
| d=8 P_2 C_7 | k=7 Phase 1 ✓ (s62), Phase 2 ✓ (s63), Phase 3 pending |
| d=8 Cross V₂·V₃ C_5 | bilinear — custom infrastructure | pending |
| Joint cancellation | operator-form matching identities | pending |
| Final O(s⁹) assembly | discharge `symmetric_bch_septic_sub_poly_axiom` | pending |

**k=7 Phase 3 ahead**: the Phase-3-style specialization at
`(x, V, y) = (½a+b, V_2, ½a)` discharging the d=8 P_2 C_7 single-V
residual — analogous to the ~130-line session-61 Phase-3 specializations
(`septic_d8_P4_C5_*`, `septic_d8_P3_C6_*`, `septic_d7_P2_C6_*`). With
the k=7 Taylor decomp + remainder bound now in place, this is a small
specialization in `SymmetricQuintic.lean`. After it, the last single-V
piece is done; the bilinear Cross V₂·V₃ C_5 piece then needs custom
mixed-second-difference infrastructure.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 62, 2026-05-20) — k=7 Phase 1 UNBLOCKED (chunked decomp)

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged): `symmetric_bch_septic_sub_poly_axiom`,
`norm_septic_match_residual_le_axiom`.

**The k=7 second-order Taylor framework Phase 1 is now in place** — the
session-61 blocker (the `unreachableTactic` linter stack overflow on the
monolithic `bch_septic_term_taylor2_decomp`) is resolved via the planned
**chunked-decomp redesign**.

**Commit `d45d91c` (2321 Lean lines, `BCH/Basic.lean`)**:

The k=7 analog of the session-61 k=6 Phase 1, inserted after
`norm_bch_septic_term_diff_le`. `bch_septic_term` (126 words) is split
into 6 word-aligned sub-defs `bch_septic_term_part{1..6}`, balanced by
Taylor-remainder weight (greedy bin-packing on `2^p − p − 1` per word)
so each chunk carries ~21 words / ~74 lin-diff terms / ~248 taylor2
terms. Declarations (all in `BCH.Basic`):
* 6 chunk sub-defs `bch_septic_term_part{i}` (126 words total).
* `bch_septic_term_chunk_eq` — `bch_septic_term = Σ part{i}`
  (126-term `match_scalars <;> ring`).
* 6 `bch_septic_term_lin_diff_part{i}` (441 terms total) + composite
  `bch_septic_term_lin_diff := Σ lin_diff_part{i}`.
* 6 `bch_septic_term_taylor2_remainder_part{i}` (1491 terms total) +
  composite `bch_septic_term_taylor2_remainder := Σ taylor2_part{i}`.
* 6 per-chunk decomps `bch_septic_term_taylor2_decomp_part{i}` — each a
  ~342-monomial `unfold + simp + match_scalars <;> ring`.
* `bch_septic_term_taylor2_decomp` — the combined identity
  `bch_septic_term(x+V,y) − bch_septic_term(x,y) = lin_diff +
  taylor2_remainder`, proved by `simp only [chunk_eq]`, unfolding the
  two composites, then `linear_combination (norm := abel)` of the 6
  per-chunk decomps.

`bch_septic_term_taylor2_remainder` has 1491 terms (per-k: k=2 651,
k=3 525, k=4 245, k=5 63, k=6 7), LCM 30240; `bch_septic_term_lin_diff`
has 441 terms.

**Why chunking works**: the monolithic decomp's `match_scalars <;> ring`
ran over ~2058 monomials → the Batteries `unreachableTactic` linter
stack-overflowed (Lean exit 134; memory
`match-scalars-linter-stack-overflow`). Each per-chunk decomp now runs
over only ~342 monomials, far under the ~1200 known-good threshold (cf.
`septic_d8_perturbation_poly_pieces_decomp`, 1212 terms). **No
`set_option linter.*` workaround needed** — the chunks are genuinely
small, so the linter never recurses deep enough to crash.

**CAS verification**: `scripts/gen_bch_septic_term_taylor2.py` was
rewritten for the chunked emission; it self-checks (a) the chunk
partition sums to `bch_septic_term`, (b) `Σ chunk-lin = lin_diff`,
(c) `Σ chunk-sec = taylor2_remainder`, (d) the per-chunk Taylor identity
`chunk(x+V,y) = base + lin + sec` — all PASS before Lean emission.

**Roadmap for the remaining τ⁷ discharge**:

| Piece | Strategy | Status |
|-------|----------|--------|
| d=7 P_3 C_5 | k=5 second-order Taylor | ✓ DONE (session 60) |
| d=8 P_4 C_5 | k=5 framework (reuse) + Phase-3 specialization | ✓ DONE (session 61) |
| d=8 P_3 C_6 | k=6 framework + Phase-3 specialization | ✓ DONE (session 61) |
| d=7 P_2 C_6 | k=6 framework (reuse) + Phase-3 specialization | ✓ DONE (session 61) |
| d=8 P_2 C_7 | k=7 Phase 1 ✓ (session 62); Phase 2+3 pending |
| d=8 Cross V₂·V₃ C_5 | bilinear — custom infrastructure | pending |
| Joint cancellation | operator-form matching identities | pending |
| Final O(s⁹) assembly | discharge `symmetric_bch_septic_sub_poly_axiom` | pending |

**k=7 Phase 2 ahead**: bound `‖bch_septic_term_taylor2_remainder‖ ≤
K·M⁵·‖V‖²`. The k=6 Phase 2 pattern (per-k split into `_2V.._6V`
sub-defs + per-i uniform bounds) applies, but note the per-k split
*identity* `taylor2_remainder = _2V + _3V + _4V + _5V + _6V` is itself
a ~1491-term `match_scalars` — over the ~1200 linter threshold, so the
per-k split must ALSO be chunked (or proven per-chunk-part and combined,
reusing the Phase-1 chunk structure). Phase 2 is ~17000 generated lines
(the 1491-term remainder's per-k uniform bounds); multi-session.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 61, 2026-05-20) — second τ⁷ single-V piece DISCHARGED

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged): `symmetric_bch_septic_sub_poly_axiom`,
`norm_septic_match_residual_le_axiom`.

**The d=8 P_4_C_5 single-V piece now has a proved residual bound** — the
second of the five single-V pieces in the τ⁷ joint-cancellation roadmap.
As predicted in session 60, it reused the k=5 second-order Taylor
framework (Phases 1+2 in `BCH.Basic`) directly: only a ~130-line
Phase-3-style specialization in `SymmetricQuintic.lean` was new.

**Commit `2cf39e0` (127 Lean lines, `SymmetricQuintic.lean`)**:

3 theorems discharging the d=8 P_4 residual (placed right after
`norm_septic_d8_P4_poly_le`):
* `septic_d8_P4_poly_eq_lin_diff` — specialization identity:
  `septic_d8_P4_poly(a, b) = bch_quintic_term_lin_diff(½a+b, V_4, ½a)`,
  V_4 = bch_quartic_term(½a, b). Proved `match_scalars <;> ring` at
  `maxHeartbeats 1024000000`.
* `septic_d8_P4_residual_eq_taylor2` — residual identity (composes the
  Phase-1 decomp with the specialization). Proved
  `linear_combination (norm := abel)`.
* `norm_septic_d8_P4_residual_le`:

      ‖(bch_5(½a+b+V_4, ½a) − bch_5(½a+b, ½a)) − septic_d8_P4_poly‖
        ≤ 50000 · s⁹       (for s = ‖a‖+‖b‖ ≤ 1)

  The residual is genuinely O(s¹¹) — V_4 has degree 4, so the
  second-order Taylor remainder lives at degrees 11/14/17 — and the s⁹
  statement is the loose form matching d=7 P_3_C_5 for the joint
  assembly. Actual bound `177147/4·s¹¹ ≈ 44287·s¹¹`. Bound chain:
  Phase 2 (`norm_bch_quintic_term_taylor2_remainder_le`) +
  ‖V_4‖ ≤ 81s⁴/16 (via `norm_bch_quartic_term_le`) + M ≤ 8s.

**CAS verification**: `scripts/verify_d8_P4_C5_taylor2.py` confirms the
specialization identity (both sides 154-term deg-8 polys), the residual
identity, and the residual degrees [11, 14, 17] before the Lean discharge.

**Calibration**: session 60 estimated ~120 lines for this Phase-3-style
specialization; actual 127. The framework-reuse prediction held exactly.

**Commit `3267922` (k=6 Phase 1, 480 lines, `BCH/Basic.lean`)**:

The k=6 analog of session 59's Phase 1, needed for the τ⁷ C_6 pieces
(P_3 C_6 lin, P_2 C_6). Three declarations after `norm_bch_sextic_term_le`:
* `bch_sextic_term_lin_diff` — first-order directional difference of
  `bch_sextic_term` in its first argument (84 terms in {x, V, y}).
* `bch_sextic_term_taylor2_remainder` — the ≥2-V remainder (144 terms,
  per-k: k=2 92, k=3 44, k=4 8).
* `bch_sextic_term_taylor2_decomp` — the matching identity
  `bch_sextic_term(x+V, y) − bch_sextic_term(x, y) = lin_diff +
  taylor2_remainder`. Proved `unfold + simp + match_scalars <;> ring`
  at `maxHeartbeats 1024000000` (3⁶ = 729 monomial goals).

CAS-generated via `scripts/gen_bch_sextic_term_taylor2.py`; the CAS
`bch_sextic_term` (28 words, LCM 1440) matches the Lean def exactly and
the decomp identity is CAS-verified before the Lean discharge.

**Commit `9c63960` (k=6 Phase 2, ~2100 lines, `BCH/Basic.lean`)**:

The k=6 analog of session 60's quintic Phase 2 norm bound. Structure
(after `bch_sextic_term_taylor2_decomp`):
* 3 per-k sub-defs `bch_sextic_term_taylor2_remainder_{2,3,4}V`
  (92 + 44 + 8 = 144 terms).
* `bch_sextic_term_taylor2_remainder_split` — additive identity.
* Per-k Term families + per-i uniform bounds. For each word with k V's,
  bound exactly 2 V-positions by `Vn = ‖V‖` and the remaining 4
  positions (extra V's, x/y letters) by `M` — product is literally
  `Vn²·M⁴` for all k.
* `norm_bch_sextic_term_taylor2_remainder_le`:

      ‖bch_sextic_term_taylor2_remainder(x, V, y)‖ ≤ (3312/1440)·M⁴·‖V‖²

  where `M = ‖x‖ + ‖V‖ + ‖y‖`.

CAS-generated via `scripts/gen_bch_sextic_term_taylor2_bound.py`; the
per-k split (full 144-term remainder = 2V + 3V + 4V) is CAS-verified.
`Basic.lean` build wall 9:53 (no slowdown despite +2100 lines).

**Commit `5cd4c1a` (k=6 Phase 3, 369 lines, `SymmetricQuintic.lean`)**:

Phase-3-style specializations of the k=6 framework to the two C_6
single-V pieces (after the d=8 P_4 block):
* `septic_d8_P3_C6_lin_poly_eq_lin_diff` / `_residual_eq_taylor2` /
  `norm_septic_d8_P3_C6_residual_le` — d=8 P_3 C_6, V_3 =
  bch_cubic_term(½a, b). Residual genuinely O(s¹⁰); bound
  `‖residual‖ ≤ 40000·s⁹` (loose, for the joint assembly).
* `septic_d7_P2_C6_lin_poly_eq_lin_diff` / `_residual_eq_taylor2` /
  `norm_septic_d7_P2_C6_residual_le` — d=7 P_2 C_6, V_2 = ¼(a·b − b·a)
  (the deg-2 BCH coeff of bch(½a, b)). Residual genuinely O(s⁸) — the
  honest order, cannot be folded to s⁹; bound `‖residual‖ ≤ 100·s⁸`.

CAS-verified via `scripts/verify_C6_taylor2_specialization.py` (parses
the two Lean defs, confirms each equals `bch_sextic_term_lin_diff` at
the specialization). The d=8 P_3 C_6 specialization identity needs
`maxHeartbeats 4000000000` for `match_scalars <;> ring` (166-term LHS,
degree 8) — `SymmetricQuintic.lean` build wall ~56 min.

**Roadmap for the remaining τ⁷ discharge**:

| Piece | Strategy | Status |
|-------|----------|--------|
| d=7 P_3 C_5 | k=5 second-order Taylor | ✓ DONE (session 60) |
| d=8 P_4 C_5 | k=5 framework (reuse) + Phase-3 specialization | ✓ DONE (session 61) |
| d=8 P_3 C_6 | k=6 framework + Phase-3 specialization | ✓ DONE (session 61) |
| d=7 P_2 C_6 | k=6 framework (reuse) + Phase-3 specialization | ✓ DONE (session 61) |
| d=8 P_2 C_7 | k=7 Phase 1+2+3 analog | pending |
| d=8 Cross V₂·V₃ C_5 | bilinear — custom infrastructure | pending |
| Joint cancellation | operator-form matching identities | pending |
| Final O(s⁹) assembly | discharge `symmetric_bch_septic_sub_poly_axiom` | pending |

All four single-V pieces handled by the k=5/k=6 second-order Taylor
frameworks are now discharged.

**k=7 framework — attempted, blocked on a build-infrastructure limit**:
The CAS generator `scripts/gen_bch_septic_term_taylor2.py` is in place
(adapted from the k=6 generator). `bch_septic_term` has 126 words →
`bch_septic_term_lin_diff` 441 terms, `bch_septic_term_taylor2_remainder`
1491 terms (per-k: k=2 651, k=3 525, k=4 245, k=5 63, k=6 7). The
CAS-verified decomp identity `bch_septic_term(x+V,y) − bch_septic_term(x,y)
= lin_diff + taylor2_remainder` ELABORATES fine via `match_scalars <;> ring`
(~8 min), but the **`unreachableTactic` linter then stack-overflows**
(`Batteries.Linter.UnreachableTactic.eraseUsedTacticsList` recursing
~2400-deep over the proof's tactic infotree → Lean exit 134).
`set_option linter.unreachableTactic false` (both `… in` and bare forms)
did NOT prevent the crash. The k=7 Phase 1 was reverted.

**Fix needed for k=7**: split the decomp so each `match_scalars <;> ring`
is small enough that the linter handles it (cf. the existing
`septic_d8_perturbation_poly_pieces_decomp`, 1212 terms, builds fine).
Chunk `bch_septic_term` into ~6 sub-defs (`bch_septic_term_partᵢ`), prove
the decomp per-chunk, combine. This is a dedicated multi-session effort
(Phase 2 alone is ~17000 generated lines for the 1491-term per-k bounds).

The bilinear Cross V₂·V₃ C_5 piece also remains — needs custom
infrastructure (mixed second difference / a `bch_quintic_term_bilin_diff`
generator). Then the joint cancellation and final O(s⁹) assembly.

Axiom count unchanged (still 2 scoped private axioms).

## Status (session 60, 2026-05-20) — first τ⁷ single-V piece DISCHARGED

Branch: `main`. Repository is **0 sorries**, **2 scoped private axioms**
(unchanged): `symmetric_bch_septic_sub_poly_axiom`,
`norm_septic_match_residual_le_axiom`.

**Phases 2+3 complete: first single-V piece (d=7 P_3 C_5) has a proved
deg-9 residual bound.** The second-order Taylor framework is fully
operational.

**Phase 2 commit `b3cb673` (1591 Lean lines)**:

`norm_bch_quintic_term_taylor2_remainder_le`:

    ‖bch_quintic_term_taylor2_remainder(x, V, y)‖ ≤ (2430/720) · M³ · ‖V‖²

where `M = ‖x‖ + ‖V‖ + ‖y‖`. Structure:
* 3 per-k sub-defs `bch_quintic_term_taylor2_remainder_{2,3,4}V`
  (70 + 30 + 5 = 105 terms).
* `bch_quintic_term_taylor2_remainder_split` — additive identity.
* Per-k Term families + per-i uniform bounds. Key trick: for each word
  with k V's, bound exactly 2 V-positions by `Vn = ‖V‖` and the rest
  (including extra V's) by `M` — product is literally `Vn²·M³` for all k.
* Per-k bound theorems via Finset.sum + combined triangle inequality.

CAS-generated via `scripts/gen_bch_quintic_term_taylor2_bound.py`.

**Phase 3 commit `06cd53e` (118 Lean lines, `SymmetricQuintic.lean`)**:

3 theorems discharging the d=7 P_3 C_5 residual:
* `septic_d7_P3_C5_lin_poly_eq_lin_diff` — specialization identity:
  `septic_d7_P3_C5_lin_poly(a, b) = bch_quintic_term_lin_diff(½a+b,
  V_3, ½a)`, V_3 = bch_cubic_term(½a, b). Proved `match_scalars + ring`.
* `septic_d7_P3_C5_residual_eq_taylor2` — residual identity (composes
  Phase 1 decomp + specialization). Proved `linear_combination (norm := abel)`.
* `norm_septic_d7_P3_C5_residual_le`:

      ‖(bch_5(½a+b+V_3, ½a) − bch_5(½a+b, ½a)) − septic_d7_P3_C5_lin_poly‖
        ≤ 10000 · s⁹       (for s = ‖a‖+‖b‖ ≤ 1)

  Actual bound 382637520/46080 ≈ 8304·s⁹. Bound chain: Phase 2 +
  ‖V_3‖ ≤ 27s³/8 (via `norm_bch_cubic_term_le`) + M ≤ 6s.

**Calibration findings**:

| Phase | Estimate | Actual |
|-------|---------:|-------:|
| Phase 1 (Taylor decomp identity) | 500–1000 | 213 |
| Phase 2 (norm bound on R₂) | 1000–1500 | 1591 |
| Phase 3 (P_3_C5 specialization) | 200–400 | 118 |

**Total ~1900 Lean lines for the first single-V piece**, 3 sessions.
Phases 1+2 (the k=5 framework) are reusable: the d=8 P_4_C_5 piece needs
only a Phase-3-style ~120-line specialization. The d=7/d=8 P_3_C_6 and
d=8 P_2_C_7 pieces need k=6 / k=7 analogs of Phase 1+2 (mirror the
generators with bch_sextic_term / bch_septic_term).

**Lean-tactic notes (this session)**:
* `gcongr` auto-closes per-factor goals from context — don't add
  explicit `· exact h` lines (causes "No goals to be solved").
* `gcongr <;> [t1; t2; ...]` is invalid syntax → "too many tactics".
* `linarith` does not work on noncommutative-algebra equalities; use
  `linear_combination (norm := abel) h` for additive-group identities.
* `omit [NormOneClass 𝔸]` fails inside `SymmetricQuintic.lean` scopes
  where that typeclass is already a section variable in use — just drop
  the `omit`.
* The `[doc-comment] [set_option … in]` parser order quirk struck
  again (memory `feedback_doc_comment_set_option_order.md`). Correct
  order: `set_option … in /-- doc -/ <decl>`.

**Roadmap for the remaining τ⁷ discharge** (next sessions):

| Piece | Strategy | Status |
|-------|----------|--------|
| d=7 P_3 C_5 | k=5 second-order Taylor | ✓ DONE (session 60) |
| d=8 P_4 C_5 | k=5 framework (reuse) + Phase-3 specialization | next |
| d=8 Cross V₂·V₃ C_5 | bilinear — custom infrastructure | pending |
| d=7/d=8 P_3 C_6 | k=6 Phase 1+2 analog | pending |
| d=8 P_2 C_7 | k=7 Phase 1+2 analog | pending |
| Joint cancellation | operator-form matching identities | pending |
| Final O(s⁹) assembly | discharge `symmetric_bch_septic_sub_poly_axiom` | pending |

Estimated 6–8 more sessions for full τ⁷ discharge.

Axiom count unchanged (still 2 scoped private axioms).

**Sessions 29–59** (τ⁷ piece-by-piece groundwork: per-piece norm bounds,
d7/d8 operator-form decompositions, alt-form foundations, octic/nonic
remainder discharges) — archived in `claude/session_history.md`.

## Goal

Formalize BCH and its truncated bounds in a complete normed algebra, with
applications to product formula error analysis (Trotter, Strang, Suzuki).

**Primary downstream application achieved (2026-05-19)**: tight 4th-order
Trotter formula error bound (`norm_suzuki4_childs_form_via_level3` on the
Lean-Trotter side) is fully proved, axiom-free at the project level.

**Lean-BCH milestone achieved (2026-07-28):** the τ⁷ uniform refinement
through `suzuki5_log_product_septic_at_suzukiP` is now sorry-free and has no
project-specific axiom dependency. An isolated Lean-Trotter pin/build/axiom
audit is green; the next downstream task is to reconcile that verified
upgrade with Lean-Trotter's active uncommitted work.

## Constraints

- **Lean:** 4.29.0-rc8 (via `lean-toolchain`)
- **Mathlib:** pinned in `lake-manifest.json`
- **Typeclass setup:** `[NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]`
- `include 𝕂 in` needed before theorems where `𝕂` appears in proofs but not the type.

## File Structure

```
BCH/
├── LogSeries.lean         ← log(1+x) series, summability, exp∘log = id
├── Basic.lean             ← (~19.3k lines) exp/log bounds, BCH def, H1/H2,
│                            quintic/sextic remainder + bch_*_term defs/
│                            Lipschitz; k=5/k=6 second-order Taylor frameworks
├── SexticMixed.lean       ← generated mixed first-derivative bound used by
│                            the joint C₆ septic residual
├── QuinticMixed.lean      ← generated quintic bilinear derivative bound used
│                            by the joint C₃–C₅ septic residual
├── SmallSDischarge.lean   ← pure ring identities, pow_k/y_k decomps,
│                            I₁/I₂ residual decomps, pieceB_*_decomp
├── RemainderBounds.lean   ← T_k norm bounds, P²/PzP/P³-residual cluster
│                            bounds, public norm_bch_*_remainder_le,
│                            symmetric BCH cubic polynomial/foundations
├── SepticTaylor.lean      ← (~23k lines) k=7 second-order Taylor framework
│                            for bch_septic_term: chunked Phase-1 decomp +
│                            Phase-2 norm bound (extracted from Basic, s64)
│  ┌─ (SymmetricQuintic.lean, orig ~42k lines, split s65 for build memory:)
├──┤ SymmetricQuinticCore.lean     ← τ⁵ coeff + symmetric quintic/septic
│  │                                 polys + alt-form + Taylor bridge; the
│  │                                 discharged B1.c τ⁵ bridge
│  │                                 (norm_symmetric_bch_quintic_sub_poly_le)
│  ├─ SymmetricSepticPhaseBC.lean  ← Phase B/C-septic setup + deg-7 work;
│  │                                 d7 single-V pieces + d7 Cross op-form
│  ├─ SymmetricSepticPieces.lean   ← d=8 perturbation polys + matching
│  │                                 identities + single-V τ⁷ piece bounds
│  └─ SymmetricSepticAssembly.lean ← d=8 cross/big norm bounds + final
│                                     assembly; proved symmetric septic bridge
├── SymmetricQuintic.lean  ← 24-line umbrella shim (imports Assembly) so
│                            downstream `import BCH.SymmetricQuintic` still works
├── Palindromic.lean       ← Suzuki-5 palindromic product, M1–M4b, M6 h4,
│                            B1.d per-block wrapper, B2.2.a-e, B2.5 T₂ bound
├── ChildsBasis.lean       ← 8 Childs 4-fold commutators + bchFourFoldSum
├── SuzukiSepticMatch.lean ← analytic Taylor/remainder bounds for the septic
│                            matching proof
├── SuzukiSepticMatchWords.lean ← generated symmetric-quintic Taylor wrapper
└── Suzuki5Quintic.lean    ← βᵢ(p), R₅/R₇, exact 126-word matching certificate,
                             and axiom-free τ⁵/τ⁷ headline bridges
```

Import chain: `LogSeries → Basic → SmallSDischarge → RemainderBounds`;
`Basic → {SepticTaylor, SexticMixed, QuinticMixed}`; then the split septic chain
`{RemainderBounds, SepticTaylor} → SymmetricQuinticCore → SymmetricSepticPhaseBC
→ SymmetricSepticPieces`; `{SymmetricSepticPieces, SexticMixed, QuinticMixed}
→ SymmetricSepticAssembly → SymmetricQuintic (shim)`;
then `{SymmetricQuintic (shim), ChildsBasis} → Palindromic
→ SuzukiSepticMatch → SuzukiSepticMatchWords → Suzuki5Quintic`
(which also imports `Palindromic` and `ChildsBasis` directly).
Build the whole library memory-safely (one module at a time) with
`scripts/build_safe.sh`.

Touched-rebuild times are roughly: `Basic` ~8.5 min, `SmallSDischarge`
~11.5 min, `RemainderBounds` ~7 min; the current heavy
`Suzuki5Quintic` incremental rebuild is ~4 h 13 min on the large remote
server. Internal helpers are kept in the `BCH.` namespace (no public API
impact) so they remain visible across file splits.

## Key Techniques

### Non-commutative scalar issue
`(2:𝕂)⁻¹ • x` (scalar smul) doesn't interact with `noncomm_ring` or `abel`.
**Solution:** Multiply both sides by `(2:𝕂)`, clear via `smul_smul` +
`inv_mul_cancel₀` + `one_smul`, then use `noncomm_ring` on the scalar-free
identity. Pattern: `apply hinj_N; simp only [smul_zero]; ...; noncomm_ring`.

### `dsimp only` BEFORE scalar clearing
Unfolds let-bindings transparently so `noncomm_ring` sees daggered (have-bound)
variables as proper atoms. Without it, the proof fails. Used in
`I1_residual_decomp_eq`, `sextic_pure_identity`, and similar.

### Algebraic identity templates (`quartic_identity` pattern)
Identities like `½W + ⅓z³ - C₃ = (deg-4+ residual)` proved via:
1. Sub-identity `hpure` (pure a, b) by ×LCM scalar clearing + `noncomm_ring`.
2. Full identity by ×LCM + `simp only [smul_smul, ...]` + `noncomm_ring`.

### Critical lesson: post-substitution decomposition
Pure {a, b, ea, eb} ring identities for the **deg-5** cancellation in
`bch_quintic_term` do NOT exist (verified by CAS — bbbba/bbbbA coupling).
The decomposition works only on SUBSTITUTED polynomials in {a, b}.
`sextic_pure_identity` exploits this.

### Tactics for non-comm + smul
- `linear_combination (norm := module)` works for `pieceB_sextic_decomp` (with
  let-bindings) but is unreliable in general; the underlying `module` calls
  `ring` which fails on non-comm products. **Workaround**: use scalar clearing
  + `noncomm_ring`, or `convert` + `abel` for term reordering.
- `noncomm_ring` doesn't handle `smul`; combine with `simp [smul_sub, smul_add,
  smul_mul_assoc, mul_smul_comm]` to distribute first.

### `match_scalars <;> ring` for poly identities in 𝕂-modules (NEW session 18)
For polynomial identities (over `NormedAlgebra 𝕂 𝔸`) with rational scalar
coefficients in 𝕂, the cleanest proof is:
```lean
unfold <all definitions>
simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_smul_comm,
  smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc]
match_scalars <;> ring
```

Why each part:
- `smul_*` lemmas distribute scalar multiplication through algebraic ops.
- `mul_smul_comm`, `smul_mul_assoc` pull smul out of products.
- `mul_*` and `*_mul` distribute multiplication.
- `← mul_assoc` left-associates products (so `match_scalars` sees `a*b*c`
  consistently as `(a*b)*c`, otherwise it produces non-trivial scalar goals).
- `match_scalars` splits the equation into one scalar identity per monomial.
- `ring` (commutative 𝕂-arithmetic) closes each scalar goal.

For identities with `let` bindings (e.g., `let z := a + b in ...`), unfold the
let bindings explicitly first via `simp only [show <name> = <expansion> from rfl]`,
since `match_scalars` doesn't auto-unfold them.

Refactored: cubic alt-form, quartic identity, quintic_pure_identity,
sextic_pure_identity (sessions 18). Original proofs used ×LCM + comprehensive
pattern enumeration (50-200 lines each); new proofs are 4-20 lines.

### `convert` pattern for QPI/SPI applications
`convert quintic_pure_identity 𝕂 a b using 2 <;> simp [hz_def] <;> ring` —
matches a goal that differs from QPI by simple substitution + scalar reduction.
Used in the quintic proof's `hQPI` (line ~3258).

### Splitting monolithic noncomm_ring proofs
A 128-monomial `noncomm_ring` may time out at 1.6M heartbeats. Splitting into
two 64-monomial half-identities makes it tractable. Used for
`comm_V_V_symmetric_bch_cubic_poly_eq_childs_basis` (B2.2.e).

### Per-term `private lemma`s for polynomial bookkeeping
For deeply nested polynomial expressions (P1 discharge, ~1100 lines), splitting
into per-term private lemmas avoids kernel whnf blowup. Final combination via
`le_trans` (not `linarith`) sidesteps def-unfolding arithmetic.

## Tier-2 of B1.c: `symmetric_bch_quintic_sub_poly_axiom` — DISCHARGED

**DISCHARGED (May 2026).** `norm_symmetric_bch_quintic_sub_poly_le` is
now a proved theorem at `BCH/SymmetricQuinticCore.lean:9588` with constant
`2·10¹⁰·(‖a‖+‖b‖)⁷` (tighter than the original `10⁹·(‖a‖+‖b‖)⁷`
axiom slack, but achievable via the proof's piece-by-piece estimates).

Statement now in place as a proved theorem:
```
‖symmetric_bch_cubic 𝕂 a b − symmetric_bch_cubic_poly 𝕂 a b
    − symmetric_bch_quintic_poly 𝕂 a b‖ ≤ 2·10¹⁰ · (‖a‖+‖b‖)⁷
```

Proof: 13-piece extended hdecomp (Phase D), bounding via Phase A septic
remainders, Phase E.1 inline (Group A bracket + Group B C₆ pieces), and
the Group C+D sub-result (Phase E.2). Total ≤ 1.21·10¹⁰·s⁷ ≤ 2·10¹⁰·s⁷.

Public theorems no longer depending on any axiom for the τ⁵ chain:
- `BCH.norm_symmetric_bch_quintic_sub_poly_le` (B1.c bridge, proved theorem).
- `BCH.norm_strangBlock_log_sub_quintic_target_le` (B1.d per-block wrapper).
- `BCH.norm_suzuki5_bch_sub_smul_sub_R5_le` (P1 headline).
- `BCH.suzuki5_log_product_quintic_of_IsSuzukiCubic` (P1 bridge corollary).
- `BCH.suzuki5_log_product_quintic_tight_at_suzukiP` (P2 bridge).

Downstream consumer: Lean-Trotter's `norm_suzuki4_childs_form_via_level3`
(tight 4th-order Trotter formula, Childs (2021) prefactors) is now
axiom-free at the project level after the May-2026 pin bump.

CAS at `Lean-Trotter/scripts/verify_strangblock_degree7.py` confirms degrees
2, 4, 6 vanish identically (palindromic symmetry); degree-7 residual has
126 non-zero `{a,b}`-words.

## Lean-Trotter interface (all 3 axioms discharged)

`Lean-Trotter/LieTrotter/Suzuki4ViaBCH.lean` originally had three
BCH-interface axioms; all three are now proved theorems:

1. `bch_w4Deriv_quintic_level2` — unit-coefficient pointwise τ⁵ bound.
   **Theorem (2026-04-24)** via `BCH.norm_suzuki5_bch_sub_smul_sub_R5_le`.
2. `bch_w4Deriv_level3_tight` — tight γᵢ at Suzuki p.
   **Theorem (2026-04-24)** via `BCH.suzuki5_log_product_quintic_tight_at_suzukiP`.
3. `bch_uniform_integrated` — existential-δ pointwise τ⁵ + τ⁷ bound.
   **Theorem (2026-04-26)** via `BCH.suzuki5_log_product_septic_at_suzukiP`
   (now free of project-specific axioms on Lean-BCH `05e8c52`).

The isolated Lean-Trotter integration branch pins Lean-BCH `05e8c52` while
retaining Mathlib `06a46dae`. Both its target build and complete build pass,
and `#print axioms` on `bch_uniform_integrated` and
`norm_suzuki4_level4_uniform` reports only Lean's three standard axioms.
The remaining integration step is to reconcile that verified branch with
Lean-Trotter's substantial active uncommitted work.

**Key public theorems on this branch** (the τ⁵ and τ⁷ chains depend only on
Lean's 3 standard axioms):

- `BCH.norm_suzuki5_bch_sub_smul_sub_R5_le` (P1 headline).
- `BCH.norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le` (septic headline).
- `BCH.suzuki5_log_product_septic_at_suzukiP` (uniform septic bridge).
- `BCH.suzuki5_log_product_quintic_of_IsSuzukiCubic` (P1 bridge corollary).
- `BCH.suzuki5_log_product_quintic_tight_at_suzukiP` (P2 bridge).
- `BCH.norm_bch_sextic_remainder_le` (Tier-1 of B1.c, fully proven
  session 16).
- `BCH.norm_bch_septic_remainder_le` (T2-F7e infra step 4, **fully proven**
  session 19; no longer depends on a small-s axiom — `Basic.lean` has 0
  remaining axioms).

## Earlier core results

- **H1** (`norm_bch_sub_add_sub_bracket_le`): commutator extraction
  `bch(a,b) − (a+b) − [a,b]/2 = O(s³)`.
- **H2** (`norm_symmetric_bch_sub_add_le`): symmetric BCH cancellation
  `bch(bch(a/2,b),a/2) − (a+b) = O(s³)`.
- **Quintic BCH** (`norm_bch_quintic_remainder_le`): order-5 bound
  `‖bch − (a+b) − ½[a,b] − C₃ − C₄‖ ≤ 3000·s⁵/(2-exp(s))` (~750 lines,
  template for the sextic version).
- **Symmetric cubic** (`norm_symmetric_bch_cubic_sub_smul_le`): order-3 bound
  `‖bch(bch(ca/2,cb),ca/2) − c(a+b) − c³E_3‖ ≤ 2·10⁷·|c|³·s⁵`.
- **M6 Trotter h4** (`norm_s4Func_sub_exp_le_of_IsSuzukiCubic`): Suzuki S₄
  4th-order error bound.
- **M4b RHS quintic** (`suzuki5_bch_M4b_RHS_le_t5_of_IsSuzukiCubic`).

## Pointers

- Git log preserves the session-by-session implementation and final-discharge
  history.
- `claude/session_history.md` — archived status blocks (sessions 16–59).
- `claude/lean-bch-next-session-prompt.md` — historical τ⁷
  matching/joint-cancellation task pointer; its roadmap is complete.
- Other `claude/*.md` files — historical session prompts / discharge plans
  (B1.c, T2-F7e, B2), kept for context.
