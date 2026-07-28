# TODO — Lean-BCH

Current verified baseline: commit `05e8c52` on `main` (2026-07-28).
Lean-BCH has zero `sorry`/`admit` placeholders and zero project-specific
axioms. The standard dependencies reported by `#print axioms` are not open
proof obligations.

Detailed proof-development history, including abandoned approaches and
intermediate constants, is retained in `CHANGELOG.md` and
`claude/session_history.md`. This file tracks only current work.

## Completed formalization

- [x] Log series, summability, norm bounds, and
  `exp (logOnePlus x) = 1 + x`.
- [x] The local inverse result
  `logOnePlus (exp a - 1) = a` and structural theorem
  `exp (bch a b) = exp a * exp b`.
- [x] Quadratic BCH control and extraction of the
  `½ * (a * b - b * a)` commutator with a cubic remainder.
- [x] Explicit homogeneous BCH terms through degree eight, with public
  remainder estimates through `norm_bch_nonic_remainder_le`.
- [x] Mathlib Lie-bracket wrappers for the associative-ring commutator.
- [x] Symmetric BCH / Strang expansion through the cubic, quintic, and
  septic polynomials, with residuals of orders five, seven, and nine.
- [x] All mixed Taylor, single-perturbation, and joint-cancellation bounds
  needed by the symmetric-septic theorem.
- [x] Palindromic identities for the 11-exponential fourth-order Suzuki
  product.
- [x] Exact Childs-basis identification and tight norm bridge for the
  quintic coefficient `suzuki5_R5`.
- [x] Exact 126-word matching certificate and norm bridge for the septic
  coefficient `suzuki5_R7`.
- [x] Final exported theorems
  `suzuki5_log_product_quintic_tight_at_suzukiP` and
  `suzuki5_log_product_septic_at_suzukiP`.
- [x] Memory-safe module splitting and sequential build support via
  `scripts/build_safe.sh`.

The former open item around `norm_symmetric_bch_cubic_sub_poly_le` was
resolved with a valid coarse constant. The former private stepping-stones
`symmetric_bch_septic_sub_poly_axiom` and
`norm_septic_match_residual_le_axiom` have both been replaced by proofs.
They are not remaining work.

## Next: Lean-Trotter integration

- [x] Lean-Trotter's local `bch_uniform_integrated` wrapper already composes
  `suzuki5_log_product_septic_at_suzukiP`; no downstream proof-body rewrite
  is required because the public bridge type is unchanged.
- [x] Pin the isolated Lean-Trotter integration branch to Lean-BCH `05e8c52`
  while preserving its direct Mathlib pin `06a46dae`.
- [x] Build the complete Lean-Trotter downstream chain and run
  `#print axioms` on its fourth-order and uniform headline theorems.
- [ ] Reconcile the isolated dependency-upgrade branch with the active
  Lean-Trotter worktree only after its substantial uncommitted Lean and
  manuscript changes have been preserved.
- [x] Record the dependency revision, build command, timing, and API
  adaptations in both projects.

## Release and maintenance

- [ ] Choose and create a tagged zero-project-axiom release after the
  Lean-Trotter integration is green.
- [ ] Add a small imported example or regression module exercising the
  structural, symmetric-septic, and Suzuki bridge APIs.
- [ ] Decide on a practical CI split: fast source/generator checks on every
  change, with cached or scheduled builds for the heavy Lean modules.
- [ ] Audit remaining source docstrings for historical phrases such as
  “future”, “axiom-gated”, or old file locations; preserve genuinely
  historical notes in `CHANGELOG.md` rather than active API documentation.
- [ ] Periodically run the source scans for `axiom`, `sorry`, and `admit`,
  plus `#print axioms` on the exported headline theorems.

## Build performance

- [ ] Profile `BCH.Suzuki5Quintic` by declaration to identify the exact
  polynomial certificates and analytic proofs dominating its approximately
  four-hour authoritative incremental rebuild.
- [ ] Consider splitting the final Suzuki module into a coefficient/certificate
  module, an analytic-remainder module, and a small public bridge module so
  ordinary edits invalidate less compiled work.
- [ ] Record per-module elapsed time and peak RSS from
  `scripts/build_safe.sh`; use the measurements to tune chunk sizes and
  `LEAN_NUM_THREADS`.
- [ ] Make the watchdog/build documentation equally clear for macOS and
  Linux hosts.

## Optional improvements

- [ ] Tighten the deliberately coarse constants in the symmetric quintic,
  symmetric septic, and Suzuki uniform bounds where a downstream application
  benefits.
- [ ] Investigate a less lossy Lipschitz/mean-value proof of
  `norm_bch_sub_add_le`.
- [ ] Upstream the general complete-normed-algebra exponential estimates
  (`norm_exp_le`, `norm_exp_sub_one_le`, and related lemmas) to Mathlib if
  they are still absent.
- [ ] Consolidate the ring-commutator and Mathlib Lie-bracket interfaces into
  a smaller reusable public API.
- [ ] Generalize reusable generated-word and Taylor-certificate machinery
  before attempting still higher BCH orders.
