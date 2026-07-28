# Lean-BCH

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

A Lean 4 formalization of the **Baker–Campbell–Hausdorff (BCH) formula** in
complete normed algebras, including explicit high-order remainder bounds and
the quintic and septic logarithmic expansions needed for the fourth-order
Suzuki product formula.

## Proof status

The repository is:

- **0 `sorry` / `admit` placeholders**
- **0 project-specific axioms**, private or public
- verified with **Lean 4.29.0-rc8** and the Mathlib revision pinned in
  `lake-manifest.json`

This does not mean that Lean's logic has no foundations. `#print axioms` on
the headline septic theorems reports only the standard Lean dependencies
`propext`, `Classical.choice`, and `Quot.sound`; it reports no assumptions
declared by Lean-BCH.

Most results are stated for a complete normed algebra `𝔸` over an `RCLike`
field `𝕂` (real or complex scalars):

```lean
[RCLike 𝕂]
[NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
[NormOneClass 𝔸] [CompleteSpace 𝔸]
```

The final Suzuki coefficient and uniform bridges specialize the scalar field
to `ℝ`.

## Main results

### Structural BCH and low-order extraction

With

$$
\operatorname{bch}(A,B)
  = \log\!\left(1+\bigl(e^A e^B-1\bigr)\right),
$$

`exp_bch` proves

$$
e^{\operatorname{bch}(A,B)}=e^A e^B
\qquad\text{when}\qquad \lVert A\rVert+\lVert B\rVert<\log 2.
$$

Writing \(s=\lVert A\rVert+\lVert B\rVert\) and
\([A,B]=AB-BA\), under the same hypothesis \(s<\log 2\) the library
proves:

$$
\left\|\operatorname{bch}(A,B)-(A+B)\right\|
  \leq \frac{3s^2}{2-e^s},
$$

and the commutator extraction theorem
`norm_bch_sub_add_sub_bracket_le`:

$$
\left\|\operatorname{bch}(A,B)-(A+B)-\tfrac12[A,B]\right\|
  \leq \frac{10s^3}{2-e^s}.
$$

The analytic foundation also includes `exp_logOnePlus`,
`logOnePlus_exp_sub_one`, general Banach-algebra exponential bounds, and a
bridge to Mathlib's Lie bracket notation `⁅·,·⁆`.

### BCH expansion through degree eight

Lean-BCH defines and bounds the explicit homogeneous BCH terms of degrees
three through eight. Under \(s<\log 2\), the public theorem
`norm_bch_nonic_remainder_le` subtracts the complete through-degree-eight
expansion and bounds the remainder by

$$
\frac{100001110\,s^9}{2-e^s}.
$$

The intermediate fourth- through eighth-order remainder theorems are public
as well. Generated noncommutative polynomial identities are accompanied by
independent checking scripts under `scripts/`.

### Symmetric BCH / Strang logarithm

Let

$$
S(A,B)=\operatorname{bch}
  \left(\operatorname{bch}\left(\tfrac12A,B\right),\tfrac12A\right).
$$

Palindromic symmetry removes the even-degree coefficients. The library
defines explicit symmetric polynomials \(E_3,E_5,E_7\) and proves, for
\(s<1/4\),

$$
\begin{aligned}
\|S-(A+B)-E_3\| &\leq 10^7s^5,\\
\|S-(A+B)-E_3-E_5\| &\leq 2\cdot10^{10}s^7,\\
\|S-(A+B)-E_3-E_5-E_7\| &\leq 10^{12}s^9.
\end{aligned}
$$

These are respectively
`norm_symmetric_bch_cubic_sub_poly_le`,
`norm_symmetric_bch_quintic_sub_poly_le`, and
`norm_symmetric_bch_septic_sub_poly_le`. The last theorem is a fully proved
joint-cancellation result, not an axiom.

### Fourth-order Suzuki product

For the 11-exponential palindromic product used by Suzuki's fourth-order
formula, `suzuki5_bch` is its local logarithm. Under the cubic cancellation
condition `IsSuzukiCubic p`, Lean-BCH constructs explicit coefficients
`suzuki5_R5` and `suzuki5_R7` and proves, for sufficiently small \(\tau\),

$$
\begin{aligned}
\|\operatorname{suzuki5\_bch}-\tau(A+B)-\tau^5R_5\|
  &\leq K|\tau|^6,\\
\|\operatorname{suzuki5\_bch}-\tau(A+B)-\tau^5R_5-\tau^7R_7\|
  &\leq K|\tau|^8.
\end{aligned}
$$

The corresponding Lean theorems are
`norm_suzuki5_bch_sub_smul_sub_R5_le` and
`norm_suzuki5_bch_sub_smul_sub_R5_sub_R7_le`. At the canonical real Suzuki
parameter `suzukiP`, the exported bridges are:

- `suzuki5_log_product_quintic_tight_at_suzukiP`
- `suzuki5_log_product_septic_at_suzukiP`

The septic proof includes an exact 126-word noncommutative matching
certificate (`suzuki5_R7_matching`) and independently checked analytic
remainder estimates.

## Relation to Lean-Trotter

This project provides the BCH infrastructure for
[Lean-Trotter](https://github.com/Jue-Xu/Lean-Trotter).

| Formula | Order | BCH result used | Project |
|---------|-------|-----------------|---------|
| Lie–Trotter: $(e^{A/n} e^{B/n})^n \to e^{A+B}$ | 1st | Direct exp bounds | [Lean-Trotter](https://github.com/Jue-Xu/Lean-Trotter) |
| Strang: $(e^{A/2n} e^{B/n} e^{A/2n})^n \to e^{A+B}$ | 2nd | **H2** (symmetric BCH, cubic error) | Lean-BCH |
| Suzuki S₄ | 4th | Quintic Childs-basis bridge | Lean-BCH |
| Uniform Suzuki refinement | through septic order | Explicit $R_7$ bridge | Lean-BCH |

The Lean-BCH side of both Suzuki bridges is complete. An isolated
Lean-Trotter integration based on commit `c583524` pins Lean-BCH `05e8c52`
without moving its Mathlib pin; both the target and complete builds pass.
`#print axioms` on its tight fourth-order and uniform septic headlines
reports only `propext`, `Classical.choice`, and `Quot.sound`. The remaining
work is to reconcile that verified dependency upgrade with Lean-Trotter's
active uncommitted development, rather than to prove another BCH lemma here.

## File Structure

```
BCH/
├── LogSeries.lean                 log(1+x), summability, exp∘log
├── ChildsBasis.lean               Childs four-fold commutator family
├── Basic.lean                     BCH, exp bounds, homogeneous terms, Taylor tools
├── SmallSDischarge.lean           algebraic identities and small-s decompositions
├── RemainderBounds.lean           public BCH bounds through the nonic remainder
├── QuinticMixed.lean              generated quintic mixed-difference estimates
├── SexticMixed.lean               generated sextic mixed-variation estimates
├── SepticTaylor.lean              chunked k=7 Taylor framework
├── SymmetricQuinticCore.lean      symmetric cubic/quintic/septic polynomials
├── SymmetricSepticPhaseBC.lean    degree-seven symmetric-septic pieces
├── SymmetricSepticPieces.lean     degree-eight pieces and residual bounds
├── SymmetricSepticAssembly.lean   joint cancellation and final O(s⁹) bridge
├── SymmetricQuintic.lean          compatibility umbrella for the split modules
├── Palindromic.lean               Suzuki product and palindromic identities
├── SuzukiSepticMatch.lean         analytic bounds for the septic match
├── SuzukiSepticMatchWords.lean    generated quintic Taylor-word wrapper
└── Suzuki5Quintic.lean            R₅/R₇ matching and exported Suzuki bridges
```

The `scripts/` directory contains the generators, independent polynomial
checkers, and memory-safe build support.

## Building

Install `elan`; the checked-in `lean-toolchain` then selects exactly
`leanprover/lean4:v4.29.0-rc8`. Dependencies are pinned by
`lake-manifest.json`.

```bash
lake exe cache get
# macOS memory-safe sequential build:
scripts/build_safe.sh
```

`scripts/build_safe.sh` compiles one project module at a time in dependency
order and runs the repository's **macOS** memory watchdog. It is the
recommended command on RAM-constrained Macs, because Lake 5 has no jobs flag
and a parallel `lake build` can elaborate several very large modules
simultaneously. The watchdog currently uses `vm_stat`; do not run it
unmodified on Linux. On a RAM-constrained Linux host, invoke the same module
targets one at a time or port/disable the watchdog first.

`LEAN_NUM_THREADS` defaults to 4. Raising it does not raise the watchdog's
default 13-GB RSS cap, so increase `RSS_CAP_GB` deliberately when the machine
has enough memory:

```bash
LEAN_NUM_THREADS=16 RSS_CAP_GB=40 scripts/build_safe.sh
```

On a high-memory machine, the ordinary target build is also valid:

```bash
lake build BCH.Suzuki5Quintic
```

The final module contains unusually large exact polynomial proofs. With all
dependencies already compiled, an authoritative incremental rebuild of
`BCH.Suzuki5Quintic` on a 384-CPU, approximately 1.48-TiB server took about
4 hours 13 minutes and peaked around 36–38 GB RSS; most of that work is
serial Lean elaboration, so core count alone does not scale it linearly.
This is not a clean full-project timing. Fully cached builds are much faster.

Independent checks for the final septic certificate require Python 3 with
SymPy. The two \(R_7\) checks also currently load
`../Lean-Trotter/scripts/compute_bch_r7.py`, so they require a sibling
`Lean-Trotter` checkout at that path:

```bash
python3 scripts/gen_suzuki_r7_matching_cert.py --check
python3 scripts/gen_sym_quintic_smul_v_taylor2.py --check
python3 scripts/verify_tau7_matching_identity.py
```

## License

Apache 2.0
