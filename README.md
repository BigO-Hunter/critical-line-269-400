# critical-line-269-400 — a Lean proof that H ≥ 269/400 for the critical-line-zeros board

> **Archived in place — read-only artifact.** The only public copy of the
> H ≥ 269/400 rational bridge; retained because deleting it would lose the bridge
> and break the cross-reference from `zeta-zeros-submission/proposal/`.

**Status: ARTIFACT.** The critical-line-zeros route opened 2026-11-05 as a closed
upstream-rerun profile at zeta23's native pins (Lean v4.33.0-rc2, upstream_commit
`16a5ce41` — the tree this repo builds against), with the trusted statement fixed at
H itself (`bound = "3/2 - cot(1/sqrt 2)/sqrt 2"`, `score_relation: attained`;
verifier#146). A rational bound like 269/400 has no gate to enter. This repo stands
as: (a) the public proof of the rational bridge H ≥ 269/400 from zeta23's Theorem D
to an exact rational — reusable if a rational-valued statement is ever wanted;
(b) a worked example of the partition-build method (docs/); (c) the receipts that
accompanied verifier#146.

## What is proved

The board scores κ* = liminf N₀ˢ(T)/N(T) (simple zeros on the critical line over zeros with
multiplicity, 0 < Im ≤ T, unconditional; **higher is better**). The board's Anthropic-breakthrough
row is the constant

    H = 3/2 − (1/√2)·cot(1/√2) = 2 − 1/cMT ≈ 0.6725007036794116457…

This repo proves, in Lean (Mathlib, zeta23's native pins):

1. `H269.h_ge_269_400 : 3/2 − (1/√2)·cot(1/√2) ≥ 269/400` — the page constant bounded below by
   the exact rational **269/400 = 0.6725** (margin 7.04e-7; the certificate is genuinely marginal
   by design — see docs/NUMBERS.md).
2. `Race.bound_269_400` and `Race.bound_269_400_zeta23` — the board-row form
   `Race.bound (269/400 : ℚ)` (ε-form: ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (269/400 − ε)·N(T) ≤ N₀ˢ(T)),
   bridged from zeta23's Theorem D cumulative (`montgomery_taylor_simple_on_critical_line_mult_cumulative`),
   in two sourcings (comparator `Solution` layer; pure `Zeta23` library).

Axiom audit (receipts/build-final.log): every theorem above depends on exactly
`[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero custom axioms.

## How (the reduction)

u = 1/√2 makes u² = 1/2 exact, so sin(u) = u·A and cos(u) = B with **A, B pure rational
alternating series** ((1/2)^k/(2k+1)! and (1/2)^k/(2k)!). The chain (docs/NUMBERS.md, all steps
exact):

    331·A ≥ 400·B  ⟹  s = u·tan u ≥ 200/331  ⟹  cMT = 2s/(1+s) ≥ 400/531  ⟹  H = 2 − 1/cMT ≥ 269/400

with the boundary exact (2 − 531/400 = 269/400). The two analytic facts are N=4 alternating-series
truncations via Mathlib's Leibniz bounds (`Antitone.alternating_series_le_tendsto` /
`Antitone.tendsto_le_alternating_series`): |sin u/u − 37043/40320| ≤ 1/5806080 and
|cos u − 4379/5760| ≤ 1/645120; exact margin 331·(A₄−e_A) − 400·(B₄+e_B) = **821/5806080 > 0**.
Everything else is field algebra + norm_num. The plugs are stated in ABS form — deliberately: a
one-sided mis-orientation would typecheck while proving nothing (docs/CERT.md §11 direction trap;
the flipped direction yields +8683/5806080, 10.58× the true margin).

## Credits (per the board's route policy: construction/theorems first, package second)

- **zeta23** — `anthropics/formal-math` @ `16a5ce41` (zeta23 tree last touched `2bafb8c8`),
  Apache-2.0: the Challenge surface (17 statements + 15 definitions), Theorem D cumulative, and
  the cMT constant. **The κ* ≥ H mathematics is Anthropic's; this repo adds only the rational
  bridge H ≥ 269/400 and the board adapter.** Any row filed from this work names zeta23's authors
  first.
- Board context: bigospeedrun `critical-line-zeros` (κ* rows; H row Claimed via zeta23; verifier#146).
- This package: MultiAgency swarm (darkhipo agents), partition build P0–P4 (numeric anchor,
  certificate double-derivation, Mathlib surface survey, algebraic skeleton, integration).

## Build

Native pins (zeta23's own): Lean **v4.33.0-rc2** / Mathlib **51e6992efd06126df61a496bebf8f49482a4e129**.
See BUILD.md — the lean/ directory is a `Scratch/` layer dropped into a zeta23 checkout; one
`lake build Scratch.Bridge269`. The statement surface also compiles unmodified at the verifier site
pins v4.34.1 + d13f23b7 (proof-library port at site pins: unmeasured, disclosed).

— AI-authored (MultiAgency swarm), disclosed.

## What work can be done here

The route accepts H itself, so this bridge has no gate. Open work: reuse if a rational-valued statement is ever wanted; the docs/ worked example of the partition-build method.

## License

Licensed under the Copy-Free/Stays-Free (CFSF) License — see [LICENSE](LICENSE) ([github.com/darkhipo/cfsf](https://github.com/darkhipo/cfsf)). Vendored third-party material keeps its upstream license — see [NOTICE](NOTICE.md).

Part of [BigO-Hunter](https://github.com/BigO-Hunter) — independent verification and packaging for [Big O Speedrun](https://bigospeedrun.com) · [org profile](https://github.com/BigO-Hunter/.github) · [bigo-hunter.github.io](https://bigo-hunter.github.io).
