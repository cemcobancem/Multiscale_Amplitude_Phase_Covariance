# Step 4A — 621 verified declarations; actual torus tangent candidate

3 December 2026. Push #298 (47064118354) and PR #299 (47064127980) passed on 2b289c2db8c275e1bd79200e40793d7ef3dc5822. Complete dependency reports agree for all 621 targets (523 theorems, 98 definitions), including all 611 preceding dependencies. The smooth open-domain metric construction, actual inverse data in the global analytic interface, simultaneous pullback covariance and Einstein conservation are verified under their stated hypotheses.

New 9 candidates (8 theorems, one definition), 630 total. Generalize the common-kernel obstruction to an arbitrary two-dimensional real model space. Instantiate Mathlib's product of unit circles, with the product manifold structure and two-dimensional tangent model; use the actual mfderiv of a map from a four-dimensional charted manifold. Prove positivity for positive-semidefinite H, degeneracy of the pure pullback and degeneracy after a single rank-one correction. The mfderiv is totalized outside differentiability; the geometric interpretation is at differentiable points. This is a pointwise theorem about a fixed target; not a construction of varying-modulus dynamics or physical time. New proofs await paired CI. No merge.

Remaining Step 4A: explicit gauge/operational assumptions, novelty comparison and acceptance review; paired verification and release freeze. Step 4B will treat angular/modular geometry and the spectral model separately.

## Stabilization of #300/#301
Both runs failed at the I2 notation declaration: Lean quotation precheck rejects projection syntax (I1).prod. Replace with the explicit ModelWithCorners.prod I1 I1, using the pinned Mathlib definition. The other diagnostics are downstream elaboration errors. All nine candidate statements, 621 verified declarations, ledgers and CI remain unchanged. Paired CI required. Owner selected Option B; see [new contribution specification](PAPER_I_OPTION_B_NOVELTY.md).

See [630 verified checkpoint and modular boundary candidate](STEP4A_630_CHECKPOINT.md).
