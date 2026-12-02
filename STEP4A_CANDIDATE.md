# Step 4A — first formal candidate (2026-12-02)

Entry gate: [main CI #273](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46881999774) passed on df35cb4c7c80ba277c6e8d13b1199ba4fa758065. All 545 historical targets are preserved. This branch introduces 14 candidate declarations (12 theorems, 2 definitions), for 559 total explicit targets if verification succeeds. No claim of new verified theorems until CI and independent dependency comparison.

## Scope
- Actual Step 2 local and global projective tensors: diagonal norm-square, PSD obstruction, inherited phase gauge and coordinate covariance.
- Fixed two-dimensional target: rank-nullity yields kernel dimension at least two; an arbitrary bilinear pullback has a nonzero radical even if the target form is indefinite.
- Rank-one modification: unchanged on the covector kernel, dual-direction evaluation, critical radical. Positive-definite / singular / Lorentzian full classification and concrete witnesses remain open.
- The torus result is pointwise: a smooth map into a fixed real 2-manifold has a tangent map of this type. A full manifold bridge is still owed; this is not a claim about arbitrary varying-modulus models.

## Remaining gates
A3 full signature and nondegeneracy theorem, explicit witnesses, smooth field and operational assumptions; A4 gauge-invariant physical clock justification remains open. Literature comparison, full checkpoint ledger, freeze and review before Step 4B. No evidence for two physical times or quantum gravity is inferred.

The existing baseline audit runs unchanged. A separate audit checks every new candidate and emits a dependency TSV. Compare push/PR artifacts before recording a permanent checkpoint. No merge at this stage.

## Stabilization of #274/#275
Both runs failed during compilation of Step4A.lean only. The correction explicitly instantiates the preferred-chart vector model for the global tensor diagonal proof; bottom-submodule membership is eliminated by simplification instead of an invalid lemma name. All 14 declarations and mathematical statements remain unchanged. Early candidate compilation now precedes the full build; historical audit and the separate 14-target audit remain mandatory. Corrected execution results are pending.

See [verified 559 checkpoint and next candidate](STEP4A_559_CHECKPOINT.md).
