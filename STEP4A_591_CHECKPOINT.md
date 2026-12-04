# Step 4A — 591 verified declarations and general adapted frame candidate

3 December 2026. Runs #286 (46955153023) and #287 (46955165836) completed successfully on acbdea8d83f2caea4bcb80e1e1a5e95aeffca7e3. Both reports agree for all 591 targets, including all 579 preceding dependencies. 495 theorems and 96 definitions. No unauthorized dependencies. Permanent cumulative ledger and source retained.

The next 7 theorem candidates construct an auxiliary real inner product from the positive form, extend the normalized dual vector to an orthonormal basis using Mathlib's finite-dimensional basis extension, calculate the actual rank-one modified entries, extend to bilinear pairings and construct an invertible frame for the general supercritical case. Total 598. The final frame theorem does not assume an adapted basis. The dual vector is determined uniquely by the positive form and covector; physical origin of the form/covector is not derived. The general theorem is pointwise; smooth fields, actual torus manifold tangent maps and a separate nonzero-curvature regression remain open. No physical novelty claim. Candidate verification pending; no merge.

## Stabilization of #288 and #289
Both failed during early compilation of Step4AAdapted.lean with identical diagnostics. Specify the scalar field explicitly for the local norm and normed-space construction. Normalize the dual using denominator clearing and the existing square-root-square equality, without rewriting the square-root argument. Supply the reverse index inequality for off-diagonal entries. Make the singleton conditional simplification robust. All seven theorem statements and the complete 591 verified baseline remain unchanged. No new declarations or assumptions; corrected full CI and cumulative dependency audit required before further extension. No merge.

## Stabilization of #290 and #291
Both runs failed only at the singleton membership deductions in lines 54–55. The earlier scalar inference, normalized dual and off-diagonal fixes no longer produce errors. Replace broad simplification of subtype membership by Set.mem_singleton_iff.mp with explicitly typed membership proofs. This avoids the simplifier reducing the hypothesis to True. Preserve all seven theorem statements, existing proof sources, 591-declaration ledger and complete audit pipeline. Corrected CI remains required before expansion or merge.

See [598 verified checkpoint and curvature candidate](STEP4A_598_CHECKPOINT.md).
