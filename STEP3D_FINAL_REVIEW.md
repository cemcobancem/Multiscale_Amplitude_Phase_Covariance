# Step 3D — final scope review, 1 December 2026

Repository-based internal review of the original five gates in [STEP3D_CURVATURE.md](STEP3D_CURVATURE.md) at verified source 8cafe63b142fd1b00590827539e06a488ea02d81; not independent peer review.

| Original gate | Evidence | Assessment |
|---|---|---|
| 1. Actual curvature, multilinearity, locality, chart independence | Step3DTensor, Step3DIntrinsic, Step3DSymmetry, Step3DRicciAtlas, Step3DRealization | Core verified under stated hypotheses |
| 2. First Bianchi, metric symmetries, Ricci symmetry | Step3DSymmetry, Step3DRicciIntrinsic | Verified |
| 3. Actual second Bianchi, contraction and Einstein divergence | Step3DBianchiIntrinsic, Step3DBianchiTensor, Step3DLoweredDerivative, Step3DContractionAlgebra, Step3DRicciDerivative, Step3DScalarDerivative, Step3DContractedBianchi, Step3DEinsteinConservation, Step3DDerivativeTransport | Principal theorem and transport verified; direct Ricci/scalar representative derivative correspondence and explicit Ricci/Einstein slot linearity to close |
| 4. Flat and nonflat benchmarks, contraction and signs | Four Minkowski regression theorems in Step3D; signed contractions verified | Flat verified; no nonflat metric regression declaration located in audited inventory. Analytic target provided in STEP3D_NONFLAT_BENCHMARK.md |
| 5. Dependencies, completeness and consolidation | 508/508 across #247/#248; all 26 ledgers | Audit passed; freeze workflow needs CI; final merge blocked by outstanding scope gates |

## Minimal closure
- Prove equality of intrinsic Ricci and scalar chart representatives with the corresponding local functions on a chart neighborhood, then derivative germ correspondence. Existing pointwise transport provides the inputs.
- Derive Ricci and Einstein slot linearity from curvature trace and Einstein product rule rather than assume tensoriality.
- Construct concrete smooth nonflat Lorentzian metric, prove regularity/signature and nonzero curvature and contraction regression using actual constructed inverse and coefficients, not a freely chosen jet. Instantiate conservation in a nonzero Einstein tensor example if possible.
- Review exact hypotheses, signs, end-to-end scope. Freeze final inventory, require successful push/PR checks including every old ledger, consolidate v1.0 and merge only after gates and applicable owner approval. Check fresh main CI before Step 4A.
No further broad classical development outside these closure tasks. Geometry is conditional on the supplied metric; emergence and physical dynamics remain open.

## Implementation update
The representative bridges and slot-linearity proofs have been submitted in Step3DClosure.lean (18 candidate declarations; see STEP3D_CLOSURE_SCOPE.md). They remain uncertified pending CI. The nonflat regression has not yet been formalized.

## Latest closure update
526 declarations passed #253/#254/#256; all 27 prior ledgers passed. Direct representative bridges and slot-linearity theorems are verified; see STEP3D_526_CHECKPOINT.md. The nonflat benchmark has now been submitted as a candidate in Step3DNonflatBenchmark.lean. Final release remains gated by successful verification and review.
