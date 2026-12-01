# Step 3D — curvature and geometric conservation

Starting baseline: main c590b4cbbf417506fe60e5eaf23d8268fea5e120, successful main run 46124949894, 323 certified declarations. All nine prior Lean modules and all five ledgers remain frozen.

## First checkpoint
Step3D.lean introduces actual coordinate derivatives of connection coefficients, Riemann curvature with convention R(X,Y)Z = ∇X∇YZ − ∇Y∇XZ − ∇[X,Y]Z, Ricci and scalar contractions, Einstein tensor expression, skew symmetry in curvature directions and flat Minkowski regression. 7 theorem candidates and 5 definitions; 335 total targets. Await both CI runs. Coordinate formulas are not yet intrinsic tensors.

## Remaining gates
1. Derive curvature from the actual Step 3C covariant derivative and prove multilinearity, germ locality and chart independence; impose and track sufficient differentiability.
2. First Bianchi identity from torsion freedom; metric-lowered curvature symmetries and Ricci symmetry.
3. Intrinsic covariant derivative of curvature and second Bianchi identity; derive contracted Bianchi and divergence-free Einstein tensor, with no conservation assumption.
4. Verify nonflat benchmark and flat limit; review actual tensor contraction and signs.
5. Audit all declarations against all five frozen ledgers; independent mathematical scope review and owner-approved consolidation.

Einstein field equations, a physical quantum-to-Lorentzian map, stress-energy sourcing, and empirical claims are not consequences of the geometric identities alone. No Step 3E or main merge without approval.

## Verified first checkpoint and second candidate checkpoint

Commit 4ccade19a86905cfb1442ce9d077e2f759a7dbca passed push 46126385940 and PR 46126390062; 335/335 clean in both, 670 reports each, exact agreement and all five earlier ledgers matched. Frozen evidence: STEP3D_335_AXIOM_AUDIT.tsv. Step3D.lean frozen at blob 4ebb428a44a86474559a781ed1ff7a0086f0ecea. Step3DBianchi.lean adds 5 theorem candidates and one definition (341 total): derivative symmetry from torsion-free coefficient fields, coordinate first Bianchi identity, metric-Christoffel specialization, intrinsic commutator and intrinsic skew symmetry under the stated metric regularity. Intrinsic tensoriality, agreement with coordinate curvature, and the second Bianchi identity remain outstanding. No merge.

## Certified 341 checkpoint and actual curvature tensor candidates

Commit 9d1a48c359a29bde298fbd29b6f1fd352f938ab6 passed push 46127436451 and PR 46127441230. All 341 declarations clean and exact cross-run agreement; all six prior ledgers matched. New frozen ledger STEP3D_341_AXIOM_AUDIT.tsv; Step3DBianchi.lean frozen at 0dac2ab381a1d6c4dc6adb4027922639301cec5f. Step3DTensor.lean adds 16 theorem candidates and 1 definition(s) (358 total). Actual local covariant commutator expansion, pointwise trilinearity, component basis comparison, field/covariant germ locality and smooth chart output, and canonical intrinsic commutator comparison are attempted. All new results await compilation. Intrinsic all-slot laws and arbitrary-chart curvature transformation, intrinsic first Bianchi and metric-lowered symmetries, curvature smooth closure, Ricci symmetry and differential Bianchi remain further obligations. No merge or later step.

## Certified 358 checkpoint and intrinsic tensor laws

Commit c62f9878bea200b0e6ee0cf34c4fe7503db839e4 passed push 46180542830 and PR 46180547564. All 358 declarations clean, 716 reports per run and exact agreement; all seven earlier ledgers matched. Frozen STEP3D_358_AXIOM_AUDIT.tsv; Step3DTensor.lean at f079a229c295a32d1cccbab7409b4fdbf9f77145. New Step3DIntrinsic.lean adds 20 theorem candidates and 1 definition (379 total), including actual intrinsic all-slot additivity/scalar linearity, point-value locality, first Bianchi via coefficient symmetry and actual derivatives, and smooth tangent-section closure. These await CI. Arbitrary-chart component comparison, metric-lowered symmetries, Ricci symmetry and differential Bianchi remain further obligations. No merge.

## Certified 379 checkpoint and symmetry candidates

Commit be67914eab81fb3f39b2c97800322e27ac6cefe2 passed push 46233116373 and PR 46233120472. All 379 declarations clean, 758 reports per run, exact agreement and all eight previous ledgers matched. Frozen STEP3D_379_AXIOM_AUDIT.tsv; Step3DIntrinsic.lean at 1d5527c0652bd7e47e2b1328b3bdf7e307c420b1. Step3DSymmetry.lean adds 13 theorem candidates and 1 definition (393 total). Actual arbitrary-chart comparison and overlap for smooth intrinsic fields; metric-skew curvature derived by differentiating LC compatibility and using Hessian symmetry; lowered skew and pair exchange plus lowered Bianchi. Await compilation; unrestricted fiber-level overlap, Ricci contraction symmetry, second and contracted Bianchi, conservation and nonflat benchmark remain obligations. No merge.

## Current status — 1 December 2026 (supersedes earlier candidate language)
508 declarations verified in #247/#248; principal geometric conservation and derivative transport achieved. See [508 checkpoint](STEP3D_508_CHECKPOINT.md), [final review](STEP3D_FINAL_REVIEW.md), and [nonflat regression](STEP3D_NONFLAT_BENCHMARK.md). Original benchmark and final release gates remain in force. No main merge or Step 4 start yet.
