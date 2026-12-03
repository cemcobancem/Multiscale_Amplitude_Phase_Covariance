# Step 4A — 630 verified declarations; Option B boundary candidate

3 December 2026. Push #302 (47078012944) and PR #303 (47078020845) passed on 2ae4fa0ec9d7c3b51f3cfcdca1de1b5dc530220a. Both dependency reports agree across 630 targets (531 theorems, 99 definitions), including all 621 earlier dependencies. The nine actual torus tangent results are certified. Permanent cumulative ledger and source preserved.

## Scope review
A1 actual Step 2 information metric positivity and common-phase gauge invariance; A2 actual product-circle torus manifold and pointwise pullback/common-kernel obstruction; A3 rank-one positivity, critical degeneracy, general adapted Lorentz frame and explicit flat/nonflat examples; A4 conditional smooth coordinate metric construction and conservation with simultaneous linear pullback covariance. These are the verified mathematical scope. A separate covector and strength are independent physical inputs, not derived from the QGT. Gauge invariance of the extra fields is a required condition, not a result about their physical origin. The fixed torus is an internal parameter space. No dynamics is inferred from Bianchi. The final release requires closure review and approval; main remains unchanged.

## Next boundary candidate
13 declarations (11 theorems, 2 definitions), 643 total. Explicit square and hexagonal determinant-one matrices, hex inverse and fixed metric congruences, shape congruences on the trace-free tangent coordinates, square action orbit cancellation and invariant covector vanishing, rank-one correction disappears at the square fixed point in this representation, and no nonzero real eigenvector for the hexagonal tangent action. These are candidates pending CI. They form the algebraic entry to Option B, kept on this branch as Step 4A closure/boundary work, not a Step 4B release. The actual variable-shape tangent manifold identification, proof that the positive state metric is invariant and full rank, and spectral argument for arbitrary invariant Lorentzian forms remain open. No priority or physics claim.

## Stabilization of #304/#305
Both early builds failed at four occurrences of matrix transpose on local notation (S2.transpose, A2.transpose, Ai2.transpose), with downstream unsolved goals. Replace those four occurrences by the explicit Matrix.transpose function. No changes to the intended mathematical statements, proof tactics, declaration inventory or historical audit ledgers. The other nine targets reported no compilation error. Corrected full CI still required. Next proof plan: [exact invariant-form classification](PAPER_I_HEX_INVARIANT_FORM_SPEC.md), checked analytically by symbolic algebra, not Lean-certified. No merge.

See [643 verified checkpoint and invariant-form candidate](STEP4A_643_CHECKPOINT.md).
