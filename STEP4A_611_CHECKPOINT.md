# Step 4A — 611 verified declarations; general smooth-field candidate

3 December 2026. Push #294 (47054189992) and PR #295 (47054195558) passed on c552bd00190f6293b78b34d1a0a5007616fd1ae8. Complete dependency reports agree for all 611 targets (514 theorems, 97 definitions), including the 598 earlier dependencies. All 13 curvature targets are certified. The origin benchmark gives R(1,0,0,1)=1, Ricci diag(1,-1,0,0), scalar -2 and Einstein diag(0,0,1,1) in the repository convention.

New 10 candidates (9 theorems, one definition), 621 total. Define actual coordinate entries of rank-one bilinear fields, prove their coordinate pairing, symmetry, signature from the general adapted-frame theorem, component regularity, constructed inverse data in the analytic global interface, and Einstein conservation on a smooth open domain. The latter requires globally defined symmetric fields, pointwise positivity and supercritical strength on the domain, and C-infinity component regularity at every point therein. The dual witness is algebraically determined by h and u; no smooth frame selection is assumed or proved. Add simultaneous linear pullback covariance. All results are conditional, not a derivation of physical time or matter. No merge; candidate verification pending.

Remaining: actual torus manifold tangent-map integration; explicit coordinate/gauge and operational assumptions; novelty comparison, acceptance review, final freeze. Main unchanged.

## Stabilization of runs #296 and #297
Both failed during early compilation with identical diagnostics: residual equalities between equivalent Fin 4 numeral representations in the standard coordinate expansion, and an unclosed real inequality 1 < 0 in the nonzero-covector proof. Close the finite index equalities by definitional equality or congruence and decidability; use norm_num to discharge the impossible inequality. All ten declaration statements, all 611 preceding declarations, the permanent ledgers, and the full audit pipeline remain unchanged. Corrected CI is required before expanding the inventory or merging.

See [621 verified checkpoint and torus candidate](STEP4A_621_CHECKPOINT.md).
