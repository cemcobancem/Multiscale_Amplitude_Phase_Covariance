# Step 4A — verified 559-declaration checkpoint

2 December 2026. Push #276 (46907395834) and PR #277 (46907406353) succeeded on 94fc80be74a5f11bc448c27c5d07601ec8711033. Both logs were compared against the 545-entry baseline and each other; 559/559 dependency sets match, 467 theorems, 92 definitions. Allowed axioms only: propext, Classical.choice, Quot.sound. Frozen source Step4A.lean and all previous ledgers retained. [Cumulative ledger](STEP4A_559_AXIOM_AUDIT.tsv).

New candidate adds ten theorems for pointwise rank-one signature: symmetric form, dual positivity, direct decomposition, exact diagonal split, subcritical positivity, critical PSD, supercritical negative direction, kernel positivity, off-critical nondegeneracy, and 3D kernel in 4D. Combined, the last results would give a negative line and positive 3-plane in the supercritical case; actual normalized frame / Step 3A signature bridge and concrete witnesses still owed. No claim of physical time or original theorem. Candidate total 569; verification pending. Main remains frozen.

## Stabilization of runs #278 and #279
Both failed in the early build at the same residual goal in step4a_covector_decompose: `u v * (1 - 1) = 0`. Close the field_simp residual with ring. The two dependent positivity proofs are unchanged. Remove an unused simp argument. All ten theorem statements and the 559 verified declarations are preserved. Add a frozen hash check for the cumulative 559 ledger; full CI remains mandatory. Corrected run results pending.

See [569 verified checkpoint](STEP4A_569_CHECKPOINT.md).
