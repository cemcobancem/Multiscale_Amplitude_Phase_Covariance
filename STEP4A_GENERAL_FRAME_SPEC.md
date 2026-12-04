# Step 4A — next general-frame and nonconstant witness proof specification

Status: mathematical specification only. No new Lean declarations in this commit. Candidate 579 must pass full CI and reproduce the 569 observed dependency ledger before implementing these tasks.

## 1. General adapted frame (remove supplied-congruence hypothesis)
Let V = R^4, h a symmetric positive-definite real bilinear form, u a nonzero real covector, and e its h-dual: h(e,v)=u(v). Establish existence of e from finite-dimensional nondegeneracy, not an assumed physical direction. Normalize e0=e/sqrt(u(e)). Let K=ker u, dimension 3. Construct an h-orthonormal basis of K using the induced positive inner product (or verified Gram-Schmidt), and combine it with e0. Prove the resulting coordinate map E is a linear equivalence by spanning and independence. Prove h(Ev,Ew)=sum_i v_i w_i, u(Ev)=sqrt(u(e))*v_0. For s=lambda*u(e), prove the actual modified pairing in this basis is diag(1-s,1,1,1). Then apply the existing Step4AFrame normalization for s>1. Do not introduce frame existence as a new hypothesis of the final general theorem.

## 2. Additional rank obstruction
For a fixed 2D torus map L: R^4 -> R^2 and any bilinear H, the form L^T H L has a radical containing ker L. A single covector correction cannot remove this degeneracy: choose a nonzero vector in ker L intersect ker u, whose dimension is at least 1 (rank-nullity applied to the combined map (L,u): R^4 -> R^3). Prove this directly with the existing Step4A pullback and rank-one definitions, including indefinite H. This is a standard linear algebra obstruction, not a novel physics claim. A positive-definite four-dimensional h is a genuinely additional hypothesis; it cannot be taken to be the fixed-torus pullback itself.

## 3. Nonconstant smooth witness
Use dimensionless model coordinates and s(x)=2+(x_1)^2 so s>1 everywhere. Define g(x)=diag(1-s(x),1,1,1), prove actual smoothness and signature pointwise, then apply the verified chart constructed Einstein-conservation theorem with the explicit normalized frame. This checks geometric integration beyond a constant benchmark; it is not a prediction or a dynamical solution. A separate curvature calculation is required before claiming nonflatness in Lean.

## 4. Remaining physical obligations
Independent justification of u, lambda and h; gauge and coordinate covariance for the added fields, units, operational clock and causality. Step 4B must distinguish torus angles, modular parameter and physical time. No physical emergence claim follows from an algebraic signature flip. Complete review, paired CI and cumulative dependency freeze before consolidation.

The 579 entry gate has passed. See [579 checkpoint and new candidate](STEP4A_579_CHECKPOINT.md).
