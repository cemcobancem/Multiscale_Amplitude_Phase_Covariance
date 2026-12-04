# Paper I Option B — modular information geometry and clock obstruction

Owner chose Option B on 3 December 2026: seek a correct distinct mathematical contribution, not an unsupported physical discovery. This document is a proposed research direction with analytic arguments, not a verified Lean result or a priority claim. Retain all earlier gates.

## Candidate 1: repair the dimensional obstruction with physical state data, not an inserted spacetime metric
Define the four-real-dimensional parameter space P = T² × S, where S consists of real symmetric positive definite 2×2 matrices H of determinant 1 (two shape parameters, fixed area). Use dimensionless angles and H; any physical length scale is separate. Define normalized pure states in l²(Z²):
p_H(n) = Z(H)^(-1) exp(-b n^T H^(-1)n), psi_(theta,H)(n) = sqrt(p_H(n)) exp(i n^T theta), b>0.
For tangent (a,K), K symmetric with tr(H^(-1)K)=0, put q_K(n)=n^T H^(-1) K H^(-1)n. The amplitude score is b(q_K-E q_K)/2; the centered phase slope is n^T a (mean zero). Therefore the real quantum geometric tensor is
h((a,K),(a',K')) = Cov(n^T a,n^T a') + (b²/4)Cov(q_K,q_K').
Full rank proof: p_H(n)>0 on the whole lattice. A zero linear variance makes n^T a constant, hence zero by n=0 and a=0 by e1,e2. A zero quadratic variance makes q_K constant, hence zero at n=0; e1,e2,e1+e2 force every entry of H^(-1) K H^(-1) to vanish and K=0. Both blocks are PSD and their sum is PD. Exponential decay on compact subsets of SPD matrices justifies differentiated lattice sums, but the full analytic proof and formalization are still owed. By parity, the imaginary cross covariance of the odd phase slope and even score vanishes. The full real QGT thus has four independent directions without a negative eigenvalue. The 4D space is a state-parameter manifold, not automatically spacetime.

Under U in SL(2,Z), theta'=U theta, H'=U^(-T) H U^(-1), n'=U^(-T)n. Then n'^T theta'=n^T theta and n'^T (H')^(-1)n'=n^T H^(-1)n. The state is relabeled by a parameter-independent unitary permutation; QGT is covariant. H here is the direct metric on the angle torus. Square and hexagonal fixed matrices must be chosen for this action.

## Candidate 2: modular fixed-point clock no-go (primary contribution target)
For invariant positive h on P, ask whether a smooth equivariant covector u and finite invariant lambda can produce g=h-lambda u⊗u with Lorentz signature everywhere. At the square point (theta=0,H=Id) the stabilizer S=[[0,-1],[1,0]] acts on the tangent angular plane by S and on the trace-free symmetric shape plane by K -> S K S^T = -K. Thus D S has no +1 eigenvector or covector. Equivariance forces u=0 at this point and g=h there. By continuity, for smooth finite lambda the quantity lambda h^(-1)(u,u) remains below 1 in a neighborhood. The construction cannot be globally Lorentzian. This is stronger than the rank-two fixed-torus pullback obstruction: the underlying information metric now has rank four.

At the hexagonal fixed point take A=[[0,-1],[1,1]] and H=(2/sqrt(3))*[[1,1/2],[1/2,1]], so A^T H A=H and H is fixed by the specified action. A acts as a rotation through 60 degrees in the angular plane after using an H-orthonormal basis. Its action on the trace-free shape plane is a rotation through 120 degrees (up to orientation). No real eigenvalue +/-1 occurs in either plane. Any A-invariant symmetric nondegenerate form g has h-selfadjoint representative B=h^(-1)g commuting with A. If index(g)=1, its one-dimensional negative eigenspace is invariant under A, which would give a real eigenvalue +/-1, contradiction. Hence no invariant Lorentzian form at this fixed point, even outside the rank-one ansatz. At the square point index-one forms may exist but an invariant future cone cannot: with invariant h the negative line has S eigenvalue -1, reversing its time orientation. This latter claim is conditional on invariant h and g at the point; prove with the spectral theorem. A generic finite stabilizer argument is established mathematics; the exact combination and application require originality review.

The zero-angle section is included by hypothesis. Removing fixed points, restricting the modular group, adding a reference field transforming nontrivially, or keeping physical spacetime separate can evade the stated hypotheses. These are research alternatives, not proven physical mechanisms. Do not infer that the physical universe has signature changes from a state-space fixed point. No relation between this parameter manifold and physical spacetime has yet been established.

## Novelty and literature gate (initial search, not exhaustive)
- Mukohyama and Uzan, From configuration to dynamics (2013), https://doi.org/10.1103/PhysRevD.87.065020 : prior emergent Lorentz signature from positive metric/clock fields; do not claim rank-one signature as novel.
- Agostini and Améndola, Discrete Gaussian Distributions via Theta Functions, https://doi.org/10.1137/18M1164937 : prior lattice Gaussian/ theta structure; do not claim exponential-family covariance as novel.
- From classical to quantum information geometry: a guide for physicists, https://doi.org/10.1088/1367-2630/aceb14 : established QGT.
- A note on moduli spaces of conformal classes for flat tori of higher dimension and on their conformal multiplication, https://doi.org/10.1007/s00209-020-02679-2 : known square/hexagonal elliptic symmetry.
- Compact Lorentz manifolds with local symmetry, https://math.uni.lu/~melnick/docs/artfinalrev.pdf : related isotropy and invariant timelike vectors; check precise theorem overlap before asserting priority.
- Mukohyama et al., Emergent Lorentzian dispersion relations from a Euclidean scalar-tensor theory, https://doi.org/10.1103/zylg-s8lf : recent prior clock-field construction.

Potential contribution: a combined rank-completion and modular isotropy no-go for a specifically defined toroidal quantum information model, with explicit evasion conditions and operational tests. It may still be a corollary of existing results; undertake systematic comparison of universal elliptic curve, orbifold isotropy, equivariant line bundles, quantum information on theta states, and disformal gravity. If equivalent prior result exists, narrow or change the theorem target.

## Implementation and falsifiability gates
1. Correct and certify 630 targets; do not add Lean declarations during stabilization.
2. Step 4A finalize scope and assumption audit; preserve main until paired verification and review.
3. Step 4B formalize matrices S,A, SPD fixed-area tangent space, modular action, fixed points, tangent representation and exact no-invariant-covector theorem. Start with finite-dimensional matrix algebra, then connect to the actual torus/manifold model.
4. Step 4C derive normalizability and smoothness of the infinite lattice model, QGT block formula, strict positivity, modular covariance, finite-sum truncation error. Numerically cross-check the analytic results with finite differences of normalized state overlaps, not just the same covariance formula.
5. Step 4D prove the stronger hexagonal no-go and square time-orientation obstruction. Evaluate evasion by independent reference structure and whether it can be physically justified without inserting a time direction. Avoid claiming a derived clock if the obstruction holds.
6. Step 4E apply existing conservation results only once metric and mapping hypotheses are independently supplied. Step 4F: operational state-preparation and QGT tomography can test the model formula/positivity and covariance; this is standard quantum mechanics and not a test of new gravity. A separate independently specified clock or dynamical coupling must yield a discriminating observable, or report a scoped no-go. Existing visibility ansatz is not unique to BBGM.
7. Manuscript contribution gate: prove and formalize the combined result, establish novelty relative to literature, distinguish model from physical spacetime, and report reproducible calculations and limitations. No publication guarantee.

## 630 checkpoint entry
The actual fixed torus manifold obstruction is verified. The first modular tangent algebra candidate is in Step4AModularBoundary.lean. See [checkpoint and scope review](STEP4A_630_CHECKPOINT.md). The full geometric identification and originality review remain open.

## Refined hexagonal no-go proof plan
[Exact invariant-form classification](PAPER_I_HEX_INVARIANT_FORM_SPEC.md) replaces the need for an abstract spectral-theorem proof at this stage. All invariant symmetric forms are parametrized by two scalar coefficients, with determinant 9 a² b²/16 and even index whenever nondegenerate. The statement is analytically checked but remains a future Lean implementation after 643-target stabilization.

## 659 checkpoint and finite information rank
The explicit hexagonal invariant Lorentzian obstruction is verified. See [finite lattice rank certificate and independent numerical benchmark](STEP4A_659_CHECKPOINT.md). The full state-space theorem, infinite lattice analytic control and physical dynamics remain open.

## 670 checkpoint
Finite lattice strict information positivity is verified. The next finite normalized complex component derivative candidate is in Step4AFiniteState.lean. See [checkpoint and scope](STEP4A_670_CHECKPOINT.md).

## 685 checkpoint
Normalized finite state component derivatives are verified. The new directional projective tensor candidate in Step4AProjectiveState.lean links the actual finite Hilbert lift to the existing QGT and proves a strict-positivity criterion. See [checkpoint and scope](STEP4A_685_CHECKPOINT.md). The full four-dimensional family and physical mechanism remain open.
