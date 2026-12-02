# Step 4A — Information-to-spacetime obstruction and minimal bridge requirements

Research specification only. Implementation gated by Step 3D v1.0 integration and successful main CI. Preserve all 545 frozen declarations.

## A1. Positive-semidefinite obstruction
For a normalized differentiable state and tangent vector $v$,
$$
\operatorname{Re}Q(v,v)=\|P_\psi D\psi[v]\|^2\ge0.
$$
For a real linear map $L$, a positive-semidefinite metric $H$ gives $h(v,v)=H(Lv,Lv)\ge0$. No negative timelike direction. Connect the theorem to the actual Step 2 tensor, not a separately stipulated PSD matrix.

## A2. Fixed two-torus rank obstruction
For $L:\mathbb R^4\to\mathbb R^2$, $h=L^THL$ has rank at most two and a nontrivial kernel. An ordinary pullback from a fixed two-dimensional target cannot produce nondegenerate 4D Lorentz geometry. Additional fields, varying moduli or dynamics change the hypotheses and require separate study.

## A3. Minimal signature modification
For positive definite $h$, nonzero covector $u$, $\lambda>0$, set
$$
g=h-\lambda u\otimes u,\qquad s=\lambda h^{-1}(u,u).
$$
Prove positive definiteness for $s<1$, degeneracy for $s=1$, and exactly one negative direction for $s>1$. Verify concrete witnesses. This known rank-one criterion does not derive time; the choice of $u,\lambda$ needs independent physical justification.

## A4. Gauge and operational requirements
Preserve common-phase invariance and coordinate covariance. Identify gauge-invariant quantities, independent physical assumptions, units and clock interpretation. Prove smooth nondegenerate 4D Lorentz metric before applying Step 3D. Internal periodic angles are not established physical clocks. Bianchi identities alone do not supply dynamics.

## Acceptance
- Explicit domains, hypotheses, theorem statements and counterexamples to overbroad claims.
- Positive, singular and Lorentzian witnesses.
- Pinned Lean compilation and all 29 historical ledgers after integration.
- Literature comparison before claiming novelty; standard rank and signature results are benchmarks.
- Record minimal additional independent physical structures needed for Step 4B–E; reject circular assumptions.
- Step 4F requires a quantitative discriminating observable. A no-go result is acceptable; no experimental prediction follows merely from these obstructions.
