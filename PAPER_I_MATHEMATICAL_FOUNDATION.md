# Paper I — scientific mathematical foundation

## 1. Information–phase covariance (Steps 1–2)

Let $q_j\ge0$, $Q_0=\sum_jq_j>0$, $p_j=q_j/Q_0$, and $a_j,b_j$ real slope variables. Weighted centering gives

$$
\sum_jq_ja_jb_j=Q_0\bar a\bar b+\sum_jq_j(a_j-\bar a)(b_j-\bar b).
$$

The analogous sum of two such second moments is the amplitude–phase residual decomposition. Nonnegative weights make its residual quadratic form PSD. For nested blocks with block means $\bar a_B$ and global mean $\bar a$,

$$
\sum_B\sum_{j\in B}q_j(a_j-\bar a)^2=
\sum_B\sum_{j\in B}q_j(a_j-\bar a_B)^2+
\sum_B Q_B(\bar a_B-\bar a)^2.
$$

The formal nested theorem assumes centered block sums vanish and nonnegative weights for monotonicity. This motivates scale-dependent modelling, not a physical renormalization group. Mean-only closure can lose essential stress information; the formal closure witness is scoped to its hypotheses.

For differentiable normalized complex state $n(x)$, horizontal projection $P_n=I-|n\rangle\langle n|$ gives

$$
Q_x(u,v)=\langle P_nDn_x[u],P_nDn_x[v]\rangle.
$$

Under $n\mapsto e^{i\chi}n$, the extra derivative is vertical, removed by $P_n$. The tensor is gauge invariant, with symmetric PSD real part and antisymmetric imaginary part. The Berry connection convention $A=-i\langle n,dn\rangle$ gives $F=dA=2\operatorname{Im}Q$ with inner product conjugate-linear in the first argument. Nonzero polar component slopes yield the Fisher/4 and phase covariance splitting in the README. Exact formal hypotheses, especially at component zeros, are in the Lean source. The global projective manifold construction is finite-dimensional; it is not physical spacetime.

Traceability: Covariance.lean — weighted_covariance, weighted_cross_covariance, nested_monotonicity, amplitude_phase_tensor, amplitude_phase_residual_psd, projectiveTensor, projective_tensor_gauge_fderiv, projective_tensor_reparam, projective_tensor_nonnegative, projective_tensor_normalized_covariance, projective_polar_covariance, no_mean_only_closure. See Step 2 baseline for atlas and tangent construction.

## 2. Lorentzian geometry and connection (Steps 3A–3C)

Assume a real four-dimensional smooth manifold $M$, symmetric smooth metric $g$, Lorentz signature $(-+++)$. In the final intrinsic conservation theorem Hausdorffness and chartwise smoothness are explicit; signature is by pointwise linear congruence to Minkowski. Neither dimension nor signature is derived from the projective tensor.

The inverse satisfies $g^{\mu\rho}g_{\rho\nu}=\delta^\mu_\nu$. The Levi-Civita construction is

$$
\Gamma^\rho_{\mu\nu}=\frac12g^{\rho\sigma}(\partial_\mu g_{\nu\sigma}+\partial_\nu g_{\mu\sigma}-\partial_\sigma g_{\mu\nu}),
$$
$$
(\nabla_XY)^\rho=X^\mu\partial_\mu Y^\rho+\Gamma^\rho_{\mu\nu}X^\mu Y^\nu.
$$

Torsion vanishes and $\nabla g=0$. The inhomogeneous coordinate transformation is essential: connection coefficients are not tensor components. Step 3C establishes actual manifold connection laws, compatibility, smooth closure and uniqueness among the stated admissible operators; see STEP3C_BASELINE_V1.0.md. This is the connection used by Step 3D, not an independent ansatz.

## 3. Curvature, contraction and conservation (Step 3D)

Use the convention

$$
R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z,
$$
$$
R^\ell{}_{kij}=\partial_i\Gamma^\ell_{jk}-\partial_j\Gamma^\ell_{ik}+
\Gamma^m_{jk}\Gamma^\ell_{im}-\Gamma^m_{ik}\Gamma^\ell_{jm}.
$$

Set $K(X,Y,Z,W)=g(R(X,Y)Z,W)$. It is skew in the first and last pairs, has pair exchange symmetry and satisfies algebraic cyclic Bianchi. The actual derivative $\nabla R$ satisfies multilinearity and chart transport; differentiated lowered symmetries follow from metric compatibility.

$$
(\nabla_AR)(X,Y)Z+(\nabla_XR)(Y,A)Z+(\nabla_YR)(A,X)Z=0.
$$

The Ricci contraction is $\operatorname{Ric}(Y,Z)=\operatorname{tr}[X\mapsto R(X,Y)Z]$. The trace of a connection commutator vanishes, $\operatorname{tr}(AB-BA)=0$, so the actual Ricci derivative equals the trace of the curvature derivative. Metric-compatible raising gives the scalar derivative

$$
d\mathcal R(A)=\operatorname{tr}_g[(\nabla_A\operatorname{Ric})].
$$

For pseudo-orthonormal frame $e_i$ with signs $\epsilon_i=(-1,+1,+1,+1)$,

$$
\operatorname{div}_g\operatorname{Ric}(V)=\sum_i\epsilon_i(\nabla_{e_i}\operatorname{Ric})(e_i,V)=\tfrac12d\mathcal R(V).
$$

The Einstein tensor $G=\operatorname{Ric}-\frac12g\mathcal R$ satisfies

$$
(\nabla_AG)(U,V)=(\nabla_A\operatorname{Ric})(U,V)-\tfrac12g(U,V)d\mathcal R(A),\qquad\operatorname{div}_gG=0.
$$

The inverse metric is not treated as constant; raising and differentiating commute because the connection is metric-compatible. Zero divergence uses the actual intrinsic Einstein representative and equality on a chart neighborhood. All three slots of its derivative transform under actual frame change. Direct intrinsic Ricci and scalar representative derivative bridges and Ricci/Einstein derivative multilinearity are now verified in Step3DClosure.lean.

| Result | Lean evidence (MicroMacro namespace) |
|---|---|
| Coordinate curvature and flat limit | Step3D.lean: coordinateRiemann, minkowski_riemann_zero, minkowski_ricci_zero, minkowski_scalar_curvature_zero, minkowski_einstein_zero |
| Actual intrinsic curvature and symmetries | Step3DIntrinsic.lean; Step3DSymmetry.lean |
| Differential Bianchi | Step3DBianchiIntrinsic.lean: chart_intrinsic_differential_bianchi |
| Derivative tensoriality and transport | Step3DBianchiTensor.lean: chart_intrinsic_curvature_partial_frame_transport |
| Differentiated symmetries and double contraction | Step3DLoweredDerivative.lean; Step3DContractionAlgebra.lean: chart_intrinsic_lowered_double_contraction |
| Ricci derivative | Step3DRicciDerivative.lean: chart_ricci_covariant_partial_trace |
| Scalar derivative | Step3DScalarDerivative.lean: chart_scalar_derivative_lorentz_frame |
| Contracted Bianchi | Step3DContractedBianchi.lean: chart_intrinsic_contracted_bianchi |
| Einstein divergence | Step3DEinsteinConservation.lean: chart_intrinsic_einstein_conservation |
| Full Ricci, scalar and Einstein transport | Step3DDerivativeTransport.lean: chart_intrinsic_ricci_partial_frame_transport, chart_intrinsic_scalar_derivative_transport, chart_intrinsic_einstein_partial_frame_transport |

The [545 ledger](STEP3D_545_AXIOM_AUDIT.tsv) records verified names and dependencies. See the [final review](STEP3D_FINAL_REVIEW.md).

### Nonflat regression
The metric $ds^2=-dt^2+dx^2+dy^2+(1+x^2)^2dz^2$ has an actual constructed inverse and Christoffel coefficients. At the origin, $R^x{}_{zxz}=-2$, $R_{xx}=R_{zz}=-2$, $\mathcal R=-4$, and $G_{tt}=-2$ are verified. The theorem benchmark_constructed_conservation verifies divergence zero throughout the coordinate domain. These are mathematical regression results, not evidence that BBGM generates this metric.

## 4. How Step 4 reuses the foundation

For a smooth map $F:M_4\to N$ into a positive metric space, $h=F^*H$ satisfies $h(v,v)=H(dF(v),dF(v))\ge0$, and $\operatorname{rank}h\le\dim N$ for finite-dimensional $N$. A fixed 2D torus cannot supply a full-rank 4D Lorentz metric through this construction.

For positive definite $h$, nonzero covector $u$, and positive $\lambda$, a candidate algebraic modification is

$$
g=h-\lambda u\otimes u,\qquad \lambda h^{-1}(u,u)>1
$$

for index one; equality gives degeneracy. This is a known rank-one signature criterion, not a physical derivation of $u,\lambda,h$. Their units and clock interpretation must be justified independently. A compact torus alone cannot supply a globally strictly increasing continuous real-valued clock along a periodic orbit.

Internal angles $\theta\in\mathbb R^2/(2\pi\mathbb Z^2)$ and modulus $\tau\in\mathbb H$ are distinct from physical time $t$ and quantum phase $\phi$. Under $\theta'=U\theta$ for $U\in SL(2,\mathbb Z)$, $H'=U^{-T}HU^{-1}$ and $n'=U^{-T}n$; consequently $n'^TH'^{-1}n'=n^TH^{-1}n$. The free-field mass benchmark in the README is conditional on a specified internal operator and scale. Neither the torus nor F-theory proves two physical times.

If Step 4 constructs a valid metric $g_{\rm eff}$, the reuse contract is:
1. Prove the real 4D smooth manifold and chart conditions, or state them as retained effective inputs.
2. Independently derive or justify $g_{\rm eff}$, symmetry, nondegeneracy, signature and regularity.
3. Instantiate the verified Levi-Civita, curvature and conservation theorems. Conservation becomes a consistency consequence, not a premise to force.
4. Compute independent curvature, clock and spectral observables; recover established physical limits.
5. If proposing field equations $G+\Lambda g=(8\pi G_N/c^4)T$, separately justify dynamics, coupling, source and controlled limits. The Bianchi identity alone does not imply these equations. For constant $\Lambda$, metric compatibility makes the geometric left-hand side divergence-free, imposing conservation on a proposed source as a consistency condition.

## 5. Evidence and scientific scope

Lean checks proof terms relative to theorem hypotheses and permitted axioms. It cannot establish that hypotheses describe nature. Classical chart covariance is not quantum diffeomorphism invariance. Physical classical limits, Hamiltonian or alternative quantum dynamics, matter coupling, entropy and UV behavior remain explicit research obligations. The proposed interferometry model must distinguish itself from conventional dephasing. See the evidence register and protocol.

Known results are benchmarks. The publication gate is a distinct nontrivial theorem or physically discriminating prediction and independent review of novelty, assumptions, noncircularity and evidence.
