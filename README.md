# Information–Phase Covariance and Effective Spacetime Geometry

**BBGM research programme — Paper I:** Modular phase structures, mathematical constraints and experimental tests (working subtitle).

This repository contains Lean 4 formalization and scientific research records investigating whether information and phase structure can constrain or generate effective spacetime geometry. It is a research programme, not an established quantum gravity theory. We distinguish mathematical theorems, physical hypotheses and experimental evidence.

## Status — 3 December 2026

**Step 3D mathematical scope complete: 545 verified declarations (455 theorems, 90 definitions).** [Push #267](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46840896677) and [PR #268](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46840906634) passed at source beecb48fac48e47af6363d962289b705faa954df. All 545 dependencies agree, all 526 preceding dependencies and 28 historical ledgers are preserved, and no unauthorized axioms are reported. [Final checkpoint](STEP3D_545_CHECKPOINT.md) · [audit ledger](STEP3D_545_AXIOM_AUDIT.tsv) · [scope review](STEP3D_FINAL_REVIEW.md) · [v1.0 release record](STEP3D_BASELINE_V1.0.md). PR #21 was merged; fresh [main CI #273](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46881999774) passed. Step 4A candidate development is now permitted. See [candidate scope](STEP4A_CANDIDATE.md); no new proof is certified until its CI passes.

**Step 4A research branch:** 621 audited declarations (523 theorems, 98 definitions) verified in [#298](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/47064118354) and [#299](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/47064127980). See [checkpoint](STEP4A_621_CHECKPOINT.md) and [publication readiness](PAPER_I_PUBLICATION_READINESS.md). The 630-target torus tangent candidate is not yet certified. Main remains at the frozen Step 3D release.

## 1. The scientific question

For complex amplitudes $\psi_j=A_j e^{i\phi_j}$, amplitude and phase variations carry information that is lost by keeping only their means. For normalized nonnegative weights $p_j$, define $\langle a\rangle=\sum_jp_ja_j$ and

$$
\operatorname{Cov}_p(a,b)=\sum_jp_j(a_j-\langle a\rangle)(b_j-\langle b\rangle).
$$

For a normalized differentiable state family, the horizontal quantum geometric tensor has the standard form

$$
Q_{\mu\nu}=\langle \partial_\mu\psi\mid(1-|\psi\rangle\langle\psi|)\partial_\nu\psi\rangle.
$$

Its real part is positive semidefinite and the projection removes the redundant common phase. On nonzero polar components, with $p_j=|\psi_j|^2$, $\alpha_{j\mu}=\partial_\mu\log A_j$, $\beta_{j\mu}=\partial_\mu\phi_j$,

$$
\operatorname{Re}Q_{\mu\nu}=\sum_jp_j\alpha_{j\mu}\alpha_{j\nu}+\operatorname{Cov}_p(\beta_\mu,\beta_\nu).
$$

The first term is one quarter of the classical Fisher information on the nonzero support where logarithmic slopes are defined. The intrinsic formulation is required at component zeros. These are mathematical identities, not evidence of extra physical time directions.

## 2. Why build classical geometry first?

A proposal for emergent spacetime must eventually produce a smooth nondegenerate Lorentzian metric $g$, and the geometry built from it must be consistent. We have formally verified the classical dependency chain:

$$
g\longrightarrow\nabla\longrightarrow R(X,Y)Z\longrightarrow\operatorname{Ric},\mathcal R\longrightarrow G.
$$

The connection is torsion-free and metric-compatible; its coefficients are

$$
\Gamma^\rho_{\mu\nu}=\tfrac12g^{\rho\sigma}(\partial_\mu g_{\nu\sigma}+\partial_\nu g_{\mu\sigma}-\partial_\sigma g_{\mu\nu}).
$$

Our curvature convention is $R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$. With $\operatorname{Ric}(Y,Z)=\operatorname{tr}[X\mapsto R(X,Y)Z]$, $\mathcal R=g^{\mu\nu}R_{\mu\nu}$, the Einstein tensor is

$$
G_{\mu\nu}=R_{\mu\nu}-\tfrac12g_{\mu\nu}\mathcal R.
$$

The differential Bianchi identity and its contraction yield

$$
\nabla^\mu R_{\mu\nu}=\tfrac12\nabla_\nu\mathcal R,\qquad
\boxed{\nabla^\mu G_{\mu\nu}=0}.
$$

The last identity is verified for the actual intrinsic Einstein tensor representative in arbitrary metric charts and Lorentz-orthonormal frames, on Hausdorff smooth real four-manifolds with the stated metric hypotheses. Full Ricci, scalar and Einstein derivative transport is also verified. These are **geometric identities**, not gravitational field equations; they neither determine $g$ from information nor establish quantum dynamics or stress-energy sourcing.

The concrete nonflat benchmark $ds^2=-dt^2+dx^2+dy^2+(1+x^2)^2dz^2$ verifies $\mathcal R(0)=-4$, $G_{tt}(0)=-2$ and vanishing chart Einstein divergence throughout the domain. Both flat and curved regression tests pass. This metric is not a vacuum solution or a BBGM prediction.

## 3. How BBGM will use this foundation

| Stage | Research task | Output or rejection gate |
|---|---|---|
| 4A | Information geometry limitations | PSD and rank obstructions; independently justify additional structures |
| 4B | Toroidal phase geometry | Distinguish physical time, internal angles, complex modulus and quantum phase |
| 4C | Modular symmetry and phase eigenmodes | Conditional spectral benchmarks and independent predictions |
| 4D | Effective time and causality | Operational clock, stable dynamics, independent Lorentz metric or no-go |
| 4E | Information-to-spacetime bridge | Discharge the metric hypotheses of Step 3D using a nontrivial model |
| 4F | Experimental falsifiability | Conventional benchmarks and a distinguishable quantitative observable |

For an internal two-torus $T^2_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$, $\operatorname{Im}\tau>0$, an ordinary pullback from a positive metric on a fixed torus cannot alone produce nondegenerate four-dimensional Lorentzian geometry: its rank is at most two and it remains positive semidefinite. A separate physically motivated mechanism is necessary.

For dimensionless angles and a positive internal metric $H$ with units of length squared, free scalar compactification gives the conditional benchmark

$$
-\Delta_Hu_n=\lambda_nu_n,\quad u_n=e^{in^T\theta},\quad
\lambda_n=n^TH^{-1}n,\qquad m_n^2=m_0^2+\frac{\hbar^2}{c^2}\lambda_n.
$$

This is known Kaluza–Klein-type mathematics, not a derivation of observed particle masses. F-theory motivates modular geometry, not a claim of two physical times or a completed F-theory embedding. Novelty requires an independent mathematical result or discriminating physical prediction beyond these baselines.

## 4. Three papers and evidence

Paper I develops mathematical and experimental foundations. Paper II investigates scale dependence and controlled effective limits. Paper III investigates quantum dynamics, matter coupling, time and gravitational consistency after the necessary prerequisites are established.

Published temporal diffraction, interference, neutron gravitational phase and equivalence-principle experiments constrain the programme. They are evidence for their demonstrated standard-physics results, **not direct evidence for BBGM**. Our proposed interferometer protocol remains unexecuted; visibility-only residuals can be equivalent to ordinary dephasing.

## 5. Documentation and reproducibility

| Document | Purpose |
|---|---|
| [Scientific mathematical foundation](PAPER_I_MATHEMATICAL_FOUNDATION.md) | Equations, hypotheses, Lean traceability and research use |
| [Research programme](RESEARCH_PROGRAM.md) | Paper I–III gates |
| [Scientific charter](PAPER_I_SCIENTIFIC_CHARTER.md) | Toroidal time, modular phase and mass hypotheses |
| [Final Step 3D review](STEP3D_FINAL_REVIEW.md) | Completeness, nonvacuity and release gates |
| [Nonflat benchmark](STEP3D_NONFLAT_BENCHMARK.md) | Verified nonflat sign and contraction regression |
| [Lean verification](LEAN_VERIFICATION.md) | Reproduce builds and audits |
| [Verification ledger](VERIFICATION_LEDGER.md) | Historical evidence |
| [Assumptions](PHYSICAL_ASSUMPTIONS_LEDGER.md), [emergence obligations](EMERGENCE_PROOF_OBLIGATIONS.md) | Separate formal premises from physical claims |
| [Evidence register](PAPER_I_EXPERIMENTAL_EVIDENCE.md), [experimental protocol](PAPER_I_EXPERIMENT_PROTOCOL.md) | Published experiments and candidate test |
| [Novelty and falsifiability](NOVELTY_AND_FALSIFIABILITY.md), [gravity obstacles](QUANTUM_GRAVITY_OBSTACLES.md) | Scientific acceptance |

Lean 4.24.0 and Mathlib v4.24.0 are pinned. Reproduce with:

```sh
lake update
lake exe cache get
lake build
lake env lean Step3DNonflatBenchmark.lean
```

CI checks the explicit audit inventory, historical dependency ledgers and frozen source hashes. The 545 count is cumulative explicit project audit inventory, not all imported Mathlib declarations or a percentage of physical theory completion.

### Historical baselines

[Step 2 v1.0](STEP2_BASELINE_V1.0.md) (174 declarations, PR #17); [Step 3A](STEP3A_BASELINE_V1.0.md) (198, PR #18); [Step 3B](STEP3B_BASELINE_V1.0.md) (217, PR #19); [Step 3C](STEP3C_BASELINE_V1.0.md) (323, PR #20; [main CI](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46124949894)). [Step 3D history](STEP3D_CURVATURE.md).

No proof of the Riemann Hypothesis, physical unification, black-hole microstate counting or completed quantum gravity theory is claimed.

## Option B research direction (3 December 2026)
See [candidate modular information geometry and clock obstruction](PAPER_I_OPTION_B_NOVELTY.md). This proposed rank-completion and modular fixed-point analysis is not yet certified or established as novel. The 630-target torus candidate is under compilation stabilization; 621 declarations remain verified.
