import Step4ANonlinearRank

/-! Explicit centered cross covariance and real bilinear metric of the
actual finite nonlinear state. No physical spacetime is assumed. -/
namespace MicroMacro
open scoped BigOperators

theorem step4b_exp_probability_centered_score {ι V : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z : ι → V → ℝ) (p u : V) (i : ι)
    (hz : ∀ j, DifferentiableAt ℝ (z j) p) :
    (1/2 : ℝ)*((step4bExpProbability z i p)⁻¹ *
      fderiv ℝ (step4bExpProbability z i) p u) =
      (1/2 : ℝ)*fderiv ℝ (z i) p u -
        ∑ j, step4bExpProbability z j p * ((1/2 : ℝ)*fderiv ℝ (z j) p u) := by
  rw [step4b_exp_probability_score z p u i hz, step4b_tilt_mean_eq]
  simp_rw [← step4b_exp_probability_any_tilt_zero z
    (fun j => (1/2 : ℝ)*fderiv ℝ (z j) p u) _ p]

theorem step4b_exp_hilbert_centered_covariance {ι V : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z theta : ι → V → ℝ) (p u v : V)
    (hz : ∀ i, DifferentiableAt ℝ (z i) p)
    (ht : ∀ i, DifferentiableAt ℝ (theta i) p) :
    let w := fun i => step4bExpProbability z i p
    let A := fun i => (1/2 : ℝ)*fderiv ℝ (z i) p u
    let C := fun i => (1/2 : ℝ)*fderiv ℝ (z i) p v
    let B := fun i => fderiv ℝ (theta i) p u
    let D := fun i => fderiv ℝ (theta i) p v
    let ac := fun i => A i - ∑ j, w j*A j
    let cc := fun i => C i - ∑ j, w j*C j
    let bc := fun i => B i - ∑ j, w j*B j
    let dc := fun i => D i - ∑ j, w j*D j
    (projectiveTensor (step4bExpHilbert z theta) p u v).re =
      ∑ i, w i*(ac i*cc i+bc i*dc i) ∧
    (projectiveTensor (step4bExpHilbert z theta) p u v).im =
      ∑ i, w i*(ac i*dc i-bc i*cc i) := by
  have H := step4b_exp_hilbert_cross_covariance z theta p u v hz ht
  dsimp only at H ⊢
  simp_rw [step4b_exp_probability_centered_score z p u _ hz,
    step4b_exp_probability_centered_score z p v _ hz] at H
  exact H

noncomputable def step4bChartAmplitudeScore {ι : Type*} (n : ι → ℤ × ℤ)
    (beta : ℝ) (p u : (ℝ × ℝ) × (ℝ × ℝ)) (i : ι) : ℝ :=
  (1/2 : ℝ)*(-beta*step4bShapeScore u.2.1 u.2.2
    (step4bShapeLowerJet p.2.1 p.2.2 u.2.1 u.2.2) (n i))

noncomputable def step4bChartPhaseScore {ι : Type*} (n : ι → ℤ × ℤ)
    (u : (ℝ × ℝ) × (ℝ × ℝ)) (i : ι) : ℝ :=
  step4bPhaseScore u.1.1 u.1.2 (n i)

theorem step4b_chart_centered_covariance {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (p u v : (ℝ × ℝ) × (ℝ × ℝ))
    (hx : 0 < p.2.1) :
    let w := fun i => step4bExpProbability (step4bChartExponent n beta) i p
    let A := step4bChartAmplitudeScore n beta p u
    let C := step4bChartAmplitudeScore n beta p v
    let B := step4bChartPhaseScore n u
    let D := step4bChartPhaseScore n v
    let ac := fun i => A i - ∑ j, w j*A j
    let cc := fun i => C i - ∑ j, w j*C j
    let bc := fun i => B i - ∑ j, w j*B j
    let dc := fun i => D i - ∑ j, w j*D j
    (projectiveTensor (step4bChartHilbert n beta) p u v).re =
      ∑ i, w i*(ac i*cc i+bc i*dc i) ∧
    (projectiveTensor (step4bChartHilbert n beta) p u v).im =
      ∑ i, w i*(ac i*dc i-bc i*cc i) := by
  have H := step4b_exp_hilbert_centered_covariance
    (step4bChartExponent n beta) (step4bChartPhase n) p u v
    (fun i => step4b_chart_exponent_differentiable n beta i p hx)
    (fun i => step4b_chart_phase_differentiable n i p)
  dsimp only at H ⊢
  simp_rw [step4b_chart_exponent_direction n beta _ p u hx,
    step4b_chart_exponent_direction n beta _ p v hx,
    step4b_chart_phase_direction n _ p u,
    step4b_chart_phase_direction n _ p v] at H
  exact H

noncomputable def step4bChartRealMetric {ι : Type*} [Fintype ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℝ) (RingHom.id ℝ)
    (fun u v => (projectiveBilinearTensor (step4bChartHilbert n beta) p u v).re)
    (by
      intro u v w
      simp only [map_add, LinearMap.add_apply, Complex.add_re])
    (by
      intro r u v
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
      exact map_smul Complex.reCLM r _)
    (by
      intro u v w
      simp only [map_add, Complex.add_re])
    (by
      intro r u v
      simp only [map_smul, RingHom.id_apply]
      exact map_smul Complex.reCLM r _)

theorem step4b_chart_real_metric_apply {ι : Type*} [Fintype ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (p u v : (ℝ × ℝ) × (ℝ × ℝ)) :
    step4bChartRealMetric n beta p u v =
      (projectiveTensor (step4bChartHilbert n beta) p u v).re := rfl

theorem step4b_chart_real_metric_symmetric {ι : Type*} [Fintype ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (p u v : (ℝ × ℝ) × (ℝ × ℝ)) :
    step4bChartRealMetric n beta p u v =
      step4bChartRealMetric n beta p v u := by
  have H := congrArg Complex.re
    (projective_tensor_hermitian (step4bChartHilbert n beta) p u v)
  simpa only [step4b_chart_real_metric_apply, Complex.star_def, Complex.conj_re] using H.symm

theorem step4b_chart_real_metric_positive {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (beta : ℝ) (hbeta : 0 < beta) (p u : (ℝ × ℝ) × (ℝ × ℝ))
    (hx : 0 < p.2.1) (hne : u ≠ 0) :
    0 < step4bChartRealMetric n beta p u u := by
  rw [step4b_chart_real_metric_apply]
  exact step4b_chart_hilbert_direction_strict n i0 i1 i2 i3 h0 h1 h2 h3 beta hbeta p u hx hne

theorem step4b_chart_real_metric_no_kernel {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (beta : ℝ) (hbeta : 0 < beta) (p u : (ℝ × ℝ) × (ℝ × ℝ))
    (hx : 0 < p.2.1) (hu : ∀ v, step4bChartRealMetric n beta p u v = 0) :
    u = 0 := by
  by_contra hne
  have hp := step4b_chart_real_metric_positive n i0 i1 i2 i3 h0 h1 h2 h3
    beta hbeta p u hx hne
  rw [hu u] at hp
  exact (lt_irrefl 0) hp

theorem step4b_chart_real_metric_injective {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (beta : ℝ) (hbeta : 0 < beta) (p : (ℝ × ℝ) × (ℝ × ℝ))
    (hx : 0 < p.2.1) :
    Function.Injective (step4bChartRealMetric n beta p) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply step4b_chart_real_metric_no_kernel n i0 i1 i2 i3 h0 h1 h2 h3 beta hbeta p _ hx
  intro w
  rw [map_sub, LinearMap.sub_apply, huv, sub_self]

end MicroMacro

#print axioms MicroMacro.step4b_exp_probability_centered_score
#print axioms MicroMacro.step4b_exp_hilbert_centered_covariance
#print axioms MicroMacro.step4bChartAmplitudeScore
#print axioms MicroMacro.step4bChartPhaseScore
#print axioms MicroMacro.step4b_chart_centered_covariance
#print axioms MicroMacro.step4bChartRealMetric
#print axioms MicroMacro.step4b_chart_real_metric_apply
#print axioms MicroMacro.step4b_chart_real_metric_symmetric
#print axioms MicroMacro.step4b_chart_real_metric_positive
#print axioms MicroMacro.step4b_chart_real_metric_no_kernel
#print axioms MicroMacro.step4b_chart_real_metric_injective
