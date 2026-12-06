import Step4AShapeJet

/-! Actual finite exponential-family Hilbert lift on an arbitrary real
normed parameter space, and its specialization to the four-coordinate
inverse-shape chart. No physical spacetime interpretation is assumed. -/
namespace MicroMacro
open scoped BigOperators

noncomputable def step4bExpProbability {ι V : Type*} [Fintype ι]
    (z : ι → V → ℝ) (i : ι) (p : V) : ℝ :=
  Real.exp (z i p) / (∑ j, Real.exp (z j p))

noncomputable def step4bExpHilbert {ι V : Type*} [Fintype ι]
    (z theta : ι → V → ℝ) (p : V) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => Complex.exp
    (((1/2 : ℝ)*Real.log (step4bExpProbability z i p) : ℝ) +
      Complex.I * (theta i p : ℂ)))

theorem step4b_exp_probability_at_tilt_zero {ι V : Type*} [Fintype ι]
    (z : ι → V → ℝ) (i : ι) (p : V) :
    step4bExpProbability z i p =
      step4bTiltProbability Finset.univ (fun j => z j p) (fun _ => 0) i 0 := by
  simp [step4bExpProbability, step4bTiltProbability, step4bTiltPartition, step4bTiltWeight]

theorem step4b_exp_hilbert_at_tilt_zero {ι V : Type*} [Fintype ι]
    (z theta : ι → V → ℝ) (p : V) :
    step4bExpHilbert z theta p =
      step4bTiltHilbert (fun i => z i p) (fun _ => 0) (fun i => theta i p)
        (fun _ => 0) 0 := by
  change WithLp.toLp 2 (fun i => Complex.exp
    (((1/2 : ℝ)*Real.log (step4bExpProbability z i p) : ℝ) +
      Complex.I * (theta i p : ℂ))) =
    WithLp.toLp 2 (fun i => step4bTiltState Finset.univ
      (fun j => z j p) (fun _ => 0) (fun j => theta j p) (fun _ => 0) i 0)
  congr 1
  funext i
  simp [step4bTiltState, step4b_exp_probability_at_tilt_zero]

theorem step4b_exp_probability_positive {ι V : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → V → ℝ) (i : ι) (p : V) : 0 < step4bExpProbability z i p := by
  rw [step4b_exp_probability_at_tilt_zero]
  exact step4b_tilt_probability_positive Finset.univ _ _ Finset.univ_nonempty i 0

theorem step4b_exp_hilbert_unit {ι V : Type*} [Fintype ι] [Nonempty ι]
    (z theta : ι → V → ℝ) (p : V) :
    inner ℂ (step4bExpHilbert z theta p) (step4bExpHilbert z theta p) = 1 := by
  rw [step4b_exp_hilbert_at_tilt_zero]
  exact step4b_tilt_hilbert_unit _ _ _ _ 0

theorem step4b_exp_hilbert_probability {ι V : Type*} [Fintype ι] [Nonempty ι]
    (z theta : ι → V → ℝ) (p : V) (i : ι) :
    (step4bExpHilbert z theta p i).re^2 +
      (step4bExpHilbert z theta p i).im^2 = step4bExpProbability z i p := by
  rw [step4b_exp_hilbert_at_tilt_zero, step4b_exp_probability_at_tilt_zero]
  exact step4b_tilt_hilbert_probability _ _ _ _ 0 i

theorem step4b_exp_probability_differentiable {ι V : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z : ι → V → ℝ) (p : V) (i : ι)
    (hz : ∀ j, DifferentiableAt ℝ (z j) p) :
    DifferentiableAt ℝ (step4bExpProbability z i) p := by
  classical
  have hsum : ∀ s : Finset ι, DifferentiableAt ℝ
      (fun u : V => ∑ j ∈ s, Real.exp (z j u)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hz j).exp.add ih
  have hn : (∑ j, Real.exp (z j p)) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
  have hnum : DifferentiableAt ℝ (fun u : V => Real.exp (z i u)) p :=
    (hz i).exp
  have hden : DifferentiableAt ℝ (fun u : V => ∑ j, Real.exp (z j u)) p :=
    hsum Finset.univ
  change DifferentiableAt ℝ
    (fun u : V => Real.exp (z i u) / (∑ j, Real.exp (z j u))) p
  have hinv : DifferentiableAt ℝ
      (fun u : V => (∑ j, Real.exp (z j u))⁻¹) p := by
    first
    | exact hden.fun_inv hn
    | exact hden.inv hn
    | fun_prop (disch := assumption)
  simpa only [div_eq_mul_inv] using hnum.fun_mul hinv

theorem step4b_exp_hilbert_differentiable {ι V : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z theta : ι → V → ℝ) (p : V)
    (hz : ∀ i, DifferentiableAt ℝ (z i) p)
    (ht : ∀ i, DifferentiableAt ℝ (theta i) p) :
    DifferentiableAt ℝ (step4bExpHilbert z theta) p := by
  have hd : DifferentiableAt ℝ (fun u : V => fun i : ι =>
      Complex.exp (((1/2 : ℝ)*Real.log (step4bExpProbability z i u) : ℝ) +
        Complex.I*(theta i u : ℂ))) p := by
    apply differentiableAt_pi.2
    intro i
    have hp := (step4b_exp_probability_differentiable z p i hz).hasFDerivAt
    have ha := (hp.log (ne_of_gt (step4b_exp_probability_positive z i p))).const_mul (1/2 : ℝ)
    have ha' := Complex.ofRealCLM.hasFDerivAt.comp p ha
    have ht' := Complex.ofRealCLM.hasFDerivAt.comp p (ht i).hasFDerivAt
    exact (ha'.add (ht'.const_mul Complex.I)).cexp.differentiableAt
  let L : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℂ ι :=
    (PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℝ)
      (β := fun _ : ι => ℂ)).symm
  exact L.differentiableAt.comp p hd

theorem step4b_exp_hilbert_cross_covariance {ι V : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z theta : ι → V → ℝ) (p u v : V)
    (hz : ∀ i, DifferentiableAt ℝ (z i) p)
    (ht : ∀ i, DifferentiableAt ℝ (theta i) p) :
    let w := fun i => step4bExpProbability z i p
    let a := fun i => (1/2 : ℝ)*((w i)⁻¹ * fderiv ℝ (step4bExpProbability z i) p u)
    let c := fun i => (1/2 : ℝ)*((w i)⁻¹ * fderiv ℝ (step4bExpProbability z i) p v)
    let b := fun i => fderiv ℝ (theta i) p u
    let d := fun i => fderiv ℝ (theta i) p v
    let B := ∑ i, w i*b i
    let D := ∑ i, w i*d i
    (projectiveTensor (step4bExpHilbert z theta) p u v).re =
      ∑ i, w i*(a i*c i+(b i-B)*(d i-D)) ∧
    (projectiveTensor (step4bExpHilbert z theta) p u v).im =
      ∑ i, w i*(a i*(d i-D)-(b i-B)*c i) := by
  have H := projective_polar_covariance (step4bExpHilbert z theta)
    (step4bExpProbability z) theta
    (fun i => fderiv ℝ (step4bExpProbability z i) p)
    (fun i => fderiv ℝ (theta i) p) p u v 1
    (step4b_exp_hilbert_differentiable z theta p hz ht)
    (step4b_exp_hilbert_unit z theta)
    (fun i => (step4b_exp_probability_differentiable z p i hz).hasFDerivAt)
    (fun i => (ht i).hasFDerivAt)
    (fun i => step4b_exp_probability_positive z i p)
    (fun i q => rfl)
  dsimp only at H ⊢
  simpa only [one_mul, step4b_exp_hilbert_probability] using H

noncomputable def step4bChartExponent {ι : Type*} (n : ι → ℤ × ℤ)
    (beta : ℝ) (i : ι) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  -beta * step4bInverseShapeQuadratic p.2.1 p.2.2 (n i)

noncomputable def step4bChartPhase {ι : Type*} (n : ι → ℤ × ℤ)
    (i : ι) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  step4bPhaseScore p.1.1 p.1.2 (n i)

noncomputable def step4bChartHilbert {ι : Type*} [Fintype ι] (n : ι → ℤ × ℤ)
    (beta : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : EuclideanSpace ℂ ι :=
  step4bExpHilbert (step4bChartExponent n beta) (step4bChartPhase n) p

theorem step4b_chart_exponent_differentiable {ι : Type*} (n : ι → ℤ × ℤ)
    (beta : ℝ) (i : ι) (p : (ℝ × ℝ) × (ℝ × ℝ)) (hx : 0 < p.2.1) :
    DifferentiableAt ℝ (step4bChartExponent n beta i) p := by
  have hne : p.2.1 ≠ 0 := ne_of_gt hx
  unfold step4bChartExponent step4bInverseShapeQuadratic step4bShapeScore step4bShapeLower
  fun_prop (disch := assumption)

theorem step4b_chart_phase_differentiable {ι : Type*} (n : ι → ℤ × ℤ)
    (i : ι) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    DifferentiableAt ℝ (step4bChartPhase n i) p := by
  unfold step4bChartPhase step4bPhaseScore
  fun_prop

theorem step4b_chart_hilbert_unit {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    inner ℂ (step4bChartHilbert n beta p) (step4bChartHilbert n beta p) = 1 :=
  step4b_exp_hilbert_unit _ _ p

theorem step4b_chart_hilbert_differentiable {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) (hx : 0 < p.2.1) :
    DifferentiableAt ℝ (step4bChartHilbert n beta) p :=
  step4b_exp_hilbert_differentiable _ _ p
    (fun i => step4b_chart_exponent_differentiable n beta i p hx)
    (fun i => step4b_chart_phase_differentiable n i p)

end MicroMacro

#print axioms MicroMacro.step4bExpProbability
#print axioms MicroMacro.step4bExpHilbert
#print axioms MicroMacro.step4b_exp_probability_at_tilt_zero
#print axioms MicroMacro.step4b_exp_hilbert_at_tilt_zero
#print axioms MicroMacro.step4b_exp_probability_positive
#print axioms MicroMacro.step4b_exp_hilbert_unit
#print axioms MicroMacro.step4b_exp_hilbert_probability
#print axioms MicroMacro.step4b_exp_probability_differentiable
#print axioms MicroMacro.step4b_exp_hilbert_differentiable
#print axioms MicroMacro.step4b_exp_hilbert_cross_covariance
#print axioms MicroMacro.step4bChartExponent
#print axioms MicroMacro.step4bChartPhase
#print axioms MicroMacro.step4bChartHilbert
#print axioms MicroMacro.step4b_chart_exponent_differentiable
#print axioms MicroMacro.step4b_chart_phase_differentiable
#print axioms MicroMacro.step4b_chart_hilbert_unit
#print axioms MicroMacro.step4b_chart_hilbert_differentiable
