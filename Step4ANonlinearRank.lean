import Step4AMultiState

/-! Link the actual nonlinear finite exponential state to its affine
first jet. The rank criterion concerns the actual coordinate map,
not an assumed metric and not a physical spacetime identification. -/
namespace MicroMacro
open scoped BigOperators

theorem step4b_exp_probability_any_tilt_zero {ι V : Type*} [Fintype ι]
    (z : ι → V → ℝ) (a : ι → ℝ) (i : ι) (p : V) :
    step4bExpProbability z i p =
      step4bTiltProbability Finset.univ (fun j => z j p) a i 0 := by
  simp [step4bExpProbability, step4bTiltProbability, step4bTiltPartition, step4bTiltWeight]

theorem step4b_exp_probability_score {ι V : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z : ι → V → ℝ) (p u : V) (i : ι)
    (hz : ∀ j, DifferentiableAt ℝ (z j) p) :
    (1/2 : ℝ) * ((step4bExpProbability z i p)⁻¹ *
      fderiv ℝ (step4bExpProbability z i) p u) =
      (1/2 : ℝ)*fderiv ℝ (z i) p u -
        step4bTiltMean Finset.univ (fun j => z j p)
          (fun j => (1/2 : ℝ)*fderiv ℝ (z j) p u) 0 := by
  let a : ι → ℝ := fun j => (1/2 : ℝ)*fderiv ℝ (z j) p u
  let q : ι → ℝ → ℝ := fun j t => Real.exp (z j (p+t • u))
  have hq : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (q j) (2*q j 0*a j) 0 := by
    intro j _
    have hd := (chart_line_derivative (z j) p u (hz j)).exp
    convert hd using 1 <;> simp [q,a] <;> ring
  have hn : (∑ j, q j 0) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
  have H := ensemble_normalized_weight_derivative Finset.univ q a 0 i
    (Finset.mem_univ i) hq hn
  have hline := chart_line_derivative (step4bExpProbability z i) p u
    (step4b_exp_probability_differentiable z p i hz)
  have hder : HasDerivAt
      (fun t : ℝ => step4bExpProbability z i (p+t • u))
      (2*step4bExpProbability z i p*
        (a i-step4bTiltMean Finset.univ (fun j => z j p) a 0)) 0 := by
    simpa [q,step4bExpProbability,step4bTiltMean,step4bTiltWeight,
      step4bTiltPartition] using H
  have he := hline.unique hder
  change (1/2 : ℝ)*((step4bExpProbability z i p)⁻¹ *
    fderiv ℝ (step4bExpProbability z i) p u) =
    a i-step4bTiltMean Finset.univ (fun j => z j p) a 0
  rw [he]
  field_simp [ne_of_gt (step4b_exp_probability_positive z i p)] <;> ring

theorem step4b_exp_hilbert_affine_metric {ι V : Type*}
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z theta : ι → V → ℝ) (p u : V)
    (hz : ∀ i, DifferentiableAt ℝ (z i) p)
    (ht : ∀ i, DifferentiableAt ℝ (theta i) p) :
    (projectiveTensor (step4bExpHilbert z theta) p u u).re =
    (projectiveTensor (step4bTiltHilbert (fun i => z i p)
      (fun i => (1/2 : ℝ)*fderiv ℝ (z i) p u)
      (fun i => theta i p) (fun i => fderiv ℝ (theta i) p u)) 0 1 1).re := by
  have H := (step4b_exp_hilbert_cross_covariance z theta p u u hz ht).1
  dsimp only at H
  rw [H, step4b_tilt_projective_metric]
  simp_rw [step4b_exp_probability_score z p u _ hz]
  simp_rw [step4b_exp_probability_any_tilt_zero z
    (fun i => (1/2 : ℝ)*fderiv ℝ (z i) p u) _ p]
  simp only [pow_two]

theorem step4b_chart_exponent_direction {ι : Type*} (n : ι → ℤ × ℤ)
    (beta : ℝ) (i : ι) (p u : (ℝ × ℝ) × (ℝ × ℝ)) (hx : 0 < p.2.1) :
    fderiv ℝ (step4bChartExponent n beta i) p u =
      -beta*step4bShapeScore u.2.1 u.2.2
        (step4bShapeLowerJet p.2.1 p.2.2 u.2.1 u.2.2) (n i) := by
  have H := chart_line_derivative (step4bChartExponent n beta i) p u
    (step4b_chart_exponent_differentiable n beta i p hx)
  have J := (step4b_shape_quadratic_derivative p.2.1 p.2.2
    u.2.1 u.2.2 hx (n i)).const_mul (-beta)
  have he : (fun t : ℝ => step4bChartExponent n beta i (p+t • u)) =
      (fun t : ℝ => -beta*step4bInverseShapeQuadratic
        (p.2.1+u.2.1*t) (p.2.2+u.2.2*t) (n i)) := by
    funext t
    change -beta*step4bInverseShapeQuadratic (p.2.1+t*u.2.1)
      (p.2.2+t*u.2.2) (n i) = _
    rw [mul_comm t u.2.1, mul_comm t u.2.2]
  rw [he] at H
  exact H.unique J

theorem step4b_chart_phase_direction {ι : Type*} (n : ι → ℤ × ℤ)
    (i : ι) (p u : (ℝ × ℝ) × (ℝ × ℝ)) :
    fderiv ℝ (step4bChartPhase n i) p u =
      step4bPhaseScore u.1.1 u.1.2 (n i) := by
  have H := chart_line_derivative (step4bChartPhase n i) p u
    (step4b_chart_phase_differentiable n i p)
  have hA : HasDerivAt (fun t : ℝ => p.1.1+u.1.1*t) u.1.1 0 := by
    simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul u.1.1).add_const p.1.1
  have hB : HasDerivAt (fun t : ℝ => p.1.2+u.1.2*t) u.1.2 0 := by
    simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul u.1.2).add_const p.1.2
  have J := (hA.mul_const ((n i).1 : ℝ)).add (hB.mul_const ((n i).2 : ℝ))
  have he : (fun t : ℝ => step4bChartPhase n i (p+t • u)) =
      (fun t : ℝ => (p.1.1+u.1.1*t)*((n i).1 : ℝ) +
        (p.1.2+u.1.2*t)*((n i).2 : ℝ)) := by
    funext t
    change (p.1.1+t*u.1.1)*((n i).1 : ℝ) +
      (p.1.2+t*u.1.2)*((n i).2 : ℝ) = _
    ring
  rw [he] at H
  exact H.unique J

theorem step4b_chart_hilbert_direction_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (beta : ℝ) (hbeta : 0 < beta) (p u : (ℝ × ℝ) × (ℝ × ℝ))
    (hx : 0 < p.2.1) (hne : u ≠ 0) :
    0 < (projectiveTensor (step4bChartHilbert n beta) p u u).re := by
  have hdir : u.1.1 ≠ 0 ∨ u.1.2 ≠ 0 ∨ u.2.1 ≠ 0 ∨ u.2.2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    rcases u with ⟨⟨a,b⟩,⟨r,s⟩⟩
    rcases h with ⟨ha,hb,hr,hs⟩
    change a = 0 at ha
    change b = 0 at hb
    change r = 0 at hr
    change s = 0 at hs
    simp [ha,hb,hr,hs]
  have ha : (fun i => (1/2 : ℝ)*fderiv ℝ (step4bChartExponent n beta i) p u) =
      (fun i => step4bShapeScore (-(beta*u.2.1/2)) (-(beta*u.2.2/2))
        (-(beta*step4bShapeLowerJet p.2.1 p.2.2 u.2.1 u.2.2/2)) (n i)) := by
    funext i
    rw [step4b_chart_exponent_direction n beta i p u hx]
    unfold step4bShapeScore
    ring
  have hb : (fun i => fderiv ℝ (step4bChartPhase n i) p u) =
      (fun i => step4bPhaseScore u.1.1 u.1.2 (n i)) :=
    funext (fun i => step4b_chart_phase_direction n i p u)
  unfold step4bChartHilbert
  rw [step4b_exp_hilbert_affine_metric _ _ p u
    (fun i => step4b_chart_exponent_differentiable n beta i p hx)
    (fun i => step4b_chart_phase_differentiable n i p), ha, hb]
  exact step4b_shape_hilbert_four_direction_strict n i0 i1 i2 i3 h0 h1 h2 h3
    p.2.1 p.2.2 beta u.1.1 u.1.2 u.2.1 u.2.2 hbeta
    (fun i => step4bChartPhase n i p) hdir

end MicroMacro

#print axioms MicroMacro.step4b_exp_probability_any_tilt_zero
#print axioms MicroMacro.step4b_exp_probability_score
#print axioms MicroMacro.step4b_exp_hilbert_affine_metric
#print axioms MicroMacro.step4b_chart_exponent_direction
#print axioms MicroMacro.step4b_chart_phase_direction
#print axioms MicroMacro.step4b_chart_hilbert_direction_strict
