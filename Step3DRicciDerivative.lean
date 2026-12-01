import Step3DContractionAlgebra

/-! Actual Ricci differentiation and the trace of the curvature derivative.
The trace of the connection commutator cancels explicitly. The scalar
derivative and Einstein divergence still need their own correspondence. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)

theorem chart_trace_composition_commute (L K : E4 →ₗ[ℝ] E4) :
    (∑ i : Fin 4, L (K (Pi.single i (1 : ℝ))) i) =
      ∑ i : Fin 4, K (L (Pi.single i (1 : ℝ))) i := by
  let b : Fin 4 → E4 := fun i => Pi.single i 1
  have h1 (i : Fin 4) : L (K (b i)) i =
      ∑ j : Fin 4, K (b i) j * L (b j) i := by
    have H := congrArg (fun z : E4 => z i) (chart_linear_basis_expand L (K (b i)))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using H
  have h2 (i : Fin 4) : K (L (b i)) i =
      ∑ j : Fin 4, L (b i) j * K (b j) i := by
    have H := congrArg (fun z : E4 => z i) (chart_linear_basis_expand K (L (b i)))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using H
  change (∑ i, L (K (b i)) i) = ∑ i, K (L (b i)) i
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem chart_ricci_directional_partial (C : Coeff4) (x a v w : E4)
    (hC : ContDiffAt ℝ ∞ C x) :
    fderiv ℝ (fun y => chartLocalRicci C y v w) x a =
      ∑ i : Fin 4, fderiv ℝ (fun y => chartLocalCurvature C y
        (Pi.single i (1 : ℝ)) v w) x a i := by
  let F : Fin 4 → E4 → E4 := fun i y =>
    chartLocalCurvature C y (Pi.single i 1) v w
  let P : Fin 4 → E4 →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj (R := ℝ) i
  have hF (i : Fin 4) : DifferentiableAt ℝ (F i) x :=
    (chart_local_curvature_smooth C (fun _ => Pi.single i (1 : ℝ))
      (fun _ => v) (fun _ => w) x hC contDiffAt_const contDiffAt_const
      contDiffAt_const).differentiableAt (by simp)
  have hd (i : Fin 4) : HasFDerivAt (fun y => F i y i)
      ((P i).comp (fderiv ℝ (F i) x)) x :=
    (P i).hasFDerivAt.comp x (hF i).hasFDerivAt
  have H : HasFDerivAt (fun y => ∑ i : Fin 4, F i y i)
      (∑ i : Fin 4, (P i).comp (fderiv ℝ (F i) x)) x :=
    HasFDerivAt.fun_sum (fun i _ => hd i)
  change fderiv ℝ (fun y => ∑ i : Fin 4, F i y i) x a =
    ∑ i : Fin 4, fderiv ℝ (F i) x a i
  rw [H.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, P,
    ContinuousLinearMap.proj_apply]

/-- Covariant derivative of the actual Ricci trace on constant
coordinate arguments. This is not defined as a curvature contraction. -/
noncomputable def chartRicciCovariantPartial (C : Coeff4) (x a v w : E4) : ℝ :=
  fderiv ℝ (fun y => chartLocalRicci C y v w) x a -
    chartLocalRicci C x (C x a v) w -
    chartLocalRicci C x v (C x a w)

/-- The derivative of the actual Ricci tensor equals the trace of the
actual curvature derivative, by cancellation of a trace commutator. -/
theorem chart_ricci_covariant_partial_trace (C : Coeff4) (x a v w : E4)
    (hC : ContDiffAt ℝ ∞ C x) :
    chartRicciCovariantPartial C x a v w =
      ∑ i : Fin 4, chartCurvatureCovariantPartial C x a
        (Pi.single i (1 : ℝ)) v w i := by
  have hc := chart_trace_composition_commute (C x a).toLinearMap
    (chartCurvatureEndomorphism C x v w)
  change (∑ i : Fin 4, C x a (chartLocalCurvature C x (Pi.single i 1) v w) i) =
    ∑ i : Fin 4, chartLocalCurvature C x (C x a (Pi.single i 1)) v w i at hc
  unfold chartRicciCovariantPartial
  rw [chart_ricci_directional_partial C x a v w hC]
  simp only [chartLocalRicci, chartCurvatureCovariantPartial, Pi.add_apply,
    Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [hc]

/-- In a Lorentz-orthonormal frame the ordinary trace is a signed
metric contraction. No skewness or curvature assumption is needed. -/
theorem chart_trace_lorentz_frame (L : E4 →ₗ[ℝ] E4)
    (B : E4 → E4 → ℝ) (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, B (e u) (e v) = coordinateMetricPair minkowskiMetric u v) :
    (∑ i : Fin 4, L (Pi.single i (1 : ℝ)) i) =
      ∑ i : Fin 4, minkowskiMetric i i *
        B (L (e (Pi.single i (1 : ℝ)))) (e (Pi.single i (1 : ℝ))) := by
  rw [← chart_frame_trace_invariant L e]
  unfold chartFrameTrace
  apply Finset.sum_congr rfl
  intro i hi
  let b : E4 := Pi.single i 1
  let z : E4 := e.symm (L (e b))
  have hz : e z = L (e b) := e.apply_symm_apply _
  change z i = minkowskiMetric i i * B (L (e b)) (e b)
  rw [← hz, he]
  have h1 : coordinateMetricPair minkowskiMetric z b = minkowskiMetric i i * z i := by
    fin_cases i <;> simp [coordinateMetricPair, minkowskiMetric, b, Fin.sum_univ_succ,
      Pi.single_apply] <;> ring
  have hk : minkowskiMetric i i * minkowskiMetric i i = 1 := by
    fin_cases i <;> norm_num [minkowskiMetric]
  rw [h1, ← mul_assoc, hk, one_mul]

theorem chart_ricci_covariant_partial_lorentz_frame (C : Coeff4) (x a v w : E4)
    (hC : ContDiffAt ℝ ∞ C x) (B : E4 → E4 → ℝ) (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, B (e u) (e v) = coordinateMetricPair minkowskiMetric u v) :
    chartRicciCovariantPartial C x a v w =
      ∑ i : Fin 4, minkowskiMetric i i *
        B (chartCurvatureCovariantPartial C x a (e (Pi.single i (1 : ℝ))) v w)
          (e (Pi.single i (1 : ℝ))) := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  let L : E4 →ₗ[ℝ] E4 :=
    { toFun := fun u => chartCurvatureCovariantPartial C x a u v w
      map_add' := fun u q => chart_curvature_partial_add_left C x a u v w q h2
      map_smul' := fun k u => chart_curvature_partial_smul_left C x a u v w k h2 }
  rw [chart_ricci_covariant_partial_trace C x a v w hC]
  exact chart_trace_lorentz_frame L B e he

end MicroMacro

#print axioms MicroMacro.chart_trace_composition_commute
#print axioms MicroMacro.chart_ricci_directional_partial
#print axioms MicroMacro.chartRicciCovariantPartial
#print axioms MicroMacro.chart_ricci_covariant_partial_trace
#print axioms MicroMacro.chart_trace_lorentz_frame
#print axioms MicroMacro.chart_ricci_covariant_partial_lorentz_frame
