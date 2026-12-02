import Step3DRealization

/-! Differential Bianchi: actual derivative of the pointwise curvature
action. No independent curvature jet or Bianchi premise is introduced. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)

theorem chart_curvature_directional_partial (C : Coeff4) (x a u v w : E4)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    fderiv ℝ (fun y => chartLocalCurvature C y u v w) x a =
      chartHessian C x a u v w - chartHessian C x a v u w +
      fderiv ℝ C x a u (C x v w) + C x u (fderiv ℝ C x a v w) -
      (fderiv ℝ C x a v (C x u w) + C x v (fderiv ℝ C x a u w)) := by
  have hd := hC.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hD := (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have H (b c d : E4) :
      DifferentiableAt ℝ (fun y => fderiv ℝ C y b c d) x :=
    ((hD.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)).clm_apply
      (differentiableAt_const d)
  have K (b c : E4) : DifferentiableAt ℝ (fun y => C y b (C y c w)) x :=
    (hd.clm_apply (differentiableAt_const b)).clm_apply
      ((hd.clm_apply (differentiableAt_const c)).clm_apply (differentiableAt_const w))
  unfold chartLocalCurvature
  change fderiv ℝ ((fun y => fderiv ℝ C y u v w) - (fun y => fderiv ℝ C y v u w) +
    (fun y => C y u (C y v w)) - (fun y => C y v (C y u w))) x a = _
  rw [fderiv_sub ((H u v w).sub (H v u w) |>.add (K u v)) (K v u),
    fderiv_add ((H u v w).sub (H v u w)) (K u v),
    fderiv_sub (H u v w) (H v u w)]
  have hconst (b : E4) : fderiv ℝ (fun _ : E4 => b) x = 0 := by
    exact congrFun (show fderiv ℝ (Function.const E4 b) = 0 from fderiv_const b) x
  have H' (b c d : E4) :
      fderiv ℝ (fun y => fderiv ℝ C y b c d) x a =
        chartHessian C x a b c d := by
    rw [fderiv_clm_apply ((hD.clm_apply (differentiableAt_const b)).clm_apply
      (differentiableAt_const c)) (differentiableAt_const d),
      fderiv_clm_apply (hD.clm_apply (differentiableAt_const b)) (differentiableAt_const c),
      fderiv_clm_apply hD (differentiableAt_const b)]
    simp only [hconst, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, chartHessian]
  have K' (b c : E4) :
      fderiv ℝ (fun y => C y b (C y c w)) x a =
        fderiv ℝ C x a b (C x c w) + C x b (fderiv ℝ C x a c w) := by
    rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const b))
      ((hd.clm_apply (differentiableAt_const c)).clm_apply (differentiableAt_const w)),
      fderiv_clm_apply hd (differentiableAt_const b),
      fderiv_clm_apply (hd.clm_apply (differentiableAt_const c)) (differentiableAt_const w),
      fderiv_clm_apply hd (differentiableAt_const c)]
    simp only [hconst, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply]
    abel
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, H', K']
  abel

/-- Covariant differentiation of the actual (1,3) curvature action
on constant coordinate arguments. -/
noncomputable def chartCurvatureCovariantPartial (C : Coeff4) (x a u v w : E4) : E4 :=
  fderiv ℝ (fun y => chartLocalCurvature C y u v w) x a +
    C x a (chartLocalCurvature C x u v w) -
    chartLocalCurvature C x (C x a u) v w -
    chartLocalCurvature C x u (C x a v) w -
    chartLocalCurvature C x u v (C x a w)

/-- Second Bianchi identity for a twice continuously differentiable
torsion-free coefficient field, derived by Hessian symmetry and
cancellation of connection products. -/
theorem chart_local_differential_bianchi (C : Coeff4) (x a u v w : E4)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x)
    (hs : ∀ y b c, C y b c = C y c b) :
    chartCurvatureCovariantPartial C x a u v w +
      chartCurvatureCovariantPartial C x u v a w +
      chartCurvatureCovariantPartial C x v a u w = 0 := by
  unfold chartCurvatureCovariantPartial
  rw [chart_curvature_directional_partial C x a u v w hC,
    chart_curvature_directional_partial C x u v a w hC,
    chart_curvature_directional_partial C x v a u w hC]
  rw [chart_hessian_symmetric_c2 C x a u hC,
    chart_hessian_symmetric_c2 C x a v hC,
    chart_hessian_symmetric_c2 C x u v hC]
  simp only [chartLocalCurvature, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  rw [hs x u a, hs x v a, hs x v u]
  abel

end MicroMacro

#print axioms MicroMacro.chart_curvature_directional_partial
#print axioms MicroMacro.chartCurvatureCovariantPartial
#print axioms MicroMacro.chart_local_differential_bianchi
