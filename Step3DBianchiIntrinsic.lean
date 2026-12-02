import Step3DBianchiMetric

/-! Moving-field differentiation of actual curvature and the intrinsic
second Bianchi identity. All derivatives are actual Fréchet derivatives;
no curvature jet or independent cyclic identity is assumed. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)

theorem chart_curvature_moving_derivative (C : Coeff4) (U V W : E4 → E4)
    (x a : E4) (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) :
    fderiv ℝ (fun y => chartLocalCurvature C y (U y) (V y) (W y)) x a =
      fderiv ℝ (fun y => chartLocalCurvature C y (U x) (V x) (W x)) x a +
      chartLocalCurvature C x (fderiv ℝ U x a) (V x) (W x) +
      chartLocalCurvature C x (U x) (fderiv ℝ V x a) (W x) +
      chartLocalCurvature C x (U x) (V x) (fderiv ℝ W x a) := by
  have hd := hC.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hD := (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have H (B D : E4 → E4) (hb : DifferentiableAt ℝ B x)
      (hc : DifferentiableAt ℝ D x) :
      DifferentiableAt ℝ (fun y => fderiv ℝ C y (B y) (D y) (W y)) x :=
    ((hD.clm_apply hb).clm_apply hc).clm_apply hW
  have K (B D : E4 → E4) (hb : DifferentiableAt ℝ B x)
      (hc : DifferentiableAt ℝ D x) :
      DifferentiableAt ℝ (fun y => C y (B y) (C y (D y) (W y))) x :=
    (hd.clm_apply hb).clm_apply ((hd.clm_apply hc).clm_apply hW)
  rw [chart_curvature_directional_partial C x a (U x) (V x) (W x) hC]
  unfold chartLocalCurvature
  -- Normalize the pointwise lambda expression to function-space
  -- addition/subtraction, as in the certified fixed-argument proof.
  change fderiv ℝ
    ((fun y => fderiv ℝ C y (U y) (V y) (W y)) -
     (fun y => fderiv ℝ C y (V y) (U y) (W y)) +
     (fun y => C y (U y) (C y (V y) (W y))) -
     (fun y => C y (V y) (C y (U y) (W y)))) x a = _
  rw [fderiv_sub (((H U V hU hV).sub (H V U hV hU)).add (K U V hU hV))
      (K V U hV hU),
    fderiv_add ((H U V hU hV).sub (H V U hV hU)) (K U V hU hV),
    fderiv_sub (H U V hU hV) (H V U hV hU)]
  have H' (B D : E4 → E4) (hb : DifferentiableAt ℝ B x)
      (hc : DifferentiableAt ℝ D x) :
      fderiv ℝ (fun y => fderiv ℝ C y (B y) (D y) (W y)) x a =
        chartHessian C x a (B x) (D x) (W x) +
        fderiv ℝ C x (fderiv ℝ B x a) (D x) (W x) +
        fderiv ℝ C x (B x) (fderiv ℝ D x a) (W x) +
        fderiv ℝ C x (B x) (D x) (fderiv ℝ W x a) := by
    rw [fderiv_clm_apply ((hD.clm_apply hb).clm_apply hc) hW,
      fderiv_clm_apply (hD.clm_apply hb) hc, fderiv_clm_apply hD hb]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, chartHessian]
    abel
  have K' (B D : E4 → E4) (hb : DifferentiableAt ℝ B x)
      (hc : DifferentiableAt ℝ D x) :
      fderiv ℝ (fun y => C y (B y) (C y (D y) (W y))) x a =
        fderiv ℝ C x a (B x) (C x (D x) (W x)) +
        C x (fderiv ℝ B x a) (C x (D x) (W x)) +
        C x (B x) (fderiv ℝ C x a (D x) (W x)) +
        C x (B x) (C x (fderiv ℝ D x a) (W x)) +
        C x (B x) (C x (D x) (fderiv ℝ W x a)) := by
    rw [fderiv_clm_apply (hd.clm_apply hb) ((hd.clm_apply hc).clm_apply hW),
      fderiv_clm_apply hd hb, fderiv_clm_apply (hd.clm_apply hc) hW,
      fderiv_clm_apply hd hc]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, map_add]
    abel
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    H' U V hU hV, H' V U hV hU, K' U V hU hV, K' V U hV hU]
  abel

theorem chart_curvature_covariant_moving (C : Coeff4) (U V W : E4 → E4)
    (x a : E4) (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) :
    chartCovariantDerivative (fun z b c => C z b c)
        (fun y => chartLocalCurvature C y (U y) (V y) (W y)) x a -
      chartLocalCurvature C x
        (chartCovariantDerivative (fun z b c => C z b c) U x a) (V x) (W x) -
      chartLocalCurvature C x (U x)
        (chartCovariantDerivative (fun z b c => C z b c) V x a) (W x) -
      chartLocalCurvature C x (U x) (V x)
        (chartCovariantDerivative (fun z b c => C z b c) W x a) =
    chartCurvatureCovariantPartial C x a (U x) (V x) (W x) := by
  unfold chartCovariantDerivative chartCurvatureCovariantPartial
  rw [chart_curvature_moving_derivative C U V W x a hC hU hV hW]
  rw [chart_local_curvature_add_left, chart_local_curvature_add_middle,
    chart_local_curvature_add_right]
  abel

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

theorem chart_intrinsic_curvature_derivative_pointwise (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (A X Y Z : Field4) (hA : chartCurvatureSmoothField A)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (p : M) :
    chartIntrinsicCurvatureDerivative G A X Y Z p =
      chartCurvatureCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G p))
        (extChartAt I4 p p) (A p) (X p) (Y p) (Z p) := by
  let x := extChartAt I4 p p
  let C := chartConstructedCoefficients (chartIntrinsicComponents G p)
  let U := chartIntrinsicField X p
  let V := chartIntrinsicField Y p
  let W := chartIntrinsicField Z p
  have hp := mem_extChartAt_source (I := I4) p
  have hu : U x = X p := by
    change chartIntrinsicField X p (extChartAt I4 p p) = X p
    rw [chart_intrinsic_field_value X p p hp, tangentCoordChange_self hp]
  have hv : V x = Y p := by
    change chartIntrinsicField Y p (extChartAt I4 p p) = Y p
    rw [chart_intrinsic_field_value Y p p hp, tangentCoordChange_self hp]
  have hw : W x = Z p := by
    change chartIntrinsicField Z p (extChartAt I4 p p) = Z p
    rw [chart_intrinsic_field_value Z p p hp, tangentCoordChange_self hp]
  have hAX := chart_curvature_covariant_chart_smooth G A X hs hsig hg hA hX
  have hAY := chart_curvature_covariant_chart_smooth G A Y hs hsig hg hA hY
  have hAZ := chart_curvature_covariant_chart_smooth G A Z hs hsig hg hA hZ
  have germ := chart_intrinsic_curvature_germ G hs hsig hg X Y Z hX hY hZ p p hp
  have h1 : chartIntrinsicCovariantDerivative G A (chartIntrinsicRiemann G X Y Z) p =
      chartCovariantDerivative (fun z b c => C z b c)
        (fun y => chartLocalCurvature C y (U y) (V y) (W y)) x (A p) := by
    change fderiv ℝ (chartIntrinsicField (chartIntrinsicRiemann G X Y Z) p) x (A p) +
      C x (A p) (chartIntrinsicField (chartIntrinsicRiemann G X Y Z) p x) = _
    rw [germ.fderiv_eq (𝕜 := ℝ), germ.eq_of_nhds] <;> rfl
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hCs : ContDiffAt ℝ ∞ C x :=
    chart_constructed_coefficients_regular_at _ _ ∞ ∞ horder (hg p p hp)
      (chart_intrinsic_signature G hsig p p hp)
  have hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hCs.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  have H := chart_curvature_covariant_moving C U V W x (A p) hC
    ((hX p p hp).differentiableAt (by simp))
    ((hY p p hp).differentiableAt (by simp))
    ((hZ p p hp).differentiableAt (by simp))
  rw [hu, hv, hw] at H
  unfold chartIntrinsicCurvatureDerivative
  rw [h1, chart_intrinsic_curvature_pointwise G _ Y Z hs hsig hg hAX hY hZ p,
    chart_intrinsic_curvature_pointwise G X _ Z hs hsig hg hX hAY hZ p,
    chart_intrinsic_curvature_pointwise G X Y _ hs hsig hg hX hY hAZ p]
  exact H

theorem chart_intrinsic_differential_bianchi (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (A X Y Z : Field4) (hA : chartCurvatureSmoothField A)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (p : M) :
    chartIntrinsicCurvatureDerivative G A X Y Z p +
      chartIntrinsicCurvatureDerivative G X Y A Z p +
      chartIntrinsicCurvatureDerivative G Y A X Z p = 0 := by
  rw [chart_intrinsic_curvature_derivative_pointwise G hs hsig hg A X Y Z hA hX hY hZ p,
    chart_intrinsic_curvature_derivative_pointwise G hs hsig hg X Y A Z hX hY hA hZ p,
    chart_intrinsic_curvature_derivative_pointwise G hs hsig hg Y A X Z hY hA hX hZ p]
  exact chart_intrinsic_metric_differential_bianchi G hs hsig hg p p
    (mem_extChartAt_source p) (A p) (X p) (Y p) (Z p)

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_curvature_moving_derivative
#print axioms MicroMacro.chart_curvature_covariant_moving
#print axioms MicroMacro.chart_intrinsic_curvature_derivative_pointwise
#print axioms MicroMacro.chart_intrinsic_differential_bianchi
