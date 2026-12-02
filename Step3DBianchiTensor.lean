import Step3DBianchiIntrinsic

/-! Tensoriality of the actual covariant curvature derivative and
transport between genuine manifold charts. No derivative tensor is
postulated separately from the intrinsic connection. -/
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

theorem chart_curvature_partial_add_direction (C : Coeff4) (x a u v w q : E4)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x (a + q) u v w =
      chartCurvatureCovariantPartial C x a u v w +
      chartCurvatureCovariantPartial C x q u v w := by
  unfold chartCurvatureCovariantPartial
  simp only [chart_curvature_directional_partial C _ _ _ _ _ hC, chartHessian,
    chartLocalCurvature, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  abel

theorem chart_curvature_partial_smul_direction (C : Coeff4) (x a u v w : E4) (k : ℝ)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x (k • a) u v w =
      k • chartCurvatureCovariantPartial C x a u v w := by
  unfold chartCurvatureCovariantPartial
  simp only [chart_curvature_directional_partial C _ _ _ _ _ hC, chartHessian,
    chartLocalCurvature, map_smul, ContinuousLinearMap.smul_apply, smul_add, smul_sub]

theorem chart_curvature_partial_add_left (C : Coeff4) (x a u v w q : E4)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x a (u + q) v w =
      chartCurvatureCovariantPartial C x a u v w +
      chartCurvatureCovariantPartial C x a q v w := by
  unfold chartCurvatureCovariantPartial
  rw [chart_curvature_directional_partial C x a (u + q) v w hC,
    chart_curvature_directional_partial C x a u v w hC,
    chart_curvature_directional_partial C x a q v w hC]
  simp only [chartHessian,
    chartLocalCurvature, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  abel

theorem chart_curvature_partial_smul_left (C : Coeff4) (x a u v w : E4) (k : ℝ)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x a (k • u) v w =
      k • chartCurvatureCovariantPartial C x a u v w := by
  unfold chartCurvatureCovariantPartial
  rw [chart_curvature_directional_partial C x a (k • u) v w hC,
    chart_curvature_directional_partial C x a u v w hC]
  simp only [chartHessian,
    chartLocalCurvature, map_add, map_sub, map_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_add, smul_sub] <;> abel

theorem chart_curvature_partial_add_middle (C : Coeff4) (x a u v w q : E4)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x a u (v + q) w =
      chartCurvatureCovariantPartial C x a u v w +
      chartCurvatureCovariantPartial C x a u q w := by
  unfold chartCurvatureCovariantPartial
  rw [chart_curvature_directional_partial C x a u (v + q) w hC,
    chart_curvature_directional_partial C x a u v w hC,
    chart_curvature_directional_partial C x a u q w hC]
  simp only [chartHessian,
    chartLocalCurvature, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  abel

theorem chart_curvature_partial_smul_middle (C : Coeff4) (x a u v w : E4) (k : ℝ)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x a u (k • v) w =
      k • chartCurvatureCovariantPartial C x a u v w := by
  unfold chartCurvatureCovariantPartial
  rw [chart_curvature_directional_partial C x a u (k • v) w hC,
    chart_curvature_directional_partial C x a u v w hC]
  simp only [chartHessian,
    chartLocalCurvature, map_add, map_sub, map_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_add, smul_sub] <;> abel

theorem chart_curvature_partial_add_right (C : Coeff4) (x a u v w q : E4)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x a u v (w + q) =
      chartCurvatureCovariantPartial C x a u v w +
      chartCurvatureCovariantPartial C x a u v q := by
  unfold chartCurvatureCovariantPartial
  rw [chart_curvature_directional_partial C x a u v (w + q) hC,
    chart_curvature_directional_partial C x a u v w hC,
    chart_curvature_directional_partial C x a u v q hC]
  simp only [chartHessian,
    chartLocalCurvature, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  abel

theorem chart_curvature_partial_smul_right (C : Coeff4) (x a u v w : E4) (k : ℝ)
    (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x) :
    chartCurvatureCovariantPartial C x a u v (k • w) =
      k • chartCurvatureCovariantPartial C x a u v w := by
  unfold chartCurvatureCovariantPartial
  rw [chart_curvature_directional_partial C x a u v (k • w) hC,
    chart_curvature_directional_partial C x a u v w hC]
  simp only [chartHessian,
    chartLocalCurvature, map_add, map_sub, map_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_add, smul_sub] <;> abel

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

/-- Arbitrary-chart correspondence for the actual field derivative. -/
theorem chart_intrinsic_curvature_derivative_arbitrary_chart (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (A X Y Z : Field4) (hA : chartCurvatureSmoothField A)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (b p : M) (hb : p ∈ (extChartAt I4 b).source) :
    tangentCoordChange I4 p b p (chartIntrinsicCurvatureDerivative G A X Y Z p) =
      chartCurvatureCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G b))
        (extChartAt I4 b p) (chartIntrinsicField A b (extChartAt I4 b p))
        (chartIntrinsicField X b (extChartAt I4 b p))
        (chartIntrinsicField Y b (extChartAt I4 b p))
        (chartIntrinsicField Z b (extChartAt I4 b p)) := by
  let x := extChartAt I4 b p
  let C := chartConstructedCoefficients (chartIntrinsicComponents G b)
  let L := tangentCoordChange I4 p b p
  let U := chartIntrinsicField X b
  let V := chartIntrinsicField Y b
  let W := chartIntrinsicField Z b
  let a := chartIntrinsicField A b x
  have hR := chart_intrinsic_curvature_chart_smooth G hs hsig hg X Y Z hX hY hZ
  have hAX := chart_curvature_covariant_chart_smooth G A X hs hsig hg hA hX
  have hAY := chart_curvature_covariant_chart_smooth G A Y hs hsig hg hA hY
  have hAZ := chart_curvature_covariant_chart_smooth G A Z hs hsig hg hA hZ
  have germ := chart_intrinsic_curvature_germ G hs hsig hg X Y Z hX hY hZ b p hb
  have h1 : L (chartIntrinsicCovariantDerivative G A (chartIntrinsicRiemann G X Y Z) p) =
      chartCovariantDerivative (fun z u v => C z u v)
        (fun y => chartLocalCurvature C y (U y) (V y) (W y)) x a := by
    rw [chart_curvature_covariant_value G hs hsig hg A _ hA hR b p hb]
    change fderiv ℝ (chartIntrinsicField (chartIntrinsicRiemann G X Y Z) b) x a +
      C x a (chartIntrinsicField (chartIntrinsicRiemann G X Y Z) b x) = _
    rw [germ.fderiv_eq (𝕜 := ℝ), germ.eq_of_nhds] <;> rfl
  have h2 : L (chartIntrinsicRiemann G (chartIntrinsicCovariantDerivative G A X) Y Z p) =
      chartLocalCurvature C x
        (chartCovariantDerivative (fun z u v => C z u v) U x a) (V x) (W x) := by
    rw [chart_intrinsic_curvature_arbitrary_chart G hs hsig hg _ Y Z hAX hY hZ b p hb,
      chart_intrinsic_field_value _ b p hb,
      chart_curvature_covariant_value G hs hsig hg A X hA hX b p hb]
  have h3 : L (chartIntrinsicRiemann G X (chartIntrinsicCovariantDerivative G A Y) Z p) =
      chartLocalCurvature C x (U x)
        (chartCovariantDerivative (fun z u v => C z u v) V x a) (W x) := by
    rw [chart_intrinsic_curvature_arbitrary_chart G hs hsig hg X _ Z hX hAY hZ b p hb,
      chart_intrinsic_field_value (chartIntrinsicCovariantDerivative G A Y) b p hb,
      chart_curvature_covariant_value G hs hsig hg A Y hA hY b p hb]
  have h4 : L (chartIntrinsicRiemann G X Y (chartIntrinsicCovariantDerivative G A Z) p) =
      chartLocalCurvature C x (U x) (V x)
        (chartCovariantDerivative (fun z u v => C z u v) W x a) := by
    rw [chart_intrinsic_curvature_arbitrary_chart G hs hsig hg X Y _ hX hY hAZ b p hb,
      chart_intrinsic_field_value (chartIntrinsicCovariantDerivative G A Z) b p hb,
      chart_curvature_covariant_value G hs hsig hg A Z hA hZ b p hb]
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hCs : ContDiffAt ℝ ∞ C x :=
    chart_constructed_coefficients_regular_at _ _ ∞ ∞ horder (hg b p hb)
      (chart_intrinsic_signature G hsig b p hb)
  have hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hCs.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  change L (chartIntrinsicCurvatureDerivative G A X Y Z p) =
    chartCurvatureCovariantPartial C x a (U x) (V x) (W x)
  unfold chartIntrinsicCurvatureDerivative
  rw [map_sub, map_sub, map_sub, h1, h2, h3, h4]
  exact chart_curvature_covariant_moving C U V W x a hC
    ((hX b p hb).differentiableAt (by simp))
    ((hY b p hb).differentiableAt (by simp))
    ((hZ b p hb).differentiableAt (by simp))

/-- All four input vectors may be arbitrary, via proved smooth
realization; this is the transport law of a (1,4) tensor. -/
theorem chart_intrinsic_curvature_partial_frame_transport [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p b : M) (hb : p ∈ (extChartAt I4 b).source) (a u v w : E4) :
    (chartTangentFrame b p hb).symm
      (chartCurvatureCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G p))
        (extChartAt I4 p p) a u v w) =
    chartCurvatureCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) ((chartTangentFrame b p hb).symm a)
      ((chartTangentFrame b p hb).symm u) ((chartTangentFrame b p hb).symm v)
      ((chartTangentFrame b p hb).symm w) := by
  obtain ⟨A, hA, ea⟩ := chart_global_smooth_field_exists p a
  obtain ⟨X, hX, eu⟩ := chart_global_smooth_field_exists p u
  obtain ⟨Y, hY, ev⟩ := chart_global_smooth_field_exists p v
  obtain ⟨Z, hZ, ew⟩ := chart_global_smooth_field_exists p w
  have H := chart_intrinsic_curvature_derivative_arbitrary_chart G hs hsig hg
    A X Y Z hA hX hY hZ b p hb
  rw [chart_intrinsic_curvature_derivative_pointwise G hs hsig hg A X Y Z hA hX hY hZ p,
    chart_intrinsic_field_value A b p hb, chart_intrinsic_field_value X b p hb,
    chart_intrinsic_field_value Y b p hb, chart_intrinsic_field_value Z b p hb,
    ea, eu, ev, ew] at H
  exact H

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_curvature_partial_add_direction
#print axioms MicroMacro.chart_curvature_partial_smul_direction
#print axioms MicroMacro.chart_curvature_partial_add_left
#print axioms MicroMacro.chart_curvature_partial_smul_left
#print axioms MicroMacro.chart_curvature_partial_add_middle
#print axioms MicroMacro.chart_curvature_partial_smul_middle
#print axioms MicroMacro.chart_curvature_partial_add_right
#print axioms MicroMacro.chart_curvature_partial_smul_right
#print axioms MicroMacro.chart_intrinsic_curvature_derivative_arbitrary_chart
#print axioms MicroMacro.chart_intrinsic_curvature_partial_frame_transport
