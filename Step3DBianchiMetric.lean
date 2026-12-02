import Step3DDifferentialBianchi

/-! Metric specialization of the actual local second Bianchi theorem,
and the field-level intrinsic covariant derivative of curvature.
The field-to-pointwise derivative correspondence is a separate next
obligation; no independent differential Bianchi hypothesis is used. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)

theorem chart_metric_differential_bianchi
    (g : E4 → Fin 4 → Fin 4 → ℝ) (x a u v w : E4)
    (hs : ∀ y i j, g y i j = g y j i)
    (hsig : hasLorentzSignature (g x))
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x) :
    chartCurvatureCovariantPartial (chartConstructedCoefficients g) x a u v w +
      chartCurvatureCovariantPartial (chartConstructedCoefficients g) x u v a w +
      chartCurvatureCovariantPartial (chartConstructedCoefficients g) x v a u w = 0 := by
  apply chart_local_differential_bianchi
  · have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
    have hC : ContDiffAt ℝ ∞ (chartConstructedCoefficients g) x :=
      chart_constructed_coefficients_regular_at g x ∞ ∞ horder hg hsig
    exact hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  · exact chart_constructed_coefficients_symmetric g hs

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

/-- Local second Bianchi for the actual metric representative in any
chart containing the point. -/
theorem chart_intrinsic_metric_differential_bianchi (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (a p : M) (ha : p ∈ (extChartAt I4 a).source) (b u v w : E4) :
    chartCurvatureCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G a))
      (extChartAt I4 a p) b u v w +
    chartCurvatureCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G a))
      (extChartAt I4 a p) u v b w +
    chartCurvatureCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G a))
      (extChartAt I4 a p) v b u w = 0 := by
  exact chart_metric_differential_bianchi _ _ b u v w
    (chart_intrinsic_components_symmetric G hs a)
    (chart_intrinsic_signature G hsig a p ha) (hg a p ha)

/-- Neighborhood equality, not merely equality at a point, of the
actual curvature representative and the local curvature action. -/
theorem chart_intrinsic_curvature_germ (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z : Field4) (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (a p : M) (ha : p ∈ (extChartAt I4 a).source) :
    chartIntrinsicField (chartIntrinsicRiemann G X Y Z) a =ᶠ[𝓝 (extChartAt I4 a p)]
      (fun z => chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G a))
        z (chartIntrinsicField X a z) (chartIntrinsicField Y a z) (chartIntrinsicField Z a z)) := by
  have hm : map (extChartAt I4 a) (𝓝 p) = 𝓝 (extChartAt I4 a p) := by
    rw [map_extChartAt_nhds' ha, ModelWithCorners.range_eq_univ, nhdsWithin_univ]
  rw [← hm]
  change ∀ᶠ q in 𝓝 p, chartIntrinsicField (chartIntrinsicRiemann G X Y Z) a
    (extChartAt I4 a q) = _
  filter_upwards [(isOpen_extChartAt_source a).mem_nhds ha] with q hq
  rw [chart_intrinsic_field_value _ a q hq]
  exact chart_intrinsic_curvature_arbitrary_chart G hs hsig hg X Y Z hX hY hZ a q hq

/-- The covariant derivative of the curvature action defined from the
actual intrinsic connection on smooth tangent fields. -/
noncomputable def chartIntrinsicCurvatureDerivative (G : Metric4)
    (A X Y Z : Field4) (p : M) : TangentSpace I4 p :=
  chartIntrinsicCovariantDerivative G A (chartIntrinsicRiemann G X Y Z) p -
    chartIntrinsicRiemann G (chartIntrinsicCovariantDerivative G A X) Y Z p -
    chartIntrinsicRiemann G X (chartIntrinsicCovariantDerivative G A Y) Z p -
    chartIntrinsicRiemann G X Y (chartIntrinsicCovariantDerivative G A Z) p

theorem chart_intrinsic_curvature_derivative_smooth (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (A X Y Z : Field4) (hA : chartCurvatureSmoothField A)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) :
    chartCurvatureSmoothField (chartIntrinsicCurvatureDerivative G A X Y Z) := by
  have hR := chart_intrinsic_curvature_chart_smooth G hs hsig hg X Y Z hX hY hZ
  have hAX := chart_curvature_covariant_chart_smooth G A X hs hsig hg hA hX
  have hAY := chart_curvature_covariant_chart_smooth G A Y hs hsig hg hA hY
  have hAZ := chart_curvature_covariant_chart_smooth G A Z hs hsig hg hA hZ
  have h1 := chart_curvature_covariant_chart_smooth G A _ hs hsig hg hA hR
  have h2 := chart_intrinsic_curvature_chart_smooth G hs hsig hg _ Y Z hAX hY hZ
  have h3 := chart_intrinsic_curvature_chart_smooth G hs hsig hg X _ Z hX hAY hZ
  have h4 := chart_intrinsic_curvature_chart_smooth G hs hsig hg X Y _ hX hY hAZ
  exact chart_curvature_smooth_sub _ _ (chart_curvature_smooth_sub _ _
    (chart_curvature_smooth_sub _ _ h1 h2) h3) h4

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_metric_differential_bianchi
#print axioms MicroMacro.chart_intrinsic_metric_differential_bianchi
#print axioms MicroMacro.chart_intrinsic_curvature_germ
#print axioms MicroMacro.chartIntrinsicCurvatureDerivative
#print axioms MicroMacro.chart_intrinsic_curvature_derivative_smooth
