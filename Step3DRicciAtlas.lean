import Step3DRicciIntrinsic

/-! Actual chart comparison on tangent values realized by smooth fields.
The realization hypothesis is explicit; no global bump-function or
paracompactness theorem is asserted here. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)
section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

theorem chart_intrinsic_ricci_add_left (G : Metric4) (p : M) (u v w : E4) :
    chartIntrinsicRicci G p (u + v) w =
      chartIntrinsicRicci G p u w + chartIntrinsicRicci G p v w :=
  chart_local_ricci_add_left _ _ u v w

theorem chart_intrinsic_ricci_add_right (G : Metric4) (p : M) (u v w : E4) :
    chartIntrinsicRicci G p u (v + w) =
      chartIntrinsicRicci G p u v + chartIntrinsicRicci G p u w :=
  chart_local_ricci_add_right _ _ u v w

theorem chart_intrinsic_ricci_smul_left (G : Metric4) (p : M) (v w : E4) (c : ℝ) :
    chartIntrinsicRicci G p (c • v) w = c * chartIntrinsicRicci G p v w :=
  chart_local_ricci_smul_left _ _ v w c

theorem chart_intrinsic_ricci_smul_right (G : Metric4) (p : M) (v w : E4) (c : ℝ) :
    chartIntrinsicRicci G p v (c • w) = c * chartIntrinsicRicci G p v w :=
  chart_local_ricci_smul_right _ _ v w c

/-- Actual chart transport of pointwise curvature, under explicit
realizability of tangent values by globally chart-smooth fields. -/
theorem chart_intrinsic_curvature_frame_transport (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p a : M) (ha : p ∈ (extChartAt I4 a).source)
    (hr : ∀ v : E4, ∃ X : Field4, chartCurvatureSmoothField X ∧ X p = v)
    (u v w : E4) :
    (chartTangentFrame a p ha).symm
      (chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G p))
        (extChartAt I4 p p) u v w) =
    chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G a))
      (extChartAt I4 a p) ((chartTangentFrame a p ha).symm u)
      ((chartTangentFrame a p ha).symm v) ((chartTangentFrame a p ha).symm w) := by
  obtain ⟨X, hX, ex⟩ := hr u
  obtain ⟨Y, hY, ey⟩ := hr v
  obtain ⟨Z, hZ, ez⟩ := hr w
  have H := chart_intrinsic_curvature_arbitrary_chart G hs hsig hg X Y Z hX hY hZ a p ha
  rw [chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p,
    chart_intrinsic_field_value X a p ha, chart_intrinsic_field_value Y a p ha,
    chart_intrinsic_field_value Z a p ha, ex, ey, ez] at H
  exact H

theorem chart_intrinsic_ricci_chart_transport (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p a : M) (ha : p ∈ (extChartAt I4 a).source)
    (hr : ∀ v : E4, ∃ X : Field4, chartCurvatureSmoothField X ∧ X p = v)
    (v w : E4) :
    chartIntrinsicRicci G p v w =
      chartLocalRicci (chartConstructedCoefficients (chartIntrinsicComponents G a))
        (extChartAt I4 a p) ((chartTangentFrame a p ha).symm v)
        ((chartTangentFrame a p ha).symm w) := by
  exact chart_local_ricci_transport _ _ _ _ v w (chartTangentFrame a p ha).symm
    (fun u => chart_intrinsic_curvature_frame_transport G hs hsig hg p a ha hr u v w)

/-- Intrinsic canonical-fiber scalar contraction; arbitrary-chart
independence of the inverse-metric contraction is still to be proved. -/
noncomputable def chartIntrinsicScalar (G : Metric4) (p : M) : ℝ :=
  chartLocalScalar (coordinateMetricInverse (chartIntrinsicComponents G p) (extChartAt I4 p p))
    (chartConstructedCoefficients (chartIntrinsicComponents G p)) (extChartAt I4 p p)

noncomputable def chartIntrinsicEinstein (G : Metric4) (p : M) (v w : E4) : ℝ :=
  chartIntrinsicRicci G p v w - (1 / 2 : ℝ) * G p v w * chartIntrinsicScalar G p

theorem chart_intrinsic_einstein_symmetric (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p : M) (v w : E4) :
    chartIntrinsicEinstein G p v w = chartIntrinsicEinstein G p w v := by
  unfold chartIntrinsicEinstein
  rw [chart_intrinsic_ricci_symmetric G hs hsig hg p v w, hs p v w]

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_intrinsic_ricci_add_left
#print axioms MicroMacro.chart_intrinsic_ricci_add_right
#print axioms MicroMacro.chart_intrinsic_ricci_smul_left
#print axioms MicroMacro.chart_intrinsic_ricci_smul_right
#print axioms MicroMacro.chart_intrinsic_curvature_frame_transport
#print axioms MicroMacro.chart_intrinsic_ricci_chart_transport
#print axioms MicroMacro.chartIntrinsicScalar
#print axioms MicroMacro.chartIntrinsicEinstein
#print axioms MicroMacro.chart_intrinsic_einstein_symmetric
