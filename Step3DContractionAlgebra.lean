import Step3DLoweredDerivative

/-! Constructed metric specialization and the algebraic double contraction
of the actual differentiated curvature. The identification of these
contractions with derivatives of Ricci and scalar curvature is separate. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)
local notation "MetricCoord4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)

theorem chart_metric_bundle_regular_infty (g : E4 → Fin 4 → Fin 4 → ℝ)
    (x : E4) (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x) :
    ContDiffAt ℝ ∞ (fun y => chartMetricBundle (g y)) x := by
  unfold chartMetricBundle
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (hg i j).smul contDiffAt_const

/-- No independent compatibility or curvature symmetry premise is
required for the constructed coefficients of the metric. -/
theorem chart_constructed_lowered_partial_symmetries
    (g : E4 → Fin 4 → Fin 4 → ℝ) (s : Set E4) (ho : IsOpen s)
    (x a : E4) (hx : x ∈ s)
    (hs : ∀ y i j, g y i j = g y j i)
    (hsig : ∀ y ∈ s, hasLorentzSignature (g y))
    (hg : ∀ y ∈ s, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y) :
    let D := chartLoweredCurvaturePartial (fun y => chartMetricBundle (g y))
      (chartConstructedCoefficients g) x a
    (∀ u v w t, D u v w t = -D v u w t) ∧
    (∀ u v w t, D u v w t = -D u v t w) ∧
    (∀ u v w t, D u v w t + D v w u t + D w u v t = 0) ∧
    (∀ u v w t, D u v w t = D w t u v) := by
  let B : MetricCoord4 := fun y => chartMetricBundle (g y)
  let C := chartConstructedCoefficients g
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  exact chart_lowered_partial_symmetries_open B C s ho x a hx
    (fun y hy => chart_metric_bundle_regular_infty g y (hg y hy))
    (fun y hy => chart_constructed_coefficients_regular_at g y ∞ ∞ horder
      (hg y hy) (hsig y hy))
    (fun y hy => chart_open_domain_directional_lift g s ho y hy
      (fun z _ => hs z) (fun i j => (hg y hy i j).differentiableAt (by simp)) (hsig y hy))
    (chart_constructed_coefficients_symmetric g hs)
    (fun y _ => chart_bundle_symmetry (g y) (hs y))

/-- Algebraic double contraction of the differential Bianchi identity.
The weights may in particular be the signs of a pseudo-orthonormal
frame. No assumption that a contracted derivative is an actual
covariant derivative of Ricci is made in this lemma. -/
theorem chart_lowered_double_contraction_algebra
    (D : E4 → E4 → E4 → E4 → E4 → ℝ)
    (hfirst : ∀ a u v w t, D a u v w t = -D a v u w t)
    (hlast : ∀ a u v w t, D a u v w t = -D a u v t w)
    (hB : ∀ a u v w t, D a u v w t + D u v a w t + D v a u w t = 0)
    (e : Fin 4 → E4) (k : Fin 4 → ℝ) (v : E4) :
    (∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D v (e i) (e j) (e j) (e i)) =
      2 * (∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D (e i) (e j) v (e i) (e j)) := by
  have H (i j : Fin 4) :
      D v (e i) (e j) (e j) (e i) =
        D (e i) (e j) v (e i) (e j) + D (e j) (e i) v (e j) (e i) := by
    have H := hB v (e i) (e j) (e j) (e i)
    rw [hlast (e i) (e j) v (e j) (e i),
      hfirst (e j) v (e i) (e j) (e i)] at H
    linarith only [H]
  have hswap :
      (∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D (e j) (e i) v (e j) (e i)) =
      (∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D (e i) (e j) v (e i) (e j)) := by
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4, k i * k j * D (e j) (e i) v (e j) (e i) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
  simp_rw [H, mul_add, Finset.sum_add_distrib]
  rw [hswap]
  ring

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

/-- Differentiated curvature symmetries on the full target of every
actual intrinsic metric chart. -/
theorem chart_intrinsic_lowered_partial_symmetries (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source) (a : E4) :
    let D := chartLoweredCurvaturePartial (fun y => chartMetricBundle (chartIntrinsicComponents G b y))
      (chartConstructedCoefficients (chartIntrinsicComponents G b)) (extChartAt I4 b p) a
    (∀ u v w t, D u v w t = -D v u w t) ∧
    (∀ u v w t, D u v w t = -D u v t w) ∧
    (∀ u v w t, D u v w t + D v w u t + D w u v t = 0) ∧
    (∀ u v w t, D u v w t = D w t u v) := by
  let g := chartIntrinsicComponents G b
  let s := (extChartAt I4 b).target
  have hl (y : E4) (hy : y ∈ s) : hasLorentzSignature (g y) := by
    have H := chart_intrinsic_signature G hsig b ((extChartAt I4 b).symm y)
      ((extChartAt I4 b).map_target hy)
    rw [(extChartAt I4 b).right_inv hy] at H
    exact H
  have hd (y : E4) (hy : y ∈ s) (i j : Fin 4) :
      ContDiffAt ℝ ∞ (fun z => g z i j) y := by
    have H := hg b ((extChartAt I4 b).symm y) ((extChartAt I4 b).map_target hy) i j
    rw [(extChartAt I4 b).right_inv hy] at H
    exact H
  exact chart_constructed_lowered_partial_symmetries g s (isOpen_extChartAt_target b)
    (extChartAt I4 b p) a ((extChartAt I4 b).map_source hb)
    (chart_intrinsic_components_symmetric G hs b) hl hd

/-- The algebraic double contraction applied to the actual derivative
of the constructed curvature in an arbitrary intrinsic chart.
Identifying the two sums with scalar derivative and Ricci divergence
still requires the contraction-derivative correspondence. -/
theorem chart_intrinsic_lowered_double_contraction (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source)
    (e : Fin 4 → E4) (k : Fin 4 → ℝ) (v : E4) :
    let D := chartLoweredCurvaturePartial (fun y => chartMetricBundle (chartIntrinsicComponents G b y))
      (chartConstructedCoefficients (chartIntrinsicComponents G b)) (extChartAt I4 b p)
    (∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D v (e i) (e j) (e j) (e i)) =
      2 * (∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D (e i) (e j) v (e i) (e j)) := by
  let g := chartIntrinsicComponents G b
  let x := extChartAt I4 b p
  let B : MetricCoord4 := fun y => chartMetricBundle (g y)
  let C := chartConstructedCoefficients g
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hCs : ContDiffAt ℝ ∞ C x :=
    chart_constructed_coefficients_regular_at g x ∞ ∞ horder (hg b p hb)
      (chart_intrinsic_signature G hsig b p hb)
  have hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hCs.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  exact chart_lowered_double_contraction_algebra (chartLoweredCurvaturePartial B C x)
    (fun a => (chart_intrinsic_lowered_partial_symmetries G hs hsig hg b p hb a).1)
    (fun a => (chart_intrinsic_lowered_partial_symmetries G hs hsig hg b p hb a).2.1)
    (fun a u v w t => chart_lowered_partial_differential_bianchi B C x a u v w t hC
      (chart_constructed_coefficients_symmetric g (chart_intrinsic_components_symmetric G hs b)))
    e k v

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_metric_bundle_regular_infty
#print axioms MicroMacro.chart_constructed_lowered_partial_symmetries
#print axioms MicroMacro.chart_lowered_double_contraction_algebra
#print axioms MicroMacro.chart_intrinsic_lowered_partial_symmetries
#print axioms MicroMacro.chart_intrinsic_lowered_double_contraction
