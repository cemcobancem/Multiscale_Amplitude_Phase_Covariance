import Step3DEinsteinConservation

/-! Transport of actual Ricci and Einstein covariant derivatives.
All transport is derived from the existing curvature derivative and
metric compatibility, with no independent tensor covariance premise. -/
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

/-- Trace invariance transports the actual Ricci derivative. -/
theorem chart_ricci_partial_transport (C D : Coeff4) (x y a u v : E4)
    (hC : ContDiffAt ℝ ∞ C x) (hD : ContDiffAt ℝ ∞ D y)
    (e : E4 ≃ₗ[ℝ] E4)
    (h : ∀ z, e (chartCurvatureCovariantPartial C x a z u v) =
      chartCurvatureCovariantPartial D y (e a) (e z) (e u) (e v)) :
    chartRicciCovariantPartial C x a u v =
      chartRicciCovariantPartial D y (e a) (e u) (e v) := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) D y :=
    hD.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  let L : E4 →ₗ[ℝ] E4 :=
    { toFun := fun z => chartCurvatureCovariantPartial D y (e a) z (e u) (e v)
      map_add' := fun z q => chart_curvature_partial_add_left D y (e a) z (e u) (e v) q h2
      map_smul' := fun k z => chart_curvature_partial_smul_left D y (e a) z (e u) (e v) k h2 }
  rw [chart_ricci_covariant_partial_trace C x a u v hC,
    chart_ricci_covariant_partial_trace D y (e a) (e u) (e v) hD]
  change (∑ i : Fin 4, chartCurvatureCovariantPartial C x a (Pi.single i 1) u v i) =
    ∑ i : Fin 4, L (Pi.single i 1) i
  rw [← chart_frame_trace_invariant L e]
  unfold chartFrameTrace
  apply Finset.sum_congr rfl
  intro i hi
  change chartCurvatureCovariantPartial C x a (Pi.single i 1) u v i =
    e.symm (chartCurvatureCovariantPartial D y (e a) (e (Pi.single i 1)) (e u) (e v)) i
  rw [← h, LinearEquiv.symm_apply_apply]

/-- Specialize the actual scalar derivative formula to the constructed
metric on an open domain. -/
theorem chart_constructed_scalar_derivative_frame
    (g : E4 → Fin 4 → Fin 4 → ℝ) (s : Set E4) (ho : IsOpen s)
    (x a : E4) (hx : x ∈ s)
    (hs : ∀ y i j, g y i j = g y j i)
    (hsig : ∀ y ∈ s, hasLorentzSignature (g y))
    (hg : ∀ y ∈ s, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, coordinateMetricPair (g x) (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v) :
    fderiv ℝ (fun y => chartLocalScalar (coordinateMetricInverse g y)
      (chartConstructedCoefficients g) y) x a =
      ∑ i : Fin 4, minkowskiMetric i i *
        chartRicciCovariantPartial (chartConstructedCoefficients g) x a
          (e (Pi.single i (1 : ℝ))) (e (Pi.single i (1 : ℝ))) := by
  let C := chartConstructedCoefficients g
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hC : ContDiffAt ℝ ∞ C x :=
    chart_constructed_coefficients_regular_at g x ∞ ∞ horder (hg x hx) (hsig x hx)
  have hc : chartLCAt (fun z u v => chartMetricBundle (g z) u v) x
      (fun u v => C x u v) :=
    chart_open_domain_directional_lift g s ho x hx (fun y _ => hs y)
      (fun i j => (hg x hx i j).differentiableAt (by simp)) (hsig x hx)
  have hn : ∀ᶠ y in 𝓝 x, hasLorentzSignature (g y) :=
    Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from ho.mem_nhds hx)
      (fun y hy => hsig y hy)
  have heB (u v : E4) : chartMetricBundle (g x) (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v := by
    rw [chart_metric_bundle_eval]
    exact he u v
  exact chart_scalar_derivative_lorentz_frame g C x a hs hn (hg x hx) hC hc e heB

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

theorem chart_intrinsic_ricci_partial_frame_transport [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p b : M) (hb : p ∈ (extChartAt I4 b).source) (a u v : E4) :
    chartRicciCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G p))
      (extChartAt I4 p p) a u v =
    chartRicciCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) ((chartTangentFrame b p hb).symm a)
      ((chartTangentFrame b p hb).symm u) ((chartTangentFrame b p hb).symm v) := by
  have hp := mem_extChartAt_source (I := I4) p
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hC := chart_constructed_coefficients_regular_at (chartIntrinsicComponents G p)
    (extChartAt I4 p p) ∞ ∞ horder (hg p p hp)
    (chart_intrinsic_signature G hsig p p hp)
  have hD := chart_constructed_coefficients_regular_at (chartIntrinsicComponents G b)
    (extChartAt I4 b p) ∞ ∞ horder (hg b p hb)
    (chart_intrinsic_signature G hsig b p hb)
  exact chart_ricci_partial_transport _ _ _ _ a u v hC hD
    (chartTangentFrame b p hb).symm
    (fun z => chart_intrinsic_curvature_partial_frame_transport G hs hsig hg p b hb a z u v)

theorem chart_intrinsic_scalar_derivative_frame (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source) (a : E4)
    (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, coordinateMetricPair
      (chartIntrinsicComponents G b (extChartAt I4 b p)) (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v) :
    fderiv ℝ (fun y => chartLocalScalar
      (coordinateMetricInverse (chartIntrinsicComponents G b) y)
      (chartConstructedCoefficients (chartIntrinsicComponents G b)) y)
      (extChartAt I4 b p) a =
      ∑ i : Fin 4, minkowskiMetric i i *
        chartRicciCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G b))
          (extChartAt I4 b p) a (e (Pi.single i (1 : ℝ))) (e (Pi.single i (1 : ℝ))) := by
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
  exact chart_constructed_scalar_derivative_frame g s (isOpen_extChartAt_target b)
    (extChartAt I4 b p) a ((extChartAt I4 b).map_source hb)
    (chart_intrinsic_components_symmetric G hs b) hl hd e he

/-- Actual scalar derivative transforms as a covector. -/
theorem chart_intrinsic_scalar_derivative_transport [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p b : M) (hb : p ∈ (extChartAt I4 b).source) (a : E4) :
    fderiv ℝ (fun y => chartLocalScalar
      (coordinateMetricInverse (chartIntrinsicComponents G p) y)
      (chartConstructedCoefficients (chartIntrinsicComponents G p)) y)
      (extChartAt I4 p p) a =
    fderiv ℝ (fun y => chartLocalScalar
      (coordinateMetricInverse (chartIntrinsicComponents G b) y)
      (chartConstructedCoefficients (chartIntrinsicComponents G b)) y)
      (extChartAt I4 b p) ((chartTangentFrame b p hb).symm a) := by
  have hp := mem_extChartAt_source (I := I4) p
  obtain ⟨e, he⟩ := hsig p
  let F := (chartTangentFrame b p hb).symm
  let f := e.trans F
  have he0 (u v : E4) : coordinateMetricPair
      (chartIntrinsicComponents G p (extChartAt I4 p p)) (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v := by
    rw [← chart_metric_bundle_eval, chart_intrinsic_metric_at_self]
    exact he u v
  have hf (u v : E4) : coordinateMetricPair
      (chartIntrinsicComponents G b (extChartAt I4 b p)) (f u) (f v) =
      coordinateMetricPair minkowskiMetric u v := by
    change coordinateMetricPair (chartIntrinsicComponents G b (extChartAt I4 b p))
      (F (e u)) (F (e v)) = _
    rw [chart_intrinsic_metric_pair_transport G p b hb]
    exact he0 u v
  rw [chart_intrinsic_scalar_derivative_frame G hs hsig hg p p hp a e he0,
    chart_intrinsic_scalar_derivative_frame G hs hsig hg b p hb (F a) f hf]
  apply Finset.sum_congr rfl
  intro i hi
  change minkowskiMetric i i * chartRicciCovariantPartial
    (chartConstructedCoefficients (chartIntrinsicComponents G p)) (extChartAt I4 p p)
    a (e (Pi.single i 1)) (e (Pi.single i 1)) =
    minkowskiMetric i i * chartRicciCovariantPartial
      (chartConstructedCoefficients (chartIntrinsicComponents G b)) (extChartAt I4 b p)
      (F a) (F (e (Pi.single i 1))) (F (e (Pi.single i 1)))
  rw [chart_intrinsic_ricci_partial_frame_transport G hs hsig hg p b hb]

/-- Product rule in actual chart representatives, using the constructed
connection rather than independent metric compatibility assumptions. -/
theorem chart_intrinsic_einstein_partial_product [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source) (a u v : E4) :
    chartBilinearCovariantPartial (chartIntrinsicEinsteinRepresentative G b)
      (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) a u v =
    chartRicciCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) a u v -
      (1 / 2 : ℝ) * coordinateMetricPair (chartIntrinsicComponents G b (extChartAt I4 b p)) u v *
        fderiv ℝ (fun y => chartLocalScalar
          (coordinateMetricInverse (chartIntrinsicComponents G b) y)
          (chartConstructedCoefficients (chartIntrinsicComponents G b)) y)
          (extChartAt I4 b p) a := by
  let g := chartIntrinsicComponents G b
  let x := extChartAt I4 b p
  let s := (extChartAt I4 b).target
  let C := chartConstructedCoefficients g
  have hx : x ∈ s := (extChartAt I4 b).map_source hb
  have hl := chart_intrinsic_signature G hsig b p hb
  have hd := hg b p hb
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hC : ContDiffAt ℝ ∞ C x :=
    chart_constructed_coefficients_regular_at g x ∞ ∞ horder hd hl
  have hc : chartLCAt (fun z u v => chartMetricBundle (g z) u v) x
      (fun u v => C x u v) :=
    chart_open_domain_directional_lift g s (isOpen_extChartAt_target b) x hx
      (fun y _ => chart_intrinsic_components_symmetric G hs b y)
      (fun i j => (hd i j).differentiableAt (by simp)) hl
  rw [chart_intrinsic_einstein_partial_correspondence G hs hsig hg b p hb,
    chart_einstein_covariant_partial_product g C x a u v hd hl hC hc,
    chart_metric_bundle_eval]

/-- Full three-slot transport of the actual Einstein tensor derivative,
not merely equality of its vanishing contracted divergence. -/
theorem chart_intrinsic_einstein_partial_frame_transport [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p b : M) (hb : p ∈ (extChartAt I4 b).source) (a u v : E4) :
    chartBilinearCovariantPartial (chartIntrinsicEinsteinRepresentative G p)
      (chartConstructedCoefficients (chartIntrinsicComponents G p))
      (extChartAt I4 p p) a u v =
    chartBilinearCovariantPartial (chartIntrinsicEinsteinRepresentative G b)
      (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) ((chartTangentFrame b p hb).symm a)
      ((chartTangentFrame b p hb).symm u) ((chartTangentFrame b p hb).symm v) := by
  have hp := mem_extChartAt_source (I := I4) p
  rw [chart_intrinsic_einstein_partial_product G hs hsig hg p p hp,
    chart_intrinsic_einstein_partial_product G hs hsig hg b p hb,
    chart_intrinsic_ricci_partial_frame_transport G hs hsig hg p b hb,
    chart_intrinsic_scalar_derivative_transport G hs hsig hg p b hb,
    chart_intrinsic_metric_pair_transport G p b hb]

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_ricci_partial_transport
#print axioms MicroMacro.chart_constructed_scalar_derivative_frame
#print axioms MicroMacro.chart_intrinsic_ricci_partial_frame_transport
#print axioms MicroMacro.chart_intrinsic_scalar_derivative_frame
#print axioms MicroMacro.chart_intrinsic_scalar_derivative_transport
#print axioms MicroMacro.chart_intrinsic_einstein_partial_product
#print axioms MicroMacro.chart_intrinsic_einstein_partial_frame_transport
