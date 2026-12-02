import Step3DDerivativeTransport

/-! Minimal closure: the actual intrinsic Ricci and scalar germs,
and multilinearity of Ricci and Einstein covariant derivatives.
No independent curvature or derivative tensor is postulated. -/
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

theorem chart_ricci_partial_add_direction (C : Coeff4) (x a u v q : E4) (hC : ContDiffAt ℝ ∞ C x) :
    chartRicciCovariantPartial C x (a + q) u v =
      chartRicciCovariantPartial C x a u v +
      chartRicciCovariantPartial C x q u v := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  simp_rw [chart_ricci_covariant_partial_trace C x _ _ _ hC]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_curvature_partial_add_direction C x a (Pi.single i (1 : ℝ)) u v q h2] <;> rfl

theorem chart_ricci_partial_smul_direction (C : Coeff4) (x a u v : E4) (k : ℝ)
    (hC : ContDiffAt ℝ ∞ C x) :
    chartRicciCovariantPartial C x (k • a) u v =
      k • chartRicciCovariantPartial C x a u v := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  simp_rw [chart_ricci_covariant_partial_trace C x _ _ _ hC]
  change (∑ i : Fin 4, chartCurvatureCovariantPartial C x (k • a) (Pi.single i (1 : ℝ)) u v i) =
    k * (∑ i : Fin 4, chartCurvatureCovariantPartial C x a (Pi.single i (1 : ℝ)) u v i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_curvature_partial_smul_direction C x a (Pi.single i (1 : ℝ)) u v k h2] <;> rfl

theorem chart_ricci_partial_add_left (C : Coeff4) (x a u v q : E4) (hC : ContDiffAt ℝ ∞ C x) :
    chartRicciCovariantPartial C x a (u + q) v =
      chartRicciCovariantPartial C x a u v +
      chartRicciCovariantPartial C x a q v := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  simp_rw [chart_ricci_covariant_partial_trace C x _ _ _ hC]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_curvature_partial_add_middle C x a (Pi.single i (1 : ℝ)) u v q h2] <;> rfl

theorem chart_ricci_partial_smul_left (C : Coeff4) (x a u v : E4) (k : ℝ)
    (hC : ContDiffAt ℝ ∞ C x) :
    chartRicciCovariantPartial C x a (k • u) v =
      k • chartRicciCovariantPartial C x a u v := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  simp_rw [chart_ricci_covariant_partial_trace C x _ _ _ hC]
  change (∑ i : Fin 4, chartCurvatureCovariantPartial C x a (Pi.single i (1 : ℝ)) (k • u) v i) =
    k * (∑ i : Fin 4, chartCurvatureCovariantPartial C x a (Pi.single i (1 : ℝ)) u v i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_curvature_partial_smul_middle C x a (Pi.single i (1 : ℝ)) u v k h2] <;> rfl

theorem chart_ricci_partial_add_right (C : Coeff4) (x a u v q : E4) (hC : ContDiffAt ℝ ∞ C x) :
    chartRicciCovariantPartial C x a u (v + q) =
      chartRicciCovariantPartial C x a u v +
      chartRicciCovariantPartial C x a u q := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  simp_rw [chart_ricci_covariant_partial_trace C x _ _ _ hC]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_curvature_partial_add_right C x a (Pi.single i (1 : ℝ)) u v q h2] <;> rfl

theorem chart_ricci_partial_smul_right (C : Coeff4) (x a u v : E4) (k : ℝ)
    (hC : ContDiffAt ℝ ∞ C x) :
    chartRicciCovariantPartial C x a u (k • v) =
      k • chartRicciCovariantPartial C x a u v := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hC.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  simp_rw [chart_ricci_covariant_partial_trace C x _ _ _ hC]
  change (∑ i : Fin 4, chartCurvatureCovariantPartial C x a (Pi.single i (1 : ℝ)) u (k • v) i) =
    k * (∑ i : Fin 4, chartCurvatureCovariantPartial C x a (Pi.single i (1 : ℝ)) u v i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_curvature_partial_smul_right C x a (Pi.single i (1 : ℝ)) u v k h2] <;> rfl

theorem chart_einstein_partial_add_direction
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v q : E4)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x (fun u v => C x u v)) :
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x (a + q) u v =
      chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u v +
      chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x q u v := by
  simp_rw [chart_einstein_covariant_partial_product g C x _ _ _ hg hsig hC hc]
  rw [chart_ricci_partial_add_direction C x a u v q hC]
  simp only [map_add, ContinuousLinearMap.add_apply] <;> ring

theorem chart_einstein_partial_smul_direction
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v : E4) (k : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x (fun u v => C x u v)) :
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x (k • a) u v =
      k • chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u v := by
  simp_rw [chart_einstein_covariant_partial_product g C x _ _ _ hg hsig hC hc]
  rw [chart_ricci_partial_smul_direction C x a u v k hC]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] <;> ring

theorem chart_einstein_partial_add_left
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v q : E4)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x (fun u v => C x u v)) :
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a (u + q) v =
      chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u v +
      chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a q v := by
  simp_rw [chart_einstein_covariant_partial_product g C x _ _ _ hg hsig hC hc]
  rw [chart_ricci_partial_add_left C x a u v q hC]
  simp only [map_add, ContinuousLinearMap.add_apply] <;> ring

theorem chart_einstein_partial_smul_left
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v : E4) (k : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x (fun u v => C x u v)) :
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a (k • u) v =
      k • chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u v := by
  simp_rw [chart_einstein_covariant_partial_product g C x _ _ _ hg hsig hC hc]
  rw [chart_ricci_partial_smul_left C x a u v k hC]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] <;> ring

theorem chart_einstein_partial_add_right
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v q : E4)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x (fun u v => C x u v)) :
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u (v + q) =
      chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u v +
      chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u q := by
  simp_rw [chart_einstein_covariant_partial_product g C x _ _ _ hg hsig hC hc]
  rw [chart_ricci_partial_add_right C x a u v q hC]
  simp only [map_add, ContinuousLinearMap.add_apply] <;> ring

theorem chart_einstein_partial_smul_right
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v : E4) (k : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x (fun u v => C x u v)) :
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u (k • v) =
      k • chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u v := by
  simp_rw [chart_einstein_covariant_partial_product g C x _ _ _ hg hsig hC hc]
  rw [chart_ricci_partial_smul_right C x a u v k hC]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] <;> ring

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

noncomputable def chartIntrinsicRicciRepresentative (G : Metric4)
    (b : M) (y u v : E4) : ℝ :=
  let q := (extChartAt I4 b).symm y
  chartIntrinsicRicci G q (tangentCoordChange I4 b q q u)
    (tangentCoordChange I4 b q q v)

noncomputable def chartIntrinsicScalarRepresentative (G : Metric4)
    (b : M) (y : E4) : ℝ :=
  chartIntrinsicScalar G ((extChartAt I4 b).symm y)

theorem chart_intrinsic_ricci_representative_value [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b : M) (y : E4) (hy : y ∈ (extChartAt I4 b).target) (u v : E4) :
    chartIntrinsicRicciRepresentative G b y u v =
      chartLocalRicci (chartConstructedCoefficients (chartIntrinsicComponents G b)) y u v := by
  let q := (extChartAt I4 b).symm y
  have hq : q ∈ (extChartAt I4 b).source := (extChartAt I4 b).map_target hy
  have hqy : extChartAt I4 b q = y := (extChartAt I4 b).right_inv hy
  let e := chartTangentFrame b q hq
  have hr := chart_intrinsic_ricci_chart_transport G hs hsig hg q b hq
    (chart_global_smooth_field_exists q) (e u) (e v)
  change chartIntrinsicRicci G q (e u) (e v) =
    chartLocalRicci (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b q) (e.symm (e u)) (e.symm (e v)) at hr
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hqy] at hr
  exact hr

theorem chart_intrinsic_scalar_representative_value [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b : M) (y : E4) (hy : y ∈ (extChartAt I4 b).target) :
    chartIntrinsicScalarRepresentative G b y =
      chartLocalScalar (coordinateMetricInverse (chartIntrinsicComponents G b) y)
        (chartConstructedCoefficients (chartIntrinsicComponents G b)) y := by
  let q := (extChartAt I4 b).symm y
  have hq : q ∈ (extChartAt I4 b).source := (extChartAt I4 b).map_target hy
  have hqy : extChartAt I4 b q = y := (extChartAt I4 b).right_inv hy
  have H := chart_intrinsic_scalar_chart_transport_hausdorff G hs hsig hg q b hq
  rw [hqy] at H
  exact H

theorem chart_intrinsic_ricci_partial_correspondence [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source) (a u v : E4) :
    chartBilinearCovariantPartial (chartIntrinsicRicciRepresentative G b)
      (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) a u v =
    chartRicciCovariantPartial (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) a u v := by
  let x := extChartAt I4 b p
  let C := chartConstructedCoefficients (chartIntrinsicComponents G b)
  have hx : x ∈ (extChartAt I4 b).target := (extChartAt I4 b).map_source hb
  have he (u v : E4) : (fun y => chartIntrinsicRicciRepresentative G b y u v) =ᶠ[𝓝 x]
      (fun y => chartLocalRicci C y u v) := by
    filter_upwards [(isOpen_extChartAt_target b).mem_nhds hx] with y hy
    exact chart_intrinsic_ricci_representative_value G hs hsig hg b y hy u v
  change chartBilinearCovariantPartial (chartIntrinsicRicciRepresentative G b) C x a u v =
    chartRicciCovariantPartial C x a u v
  unfold chartBilinearCovariantPartial chartRicciCovariantPartial
  rw [(he u v).fderiv_eq (𝕜 := ℝ), (he (C x a u) v).eq_of_nhds,
    (he u (C x a v)).eq_of_nhds]

theorem chart_intrinsic_scalar_fderiv_correspondence [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source) :
    fderiv ℝ (chartIntrinsicScalarRepresentative G b) (extChartAt I4 b p) =
    fderiv ℝ (fun y => chartLocalScalar
      (coordinateMetricInverse (chartIntrinsicComponents G b) y)
      (chartConstructedCoefficients (chartIntrinsicComponents G b)) y) (extChartAt I4 b p) := by
  let x := extChartAt I4 b p
  have hx : x ∈ (extChartAt I4 b).target := (extChartAt I4 b).map_source hb
  have he : chartIntrinsicScalarRepresentative G b =ᶠ[𝓝 x]
      (fun y => chartLocalScalar (coordinateMetricInverse (chartIntrinsicComponents G b) y)
        (chartConstructedCoefficients (chartIntrinsicComponents G b)) y) := by
    filter_upwards [(isOpen_extChartAt_target b).mem_nhds hx] with y hy
    exact chart_intrinsic_scalar_representative_value G hs hsig hg b y hy
  exact he.fderiv_eq (𝕜 := ℝ)

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_ricci_partial_add_direction
#print axioms MicroMacro.chart_ricci_partial_smul_direction
#print axioms MicroMacro.chart_ricci_partial_add_left
#print axioms MicroMacro.chart_ricci_partial_smul_left
#print axioms MicroMacro.chart_ricci_partial_add_right
#print axioms MicroMacro.chart_ricci_partial_smul_right
#print axioms MicroMacro.chart_einstein_partial_add_direction
#print axioms MicroMacro.chart_einstein_partial_smul_direction
#print axioms MicroMacro.chart_einstein_partial_add_left
#print axioms MicroMacro.chart_einstein_partial_smul_left
#print axioms MicroMacro.chart_einstein_partial_add_right
#print axioms MicroMacro.chart_einstein_partial_smul_right
#print axioms MicroMacro.chartIntrinsicRicciRepresentative
#print axioms MicroMacro.chartIntrinsicScalarRepresentative
#print axioms MicroMacro.chart_intrinsic_ricci_representative_value
#print axioms MicroMacro.chart_intrinsic_scalar_representative_value
#print axioms MicroMacro.chart_intrinsic_ricci_partial_correspondence
#print axioms MicroMacro.chart_intrinsic_scalar_fderiv_correspondence
