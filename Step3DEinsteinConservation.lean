import Step3DContractedBianchi

/-! Actual Einstein tensor differentiation and conservation. The
intrinsic representative is formed from the already defined intrinsic
Einstein tensor, not from a separately stipulated divergence. -/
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
local notation "MetricCoord4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)

theorem chart_local_scalar_smooth_actual (g : E4 → Fin 4 → Fin 4 → ℝ)
    (C : Coeff4) (x : E4)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x) :
    ContDiffAt ℝ ∞ (fun y => chartLocalScalar (coordinateMetricInverse g y) C y) x := by
  unfold chartLocalScalar
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (chart_inverse_regular_at g x ∞ hg hsig i j).mul
    (chart_local_ricci_smooth C x (Pi.single i 1) (Pi.single j 1) hC)

/-- Contraction of the metric with a covector in a Lorentz frame. -/
theorem chart_lorentz_covector_contraction (B : E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (e : E4 ≃ₗ[ℝ] E4) (L : E4 →L[ℝ] ℝ) (v : E4)
    (hs : ∀ u w, B u w = B w u)
    (he : ∀ u w, B (e u) (e w) = coordinateMetricPair minkowskiMetric u w) :
    (∑ i : Fin 4, minkowskiMetric i i * B (e (Pi.single i (1 : ℝ))) v *
      L (e (Pi.single i (1 : ℝ)))) = L v := by
  let z := e.symm v
  have hz : e z = v := e.apply_symm_apply v
  have hv : v = ∑ i : Fin 4, z i • e (Pi.single i (1 : ℝ)) := by
    have H := chart_linear_basis_expand e.toLinearMap z
    change e z = ∑ i : Fin 4, z i • e (Pi.single i (1 : ℝ)) at H
    rw [hz] at H
    exact H
  calc
    _ = ∑ i : Fin 4, z i * L (e (Pi.single i (1 : ℝ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      let b : E4 := Pi.single i 1
      have hb : coordinateMetricPair minkowskiMetric z b = minkowskiMetric i i * z i := by
        fin_cases i <;> simp [coordinateMetricPair, minkowskiMetric, b, Fin.sum_univ_succ,
          Pi.single_apply] <;> ring
      have hk : minkowskiMetric i i * minkowskiMetric i i = 1 := by
        fin_cases i <;> norm_num [minkowskiMetric]
      have hB : B (e b) v = minkowskiMetric i i * z i := by
        rw [hs (e b) v, ← hz, he, hb]
      change minkowskiMetric i i * B (e b) v * L (e b) = z i * L (e b)
      rw [hB, ← mul_assoc, hk, one_mul]
    _ = L (∑ i : Fin 4, z i • e (Pi.single i (1 : ℝ))) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = L v := by rw [← hv]

noncomputable def chartLocalEinsteinActual
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x u v : E4) : ℝ :=
  chartLocalRicci C x u v - (1 / 2 : ℝ) * chartMetricBundle (g x) u v *
    chartLocalScalar (coordinateMetricInverse g x) C x

/-- Covariant differentiation of the evaluations of an actual bilinear
tensor representative on constant coordinate vectors. -/
noncomputable def chartBilinearCovariantPartial (T : E4 → E4 → E4 → ℝ)
    (C : Coeff4) (x a u v : E4) : ℝ :=
  fderiv ℝ (fun y => T y u v) x a -
    T x (C x a u) v - T x u (C x a v)

theorem chart_einstein_covariant_partial_product
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v : E4)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x
      (fun u v => C x u v)) :
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x a u v =
      chartRicciCovariantPartial C x a u v -
        (1 / 2 : ℝ) * chartMetricBundle (g x) u v *
          fderiv ℝ (fun y => chartLocalScalar (coordinateMetricInverse g y) C y) x a := by
  let B := fun y => chartMetricBundle (g y)
  let S := fun y => chartLocalScalar (coordinateMetricInverse g y) C y
  have hB : DifferentiableAt ℝ B x :=
    (chart_metric_bundle_regular_infty g x hg).differentiableAt (by simp)
  have hBuv : DifferentiableAt ℝ (fun y => B y u v) x :=
    (hB.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have hR : DifferentiableAt ℝ (fun y => chartLocalRicci C y u v) x :=
    (chart_local_ricci_smooth C x u v hC).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ S x :=
    (chart_local_scalar_smooth_actual g C x hg hsig hC).differentiableAt (by simp)
  have hhalf : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * B y u v) x :=
    (differentiableAt_const (1 / 2 : ℝ)).mul hBuv
  have hz : fderiv ℝ (fun _ : E4 => (1 / 2 : ℝ)) x = 0 := by
    exact congrFun (show fderiv ℝ (Function.const E4 (1 / 2 : ℝ)) = 0 from
      fderiv_const (1 / 2 : ℝ)) x
  have hm : fderiv ℝ (fun y => B y u v) x a =
      B x (C x a u) v + B x u (C x a v) := hc.2 a u v
  unfold chartBilinearCovariantPartial chartLocalEinsteinActual chartRicciCovariantPartial
  change fderiv ℝ (fun y => chartLocalRicci C y u v -
    (1 / 2 : ℝ) * B y u v * S y) x a -
      (chartLocalRicci C x (C x a u) v - (1 / 2 : ℝ) * B x (C x a u) v * S x) -
      (chartLocalRicci C x u (C x a v) - (1 / 2 : ℝ) * B x u (C x a v) * S x) =
    fderiv ℝ (fun y => chartLocalRicci C y u v) x a -
      chartLocalRicci C x (C x a u) v - chartLocalRicci C x u (C x a v) -
      (1 / 2 : ℝ) * B x u v * fderiv ℝ S x a
  -- Give the pointwise product its explicit lambda type before
  -- applying the differentiation lemmas. This avoids rewrite matching
  -- against the definitionally equal function-space multiplication.
  have hP : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * B y u v * S y) x :=
    hhalf.mul hS
  have hsub :
      fderiv ℝ (fun y => chartLocalRicci C y u v -
        (1 / 2 : ℝ) * B y u v * S y) x =
        fderiv ℝ (fun y => chartLocalRicci C y u v) x -
          fderiv ℝ (fun y => (1 / 2 : ℝ) * B y u v * S y) x :=
    fderiv_fun_sub hR hP
  have hmul :
      fderiv ℝ (fun y => (1 / 2 : ℝ) * B y u v * S y) x =
        ((1 / 2 : ℝ) * B x u v) • fderiv ℝ S x +
          S x • fderiv ℝ (fun y => (1 / 2 : ℝ) * B y u v) x :=
    fderiv_fun_mul hhalf hS
  have hhalfder :
      fderiv ℝ (fun y => (1 / 2 : ℝ) * B y u v) x =
        (1 / 2 : ℝ) • fderiv ℝ (fun y => B y u v) x +
          B x u v • fderiv ℝ (fun _ : E4 => (1 / 2 : ℝ)) x :=
    fderiv_fun_mul (differentiableAt_const (1 / 2 : ℝ)) hBuv
  rw [hsub, hmul, hhalfder, hz]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
    mul_zero, add_zero]
  rw [hm]
  ring

noncomputable def chartBilinearDivergenceInFrame (T : E4 → E4 → E4 → ℝ)
    (C : Coeff4) (x : E4) (e : E4 ≃ₗ[ℝ] E4) (v : E4) : ℝ :=
  ∑ i : Fin 4, minkowskiMetric i i *
    chartBilinearCovariantPartial T C x (e (Pi.single i (1 : ℝ)))
      (e (Pi.single i (1 : ℝ))) v

theorem chart_constructed_einstein_conservation
    (g : E4 → Fin 4 → Fin 4 → ℝ) (s : Set E4) (ho : IsOpen s)
    (x v : E4) (hx : x ∈ s)
    (hs : ∀ y i j, g y i j = g y j i)
    (hsig : ∀ y ∈ s, hasLorentzSignature (g y))
    (hg : ∀ y ∈ s, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u w, coordinateMetricPair (g x) (e u) (e w) =
      coordinateMetricPair minkowskiMetric u w) :
    chartBilinearDivergenceInFrame
      (chartLocalEinsteinActual g (chartConstructedCoefficients g))
      (chartConstructedCoefficients g) x e v = 0 := by
  let C : Coeff4 := chartConstructedCoefficients g
  let B := chartMetricBundle (g x)
  let S := fun y => chartLocalScalar (coordinateMetricInverse g y) C y
  let f : Fin 4 → E4 := fun i => e (Pi.single i 1)
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hCs : ContDiffAt ℝ ∞ C x :=
    chart_constructed_coefficients_regular_at g x ∞ ∞ horder (hg x hx) (hsig x hx)
  have hc : chartLCAt (fun y u v => chartMetricBundle (g y) u v) x
      (fun u v => C x u v) :=
    chart_open_domain_directional_lift g s ho x hx (fun y _ => hs y)
      (fun i j => (hg x hx i j).differentiableAt (by simp)) (hsig x hx)
  have heB (u w : E4) : B (e u) (e w) = coordinateMetricPair minkowskiMetric u w := by
    change chartMetricBundle (g x) (e u) (e w) = _
    rw [chart_metric_bundle_eval]
    exact he u w
  have hb := chart_constructed_contracted_bianchi g s ho x v hx hs hsig hg e he
  have htrace := chart_lorentz_covector_contraction B e (fderiv ℝ S x) v
    (chart_bundle_symmetry (g x) (hs x)) heB
  change (∑ i : Fin 4, minkowskiMetric i i *
    chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x (f i) (f i) v) = 0
  have H (i : Fin 4) :
      chartBilinearCovariantPartial (chartLocalEinsteinActual g C) C x (f i) (f i) v =
        chartRicciCovariantPartial C x (f i) (f i) v -
          (1 / 2 : ℝ) * B (f i) v * fderiv ℝ S x (f i) :=
    chart_einstein_covariant_partial_product g C x (f i) (f i) v
      (hg x hx) (hsig x hx) hCs hc
  have hsum :
      (∑ i : Fin 4, minkowskiMetric i i *
        ((1 / 2 : ℝ) * B (f i) v * fderiv ℝ S x (f i))) =
      (1 / 2 : ℝ) * fderiv ℝ S x v := by
    rw [← htrace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp_rw [H, mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  change chartRicciDivergenceInFrame C x e v - (1 / 2 : ℝ) * fderiv ℝ S x v = 0
  change fderiv ℝ S x v = 2 * chartRicciDivergenceInFrame C x e v at hb
  linarith only [hb]

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

/-- Pull back the actual intrinsic Einstein tensor to coordinate
vectors of a fixed chart. Values outside the chart target are immaterial. -/
noncomputable def chartIntrinsicEinsteinRepresentative (G : Metric4)
    (b : M) (y u v : E4) : ℝ :=
  let q := (extChartAt I4 b).symm y
  chartIntrinsicEinstein G q (tangentCoordChange I4 b q q u)
    (tangentCoordChange I4 b q q v)

theorem chart_intrinsic_einstein_representative_value [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b : M) (y : E4) (hy : y ∈ (extChartAt I4 b).target) (u v : E4) :
    chartIntrinsicEinsteinRepresentative G b y u v =
      chartLocalEinsteinActual (chartIntrinsicComponents G b)
        (chartConstructedCoefficients (chartIntrinsicComponents G b)) y u v := by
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
  have hS := chart_intrinsic_scalar_chart_transport_hausdorff G hs hsig hg q b hq
  rw [hqy] at hS
  have hm : chartMetricBundle (chartIntrinsicComponents G b y) u v = G q (e u) (e v) := by
    rw [← hqy, chart_intrinsic_components_bundle, chart_intrinsic_form_value G b q hq]
    rfl
  change chartIntrinsicEinstein G q (e u) (e v) = _
  unfold chartIntrinsicEinstein chartLocalEinsteinActual
  rw [hr, hS, hm]

/-- Equality of actual intrinsic and local tensor germs, so the
directional derivatives agree, not just the values at the point. -/
theorem chart_intrinsic_einstein_partial_correspondence [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source) (a u v : E4) :
    chartBilinearCovariantPartial (chartIntrinsicEinsteinRepresentative G b)
      (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) a u v =
    chartBilinearCovariantPartial (chartLocalEinsteinActual (chartIntrinsicComponents G b)
      (chartConstructedCoefficients (chartIntrinsicComponents G b)))
      (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) a u v := by
  let x := extChartAt I4 b p
  let C := chartConstructedCoefficients (chartIntrinsicComponents G b)
  let T := chartLocalEinsteinActual (chartIntrinsicComponents G b) C
  have hx : x ∈ (extChartAt I4 b).target := (extChartAt I4 b).map_source hb
  have he (u v : E4) : (fun y => chartIntrinsicEinsteinRepresentative G b y u v) =ᶠ[𝓝 x]
      (fun y => T y u v) := by
    filter_upwards [(isOpen_extChartAt_target b).mem_nhds hx] with y hy
    exact chart_intrinsic_einstein_representative_value G hs hsig hg b y hy u v
  change chartBilinearCovariantPartial (chartIntrinsicEinsteinRepresentative G b) C x a u v =
    chartBilinearCovariantPartial T C x a u v
  unfold chartBilinearCovariantPartial
  rw [(he u v).fderiv_eq (𝕜 := ℝ), (he (C x a u) v).eq_of_nhds,
    (he u (C x a v)).eq_of_nhds]

/-- Divergence of the actual intrinsic Einstein tensor, evaluated in
any chart and any Lorentz-orthonormal frame at the point. -/
theorem chart_intrinsic_einstein_conservation [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (b p : M) (hb : p ∈ (extChartAt I4 b).source) (v : E4)
    (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u w, coordinateMetricPair
      (chartIntrinsicComponents G b (extChartAt I4 b p)) (e u) (e w) =
      coordinateMetricPair minkowskiMetric u w) :
    chartBilinearDivergenceInFrame (chartIntrinsicEinsteinRepresentative G b)
      (chartConstructedCoefficients (chartIntrinsicComponents G b))
      (extChartAt I4 b p) e v = 0 := by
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
  have H := chart_constructed_einstein_conservation g s (isOpen_extChartAt_target b)
    (extChartAt I4 b p) v ((extChartAt I4 b).map_source hb)
    (chart_intrinsic_components_symmetric G hs b) hl hd e he
  rw [← H]
  unfold chartBilinearDivergenceInFrame
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_intrinsic_einstein_partial_correspondence G hs hsig hg b p hb]

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_local_scalar_smooth_actual
#print axioms MicroMacro.chart_lorentz_covector_contraction
#print axioms MicroMacro.chartLocalEinsteinActual
#print axioms MicroMacro.chartBilinearCovariantPartial
#print axioms MicroMacro.chart_einstein_covariant_partial_product
#print axioms MicroMacro.chartBilinearDivergenceInFrame
#print axioms MicroMacro.chart_constructed_einstein_conservation
#print axioms MicroMacro.chartIntrinsicEinsteinRepresentative
#print axioms MicroMacro.chart_intrinsic_einstein_representative_value
#print axioms MicroMacro.chart_intrinsic_einstein_partial_correspondence
#print axioms MicroMacro.chart_intrinsic_einstein_conservation
