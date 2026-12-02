import Step3DScalarDerivative

/-! Contracted Bianchi for the actual constructed metric and its
Levi-Civita connection. Both contractions are identified with the
previously defined Ricci and scalar derivatives. No independent
contracted Bianchi hypothesis or constant inverse metric is used. -/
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

/-- Signed contraction of the actual covariant Ricci derivative in a
frame. A Lorentz-orthonormal frame is required for its metric meaning. -/
noncomputable def chartRicciDivergenceInFrame (C : Coeff4) (x : E4)
    (e : E4 ≃ₗ[ℝ] E4) (v : E4) : ℝ :=
  ∑ i : Fin 4, minkowskiMetric i i *
    chartRicciCovariantPartial C x (e (Pi.single i (1 : ℝ)))
      (e (Pi.single i (1 : ℝ))) v

/-- The covariant Ricci derivative is symmetric in its last two
arguments, from the differentiated metric curvature symmetries. -/
theorem chart_ricci_partial_symmetric_of_lowered (B : MetricCoord4) (C : Coeff4)
    (x a : E4) (hC : ContDiffAt ℝ ∞ C x)
    (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, B x (e u) (e v) = coordinateMetricPair minkowskiMetric u v)
    (hfirst : ∀ u v w t, chartLoweredCurvaturePartial B C x a u v w t =
      -chartLoweredCurvaturePartial B C x a v u w t)
    (hlast : ∀ u v w t, chartLoweredCurvaturePartial B C x a u v w t =
      -chartLoweredCurvaturePartial B C x a u v t w)
    (hpair : ∀ u v w t, chartLoweredCurvaturePartial B C x a u v w t =
      chartLoweredCurvaturePartial B C x a w t u v)
    (u v : E4) :
    chartRicciCovariantPartial C x a u v =
      chartRicciCovariantPartial C x a v u := by
  rw [chart_ricci_covariant_partial_lorentz_frame C x a u v hC
      (fun u v => B x u v) e he,
    chart_ricci_covariant_partial_lorentz_frame C x a v u hC
      (fun u v => B x u v) e he]
  apply Finset.sum_congr rfl
  intro i hi
  let z : E4 := e (Pi.single i 1)
  change minkowskiMetric i i * chartLoweredCurvaturePartial B C x a z u v z =
    minkowskiMetric i i * chartLoweredCurvaturePartial B C x a z v u z
  rw [hpair z u v z, hfirst v z z u, hlast z v z u, neg_neg]

/-- Contract the actual differential curvature identity after
specializing all metric-compatibility and regularity hypotheses to
the constructed metric coefficients on an open domain. -/
theorem chart_constructed_contracted_bianchi
    (g : E4 → Fin 4 → Fin 4 → ℝ) (s : Set E4) (ho : IsOpen s)
    (x v : E4) (hx : x ∈ s)
    (hs : ∀ y i j, g y i j = g y j i)
    (hsig : ∀ y ∈ s, hasLorentzSignature (g y))
    (hg : ∀ y ∈ s, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, coordinateMetricPair (g x) (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v) :
    fderiv ℝ (fun y => chartLocalScalar (coordinateMetricInverse g y)
      (chartConstructedCoefficients g) y) x v =
      2 * chartRicciDivergenceInFrame (chartConstructedCoefficients g) x e v := by
  let B : MetricCoord4 := fun y => chartMetricBundle (g y)
  let C : Coeff4 := chartConstructedCoefficients g
  let D := chartLoweredCurvaturePartial B C x
  let f : Fin 4 → E4 := fun i => e (Pi.single i 1)
  let k : Fin 4 → ℝ := fun i => minkowskiMetric i i
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hCs : ContDiffAt ℝ ∞ C x :=
    chart_constructed_coefficients_regular_at g x ∞ ∞ horder (hg x hx) (hsig x hx)
  have hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x :=
    hCs.of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out
  have hc : chartLCAt (fun z u v => B z u v) x (fun u v => C x u v) :=
    chart_open_domain_directional_lift g s ho x hx (fun y _ => hs y)
      (fun i j => (hg x hx i j).differentiableAt (by simp)) (hsig x hx)
  have hn : ∀ᶠ y in 𝓝 x, hasLorentzSignature (g y) :=
    Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from ho.mem_nhds hx)
      (fun y hy => hsig y hy)
  have heB (u v : E4) : B x (e u) (e v) = coordinateMetricPair minkowskiMetric u v := by
    change chartMetricBundle (g x) (e u) (e v) = _
    rw [chart_metric_bundle_eval]
    exact he u v
  have hsym (a : E4) :=
    chart_constructed_lowered_partial_symmetries g s ho x a hx hs hsig hg
  have hfirst (a u v w t : E4) : D a u v w t = -D a v u w t :=
    (hsym a).1 u v w t
  have hlast (a u v w t : E4) : D a u v w t = -D a u v t w :=
    (hsym a).2.1 u v w t
  have hpair (a u v w t : E4) : D a u v w t = D a w t u v :=
    (hsym a).2.2.2 u v w t
  have hrSym (a u v : E4) : chartRicciCovariantPartial C x a u v =
      chartRicciCovariantPartial C x a v u :=
    chart_ricci_partial_symmetric_of_lowered B C x a hCs e heB
      (hfirst a) (hlast a) (hpair a) u v
  have hr (a u w : E4) : chartRicciCovariantPartial C x a u w =
      ∑ j : Fin 4, k j * D a (f j) u w (f j) :=
    chart_ricci_covariant_partial_lorentz_frame C x a u w hCs
      (fun u v => B x u v) e heB
  have H := chart_lowered_double_contraction_algebra D hfirst hlast
    (fun a u v w t => chart_lowered_partial_differential_bianchi B C x a u v w t hC
      (chart_constructed_coefficients_symmetric g hs)) f k v
  have hscalar :
      fderiv ℝ (fun y => chartLocalScalar (coordinateMetricInverse g y) C y) x v =
        ∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D v (f i) (f j) (f j) (f i) := by
    calc
      _ = ∑ i : Fin 4, k i * chartRicciCovariantPartial C x v (f i) (f i) :=
        chart_scalar_derivative_lorentz_frame g C x v hs hn (hg x hx) hCs hc e heB
      _ = ∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D v (f j) (f i) (f i) (f j) := by
        simp_rw [hr, Finset.mul_sum, ← mul_assoc]
      _ = ∑ j : Fin 4, ∑ i : Fin 4, k i * k j * D v (f j) (f i) (f i) (f j) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hdiv : chartRicciDivergenceInFrame C x e v =
      ∑ i : Fin 4, ∑ j : Fin 4, k i * k j * D (f i) (f j) v (f i) (f j) := by
    change (∑ i : Fin 4, k i * chartRicciCovariantPartial C x (f i) (f i) v) = _
    calc
      _ = ∑ i : Fin 4, k i * chartRicciCovariantPartial C x (f i) v (f i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hrSym (f i) (f i) v]
      _ = _ := by simp_rw [hr, Finset.mul_sum, ← mul_assoc]
  change fderiv ℝ (fun y => chartLocalScalar (coordinateMetricInverse g y) C y) x v =
    2 * chartRicciDivergenceInFrame C x e v
  rw [hscalar, hdiv]
  exact H

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

/-- Contracted Bianchi in every actual metric chart and every
Lorentz-orthonormal frame at the point. -/
theorem chart_intrinsic_contracted_bianchi (G : Metric4)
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
    fderiv ℝ (fun y => chartLocalScalar
      (coordinateMetricInverse (chartIntrinsicComponents G b) y)
      (chartConstructedCoefficients (chartIntrinsicComponents G b)) y)
      (extChartAt I4 b p) v =
      2 * chartRicciDivergenceInFrame (chartConstructedCoefficients (chartIntrinsicComponents G b))
        (extChartAt I4 b p) e v := by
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
  exact chart_constructed_contracted_bianchi g s (isOpen_extChartAt_target b)
    (extChartAt I4 b p) v ((extChartAt I4 b).map_source hb)
    (chart_intrinsic_components_symmetric G hs b) hl hd e he

end Manifold
end MicroMacro

#print axioms MicroMacro.chartRicciDivergenceInFrame
#print axioms MicroMacro.chart_ricci_partial_symmetric_of_lowered
#print axioms MicroMacro.chart_constructed_contracted_bianchi
#print axioms MicroMacro.chart_intrinsic_contracted_bianchi
