import Step3DBianchiTensor

/-! Differentiate the actual metric-lowered curvature identities.
The open-domain theorem derives the input curvature symmetries from
smoothness and Levi-Civita compatibility, not from independent jets. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)
local notation "MetricCoord4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)

noncomputable def chartLoweredCurvatureAt (B : MetricCoord4) (C : Coeff4)
    (x u v w t : E4) : ℝ :=
  B x (chartLocalCurvature C x u v w) t

noncomputable def chartLoweredCurvaturePartial (B : MetricCoord4) (C : Coeff4)
    (x a u v w t : E4) : ℝ :=
  B x (chartCurvatureCovariantPartial C x a u v w) t

theorem chart_lowered_curvature_differentiable (B : MetricCoord4) (C : Coeff4)
    (x u v w t : E4) (hB : DifferentiableAt ℝ B x)
    (hC : ContDiffAt ℝ ∞ C x) :
    DifferentiableAt ℝ (fun y => chartLoweredCurvatureAt B C y u v w t) x := by
  have hR := (chart_local_curvature_smooth C (fun _ => u) (fun _ => v)
    (fun _ => w) x hC contDiffAt_const contDiffAt_const contDiffAt_const).differentiableAt
      (by simp)
  exact (hB.clm_apply hR).clm_apply (differentiableAt_const t)

/-- Metric compatibility expresses the ordinary derivative as the
covariant lowered derivative plus the four input connection terms. -/
theorem chart_lowered_curvature_derivative (B : MetricCoord4) (C : Coeff4)
    (x a u v w t : E4) (hB : DifferentiableAt ℝ B x)
    (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun z u v => B z u v) x (fun u v => C x u v)) :
    fderiv ℝ (fun y => chartLoweredCurvatureAt B C y u v w t) x a =
      chartLoweredCurvaturePartial B C x a u v w t +
      chartLoweredCurvatureAt B C x (C x a u) v w t +
      chartLoweredCurvatureAt B C x u (C x a v) w t +
      chartLoweredCurvatureAt B C x u v (C x a w) t +
      chartLoweredCurvatureAt B C x u v w (C x a t) := by
  have hR := (chart_local_curvature_smooth C (fun _ => u) (fun _ => v)
    (fun _ => w) x hC contDiffAt_const contDiffAt_const contDiffAt_const).differentiableAt
      (by simp)
  unfold chartLoweredCurvatureAt chartLoweredCurvaturePartial
  rw [chart_covariant_metric_fields B C
    (fun y => chartLocalCurvature C y u v w) (fun _ => t) x a
    hB hR (differentiableAt_const t) hc]
  have ht : fderiv ℝ (fun _ : E4 => t) x = 0 := by
    exact congrFun (show fderiv ℝ (Function.const E4 t) = 0 from fderiv_const t) x
  simp only [chartCovariantDerivative, chartCurvatureCovariantPartial, ht,
    ContinuousLinearMap.zero_apply, zero_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply] <;> abel

theorem chart_lowered_partial_skew_first (B : MetricCoord4) (C : Coeff4)
    (x a u v w t : E4) (hB : DifferentiableAt ℝ B x)
    (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun z u v => B z u v) x (fun u v => C x u v))
    (hnear : ∀ᶠ y in 𝓝 x, ∀ u v w t : E4,
        chartLoweredCurvatureAt B C y u v w t +
        chartLoweredCurvatureAt B C y v u w t = 0) :
    chartLoweredCurvaturePartial B C x a u v w t +
      chartLoweredCurvaturePartial B C x a v u w t = 0 := by
  have hd1 := chart_lowered_curvature_differentiable B C x u v w t hB hC
  have hd2 := chart_lowered_curvature_differentiable B C x v u w t hB hC
  have he : ((fun y => chartLoweredCurvatureAt B C y u v w t) + (fun y => chartLoweredCurvatureAt B C y v u w t)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hnear] with y hy
    exact hy u v w t
  have H := congrArg (fun L : E4 →L[ℝ] ℝ => L a) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_add hd1 hd2] at H
  have hz : fderiv ℝ (fun _ : E4 => (0 : ℝ)) x = 0 := by
    exact congrFun (show fderiv ℝ (Function.const E4 (0 : ℝ)) = 0 from fderiv_const (0 : ℝ)) x
  rw [hz] at H
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] at H
  rw [chart_lowered_curvature_derivative B C x a u v w t hB hC hc,
    chart_lowered_curvature_derivative B C x a v u w t hB hC hc] at H
  have hp : ∀ u v w t : E4, chartLoweredCurvatureAt B C x u v w t +
      chartLoweredCurvatureAt B C x v u w t = 0 := hnear.self_of_nhds
  have e1 := hp (C x a u) v w t
  have e2 := hp u (C x a v) w t
  have e3 := hp u v (C x a w) t
  have e4 := hp u v w (C x a t)
  linarith only [H, e1, e2, e3, e4]

theorem chart_lowered_partial_skew_last (B : MetricCoord4) (C : Coeff4)
    (x a u v w t : E4) (hB : DifferentiableAt ℝ B x)
    (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun z u v => B z u v) x (fun u v => C x u v))
    (hnear : ∀ᶠ y in 𝓝 x, ∀ u v w t : E4,
        chartLoweredCurvatureAt B C y u v w t +
        chartLoweredCurvatureAt B C y u v t w = 0) :
    chartLoweredCurvaturePartial B C x a u v w t +
      chartLoweredCurvaturePartial B C x a u v t w = 0 := by
  have hd1 := chart_lowered_curvature_differentiable B C x u v w t hB hC
  have hd2 := chart_lowered_curvature_differentiable B C x u v t w hB hC
  have he : ((fun y => chartLoweredCurvatureAt B C y u v w t) + (fun y => chartLoweredCurvatureAt B C y u v t w)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hnear] with y hy
    exact hy u v w t
  have H := congrArg (fun L : E4 →L[ℝ] ℝ => L a) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_add hd1 hd2] at H
  have hz : fderiv ℝ (fun _ : E4 => (0 : ℝ)) x = 0 := by
    exact congrFun (show fderiv ℝ (Function.const E4 (0 : ℝ)) = 0 from fderiv_const (0 : ℝ)) x
  rw [hz] at H
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] at H
  rw [chart_lowered_curvature_derivative B C x a u v w t hB hC hc,
    chart_lowered_curvature_derivative B C x a u v t w hB hC hc] at H
  have hp : ∀ u v w t : E4, chartLoweredCurvatureAt B C x u v w t +
      chartLoweredCurvatureAt B C x u v t w = 0 := hnear.self_of_nhds
  have e1 := hp (C x a u) v w t
  have e2 := hp u (C x a v) w t
  have e3 := hp u v (C x a w) t
  have e4 := hp u v w (C x a t)
  linarith only [H, e1, e2, e3, e4]

theorem chart_lowered_partial_first_bianchi (B : MetricCoord4) (C : Coeff4)
    (x a u v w t : E4) (hB : DifferentiableAt ℝ B x)
    (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun z u v => B z u v) x (fun u v => C x u v))
    (hnear : ∀ᶠ y in 𝓝 x, ∀ u v w t : E4,
        chartLoweredCurvatureAt B C y u v w t +
        chartLoweredCurvatureAt B C y v w u t +
        chartLoweredCurvatureAt B C y w u v t = 0) :
    chartLoweredCurvaturePartial B C x a u v w t +
      chartLoweredCurvaturePartial B C x a v w u t +
      chartLoweredCurvaturePartial B C x a w u v t = 0 := by
  have hd1 := chart_lowered_curvature_differentiable B C x u v w t hB hC
  have hd2 := chart_lowered_curvature_differentiable B C x v w u t hB hC
  have hd3 := chart_lowered_curvature_differentiable B C x w u v t hB hC
  have he : ((fun y => chartLoweredCurvatureAt B C y u v w t) + (fun y => chartLoweredCurvatureAt B C y v w u t) + (fun y => chartLoweredCurvatureAt B C y w u v t)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hnear] with y hy
    exact hy u v w t
  have H := congrArg (fun L : E4 →L[ℝ] ℝ => L a) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_add (hd1.add hd2) hd3, fderiv_add hd1 hd2] at H
  have hz : fderiv ℝ (fun _ : E4 => (0 : ℝ)) x = 0 := by
    exact congrFun (show fderiv ℝ (Function.const E4 (0 : ℝ)) = 0 from fderiv_const (0 : ℝ)) x
  rw [hz] at H
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] at H
  rw [chart_lowered_curvature_derivative B C x a u v w t hB hC hc,
    chart_lowered_curvature_derivative B C x a v w u t hB hC hc,
    chart_lowered_curvature_derivative B C x a w u v t hB hC hc] at H
  have hp : ∀ u v w t : E4, chartLoweredCurvatureAt B C x u v w t +
      chartLoweredCurvatureAt B C x v w u t +
      chartLoweredCurvatureAt B C x w u v t = 0 := hnear.self_of_nhds
  have e1 := hp (C x a u) v w t
  have e2 := hp u (C x a v) w t
  have e3 := hp u v (C x a w) t
  have e4 := hp u v w (C x a t)
  linarith only [H, e1, e2, e3, e4]

/-- All algebraic symmetries of the differentiated lowered curvature
on an actual smooth LC coefficient domain. -/
theorem chart_lowered_partial_symmetries_open (B : MetricCoord4) (C : Coeff4)
    (s : Set E4) (ho : IsOpen s) (x a : E4) (hx : x ∈ s)
    (hB : ∀ y ∈ s, ContDiffAt ℝ ∞ B y)
    (hC : ∀ y ∈ s, ContDiffAt ℝ ∞ C y)
    (hc : ∀ y ∈ s, chartLCAt (fun z u v => B z u v) y (fun u v => C y u v))
    (hs : ∀ y u v, C y u v = C y v u)
    (hm : ∀ y ∈ s, ∀ u v, B y u v = B y v u) :
    (∀ u v w t, chartLoweredCurvaturePartial B C x a u v w t =
      -chartLoweredCurvaturePartial B C x a v u w t) ∧
    (∀ u v w t, chartLoweredCurvaturePartial B C x a u v w t =
      -chartLoweredCurvaturePartial B C x a u v t w) ∧
    (∀ u v w t, chartLoweredCurvaturePartial B C x a u v w t +
      chartLoweredCurvaturePartial B C x a v w u t +
      chartLoweredCurvaturePartial B C x a w u v t = 0) ∧
    (∀ u v w t, chartLoweredCurvaturePartial B C x a u v w t =
      chartLoweredCurvaturePartial B C x a w t u v) := by
  have hdB := (hB x hx).differentiableAt (by simp)
  have h1 (u v w t : E4) : chartLoweredCurvaturePartial B C x a u v w t =
      -chartLoweredCurvaturePartial B C x a v u w t := by
    apply eq_neg_iff_add_eq_zero.mpr
    apply chart_lowered_partial_skew_first B C x a u v w t hdB (hC x hx) (hc x hx)
    filter_upwards [ho.mem_nhds hx] with y hy
    intro U V W T
    unfold chartLoweredCurvatureAt
    rw [chart_local_curvature_skew C y U V W, map_neg, ContinuousLinearMap.neg_apply]
    exact neg_add_cancel _
  have h2 (u v w t : E4) : chartLoweredCurvaturePartial B C x a u v w t =
      -chartLoweredCurvaturePartial B C x a u v t w := by
    apply eq_neg_iff_add_eq_zero.mpr
    apply chart_lowered_partial_skew_last B C x a u v w t hdB (hC x hx) (hc x hx)
    filter_upwards [ho.mem_nhds hx] with y hy
    intro U V W T
    have hnear : ∀ᶠ z in 𝓝 y, chartLCAt (fun z u v => B z u v) z (fun u v => C z u v) :=
      Filter.Eventually.mono (show ∀ᶠ z in 𝓝 y, z ∈ s from ho.mem_nhds hy)
        (fun z hz => hc z hz)
    have H := chart_local_metric_curvature_skew B C y U V W T
      ((hB y hy).of_le (inferInstance : ENat.LEInfty (2 : WithTop ℕ∞)).out)
      ((hC y hy).differentiableAt (by simp)) (hc y hy) hnear
    unfold chartLoweredCurvatureAt
    rw [hm y hy (chartLocalCurvature C y U V T) W]
    exact H
  have h3 (u v w t : E4) : chartLoweredCurvaturePartial B C x a u v w t +
      chartLoweredCurvaturePartial B C x a v w u t +
      chartLoweredCurvaturePartial B C x a w u v t = 0 := by
    apply chart_lowered_partial_first_bianchi B C x a u v w t hdB (hC x hx) (hc x hx)
    filter_upwards [ho.mem_nhds hx] with y hy
    intro U V W T
    have H := chart_local_first_bianchi C hs y U V W ((hC y hy).differentiableAt (by simp))
    have E := congrArg (fun z : E4 => B y z T) H
    simpa only [chartLoweredCurvatureAt, map_add, ContinuousLinearMap.add_apply,
      map_zero, ContinuousLinearMap.zero_apply] using E
  exact ⟨h1, h2, h3, chart_curvature_pair_exchange_algebra
    (chartLoweredCurvaturePartial B C x a) h1 h2 h3⟩

theorem chart_lowered_partial_differential_bianchi (B : MetricCoord4) (C : Coeff4)
    (x a u v w t : E4) (hC : ContDiffAt ℝ (2 : WithTop ℕ∞) C x)
    (hs : ∀ y u v, C y u v = C y v u) :
    chartLoweredCurvaturePartial B C x a u v w t +
      chartLoweredCurvaturePartial B C x u v a w t +
      chartLoweredCurvaturePartial B C x v a u w t = 0 := by
  have H := congrArg (fun z : E4 => B x z t)
    (chart_local_differential_bianchi C x a u v w hC hs)
  simpa only [chartLoweredCurvaturePartial, map_add, ContinuousLinearMap.add_apply,
    map_zero, ContinuousLinearMap.zero_apply] using H

end MicroMacro

#print axioms MicroMacro.chartLoweredCurvatureAt
#print axioms MicroMacro.chartLoweredCurvaturePartial
#print axioms MicroMacro.chart_lowered_curvature_differentiable
#print axioms MicroMacro.chart_lowered_curvature_derivative
#print axioms MicroMacro.chart_lowered_partial_skew_first
#print axioms MicroMacro.chart_lowered_partial_skew_last
#print axioms MicroMacro.chart_lowered_partial_first_bianchi
#print axioms MicroMacro.chart_lowered_partial_symmetries_open
#print axioms MicroMacro.chart_lowered_partial_differential_bianchi
