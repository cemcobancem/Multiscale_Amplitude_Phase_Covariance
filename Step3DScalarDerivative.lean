import Step3DRicciDerivative

/-! Differentiation of the actual scalar curvature, via the raised Ricci
endomorphism and metric compatibility. The inverse is the previously
constructed matrix inverse; no constant-inverse assumption is used. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)
local notation "End4" => (E4 →ₗ[ℝ] E4)

theorem chart_local_ricci_smooth (C : Coeff4) (x u v : E4)
    (hC : ContDiffAt ℝ ∞ C x) :
    ContDiffAt ℝ ∞ (fun y => chartLocalRicci C y u v) x := by
  unfold chartLocalRicci
  apply ContDiffAt.sum
  intro i hi
  exact contDiffAt_pi.mp
    (chart_local_curvature_smooth C (fun _ => Pi.single i (1 : ℝ))
      (fun _ => u) (fun _ => v) x hC contDiffAt_const contDiffAt_const
      contDiffAt_const) i

theorem chart_raised_ricci_smooth (g : E4 → Fin 4 → Fin 4 → ℝ)
    (C : Coeff4) (x u : E4)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hsig : hasLorentzSignature (g x)) (hC : ContDiffAt ℝ ∞ C x) :
    ContDiffAt ℝ ∞ (fun y => chartRicciRaised (coordinateMetricInverse g y) C y u) x := by
  apply contDiffAt_pi.2
  intro i
  change ContDiffAt ℝ ∞ (fun y => ∑ j : Fin 4, coordinateMetricInverse g y i j *
    chartLocalRicci C y (Pi.single j (1 : ℝ)) u) x
  apply ContDiffAt.sum
  intro j hj
  exact (chart_inverse_regular_at g x ∞ hg hsig i j).mul
    (chart_local_ricci_smooth C x (Pi.single j 1) u hC)

/-- Directional derivative of a varying linear endomorphism, represented
as a linear endomorphism using actual derivatives of its evaluations. -/
noncomputable def chartLinearFamilyPartial (L : E4 → End4) (x a : E4)
    (hL : ∀ u, DifferentiableAt ℝ (fun y => L y u) x) : End4 where
  toFun u := fderiv ℝ (fun y => L y u) x a
  map_add' u v := by
    have h : (fun y => L y (u + v)) = (fun y => L y u + L y v) := by
      funext y
      exact map_add (L y) u v
    rw [h, fderiv_fun_add (hL u) (hL v), ContinuousLinearMap.add_apply]
  map_smul' k u := by
    have h : (fun y => L y (k • u)) = (fun y => k • L y u) := by
      funext y
      exact map_smul (L y) k u
    rw [h, fderiv_fun_const_smul (hL u) k, ContinuousLinearMap.smul_apply,
      RingHom.id_apply]

/-- Covariant derivative of a (1,1) tensor, with the two connection
terms explicitly represented by a commutator. -/
noncomputable def chartLinearFamilyCovariantPartial (L : E4 → End4) (C : Coeff4)
    (x a : E4) (hL : ∀ u, DifferentiableAt ℝ (fun y => L y u) x) : End4 :=
  chartLinearFamilyPartial L x a hL + (C x a).toLinearMap.comp (L x) -
    (L x).comp (C x a).toLinearMap

theorem chart_linear_family_trace_derivative (L : E4 → End4) (x a : E4)
    (hL : ∀ u, DifferentiableAt ℝ (fun y => L y u) x) :
    fderiv ℝ (fun y => ∑ i : Fin 4, L y (Pi.single i (1 : ℝ)) i) x a =
      ∑ i : Fin 4, chartLinearFamilyPartial L x a hL (Pi.single i (1 : ℝ)) i := by
  let F : Fin 4 → E4 → E4 := fun i y => L y (Pi.single i 1)
  let P : Fin 4 → E4 →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj (R := ℝ) i
  have hd (i : Fin 4) : HasFDerivAt (fun y => F i y i)
      ((P i).comp (fderiv ℝ (F i) x)) x :=
    (P i).hasFDerivAt.comp x (hL (Pi.single i 1)).hasFDerivAt
  have H : HasFDerivAt (fun y => ∑ i : Fin 4, F i y i)
      (∑ i : Fin 4, (P i).comp (fderiv ℝ (F i) x)) x :=
    HasFDerivAt.fun_sum (fun i _ => hd i)
  change fderiv ℝ (fun y => ∑ i : Fin 4, F i y i) x a =
    ∑ i : Fin 4, fderiv ℝ (F i) x a i
  rw [H.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, P,
    ContinuousLinearMap.proj_apply]

theorem chart_linear_family_covariant_trace (L : E4 → End4) (C : Coeff4)
    (x a : E4) (hL : ∀ u, DifferentiableAt ℝ (fun y => L y u) x) :
    fderiv ℝ (fun y => ∑ i : Fin 4, L y (Pi.single i (1 : ℝ)) i) x a =
      ∑ i : Fin 4, chartLinearFamilyCovariantPartial L C x a hL (Pi.single i (1 : ℝ)) i := by
  rw [chart_linear_family_trace_derivative L x a hL]
  have hc := chart_trace_composition_commute (C x a).toLinearMap (L x)
  change (∑ i : Fin 4, C x a (L x (Pi.single i 1)) i) =
    ∑ i : Fin 4, L x (C x a (Pi.single i 1)) i at hc
  change (∑ i : Fin 4, chartLinearFamilyPartial L x a hL (Pi.single i 1) i) =
    ∑ i : Fin 4, (chartLinearFamilyPartial L x a hL (Pi.single i 1) +
      C x a (L x (Pi.single i 1)) - L x (C x a (Pi.single i 1))) i
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [hc]

/-- Raising commutes with the actual covariant derivative because the
constructed metric is compatible with the connection. The identity of
the lowered raised-Ricci map with Ricci holds on a neighborhood. -/
theorem chart_raised_ricci_covariant_pair
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a u v : E4)
    (hs : ∀ y i j, g y i j = g y j i)
    (hnear : ∀ᶠ y in 𝓝 x, hasLorentzSignature (g y))
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hc : chartLCAt (fun z u v => chartMetricBundle (g z) u v) x
      (fun u v => C x u v))
    (hL : ∀ u, DifferentiableAt ℝ (fun y =>
      chartRicciRaised (coordinateMetricInverse g y) C y u) x) :
    chartMetricBundle (g x)
      (chartLinearFamilyCovariantPartial
        (fun y => chartRicciRaised (coordinateMetricInverse g y) C y)
        C x a hL u) v =
      chartRicciCovariantPartial C x a v u := by
  let B := fun y => chartMetricBundle (g y)
  let L : E4 → End4 := fun y => chartRicciRaised (coordinateMetricInverse g y) C y
  have he (u v : E4) : (fun y => B y (L y u) v) =ᶠ[𝓝 x]
      (fun y => chartLocalRicci C y v u) := by
    filter_upwards [hnear] with y hy
    change chartMetricBundle (g y) (L y u) v = chartLocalRicci C y v u
    rw [chart_metric_bundle_eval]
    exact chart_ricci_raised_pair g y C hs hy u v
  have h0 (u v : E4) : B x (L x u) v = chartLocalRicci C x v u :=
    (he u v).eq_of_nhds
  have hB : DifferentiableAt ℝ B x :=
    (chart_metric_bundle_regular_infty g x hg).differentiableAt (by simp)
  have H := chart_covariant_metric_fields B C (fun y => L y u) (fun _ => v)
    x a hB (hL u) (differentiableAt_const v) hc
  rw [(he u v).fderiv_eq (𝕜 := ℝ)] at H
  have hv : fderiv ℝ (fun _ : E4 => v) x = 0 := by
    exact congrFun (show fderiv ℝ (Function.const E4 v) = 0 from fderiv_const v) x
  simp only [chartCovariantDerivative, hv, ContinuousLinearMap.zero_apply, zero_add,
    map_add, ContinuousLinearMap.add_apply] at H
  rw [h0 u (C x a v)] at H
  change B x (fderiv ℝ (fun y => L y u) x a + C x a (L x u) -
    L x (C x a u)) v = chartRicciCovariantPartial C x a v u
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    h0 (C x a u) v, chartRicciCovariantPartial]
  linarith only [H]

/-- Actual scalar curvature differentiation equals signed contraction
of the actual Ricci covariant derivative in a fixed frame at x. The
frame is not assumed to stay orthonormal away from x. -/
theorem chart_scalar_derivative_lorentz_frame
    (g : E4 → Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x a : E4)
    (hs : ∀ y i j, g y i j = g y j i)
    (hnear : ∀ᶠ y in 𝓝 x, hasLorentzSignature (g y))
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x)
    (hC : ContDiffAt ℝ ∞ C x)
    (hc : chartLCAt (fun z u v => chartMetricBundle (g z) u v) x
      (fun u v => C x u v))
    (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, chartMetricBundle (g x) (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v) :
    fderiv ℝ (fun y => chartLocalScalar (coordinateMetricInverse g y) C y) x a =
      ∑ i : Fin 4, minkowskiMetric i i *
        chartRicciCovariantPartial C x a (e (Pi.single i (1 : ℝ))) (e (Pi.single i (1 : ℝ))) := by
  let L : E4 → End4 := fun y => chartRicciRaised (coordinateMetricInverse g y) C y
  have hsig : hasLorentzSignature (g x) := hnear.self_of_nhds
  have hL (u : E4) : DifferentiableAt ℝ (fun y => L y u) x :=
    (chart_raised_ricci_smooth g C x u hg hsig hC).differentiableAt (by simp)
  have hscalar : (fun y => chartLocalScalar (coordinateMetricInverse g y) C y) =
      (fun y => ∑ i : Fin 4, L y (Pi.single i (1 : ℝ)) i) := by
    funext y
    exact chart_scalar_trace (coordinateMetricInverse g y) C y
      (coordinate_inverse_symmetric g hs y)
  rw [hscalar, chart_linear_family_covariant_trace L C x a hL,
    chart_trace_lorentz_frame (chartLinearFamilyCovariantPartial L C x a hL)
      (fun u v => chartMetricBundle (g x) u v) e he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chart_raised_ricci_covariant_pair g C x a (e (Pi.single i 1))
    (e (Pi.single i 1)) hs hnear hg hc hL]

end MicroMacro

#print axioms MicroMacro.chart_local_ricci_smooth
#print axioms MicroMacro.chart_raised_ricci_smooth
#print axioms MicroMacro.chartLinearFamilyPartial
#print axioms MicroMacro.chartLinearFamilyCovariantPartial
#print axioms MicroMacro.chart_linear_family_trace_derivative
#print axioms MicroMacro.chart_linear_family_covariant_trace
#print axioms MicroMacro.chart_raised_ricci_covariant_pair
#print axioms MicroMacro.chart_scalar_derivative_lorentz_frame
