import Step3DScalar

/-! Discharge the raising equation with the actual nonsingular inverse,
and apply scalar frame invariance to the intrinsic chart representatives.
The smooth tangent-field realization hypothesis is inherited explicitly. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)

theorem chart_local_ricci_basis_expand (C : Coeff4) (x u v : E4) :
    chartLocalRicci C x u v =
      ∑ j : Fin 4, u j * chartLocalRicci C x (Pi.single j (1 : ℝ)) v := by
  let L : E4 →ₗ[ℝ] ℝ :=
    { toFun := fun z => chartLocalRicci C x z v
      map_add' := fun a b => chart_local_ricci_add_left C x a b v
      map_smul' := fun a b => chart_local_ricci_smul_left C x b v a }
  have H := chart_linear_basis_expand (LinearMap.id : E4 →ₗ[ℝ] E4) u
  change u = (∑ j : Fin 4, u j • (Pi.single j (1 : ℝ) : E4)) at H
  calc
    chartLocalRicci C x u v = L u := rfl
    _ = L (∑ j : Fin 4, u j • (Pi.single j (1 : ℝ) : E4)) := congrArg L H
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact chart_local_ricci_smul_left C x (Pi.single j 1) v (u j)

theorem chart_constructed_inverse_at
    (g : E4 → Fin 4 → Fin 4 → ℝ) (x : E4)
    (hsig : hasLorentzSignature (g x)) (i j : Fin 4) :
    (∑ k : Fin 4, coordinateMetricInverse g x i k * g x k j) =
      if i = j then 1 else 0 := by
  have hd := coordinate_det_ne_zero (g x) (lorentz_signature_no_kernel (g x) hsig)
  have H := Matrix.nonsing_inv_mul (Matrix.of (g x)) (isUnit_iff_ne_zero.mpr hd)
  have E := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) H
  simpa [Matrix.mul_apply, Matrix.one_apply, coordinateMetricInverse] using E

theorem chart_ricci_raised_pair (g : E4 → Fin 4 → Fin 4 → ℝ)
    (x : E4) (C : Coeff4)
    (hs : ∀ z i j, g z i j = g z j i)
    (hsig : hasLorentzSignature (g x)) (u v : E4) :
    coordinateMetricPair (g x) (chartRicciRaised (coordinateMetricInverse g x) C x u) v =
      chartLocalRicci C x v u := by
  let A := coordinateMetricInverse g x
  let q : Fin 4 → ℝ := fun j => chartLocalRicci C x (Pi.single j 1) u
  change (∑ i : Fin 4, ∑ j : Fin 4, g x i j *
      (∑ k : Fin 4, A i k * q k) * v j) = _
  rw [Finset.sum_comm]
  have H (j : Fin 4) : (∑ i : Fin 4, g x i j *
      (∑ k : Fin 4, A i k * q k) * v j) = v j * q j := by
    calc
      _ = ∑ i : Fin 4, ∑ k : Fin 4, (A k i * g x i j) * q k * v j := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [show A i k = A k i from coordinate_inverse_symmetric g hs x i k]
        ring
      _ = ∑ k : Fin 4, ∑ i : Fin 4, (A k i * g x i j) * q k * v j :=
        Finset.sum_comm
      _ = ∑ k : Fin 4, (if k = j then 1 else 0) * q k * v j := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        rw [show (∑ i : Fin 4, A k i * g x i j) = if k = j then 1 else 0 from
          chart_constructed_inverse_at g x hsig k j]
      _ = _ := by simp [ite_mul, mul_comm]
  simp_rw [H]
  exact (chart_local_ricci_basis_expand C x v u).symm

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

theorem chart_intrinsic_metric_pair_transport (G : Metric4)
    (p a : M) (ha : p ∈ (extChartAt I4 a).source) (u v : E4) :
    coordinateMetricPair (chartIntrinsicComponents G a (extChartAt I4 a p))
      ((chartTangentFrame a p ha).symm u) ((chartTangentFrame a p ha).symm v) =
    coordinateMetricPair (chartIntrinsicComponents G p (extChartAt I4 p p)) u v := by
  rw [← chart_metric_bundle_eval, chart_intrinsic_components_bundle,
    chart_intrinsic_form_value G a p ha, ← chart_metric_bundle_eval,
    chart_intrinsic_metric_at_self]
  change G p ((chartTangentFrame a p ha) ((chartTangentFrame a p ha).symm u))
    ((chartTangentFrame a p ha) ((chartTangentFrame a p ha).symm v)) = G p u v
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem chart_intrinsic_scalar_chart_transport (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p a : M) (ha : p ∈ (extChartAt I4 a).source)
    (hr : ∀ v : E4, ∃ X : Field4, chartCurvatureSmoothField X ∧ X p = v) :
    chartIntrinsicScalar G p =
      chartLocalScalar (coordinateMetricInverse (chartIntrinsicComponents G a) (extChartAt I4 a p))
        (chartConstructedCoefficients (chartIntrinsicComponents G a)) (extChartAt I4 a p) := by
  let g := chartIntrinsicComponents G p
  let d := chartIntrinsicComponents G a
  let x := extChartAt I4 p p
  let y := extChartAt I4 a p
  let e := (chartTangentFrame a p ha).symm
  have hgs := chart_intrinsic_components_symmetric G hs p
  have hds := chart_intrinsic_components_symmetric G hs a
  have hgl := chart_intrinsic_signature G hsig p p (mem_extChartAt_source p)
  have hdl := chart_intrinsic_signature G hsig a p ha
  change chartLocalScalar (coordinateMetricInverse g x) (chartConstructedCoefficients g) x =
    chartLocalScalar (coordinateMetricInverse d y) (chartConstructedCoefficients d) y
  apply chart_scalar_frame_transport _ _ _ _ _ _
    (coordinateMetricPair (g x)) (coordinateMetricPair (d y)) e
  · exact coordinate_inverse_symmetric g hgs x
  · exact coordinate_inverse_symmetric d hds y
  · exact chart_intrinsic_metric_pair_transport G p a ha
  · intro u v
    exact (chart_intrinsic_ricci_chart_transport G hs hsig hg p a ha hr v u).symm
  · exact chart_ricci_raised_pair g x _ hgs hgl
  · exact chart_ricci_raised_pair d y _ hds hdl
  · exact chart_metric_pair_separates (d y) (hds y) hdl

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_local_ricci_basis_expand
#print axioms MicroMacro.chart_constructed_inverse_at
#print axioms MicroMacro.chart_ricci_raised_pair
#print axioms MicroMacro.chart_intrinsic_metric_pair_transport
#print axioms MicroMacro.chart_intrinsic_scalar_chart_transport
