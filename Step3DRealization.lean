import Step3DScalarAtlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth tangent-field realization using a supported local constant
frame. Hausdorffness is explicit. No curvature law is assumed. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)
section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M] [IsManifold I4 ∞ M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

/-- A constant frame vector is a smooth local section on its chart. -/
theorem chart_constant_frame_section (p : M) (v : E4) :
    ContMDiffOn I4 (ModelWithCorners.prod I4 I4) ∞
      (fun q => (TotalSpace.mk' E4 q (tangentCoordChange I4 p q q v :
        TangentSpace I4 q) : TotalSpace E4 (TangentSpace I4))) (extChartAt I4 p).source := by
  let X : Field4 := fun q => tangentCoordChange I4 p q q v
  let e := trivializationAt E4 (TangentSpace I4) p
  have hb : e.baseSet = (extChartAt I4 p).source := by
    rw [show e.baseSet = (chartAt E4 p).source from rfl, extChartAt_source]
  change ContMDiffOn I4 (ModelWithCorners.prod I4 I4) ∞ (fun q => TotalSpace.mk' E4 q (X q))
    (extChartAt I4 p).source
  rw [← hb]
  apply (e.contMDiffOn_section_baseSet_iff).2
  apply contMDiff_const.contMDiffOn.congr
  intro q hq
  have hq' : q ∈ (extChartAt I4 p).source := hb ▸ hq
  change tangentCoordChange I4 q p q (tangentCoordChange I4 p q q v) = v
  rw [chart_manifold_tangent_cocycle p q p q v hq' (mem_extChartAt_source q) hq']
  exact tangentCoordChange_self hq'

/-- Actual chart representatives of a globally smooth section are smooth. -/
theorem chart_smooth_section_realizes_rep (X : Field4)
    (hX : ContMDiff I4 (ModelWithCorners.prod I4 I4) ∞ (fun q => TotalSpace.mk' E4 q (X q))) :
    chartCurvatureSmoothField X := by
  intro a p ha
  let e := trivializationAt E4 (TangentSpace I4) a
  have hb : p ∈ e.baseSet := by
    change p ∈ (chartAt E4 a).source
    simpa only [extChartAt_source] using ha
  have h := (e.contMDiffAt_section_iff (s := X) hb).1 (hX p)
  have ht : extChartAt I4 a p ∈ (extChartAt I4 a).target :=
    (extChartAt I4 a).map_source ha
  have hi := (contMDiffWithinAt_extChartAt_symm_range (I := I4)
    (n := ∞) a ht)
  rw [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] at hi
  have h' : ContMDiffAt I4 I4 ∞
      (fun q => (e (TotalSpace.mk' E4 q (X q))).2) ((extChartAt I4 a).symm (extChartAt I4 a p)) := by
    rw [(extChartAt I4 a).left_inv ha]
    exact h
  have H := h'.comp _ hi
  apply contMDiffAt_iff_contDiffAt.mp
  exact H

/-- Every tangent vector on a Hausdorff smooth manifold is realized
by a globally smooth tangent field, using a chart-supported bump. -/
theorem chart_global_smooth_field_exists [T2Space M] (p : M) (v : E4) :
    ∃ X : Field4, chartCurvatureSmoothField X ∧ X p = v := by
  obtain ⟨f, _, _⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I4) p).mem_iff.mp
    (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 p)
  let Y : Field4 := fun q => tangentCoordChange I4 p q q v
  let X : Field4 := fun q => f q • Y q
  have hY : ContMDiffOn I4 (ModelWithCorners.prod I4 I4) ∞ (fun q => TotalSpace.mk' E4 q (Y q))
      (extChartAt I4 p).source := chart_constant_frame_section p v
  have hX : ContMDiff I4 (ModelWithCorners.prod I4 I4) ∞ (fun q => TotalSpace.mk' E4 q (X q)) :=
    ContMDiffOn.smul_section_of_tsupport f.contMDiff.contMDiffOn
      (isOpen_extChartAt_source p) f.tsupport_subset_extChartAt_source hY
  refine ⟨X, chart_smooth_section_realizes_rep X hX, ?_⟩
  change f p • tangentCoordChange I4 p p p v = v
  rw [f.eq_one, one_smul, tangentCoordChange_self (mem_extChartAt_source p)]

/-- Remove the explicit field-realization premise from scalar chart
transport on Hausdorff smooth manifolds. -/
theorem chart_intrinsic_scalar_chart_transport_hausdorff [T2Space M] (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p a : M) (ha : p ∈ (extChartAt I4 a).source) :
    chartIntrinsicScalar G p =
      chartLocalScalar (coordinateMetricInverse (chartIntrinsicComponents G a) (extChartAt I4 a p))
        (chartConstructedCoefficients (chartIntrinsicComponents G a)) (extChartAt I4 a p) :=
  chart_intrinsic_scalar_chart_transport G hs hsig hg p a ha
    (chart_global_smooth_field_exists p)

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_constant_frame_section
#print axioms MicroMacro.chart_smooth_section_realizes_rep
#print axioms MicroMacro.chart_global_smooth_field_exists
#print axioms MicroMacro.chart_intrinsic_scalar_chart_transport_hausdorff
