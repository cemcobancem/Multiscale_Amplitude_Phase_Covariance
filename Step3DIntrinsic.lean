import Step3DTensor

/-! Step 3D: transport of the verified pointwise curvature to smooth
intrinsic fields, first Bianchi, and actual arbitrary-chart comparison.
All regularity hypotheses refer to the existing intrinsic chart
representatives. No curvature tensor law is assumed. -/
namespace MicroMacro

-- Nested continuous linear maps and dependent tangent fields require
-- more elaboration resources; this does not change any proof obligation.
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)

/-- Symmetric coefficient arrays give symmetric bundled maps. -/
theorem chart_coefficient_bundle_symmetric (A : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : ∀ i j l, A i j l = A j i l) (u v : E4) :
    chartCoefficientBundle A u v = chartCoefficientBundle A v u := by
  let B := chartCoefficientBundle A
  have he : B = B.flip := by
    apply chart_basis_ext
    intro i
    apply chart_basis_ext
    intro j
    change chartCoefficientBundle A (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) =
      chartCoefficientBundle A (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
    rw [chart_coefficient_bundle_basis, chart_coefficient_bundle_basis]
    funext l
    exact h i j l
  exact congrArg (fun L : E4 →L[ℝ] E4 →L[ℝ] E4 => L u v) he

theorem chart_constructed_coefficients_symmetric
    (g : E4 → Fin 4 → Fin 4 → ℝ) (hg : ∀ x i j, g x i j = g x j i)
    (x u v : E4) :
    chartConstructedCoefficients g x u v = chartConstructedCoefficients g x v u :=
  chart_coefficient_bundle_symmetric _ (metric_christoffel_torsion_symmetry g
    (coordinateMetricInverse g) hg x) u v

/-- Differentiation preserves the symmetry of the actual bundled
coefficient field. -/
theorem chart_curvature_derivative_symmetry (C : Coeff4)
    (hs : ∀ x u v, C x u v = C x v u)
    (x a u v : E4) (hC : DifferentiableAt ℝ C x) :
    fderiv ℝ C x a u v = fderiv ℝ C x a v u := by
  have hd := chart_line_derivative C x a hC
  have h1 := (hd.clm_apply (hasDerivAt_const (0 : ℝ) u)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have h2 := (hd.clm_apply (hasDerivAt_const (0 : ℝ) v)).clm_apply
    (hasDerivAt_const (0 : ℝ) u)
  have hfun : (fun t : ℝ => C (x + t • a) u v) =
      fun t : ℝ => C (x + t • a) v u := by
    funext t
    exact hs _ _ _
  have h1' : HasDerivAt (fun t : ℝ => C (x + t • a) v u)
      (fderiv ℝ C x a u v) 0 := by
    rw [← hfun]
    simpa only [zero_smul, add_zero, map_zero, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.zero_apply] using h1
  have h2' : HasDerivAt (fun t : ℝ => C (x + t • a) v u)
      (fderiv ℝ C x a v u) 0 := by
    simpa only [zero_smul, add_zero, map_zero, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.zero_apply] using h2
  exact h1'.unique h2'

/-- First Bianchi for arbitrary tangent arguments, derived by cancellation
from symmetry of the actual connection field and its derivative. -/
theorem chart_local_first_bianchi (C : Coeff4)
    (hs : ∀ x u v, C x u v = C x v u)
    (x u v w : E4) (hC : DifferentiableAt ℝ C x) :
    chartLocalCurvature C x u v w + chartLocalCurvature C x v w u +
      chartLocalCurvature C x w u v = 0 := by
  have hd := chart_curvature_derivative_symmetry C hs x
  unfold chartLocalCurvature
  rw [hd u v w hC, hd v w u hC, hd w u v hC,
    hs x w u, hs x v u, hs x w v]
  abel

/-- Curvature of a smooth coefficient field varies smoothly with three
smooth vector representatives. -/
theorem chart_local_curvature_smooth (C : Coeff4) (U V W : E4 → E4) (x : E4)
    (hC : ContDiffAt ℝ ∞ C x)
    (hU : ContDiffAt ℝ ∞ U x) (hV : ContDiffAt ℝ ∞ V x)
    (hW : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun y => chartLocalCurvature C y (U y) (V y) (W y)) x := by
  -- Stage canonical instances for the three levels of continuous linear
  -- maps instead of rebuilding the entire instance tree at each use.
  letI : NormedAddCommGroup (E4 →L[ℝ] E4) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E4 →L[ℝ] E4) :=
    ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4) :=
    ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4) :=
    ContinuousLinearMap.toNormedSpace
  have horder : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ C) x := hC.fderiv_right horder
  unfold chartLocalCurvature
  have h1 := ((hD.clm_apply hU).clm_apply hV).clm_apply hW
  have h2 := ((hD.clm_apply hV).clm_apply hU).clm_apply hW
  have h3 := (hC.clm_apply hU).clm_apply ((hC.clm_apply hV).clm_apply hW)
  have h4 := (hC.clm_apply hV).clm_apply ((hC.clm_apply hU).clm_apply hW)
  exact (((h1.sub h2).add h3).sub h4)

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

/-- Regularity of the actual chart representatives on chart sources. -/
def chartCurvatureSmoothField (X : Field4) : Prop :=
  ∀ a p, p ∈ (extChartAt I4 a).source →
    ContDiffAt ℝ ∞ (chartIntrinsicField X a) (extChartAt I4 a p)

theorem chart_curvature_smooth_add (X Y : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y) :
    chartCurvatureSmoothField (fun p => X p + Y p) := by
  intro a p ha
  rw [chart_intrinsic_field_add_rep]
  exact (hX a p ha).add (hY a p ha)

theorem chart_curvature_field_sub_rep (X Y : Field4) (a : M) :
    chartIntrinsicField (fun p => X p - Y p) a =
      fun z => chartIntrinsicField X a z - chartIntrinsicField Y a z := by
  funext z
  simp [chartIntrinsicField, map_sub]

theorem chart_curvature_smooth_sub (X Y : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y) :
    chartCurvatureSmoothField (fun p => X p - Y p) := by
  intro a p ha
  rw [chart_curvature_field_sub_rep]
  exact (hX a p ha).sub (hY a p ha)

theorem chart_curvature_smooth_smul (f : M → ℝ) (X : Field4)
    (hf : ∀ a p, p ∈ (extChartAt I4 a).source →
      ContDiffAt ℝ ∞ (fun z => f ((extChartAt I4 a).symm z)) (extChartAt I4 a p))
    (hX : chartCurvatureSmoothField X) :
    chartCurvatureSmoothField (fun p => f p • X p) := by
  intro a p ha
  rw [chart_intrinsic_field_smul_rep]
  exact (hf a p ha).smul (hX a p ha)

/-- Actual intrinsic curvature depends only on tangent values. -/
theorem chart_intrinsic_curvature_locality (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z X' Y' Z' : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (hX' : chartCurvatureSmoothField X')
    (hY' : chartCurvatureSmoothField Y') (hZ' : chartCurvatureSmoothField Z')
    (p : M) (ex : X p = X' p) (ey : Y p = Y' p) (ez : Z p = Z' p) :
    chartIntrinsicRiemann G X Y Z p = chartIntrinsicRiemann G X' Y' Z' p := by
  rw [chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p,
    chart_intrinsic_curvature_pointwise G X' Y' Z' hs hsig hg hX' hY' hZ' p,
    ex, ey, ez]

theorem chart_intrinsic_curvature_add_left (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z T : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (hT : chartCurvatureSmoothField T) (p : M) :
    chartIntrinsicRiemann G (fun q => X q + T q) Y Z p =
      chartIntrinsicRiemann G X Y Z p + chartIntrinsicRiemann G T Y Z p := by
  rw [chart_intrinsic_curvature_pointwise G (fun q => X q + T q) Y Z hs hsig hg (chart_curvature_smooth_add X T hX hT) hY hZ p,
    chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p,
    chart_intrinsic_curvature_pointwise G T Y Z hs hsig hg hT hY hZ p]
  exact chart_local_curvature_add_left _ _ (X p) (T p) (Y p) (Z p)

theorem chart_intrinsic_curvature_smul_left (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (f : M → ℝ) (X Y Z : Field4)
    (hf : ∀ a p, p ∈ (extChartAt I4 a).source →
      ContDiffAt ℝ ∞ (fun z => f ((extChartAt I4 a).symm z)) (extChartAt I4 a p))
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (p : M) :
    chartIntrinsicRiemann G (fun q => f q • X q) Y Z p =
      f p • chartIntrinsicRiemann G X Y Z p := by
  rw [chart_intrinsic_curvature_pointwise G (fun q => f q • X q) Y Z hs hsig hg (chart_curvature_smooth_smul f X hf hX) hY hZ p,
    chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p]
  exact chart_local_curvature_smul_left _ _ (X p) (Y p) (Z p) (f p)

theorem chart_intrinsic_curvature_add_middle (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z T : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (hT : chartCurvatureSmoothField T) (p : M) :
    chartIntrinsicRiemann G X (fun q => Y q + T q) Z p =
      chartIntrinsicRiemann G X Y Z p + chartIntrinsicRiemann G X T Z p := by
  rw [chart_intrinsic_curvature_pointwise G X (fun q => Y q + T q) Z hs hsig hg hX (chart_curvature_smooth_add Y T hY hT) hZ p,
    chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p,
    chart_intrinsic_curvature_pointwise G X T Z hs hsig hg hX hT hZ p]
  exact chart_local_curvature_add_middle _ _ (X p) (Y p) (T p) (Z p)

theorem chart_intrinsic_curvature_smul_middle (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (f : M → ℝ) (X Y Z : Field4)
    (hf : ∀ a p, p ∈ (extChartAt I4 a).source →
      ContDiffAt ℝ ∞ (fun z => f ((extChartAt I4 a).symm z)) (extChartAt I4 a p))
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (p : M) :
    chartIntrinsicRiemann G X (fun q => f q • Y q) Z p =
      f p • chartIntrinsicRiemann G X Y Z p := by
  rw [chart_intrinsic_curvature_pointwise G X (fun q => f q • Y q) Z hs hsig hg hX (chart_curvature_smooth_smul f Y hf hY) hZ p,
    chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p]
  exact chart_local_curvature_smul_middle _ _ (X p) (Y p) (Z p) (f p)

theorem chart_intrinsic_curvature_add_right (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z T : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (hT : chartCurvatureSmoothField T) (p : M) :
    chartIntrinsicRiemann G X Y (fun q => Z q + T q) p =
      chartIntrinsicRiemann G X Y Z p + chartIntrinsicRiemann G X Y T p := by
  rw [chart_intrinsic_curvature_pointwise G X Y (fun q => Z q + T q) hs hsig hg hX hY (chart_curvature_smooth_add Z T hZ hT) p,
    chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p,
    chart_intrinsic_curvature_pointwise G X Y T hs hsig hg hX hY hT p]
  exact chart_local_curvature_add_right _ _ (X p) (Y p) (Z p) (T p)

theorem chart_intrinsic_curvature_smul_right (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (f : M → ℝ) (X Y Z : Field4)
    (hf : ∀ a p, p ∈ (extChartAt I4 a).source →
      ContDiffAt ℝ ∞ (fun z => f ((extChartAt I4 a).symm z)) (extChartAt I4 a p))
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (p : M) :
    chartIntrinsicRiemann G X Y (fun q => f q • Z q) p =
      f p • chartIntrinsicRiemann G X Y Z p := by
  rw [chart_intrinsic_curvature_pointwise G X Y (fun q => f q • Z q) hs hsig hg hX hY (chart_curvature_smooth_smul f Z hf hZ) p,
    chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p]
  exact chart_local_curvature_smul_right _ _ (X p) (Y p) (Z p) (f p)

/-- First Bianchi for the actual intrinsic curvature, not just a
coordinate array. -/
theorem chart_intrinsic_first_bianchi (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (p : M) :
    chartIntrinsicRiemann G X Y Z p + chartIntrinsicRiemann G Y Z X p +
      chartIntrinsicRiemann G Z X Y p = 0 := by
  rw [chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p,
    chart_intrinsic_curvature_pointwise G Y Z X hs hsig hg hY hZ hX p,
    chart_intrinsic_curvature_pointwise G Z X Y hs hsig hg hZ hX hY p]
  let g := chartIntrinsicComponents G p
  let x := extChartAt I4 p p
  have hd : DifferentiableAt ℝ (chartConstructedCoefficients g) x :=
    (chart_constructed_coefficients_regular_at g x 1 2 (by norm_num)
      (fun i j => chart_smooth_transition_c2 _ _ (hg p p (mem_extChartAt_source p) i j))
      (chart_intrinsic_signature G hsig p p (mem_extChartAt_source p))).differentiableAt (by norm_num)
  exact chart_local_first_bianchi (chartConstructedCoefficients g)
    (chart_constructed_coefficients_symmetric g (chart_intrinsic_components_symmetric G hs p))
    x (X p) (Y p) (Z p) hd

/-- Smooth bracket representatives follow from torsion freedom and
smooth closure of the two actual covariant derivatives. -/
theorem chart_curvature_bracket_smooth (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y) :
    chartCurvatureSmoothField (VectorField.mlieBracket I4 X Y) := by
  have he : VectorField.mlieBracket I4 X Y =
      fun p => chartIntrinsicCovariantDerivative G X Y p -
        chartIntrinsicCovariantDerivative G Y X p := by
    funext p
    exact (chart_intrinsic_torsion G hs hsig p X Y
      (fun i j => (hg p p (mem_extChartAt_source p) i j).differentiableAt (by simp))).symm
  rw [he]
  exact chart_curvature_smooth_sub _ _
    (chart_curvature_covariant_chart_smooth G X Y hs hsig hg hX hY)
    (chart_curvature_covariant_chart_smooth G Y X hs hsig hg hY hX)

/-- Smoothness of the intrinsic curvature applied to smooth fields,
derived through closure of the actual covariant derivatives and bracket. -/
theorem chart_intrinsic_curvature_chart_smooth (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) :
    chartCurvatureSmoothField (chartIntrinsicRiemann G X Y Z) := by
  have hYZ : chartCurvatureSmoothField (chartIntrinsicCovariantDerivative G Y Z) :=
    chart_curvature_covariant_chart_smooth G Y Z hs hsig hg hY hZ
  have hXZ : chartCurvatureSmoothField (chartIntrinsicCovariantDerivative G X Z) :=
    chart_curvature_covariant_chart_smooth G X Z hs hsig hg hX hZ
  have h1 := chart_curvature_covariant_chart_smooth G X _ hs hsig hg hX hYZ
  have h2 := chart_curvature_covariant_chart_smooth G Y _ hs hsig hg hY hXZ
  have h3 := chart_curvature_covariant_chart_smooth G (VectorField.mlieBracket I4 X Y) Z
    hs hsig hg (chart_curvature_bracket_smooth G hs hsig hg X Y hX hY) hZ
  exact chart_curvature_smooth_sub _ _ (chart_curvature_smooth_sub _ _ h1 h2) h3

/-- The smooth actual tangent section, from smoothness of its coordinate
representatives in the canonical bundle trivializations. -/
theorem chart_intrinsic_curvature_section_smooth (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z : Field4)
    (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) :
    ContMDiff I4 (ModelWithCorners.prod I4 I4) ∞
      (fun p => TotalSpace.mk' E4 p (chartIntrinsicRiemann G X Y Z p)) := by
  let S := chartIntrinsicRiemann G X Y Z
  have hS := chart_intrinsic_curvature_chart_smooth G hs hsig hg X Y Z hX hY hZ
  intro p
  apply (Bundle.contMDiffAt_section (n := ∞) (s := S) p).2
  have he : (fun q => (trivializationAt E4 (TangentSpace I4) p
      (TotalSpace.mk' E4 q (S q))).2) =ᶠ[𝓝 p]
      fun q => chartIntrinsicField S p (extChartAt I4 p q) := by
    filter_upwards [extChartAt_source_mem_nhds (I := I4) p] with q hq
    change tangentCoordChange I4 q p q (S q) = _
    exact (chart_intrinsic_field_value S p q hq).symm
  have hq : ContMDiffAt I4 I4 ∞ (chartIntrinsicField S p) (extChartAt I4 p p) :=
    contMDiffAt_iff_contDiffAt.mpr (hS p p (mem_extChartAt_source p))
  have hc := hq.comp p (contMDiffAt_extChartAt' (I := I4) (n := ∞)
    (x := p) (by simpa only [extChartAt_source] using mem_extChartAt_source (I := I4) p))
  exact (he.contMDiffAt_iff).2 hc

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_coefficient_bundle_symmetric
#print axioms MicroMacro.chart_constructed_coefficients_symmetric
#print axioms MicroMacro.chart_curvature_derivative_symmetry
#print axioms MicroMacro.chart_local_first_bianchi
#print axioms MicroMacro.chart_local_curvature_smooth
#print axioms MicroMacro.chartCurvatureSmoothField
#print axioms MicroMacro.chart_curvature_smooth_add
#print axioms MicroMacro.chart_curvature_field_sub_rep
#print axioms MicroMacro.chart_curvature_smooth_sub
#print axioms MicroMacro.chart_curvature_smooth_smul
#print axioms MicroMacro.chart_intrinsic_curvature_locality
#print axioms MicroMacro.chart_intrinsic_curvature_add_left
#print axioms MicroMacro.chart_intrinsic_curvature_smul_left
#print axioms MicroMacro.chart_intrinsic_curvature_add_middle
#print axioms MicroMacro.chart_intrinsic_curvature_smul_middle
#print axioms MicroMacro.chart_intrinsic_curvature_add_right
#print axioms MicroMacro.chart_intrinsic_curvature_smul_right
#print axioms MicroMacro.chart_intrinsic_first_bianchi
#print axioms MicroMacro.chart_curvature_bracket_smooth
#print axioms MicroMacro.chart_intrinsic_curvature_chart_smooth
#print axioms MicroMacro.chart_intrinsic_curvature_section_smooth
