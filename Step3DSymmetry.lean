import Step3DIntrinsic

/-! Curvature in arbitrary actual tangent charts and metric-lowered
symmetries derived from differentiated metric compatibility. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "I4" => 𝓘(ℝ, E4)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)
local notation "MetricCoord4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)

theorem chart_local_curvature_skew (C : Coeff4) (x u v w : E4) :
    chartLocalCurvature C x u v w = - chartLocalCurvature C x v u w := by
  unfold chartLocalCurvature
  abel

theorem chart_curvature_constant_derivative (C : Coeff4) (x u v w : E4)
    (hC : DifferentiableAt ℝ C x) :
    fderiv ℝ (fun y => C y v w) x u = fderiv ℝ C x u v w := by
  rw [fderiv_clm_apply (hC.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply hC (differentiableAt_const v)]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- Differentiate the actual metric compatibility equation and use
Hessian symmetry. The only compatibility assumption is the original
first-order LC law on a neighborhood, not a curvature symmetry. -/
theorem chart_local_metric_curvature_skew (B : MetricCoord4) (C : Coeff4)
    (x u v w t : E4) (hB : ContDiffAt ℝ (2 : WithTop ℕ∞) B x)
    (hC : DifferentiableAt ℝ C x)
    (hc : chartLCAt (fun z a b => B z a b) x (fun a b => C x a b))
    (hnear : ∀ᶠ y in 𝓝 x, chartLCAt (fun z a b => B z a b) y (fun a b => C y a b)) :
    B x (chartLocalCurvature C x u v w) t +
      B x w (chartLocalCurvature C x u v t) = 0 := by
  let F : E4 → ℝ := fun y => B y w t
  have hF : ContDiffAt ℝ (2 : WithTop ℕ∞) F x :=
    (hB.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdB := hB.differentiableAt (by norm_num)
  have hfield (a b : E4) : DifferentiableAt ℝ (fun y => C y a b) x :=
    (hC.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have he (b : E4) :
      (fun y => fderiv ℝ F y b) =ᶠ[𝓝 x]
        (fun y => B y (C y b w) t + B y w (C y b t)) := by
    filter_upwards [hnear] with y hy
    exact hy.2 b w t
  have hstep (a b : E4) :
      chartHessian F x a b =
        B x (fderiv ℝ C x a b w + C x a (C x b w)) t +
        B x (C x b w) (C x a t) +
        (B x (C x a w) (C x b t) +
          B x w (fderiv ℝ C x a b t + C x a (C x b t))) := by
    have hL : DifferentiableAt ℝ (fun y => B y (C y b w) t) x :=
      (hdB.clm_apply (hfield b w)).clm_apply (differentiableAt_const t)
    have hR : DifferentiableAt ℝ (fun y => B y w (C y b t)) x :=
      (hdB.clm_apply (differentiableAt_const w)).clm_apply (hfield b t)
    have h := congrArg (fun L : E4 →L[ℝ] ℝ => L a) ((he b).fderiv_eq (𝕜 := ℝ))
    rw [fderiv_clm_apply hDF (differentiableAt_const b), fderiv_fun_add hL hR] at h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, fderiv_const, ContinuousLinearMap.zero_apply,
      map_zero, zero_add, add_zero] at h
    rw [show fderiv ℝ (fun _ : E4 => b) x = 0 by exact congrFun (show fderiv ℝ (Function.const E4 b) = 0 from fderiv_const b) x] at h
    simp only [ContinuousLinearMap.zero_apply, map_zero, zero_add] at h
    change chartHessian F x a b = _ at h
    rw [chart_covariant_metric_fields B C (fun y => C y b w) (fun _ => t) x a
      hdB (hfield b w) (differentiableAt_const t) hc,
      chart_covariant_metric_fields B C (fun _ => w) (fun y => C y b t) x a
      hdB (differentiableAt_const w) (hfield b t) hc] at h
    simp only [chartCovariantDerivative, fderiv_const, ContinuousLinearMap.zero_apply,
      zero_add, chart_curvature_constant_derivative C x a b w hC,
      chart_curvature_constant_derivative C x a b t hC] at h
    have hw : fderiv ℝ (fun _ : E4 => w) x = 0 := by
      exact congrFun (show fderiv ℝ (Function.const E4 w) = 0 from fderiv_const w) x
    have ht : fderiv ℝ (fun _ : E4 => t) x = 0 := by
      exact congrFun (show fderiv ℝ (Function.const E4 t) = 0 from fderiv_const t) x
    rw [hw, ht] at h
    simpa only [ContinuousLinearMap.zero_apply, zero_add] using h
  have h := chart_hessian_symmetric_c2 F x u v hF
  rw [hstep u v, hstep v u] at h
  unfold chartLocalCurvature
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  simp only [map_add, ContinuousLinearMap.add_apply] at h
  linarith only [h]

/-- Algebraic pair exchange from the two skew symmetries and first
Bianchi. This auxiliary lemma is later applied to derived identities. -/
theorem chart_curvature_pair_exchange_algebra {V : Type*} (K : V → V → V → V → ℝ)
    (h1 : ∀ a b c d, K a b c d = -K b a c d)
    (h2 : ∀ a b c d, K a b c d = -K a b d c)
    (h3 : ∀ a b c d, K a b c d + K b c a d + K c a b d = 0)
    (a b c d : V) :
    K a b c d = K c d a b := by
  have e1 := h3 a b c d
  have e2 := h3 a b d c
  have e3 := h3 c d a b
  have e4 := h3 c d b a
  rw [h2 a b d c] at e2
  rw [h2 d a c b, h1 a c d b, h2 c a d b] at e3
  rw [h2 c d b a, h1 d b c a, h2 b d c a, h2 b c d a] at e4
  linarith only [e1, e2, e3, e4]

/-- Regularity of the bundled metric follows from its actual components. -/
theorem chart_metric_bundle_regular_c2 (g : E4 → Fin 4 → Fin 4 → ℝ) (x : E4)
    (hg : ∀ i j, ContDiffAt ℝ (2 : WithTop ℕ∞) (fun y => g y i j) x) :
    ContDiffAt ℝ (2 : WithTop ℕ∞) (fun y => chartMetricBundle (g y)) x := by
  unfold chartMetricBundle
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (hg i j).smul contDiffAt_const

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M]
set_option quotPrecheck false in
local notation "Field4" => (∀ p : M, TangentSpace I4 p)
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

theorem chart_curvature_covariant_value (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y : Field4) (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (a p : M) (ha : p ∈ (extChartAt I4 a).source) :
    tangentCoordChange I4 p a p (chartIntrinsicCovariantDerivative G X Y p) =
      chartCovariantDerivative
        (fun z u v => chartConstructedCoefficients (chartIntrinsicComponents G a) z u v)
        (chartIntrinsicField Y a) (extChartAt I4 a p) (chartIntrinsicField X a (extChartAt I4 a p)) := by
  have h := (chart_curvature_covariant_germ G X Y hs hsig hg hX hY a p ha).eq_of_nhds
  rw [chart_intrinsic_field_value _ a p ha] at h
  exact h

/-- The actual intrinsic commutator in ANY extended tangent chart.
The bracket is transported using the verified torsion law. -/
theorem chart_intrinsic_curvature_arbitrary_chart (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z : Field4) (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (a p : M) (ha : p ∈ (extChartAt I4 a).source) :
    tangentCoordChange I4 p a p (chartIntrinsicRiemann G X Y Z p) =
      chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G a))
        (extChartAt I4 a p) (chartIntrinsicField X a (extChartAt I4 a p))
        (chartIntrinsicField Y a (extChartAt I4 a p)) (chartIntrinsicField Z a (extChartAt I4 a p)) := by
  let x := extChartAt I4 a p
  let g := chartIntrinsicComponents G a
  let C := chartConstructedCoefficients g
  let U := chartIntrinsicField X a
  let V := chartIntrinsicField Y a
  let W := chartIntrinsicField Z a
  let L := tangentCoordChange I4 p a p
  let DY : E4 → E4 := fun y => chartCovariantDerivative (fun z u v => C z u v) W y (V y)
  let DX : E4 → E4 := fun y => chartCovariantDerivative (fun z u v => C z u v) W y (U y)
  have eY : chartIntrinsicField (chartIntrinsicCovariantDerivative G Y Z) a =ᶠ[𝓝 x] DY :=
    chart_curvature_covariant_germ G Y Z hs hsig hg hY hZ a p ha
  have eX : chartIntrinsicField (chartIntrinsicCovariantDerivative G X Z) a =ᶠ[𝓝 x] DX :=
    chart_curvature_covariant_germ G X Z hs hsig hg hX hZ a p ha
  have hYZ : chartCurvatureSmoothField (chartIntrinsicCovariantDerivative G Y Z) :=
    chart_curvature_covariant_chart_smooth G Y Z hs hsig hg hY hZ
  have hXZ : chartCurvatureSmoothField (chartIntrinsicCovariantDerivative G X Z) :=
    chart_curvature_covariant_chart_smooth G X Z hs hsig hg hX hZ
  have hbr : chartIntrinsicField (VectorField.mlieBracket I4 X Y) a x =
      fderiv ℝ V x (U x) - fderiv ℝ U x (V x) := by
    rw [chart_intrinsic_field_value _ a p ha, ← chart_intrinsic_torsion G hs hsig p X Y
      (fun i j => (hg p p (mem_extChartAt_source p) i j).differentiableAt (by simp)), map_sub,
      chart_curvature_covariant_value G hs hsig hg X Y hX hY a p ha,
      chart_curvature_covariant_value G hs hsig hg Y X hY hX a p ha]
    change chartCovariantDerivative (fun z u v => C z u v) V x (U x) -
      chartCovariantDerivative (fun z u v => C z u v) U x (V x) = _
    unfold chartCovariantDerivative
    change fderiv ℝ V x (U x) + C x (U x) (V x) -
      (fderiv ℝ U x (V x) + C x (V x) (U x)) = _
    have hsym : C x (U x) (V x) = C x (V x) (U x) :=
      chart_constructed_coefficients_symmetric g (chart_intrinsic_components_symmetric G hs a) x
        (U x) (V x)
    rw [hsym]
    abel
  have h1 : L (chartIntrinsicCovariantDerivative G X (chartIntrinsicCovariantDerivative G Y Z) p) =
      chartCovariantDerivative (fun z u v => C z u v) DY x (U x) := by
    rw [chart_curvature_covariant_value G hs hsig hg X _ hX hYZ a p ha]
    change fderiv ℝ (chartIntrinsicField (chartIntrinsicCovariantDerivative G Y Z) a) x (U x) +
      C x (U x) (chartIntrinsicField (chartIntrinsicCovariantDerivative G Y Z) a x) = _
    rw [eY.fderiv_eq (𝕜 := ℝ), eY.eq_of_nhds] <;> rfl
  have h2 : L (chartIntrinsicCovariantDerivative G Y (chartIntrinsicCovariantDerivative G X Z) p) =
      chartCovariantDerivative (fun z u v => C z u v) DX x (V x) := by
    rw [chart_curvature_covariant_value G hs hsig hg Y _ hY hXZ a p ha]
    change fderiv ℝ (chartIntrinsicField (chartIntrinsicCovariantDerivative G X Z) a) x (V x) +
      C x (V x) (chartIntrinsicField (chartIntrinsicCovariantDerivative G X Z) a x) = _
    rw [eX.fderiv_eq (𝕜 := ℝ), eX.eq_of_nhds] <;> rfl
  have h3 : L (chartIntrinsicCovariantDerivative G (VectorField.mlieBracket I4 X Y) Z p) =
      chartCovariantDerivative (fun z u v => C z u v) W x
        (fderiv ℝ V x (U x) - fderiv ℝ U x (V x)) := by
    rw [chart_curvature_covariant_value G hs hsig hg _ Z
      (chart_curvature_bracket_smooth G hs hsig hg X Y hX hY) hZ a p ha, hbr]
  have hC : DifferentiableAt ℝ C x :=
    (chart_constructed_coefficients_regular_at g x 1 2 (by norm_num)
      (fun i j => chart_smooth_transition_c2 _ _ (hg a p ha i j))
      (chart_intrinsic_signature G hsig a p ha)).differentiableAt (by norm_num)
  have H := chart_local_curvature_commutator C U V W x hC
    ((chart_smooth_transition_c2 _ _ (hX a p ha)).differentiableAt (by norm_num))
    ((chart_smooth_transition_c2 _ _ (hY a p ha)).differentiableAt (by norm_num))
    (chart_smooth_transition_c2 _ _ (hZ a p ha))
  change L (chartIntrinsicRiemann G X Y Z p) = chartLocalCurvature C x (U x) (V x) (W x)
  unfold chartIntrinsicRiemann
  rw [map_sub, map_sub, h1, h2, h3]
  exact H

/-- Homogeneous curvature transformation on overlaps, for actual smooth
fields, obtained from the two arbitrary-chart identities. -/
theorem chart_intrinsic_curvature_overlap (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z : Field4) (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (a b p : M)
    (ha : p ∈ (extChartAt I4 a).source) (hb : p ∈ (extChartAt I4 b).source) :
    tangentCoordChange I4 a b p
      (chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G a))
        (extChartAt I4 a p) (chartIntrinsicField X a (extChartAt I4 a p))
        (chartIntrinsicField Y a (extChartAt I4 a p)) (chartIntrinsicField Z a (extChartAt I4 a p))) =
      chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G b))
        (extChartAt I4 b p) (chartIntrinsicField X b (extChartAt I4 b p))
        (chartIntrinsicField Y b (extChartAt I4 b p)) (chartIntrinsicField Z b (extChartAt I4 b p)) := by
  rw [← chart_intrinsic_curvature_arbitrary_chart G hs hsig hg X Y Z hX hY hZ a p ha,
    ← chart_intrinsic_curvature_arbitrary_chart G hs hsig hg X Y Z hX hY hZ b p hb]
  exact chart_manifold_tangent_cocycle p a b p _ (mem_extChartAt_source p) ha hb

/-- Metric-skew curvature on the actual canonical tangent fiber.
Metric compatibility is derived in a neighborhood from the constructed
LC coefficients and the intrinsic smooth metric hypotheses. -/
theorem chart_intrinsic_point_curvature_metric_skew (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p : M) (u v w t : E4) :
    G p (chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G p))
      (extChartAt I4 p p) u v w) t +
    G p w (chartLocalCurvature (chartConstructedCoefficients (chartIntrinsicComponents G p))
      (extChartAt I4 p p) u v t) = 0 := by
  let g := chartIntrinsicComponents G p
  let x := extChartAt I4 p p
  let B : MetricCoord4 := fun y => chartMetricBundle (g y)
  let C := chartConstructedCoefficients g
  have hp := mem_extChartAt_source (I := I4) p
  have hB : ContDiffAt ℝ (2 : WithTop ℕ∞) B x :=
    chart_metric_bundle_regular_c2 g x (fun i j => chart_smooth_transition_c2 _ _ (hg p p hp i j))
  have hC : DifferentiableAt ℝ C x :=
    (chart_constructed_coefficients_regular_at g x 1 2 (by norm_num)
      (fun i j => chart_smooth_transition_c2 _ _ (hg p p hp i j))
      (chart_intrinsic_signature G hsig p p hp)).differentiableAt (by norm_num)
  have hLC (q : M) (hq : q ∈ (extChartAt I4 p).source) :
      chartLCAt (fun z a b => B z a b) (extChartAt I4 p q)
        (fun a b => C (extChartAt I4 p q) a b) :=
    chart_open_domain_directional_lift g Set.univ isOpen_univ _ (Set.mem_univ _)
      (fun z _ i j => chart_intrinsic_components_symmetric G hs p z i j)
      (fun i j => (hg p q hq i j).differentiableAt (by simp))
      (chart_intrinsic_signature G hsig p q hq)
  have hnear : ∀ᶠ y in 𝓝 x, chartLCAt (fun z a b => B z a b) y (fun a b => C y a b) := by
    filter_upwards [extChartAt_target_mem_nhds (I := I4) p] with y hy
    let q := (extChartAt I4 p).symm y
    have hq := (extChartAt I4 p).map_target hy
    have H := hLC q hq
    rw [(extChartAt I4 p).right_inv hy] at H
    exact H
  have H := chart_local_metric_curvature_skew B C x u v w t hB hC (hLC p hp) hnear
  change chartMetricBundle (g x) (chartLocalCurvature C x u v w) t +
    chartMetricBundle (g x) w (chartLocalCurvature C x u v t) = 0 at H
  unfold g x at H
  rw [chart_intrinsic_metric_at_self, chart_intrinsic_metric_at_self] at H
  exact H

/-- Metric-lowered actual intrinsic curvature, with the convention
K(X,Y,Z,W) = g(R(X,Y)Z,W). -/
noncomputable def chartIntrinsicLoweredRiemann (G : Metric4)
    (X Y Z W : Field4) (p : M) : ℝ :=
  G p (chartIntrinsicRiemann G X Y Z p) (W p)

theorem chart_intrinsic_lowered_skew_first (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z W : Field4) (p : M) :
    chartIntrinsicLoweredRiemann G X Y Z W p =
      -chartIntrinsicLoweredRiemann G Y X Z W p := by
  unfold chartIntrinsicLoweredRiemann
  rw [chart_intrinsic_riemann_skew G hs hsig
    (fun q i j => (hg q q (mem_extChartAt_source q) i j).differentiableAt (by simp)) X Y Z p]
  simp only [map_neg, ContinuousLinearMap.neg_apply]

theorem chart_intrinsic_lowered_skew_last (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z W : Field4) (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (hW : chartCurvatureSmoothField W) (p : M) :
    chartIntrinsicLoweredRiemann G X Y Z W p =
      -chartIntrinsicLoweredRiemann G X Y W Z p := by
  unfold chartIntrinsicLoweredRiemann
  rw [chart_intrinsic_curvature_pointwise G X Y Z hs hsig hg hX hY hZ p,
    chart_intrinsic_curvature_pointwise G X Y W hs hsig hg hX hY hW p]
  have h := chart_intrinsic_point_curvature_metric_skew G hs hsig hg p (X p) (Y p) (Z p) (W p)
  rw [hs p (Z p) _] at h
  linarith only [h]

theorem chart_intrinsic_lowered_first_bianchi (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z W : Field4) (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (p : M) :
    chartIntrinsicLoweredRiemann G X Y Z W p +
      chartIntrinsicLoweredRiemann G Y Z X W p +
      chartIntrinsicLoweredRiemann G Z X Y W p = 0 := by
  have H := congrArg (fun u : E4 => G p u (W p))
    (chart_intrinsic_first_bianchi G hs hsig hg X Y Z hX hY hZ p)
  simpa only [chartIntrinsicLoweredRiemann, map_add, ContinuousLinearMap.add_apply,
    map_zero, ContinuousLinearMap.zero_apply] using H

/-- Pair exchange on actual smooth fields, by the derived skew and cyclic
identities, not an assumed algebraic curvature tensor. -/
theorem chart_intrinsic_lowered_pair_exchange (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (X Y Z W : Field4) (hX : chartCurvatureSmoothField X) (hY : chartCurvatureSmoothField Y)
    (hZ : chartCurvatureSmoothField Z) (hW : chartCurvatureSmoothField W) (p : M) :
    chartIntrinsicLoweredRiemann G X Y Z W p =
      chartIntrinsicLoweredRiemann G Z W X Y p := by
  let K : {F : Field4 // chartCurvatureSmoothField F} →
      {F : Field4 // chartCurvatureSmoothField F} →
      {F : Field4 // chartCurvatureSmoothField F} →
      {F : Field4 // chartCurvatureSmoothField F} → ℝ :=
    fun A B C D => chartIntrinsicLoweredRiemann G A.val B.val C.val D.val p
  exact chart_curvature_pair_exchange_algebra K
    (fun A B C D => chart_intrinsic_lowered_skew_first G hs hsig hg A.val B.val C.val D.val p)
    (fun A B C D => chart_intrinsic_lowered_skew_last G hs hsig hg A.val B.val C.val D.val
      A.property B.property C.property D.property p)
    (fun A B C D => chart_intrinsic_lowered_first_bianchi G hs hsig hg A.val B.val C.val D.val
      A.property B.property C.property p)
    ⟨X,hX⟩ ⟨Y,hY⟩ ⟨Z,hZ⟩ ⟨W,hW⟩

end Manifold
end MicroMacro

#print axioms MicroMacro.chart_local_curvature_skew
#print axioms MicroMacro.chart_curvature_constant_derivative
#print axioms MicroMacro.chart_local_metric_curvature_skew
#print axioms MicroMacro.chart_curvature_pair_exchange_algebra
#print axioms MicroMacro.chart_metric_bundle_regular_c2
#print axioms MicroMacro.chart_curvature_covariant_value
#print axioms MicroMacro.chart_intrinsic_curvature_arbitrary_chart
#print axioms MicroMacro.chart_intrinsic_curvature_overlap
#print axioms MicroMacro.chart_intrinsic_point_curvature_metric_skew
#print axioms MicroMacro.chartIntrinsicLoweredRiemann
#print axioms MicroMacro.chart_intrinsic_lowered_skew_first
#print axioms MicroMacro.chart_intrinsic_lowered_skew_last
#print axioms MicroMacro.chart_intrinsic_lowered_first_bianchi
#print axioms MicroMacro.chart_intrinsic_lowered_pair_exchange
