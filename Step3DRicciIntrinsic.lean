import Step3DRicci

/-! Trace invariance and Ricci symmetry using an explicit linear frame.
No curvature symmetry or trace condition is added to the intrinsic
metric hypotheses. The frame transport lemma is algebraic; its
application to actual chart overlaps is a separate obligation. -/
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

noncomputable def chartCurvatureEndomorphism (C : Coeff4) (x v w : E4) : E4 →ₗ[ℝ] E4 where
  toFun u := chartLocalCurvature C x u v w
  map_add' u u' := chart_local_curvature_add_left C x u u' v w
  map_smul' a u := chart_local_curvature_smul_left C x u v w a

noncomputable def chartCurvatureLastEndomorphism (C : Coeff4) (x u v : E4) : E4 →ₗ[ℝ] E4 where
  toFun w := chartLocalCurvature C x u v w
  map_add' w w' := chart_local_curvature_add_right C x u v w w'
  map_smul' a w := chart_local_curvature_smul_right C x u v w a

/-- Coordinate trace of a linear endomorphism, in an arbitrary linear frame. -/
noncomputable def chartFrameTrace (L : E4 →ₗ[ℝ] E4) (e : E4 ≃ₗ[ℝ] E4) : ℝ :=
  ∑ i : Fin 4, e.symm (L (e (Pi.single i (1 : ℝ)))) i

theorem chart_linear_basis_expand (L : E4 →ₗ[ℝ] E4) (u : E4) :
    L u = ∑ j : Fin 4, u j • L (Pi.single j (1 : ℝ)) := by
  have H : u = ∑ j : Fin 4, u j • (Pi.single j (1 : ℝ) : E4) := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  calc
    L u = L (∑ j : Fin 4, u j • (Pi.single j (1 : ℝ) : E4)) := congrArg L H
    _ = _ := by simp only [map_sum, map_smul]

theorem chart_frame_trace_invariant (L : E4 →ₗ[ℝ] E4) (e : E4 ≃ₗ[ℝ] E4) :
    chartFrameTrace L e = ∑ i : Fin 4, L (Pi.single i (1 : ℝ)) i := by
  classical
  unfold chartFrameTrace
  let b : Fin 4 → E4 := fun i => Pi.single i 1
  change (∑ i, e.symm (L (e (b i))) i) = ∑ i, L (b i) i
  have H (i : Fin 4) : e.symm (L (e (b i))) i =
      ∑ j : Fin 4, e (b i) j * e.symm (L (b j)) i := by
    rw [chart_linear_basis_expand L (e (b i))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have E := congrArg (fun z : E4 => z j)
    (chart_linear_basis_expand e.toLinearMap (e.symm (L (b j))))
  change e (e.symm (L (b j))) j =
    (∑ i : Fin 4, e.symm (L (b j)) i • e (b i)) j at E
  simp only [LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at E
  rw [E]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem chart_local_ricci_frame (C : Coeff4) (x v w : E4) (e : E4 ≃ₗ[ℝ] E4) :
    chartFrameTrace (chartCurvatureEndomorphism C x v w) e = chartLocalRicci C x v w := by
  rw [chart_frame_trace_invariant]
  rfl

/-- Conjugacy of curvature actions implies equality of their Ricci traces. -/
theorem chart_local_ricci_transport (C D : Coeff4) (x y v w : E4)
    (e : E4 ≃ₗ[ℝ] E4)
    (h : ∀ u, e (chartLocalCurvature C x u v w) =
      chartLocalCurvature D y (e u) (e v) (e w)) :
    chartLocalRicci C x v w = chartLocalRicci D y (e v) (e w) := by
  rw [← chart_local_ricci_frame D y (e v) (e w) e]
  unfold chartFrameTrace chartLocalRicci
  apply Finset.sum_congr rfl
  intro i hi
  change chartLocalCurvature C x (Pi.single i 1) v w i =
    e.symm (chartLocalCurvature D y (e (Pi.single i 1)) (e v) (e w)) i
  rw [← h, LinearEquiv.symm_apply_apply]

/-- A metric-skew endomorphism has zero trace in a Lorentz-orthonormal frame. -/
theorem chart_metric_skew_trace_zero (L : E4 →ₗ[ℝ] E4)
    (B : E4 → E4 → ℝ) (e : E4 ≃ₗ[ℝ] E4)
    (he : ∀ u v, B (e u) (e v) = coordinateMetricPair minkowskiMetric u v)
    (hs : ∀ u v, B (L u) v + B u (L v) = 0) :
    (∑ i : Fin 4, L (Pi.single i (1 : ℝ)) i) = 0 := by
  rw [← chart_frame_trace_invariant L e]
  unfold chartFrameTrace
  apply Finset.sum_eq_zero
  intro i hi
  let b : E4 := Pi.single i 1
  let z : E4 := e.symm (L (e b))
  have H := hs (e b) (e b)
  have hz : e z = L (e b) := e.apply_symm_apply _
  rw [← hz, he, he] at H
  have h1 : coordinateMetricPair minkowskiMetric z b = minkowskiMetric i i * z i := by
    fin_cases i <;> simp [coordinateMetricPair, minkowskiMetric, b, Fin.sum_univ_succ, Pi.single_apply] <;> ring
  have h2 : coordinateMetricPair minkowskiMetric b z = minkowskiMetric i i * z i := by
    fin_cases i <;> simp [coordinateMetricPair, minkowskiMetric, b, Fin.sum_univ_succ, Pi.single_apply] <;> ring
  rw [h1, h2] at H
  have hn : minkowskiMetric i i ≠ 0 := by fin_cases i <;> norm_num [minkowskiMetric]
  have H0 : minkowskiMetric i i * z i = 0 := by linarith only [H]
  exact (mul_eq_zero.mp H0).resolve_left hn

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold I4 2 M] [IsManifold I4 1 M]
set_option quotPrecheck false in
local notation "Metric4" => (∀ p : M, TangentSpace I4 p →L[ℝ] TangentSpace I4 p →L[ℝ] ℝ)

noncomputable def chartIntrinsicRicci (G : Metric4) (p : M) (v w : E4) : ℝ :=
  chartLocalRicci (chartConstructedCoefficients (chartIntrinsicComponents G p))
    (extChartAt I4 p p) v w

theorem chart_intrinsic_ricci_symmetric (G : Metric4)
    (hs : ∀ p u v, G p u v = G p v u)
    (hsig : ∀ p, ∃ e : E4 ≃ₗ[ℝ] E4, ∀ u v, G p (e u) (e v) =
      coordinateMetricPair minkowskiMetric u v)
    [IsManifold I4 ∞ M]
    (hg : ∀ a p, p ∈ (extChartAt I4 a).source → ∀ i j,
      ContDiffAt ℝ ∞ (fun z => chartIntrinsicComponents G a z i j) (extChartAt I4 a p))
    (p : M) (v w : E4) :
    chartIntrinsicRicci G p v w = chartIntrinsicRicci G p w v := by
  let g := chartIntrinsicComponents G p
  let C := chartConstructedCoefficients g
  let x := extChartAt I4 p p
  have hp := mem_extChartAt_source (I := I4) p
  have hC : DifferentiableAt ℝ C x :=
    (chart_constructed_coefficients_regular_at g x 1 2 (by norm_num)
      (fun i j => chart_smooth_transition_c2 _ _ (hg p p hp i j))
      (chart_intrinsic_signature G hsig p p hp)).differentiableAt (by norm_num)
  obtain ⟨e, he⟩ := hsig p
  have ht := chart_metric_skew_trace_zero (chartCurvatureLastEndomorphism C x v w)
    (fun u t => G p u t) e he
    (fun u t => chart_intrinsic_point_curvature_metric_skew G hs hsig hg p v w u t)
  change (∑ i : Fin 4, chartLocalCurvature C x v w (Pi.single i 1) i) = 0 at ht
  have H := chart_local_ricci_bianchi C
    (chart_constructed_coefficients_symmetric g (chart_intrinsic_components_symmetric G hs p))
    x v w hC
  change chartLocalRicci C x v w = chartLocalRicci C x w v
  rw [ht, neg_zero] at H
  exact sub_eq_zero.mp H

end Manifold
end MicroMacro

#print axioms MicroMacro.chartCurvatureEndomorphism
#print axioms MicroMacro.chartCurvatureLastEndomorphism
#print axioms MicroMacro.chartFrameTrace
#print axioms MicroMacro.chart_linear_basis_expand
#print axioms MicroMacro.chart_frame_trace_invariant
#print axioms MicroMacro.chart_local_ricci_frame
#print axioms MicroMacro.chart_local_ricci_transport
#print axioms MicroMacro.chart_metric_skew_trace_zero
#print axioms MicroMacro.chartIntrinsicRicci
#print axioms MicroMacro.chart_intrinsic_ricci_symmetric
