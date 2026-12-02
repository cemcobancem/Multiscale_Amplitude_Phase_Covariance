import Step3DRicciAtlas

/-! Scalar contraction as a trace of the metric-raised Ricci map.
The raising equation is solved explicitly using the inverse metric.
Frame transport is derived from metric and Ricci transport, not assumed
for the scalar. Actual manifold application is a subsequent obligation. -/
namespace MicroMacro
open scoped BigOperators
set_option maxHeartbeats 1000000
local notation "E4" => (Fin 4 → ℝ)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)

noncomputable def chartRicciRaised (A : Fin 4 → Fin 4 → ℝ)
    (C : Coeff4) (x : E4) : E4 →ₗ[ℝ] E4 where
  toFun v := fun i => ∑ j : Fin 4, A i j * chartLocalRicci C x (Pi.single j (1 : ℝ)) v
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, chart_local_ricci_add_right, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, chart_local_ricci_smul_right, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem chart_scalar_trace (A : Fin 4 → Fin 4 → ℝ) (C : Coeff4) (x : E4)
    (hs : ∀ i j, A i j = A j i) :
    chartLocalScalar A C x =
      ∑ i : Fin 4, chartRicciRaised A C x (Pi.single i (1 : ℝ)) i := by
  unfold chartLocalScalar
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ j : Fin 4, A j i * chartLocalRicci C x (Pi.single j 1) (Pi.single i 1)) =
    ∑ j : Fin 4, A i j * chartLocalRicci C x (Pi.single j 1) (Pi.single i 1)
  apply Finset.sum_congr rfl
  intro j hj
  rw [hs j i]

/-- Invariance of the trace of two conjugate endomorphisms. -/
theorem chart_linear_trace_conjugacy (L K : E4 →ₗ[ℝ] E4) (e : E4 ≃ₗ[ℝ] E4)
    (h : ∀ u, e (L u) = K (e u)) :
    (∑ i : Fin 4, L (Pi.single i (1 : ℝ)) i) =
      ∑ i : Fin 4, K (Pi.single i (1 : ℝ)) i := by
  rw [← chart_frame_trace_invariant K e]
  unfold chartFrameTrace
  apply Finset.sum_congr rfl
  intro i hi
  rw [← h, LinearEquiv.symm_apply_apply]

/-- A metric and Ricci pairing determine a unique raised map whenever
the target metric pairing has trivial kernel in its first argument. -/
theorem chart_raised_map_transport (B D : E4 → E4 → ℝ)
    (P Q : E4 → E4 → ℝ) (L K : E4 →ₗ[ℝ] E4) (e : E4 ≃ₗ[ℝ] E4)
    (hm : ∀ u v, D (e u) (e v) = B u v)
    (hr : ∀ u v, Q (e u) (e v) = P u v)
    (hl : ∀ u v, B (L u) v = P u v)
    (hk : ∀ u v, D (K u) v = Q u v)
    (hn : ∀ a b : E4, (∀ v, D a v = D b v) → a = b) :
    ∀ u, e (L u) = K (e u) := by
  intro u
  apply hn
  intro v
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [hm, hl, hk, hr]

/-- Scalar frame invariance follows from the raising equation and
nondegeneracy. No scalar invariance hypothesis is used. -/
theorem chart_scalar_frame_transport
    (A A' : Fin 4 → Fin 4 → ℝ) (C C' : Coeff4) (x x' : E4)
    (B D : E4 → E4 → ℝ) (e : E4 ≃ₗ[ℝ] E4)
    (ha : ∀ i j, A i j = A j i) (ha' : ∀ i j, A' i j = A' j i)
    (hm : ∀ u v, D (e u) (e v) = B u v)
    (hr : ∀ u v, chartLocalRicci C' x' (e v) (e u) = chartLocalRicci C x v u)
    (hl : ∀ u v, B (chartRicciRaised A C x u) v = chartLocalRicci C x v u)
    (hk : ∀ u v, D (chartRicciRaised A' C' x' u) v = chartLocalRicci C' x' v u)
    (hn : ∀ a b : E4, (∀ v, D a v = D b v) → a = b) :
    chartLocalScalar A C x = chartLocalScalar A' C' x' := by
  rw [chart_scalar_trace A C x ha, chart_scalar_trace A' C' x' ha']
  exact chart_linear_trace_conjugacy _ _ e
    (chart_raised_map_transport B D (fun u v => chartLocalRicci C x v u)
      (fun u v => chartLocalRicci C' x' v u) _ _ e hm hr hl hk hn)

/-- Nondegeneracy of the coordinate metric pairing from Lorentz signature. -/
theorem chart_metric_pair_separates (g : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, g i j = g j i) (hsig : hasLorentzSignature g)
    (a b : E4) (h : ∀ v, coordinateMetricPair g a v = coordinateMetricPair g b v) :
    a = b := by
  apply sub_eq_zero.mp
  apply lorentz_signature_no_kernel g hsig
  intro i
  have H := h (Pi.single i (1 : ℝ))
  unfold coordinateMetricPair at H
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at H
  have E : (∑ j : Fin 4, g i j * (a - b) j) =
      (∑ j : Fin 4, g j i * a j) - ∑ j : Fin 4, g j i * b j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs i j]
    simp only [Pi.sub_apply, mul_sub]
  rw [E, H, sub_self]

end MicroMacro

#print axioms MicroMacro.chartRicciRaised
#print axioms MicroMacro.chart_scalar_trace
#print axioms MicroMacro.chart_linear_trace_conjugacy
#print axioms MicroMacro.chart_raised_map_transport
#print axioms MicroMacro.chart_scalar_frame_transport
#print axioms MicroMacro.chart_metric_pair_separates
