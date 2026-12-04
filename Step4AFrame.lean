import Step4ASignature
import Step3DNonflatBenchmark

/-! Explicit pointwise signature normalization and smooth constant
benchmark. No physical interpretation of the distinguished slot is assumed. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
local notation "E4" => (Fin 4 → ℝ)

noncomputable def step4aDiagonalMetric (s : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then (if i = 0 then 1 - s else 1) else 0

noncomputable def step4aTimeFrame (d : ℝ) (hd : d ≠ 0) : E4 ≃ₗ[ℝ] E4 where
  toFun v i := if i = 0 then v i / d else v i
  invFun v i := if i = 0 then v i * d else v i
  left_inv v := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, hd]
  right_inv v := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, hd]
  map_add' v w := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, add_div]
  map_smul' k v := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem step4a_diagonal_symmetric (s : ℝ) (i j : Fin 4) :
    step4aDiagonalMetric s i j = step4aDiagonalMetric s j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [step4aDiagonalMetric, h, Ne.symm h]

theorem step4a_diagonal_rank_one_pair (s : ℝ) (v w : E4) :
    coordinateMetricPair (step4aDiagonalMetric s) v w =
      coordinateMetricPair (step4aDiagonalMetric 0) v w - s * v 0 * w 0 := by
  simp [coordinateMetricPair, step4aDiagonalMetric, Fin.sum_univ_four]
  <;> ring

theorem step4a_normalized_frame_pair (s d : ℝ) (hd : d ≠ 0)
    (hs : d ^ 2 = s - 1) (v w : E4) :
    coordinateMetricPair (step4aDiagonalMetric s) (step4aTimeFrame d hd v)
        (step4aTimeFrame d hd w) = coordinateMetricPair minkowskiMetric v w := by
  have h : s = 1 + d ^ 2 := by linarith only [hs]
  rw [h]
  simp [coordinateMetricPair, step4aDiagonalMetric, step4aTimeFrame,
    minkowskiMetric, Fin.sum_univ_four]
  <;> field_simp <;> ring

theorem step4a_diagonal_lorentz_signature (s : ℝ) (hs : 1 < s) :
    hasLorentzSignature (step4aDiagonalMetric s) := by
  have hp : 0 < s - 1 := sub_pos.mpr hs
  have hd : Real.sqrt (s - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  exact ⟨step4aTimeFrame (Real.sqrt (s - 1)) hd,
    step4a_normalized_frame_pair s _ hd (Real.sq_sqrt hp.le)⟩

/-- An adapted invertible frame that realizes the diagonal pairing
can be normalized. Existence of such a frame for arbitrary h is a separate obligation. -/
theorem step4a_adapted_frame_lorentz_signature (g : Fin 4 → Fin 4 → ℝ)
    (E : E4 ≃ₗ[ℝ] E4) (s : ℝ) (hs : 1 < s)
    (hE : ∀ v w, coordinateMetricPair g (E v) (E w) =
      coordinateMetricPair (step4aDiagonalMetric s) v w) :
    hasLorentzSignature g := by
  obtain ⟨F,hF⟩ := step4a_diagonal_lorentz_signature s hs
  refine ⟨F.trans E, ?_⟩
  intro v w
  change coordinateMetricPair g (E (F v)) (E (F w)) = _
  rw [hE]
  exact hF v w

theorem step4a_diagonal_critical_witness :
    ∃ v : E4, v ≠ 0 ∧ ∀ w : E4,
      coordinateMetricPair (step4aDiagonalMetric 1) v w = 0 := by
  refine ⟨Pi.single 0 1, ?_, ?_⟩
  · intro h
    have hv := congrFun h (0 : Fin 4)
    simpa using hv
  · intro w
    simp [coordinateMetricPair, step4aDiagonalMetric, Fin.sum_univ_four, Pi.single_apply]

theorem step4a_diagonal_constant_data (s : ℝ) (hs : 1 < s) :
    lorentzCoordinateData (fun _ : E4 => step4aDiagonalMetric s)
      (coordinateMetricInverse (fun _ : E4 => step4aDiagonalMetric s)) := by
  apply lorentz_data_from_metric
  · intro x i j
    exact step4a_diagonal_symmetric s i j
  · intro i j
    exact contDiff_const
  · intro x
    exact step4a_diagonal_lorentz_signature s hs

theorem step4a_diagonal_constructed_conservation (s : ℝ) (hs : 1 < s) (x v : E4) :
    let g : E4 → Fin 4 → Fin 4 → ℝ := fun _ => step4aDiagonalMetric s
    let F := step4aTimeFrame (Real.sqrt (s - 1)) (ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hs)))
    chartBilinearDivergenceInFrame
      (chartLocalEinsteinActual g (chartConstructedCoefficients g))
      (chartConstructedCoefficients g) x F v = 0 := by
  dsimp only
  exact chart_constructed_einstein_conservation (fun _ : E4 => step4aDiagonalMetric s)
    Set.univ isOpen_univ x v (Set.mem_univ x)
    (fun _ i j => step4a_diagonal_symmetric s i j)
    (fun _ _ => step4a_diagonal_lorentz_signature s hs)
    (fun _ _ _ _ => contDiffAt_const)
    (step4aTimeFrame (Real.sqrt (s - 1)) (ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hs))))
    (step4a_normalized_frame_pair s _ _ (Real.sq_sqrt (sub_pos.mpr hs).le))

end MicroMacro

#print axioms MicroMacro.step4aDiagonalMetric
#print axioms MicroMacro.step4aTimeFrame
#print axioms MicroMacro.step4a_diagonal_symmetric
#print axioms MicroMacro.step4a_diagonal_rank_one_pair
#print axioms MicroMacro.step4a_normalized_frame_pair
#print axioms MicroMacro.step4a_diagonal_lorentz_signature
#print axioms MicroMacro.step4a_adapted_frame_lorentz_signature
#print axioms MicroMacro.step4a_diagonal_critical_witness
#print axioms MicroMacro.step4a_diagonal_constant_data
#print axioms MicroMacro.step4a_diagonal_constructed_conservation
