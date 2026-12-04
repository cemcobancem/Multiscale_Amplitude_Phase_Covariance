import Step4AFrame

/-! Step 4A: dual existence, fixed-torus obstruction beyond a rank-one
correction, and a nonconstant smooth metric witness. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
local notation "E4" => (Fin 4 → ℝ)

theorem step4a_positive_form_dual_exists_unique
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) :
    ∃! e : E4, ∀ w, h e w = u w := by
  have hinj : Function.Injective h := by
    intro v w hvw
    have hzmap : h (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    have hz : h (v - w) (v - w) = 0 := by
      rw [hzmap]
      simp
    have hv : v - w = 0 := by
      by_contra hn
      exact (ne_of_gt (hp (v - w) hn)) hz
    exact sub_eq_zero.mp hv
  have hdim : Module.finrank ℝ E4 =
      Module.finrank ℝ (E4 →ₗ[ℝ] ℝ) := by
    change Module.finrank ℝ E4 = Module.finrank ℝ (Module.Dual ℝ E4)
    simp
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := h) hdim).mp hinj
  obtain ⟨e,he⟩ := hs u
  refine ⟨e, ?_, ?_⟩
  · intro w
    rw [he]
  · intro v hv
    apply hinj
    calc
      h v = u := LinearMap.ext fun z => hv z
      _ = h e := he.symm

theorem step4a_nonzero_dual
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (hu : u ≠ 0) (e : E4) (he : ∀ w, h e w = u w) : e ≠ 0 := by
  intro he0
  apply hu
  apply LinearMap.ext
  intro z
  rw [← he z, he0]
  simp

theorem step4a_rank_one_bilinear_split
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ) (lam a b : ℝ)
    (e v w : E4) (hs : ∀ x y, h x y = h y x)
    (he : ∀ z, h e z = u z) (hv : u v = 0) (hw : u w = 0) :
    step4aRankOne h u lam (a • e + v) (b • e + w) =
      a * b * (u e * (1 - lam * u e)) + h v w := by
  have hve : h v e = 0 := by rw [hs v e, he, hv]
  unfold step4aRankOne
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, he, hve, hv, hw]
  ring

theorem step4a_combined_kernel_dimension
    (L : E4 →ₗ[ℝ] (Fin 2 → ℝ)) (u : E4 →ₗ[ℝ] ℝ) :
    1 ≤ Module.finrank ℝ (LinearMap.ker (L.prod u)) := by
  have hr : Module.finrank ℝ (LinearMap.range (L.prod u)) ≤ 3 := by
    calc
      _ ≤ Module.finrank ℝ ((Fin 2 → ℝ) × ℝ) := Submodule.finrank_le _
      _ = 3 := by rw [Module.finrank_prod]; simp
  have h := LinearMap.finrank_range_add_finrank_ker (L.prod u)
  have hd : Module.finrank ℝ E4 = 4 := by simp
  rw [hd] at h
  omega

theorem step4a_common_kernel_nonzero
    (L : E4 →ₗ[ℝ] (Fin 2 → ℝ)) (u : E4 →ₗ[ℝ] ℝ) :
    ∃ v : E4, v ≠ 0 ∧ L v = 0 ∧ u v = 0 := by
  by_contra h
  have hk : LinearMap.ker (L.prod u) = ⊥ := by
    ext v
    constructor
    · intro hv
      have hz := LinearMap.mem_ker.mp hv
      have hl : L v = 0 := by
        have hh := congrArg Prod.fst hz
        simpa using hh
      have hu : u v = 0 := by
        have hh := congrArg Prod.snd hz
        simpa using hh
      have hv0 : v = 0 := by
        by_contra hn
        exact h ⟨v, hn, hl, hu⟩
      simp [hv0]
    · intro hv
      have hv0 : v = 0 := by simpa using hv
      simp [hv0]
  have hd := step4a_combined_kernel_dimension L u
  rw [hk] at hd
  simp at hd

theorem step4a_torus_rank_one_degenerate
    (L : E4 →ₗ[ℝ] (Fin 2 → ℝ))
    (H : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (u : E4 →ₗ[ℝ] ℝ) (lam : ℝ) :
    ∃ v : E4, v ≠ 0 ∧ ∀ w : E4,
      step4aPullback L H v w - lam * u v * u w = 0 := by
  obtain ⟨v,hv,hl,hu⟩ := step4a_common_kernel_nonzero L u
  refine ⟨v,hv,?_⟩
  intro w
  simp [step4aPullback, hl, hu]

noncomputable def step4aVariableStrength (x : E4) : ℝ := 2 + (x 1)^2

noncomputable def step4aVariableMetric (x : E4) (i j : Fin 4) : ℝ :=
  step4aDiagonalMetric (step4aVariableStrength x) i j

theorem step4a_variable_supercritical (x : E4) :
    1 < step4aVariableStrength x := by
  unfold step4aVariableStrength
  nlinarith [sq_nonneg (x 1)]

theorem step4a_variable_metric_smooth (i j : Fin 4) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : E4 => step4aVariableMetric x i j) := by
  by_cases hij : i = j
  · by_cases hi : i = 0
    · simp only [step4aVariableMetric, step4aDiagonalMetric, if_pos hij, if_pos hi,
        step4aVariableStrength]
      fun_prop
    · simp only [step4aVariableMetric, step4aDiagonalMetric, if_pos hij, if_neg hi]
      exact contDiff_const
  · simp only [step4aVariableMetric, step4aDiagonalMetric, if_neg hij]
    exact contDiff_const

theorem step4a_variable_metric_data :
    lorentzCoordinateData step4aVariableMetric (coordinateMetricInverse step4aVariableMetric) := by
  apply lorentz_data_from_metric
  · intro x i j
    exact step4a_diagonal_symmetric (step4aVariableStrength x) i j
  · exact step4a_variable_metric_smooth
  · intro x
    exact step4a_diagonal_lorentz_signature _ (step4a_variable_supercritical x)

theorem step4a_variable_constructed_conservation (x v : E4) :
    let s := step4aVariableStrength x
    let F := step4aTimeFrame (Real.sqrt (s - 1))
      (ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr (step4a_variable_supercritical x))))
    chartBilinearDivergenceInFrame
      (chartLocalEinsteinActual step4aVariableMetric
        (chartConstructedCoefficients step4aVariableMetric))
      (chartConstructedCoefficients step4aVariableMetric) x F v = 0 := by
  dsimp only
  exact chart_constructed_einstein_conservation step4aVariableMetric
    Set.univ isOpen_univ x v (Set.mem_univ x)
    (fun y i j => step4a_diagonal_symmetric (step4aVariableStrength y) i j)
    (fun y _ => step4a_diagonal_lorentz_signature _ (step4a_variable_supercritical y))
    (fun y _ i j => ((step4a_variable_metric_smooth i j).of_le
      (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt)
    (step4aTimeFrame (Real.sqrt (step4aVariableStrength x - 1))
      (ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr (step4a_variable_supercritical x)))))
    (step4a_normalized_frame_pair _ _ _
      (Real.sq_sqrt (sub_pos.mpr (step4a_variable_supercritical x)).le))

end MicroMacro

#print axioms MicroMacro.step4a_positive_form_dual_exists_unique
#print axioms MicroMacro.step4a_nonzero_dual
#print axioms MicroMacro.step4a_rank_one_bilinear_split
#print axioms MicroMacro.step4a_combined_kernel_dimension
#print axioms MicroMacro.step4a_common_kernel_nonzero
#print axioms MicroMacro.step4a_torus_rank_one_degenerate
#print axioms MicroMacro.step4aVariableStrength
#print axioms MicroMacro.step4aVariableMetric
#print axioms MicroMacro.step4a_variable_supercritical
#print axioms MicroMacro.step4a_variable_metric_smooth
#print axioms MicroMacro.step4a_variable_metric_data
#print axioms MicroMacro.step4a_variable_constructed_conservation
