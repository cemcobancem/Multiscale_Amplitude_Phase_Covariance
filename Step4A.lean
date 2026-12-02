import Covariance

/-! Step 4A: information-to-spacetime obstructions.
The following are mathematical constraints, not a derivation of physical time. -/
namespace MicroMacro

theorem step4a_projective_diagonal_norm_sq {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (n : V → E) (x v : V) :
    (projectiveTensor n x v v).re =
      ‖horizontalProjection (n x) (fderiv ℝ n x v)‖^2 := by
  unfold projectiveTensor projectivePullback
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem step4a_projective_no_negative_direction {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (n : V → E) (x : V) :
    ¬ ∃ v : V, (projectiveTensor n x v v).re < 0 := by
  rintro ⟨v, hv⟩
  exact (not_lt_of_ge (projective_tensor_nonnegative n x v)) hv

attribute [local instance] projectiveRayTopology projectiveChartedSpace projective_isManifold

theorem step4a_global_tensor_nonnegative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (p : Projectivization ℂ E)
    (v : TangentSpace (modelWithCornersSelf ℂ (Fin (Module.finrank ℂ E-1) → ℂ)) p) :
    0 ≤ (projectiveGlobalTensor p v v).re := by
  -- Force the concrete preferred-chart model, avoiding typeclass search on the tangent alias.
  change 0 ≤ (projectiveTensor (V := Fin (Module.finrank ℂ E-1) → ℂ)
    (projectivePreferredLift p) (projectivePreferredChart p p) v v).re
  exact projective_tensor_nonnegative (V := Fin (Module.finrank ℂ E-1) → ℂ)
    (projectivePreferredLift p) (projectivePreferredChart p p) v

theorem step4a_real_tensor_phase_invariance {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
    (n : V → E) (c : V → ℂ) (x u v : V)
    (hn : DifferentiableAt ℝ n x) (hc : DifferentiableAt ℝ c x)
    (hunit : inner ℂ (n x) (n x) = 1) (hphase : star (c x)*c x = 1) :
    (projectiveTensor (fun y => c y • n y) x u v).re =
      (projectiveTensor n x u v).re := by
  rw [projective_tensor_gauge_fderiv n c x u v hn hc hunit hphase]

theorem step4a_real_tensor_coordinate_pullback {U V E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    (n : V → E) (g : U → V) (x u v : U)
    (hn : DifferentiableAt ℝ n (g x)) (hg : DifferentiableAt ℝ g x) :
    (projectiveTensor (n ∘ g) x u v).re =
      (projectiveTensor n (g x) (fderiv ℝ g x u) (fderiv ℝ g x v)).re := by
  rw [projective_tensor_reparam n g x u v hn hg]

def step4aPullback {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (H : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u v : V) : ℝ :=
  H (L u) (L v)

theorem step4a_pullback_nonnegative {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (H : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hH : ∀ w, 0 ≤ H w w) (v : V) :
    0 ≤ step4aPullback L H v v := hH (L v)

theorem step4a_kernel_dimension (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
  have hr : Module.finrank ℝ (LinearMap.range L) ≤ 2 := by
    calc
      _ ≤ Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le _
      _ = 2 := by simp
  have h := LinearMap.finrank_range_add_finrank_ker L
  have hd : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  rw [hd] at h
  omega

theorem step4a_nonzero_kernel (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ L v = 0 := by
  by_contra h
  have hk : LinearMap.ker L = ⊥ := by
    ext v
    constructor
    · intro hv
      have hz : L v = 0 := LinearMap.mem_ker.mp hv
      have hv0 : v = 0 := by
        by_contra hn
        exact h ⟨v, hn, hz⟩
      simp [hv0]
    · intro hv
      have hv0 : v = 0 := by simpa using hv
      simp [hv0]
  have hdim := step4a_kernel_dimension L
  rw [hk] at hdim
  simp at hdim

theorem step4a_two_dimensional_pullback_degenerate
    (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (H : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ ∀ w, step4aPullback L H v w = 0 := by
  obtain ⟨v, hv, hL⟩ := step4a_nonzero_kernel L
  refine ⟨v, hv, ?_⟩
  intro w
  simp [step4aPullback, hL]

/-- Rank-one update at a point, with a covector rather than a stipulated time coordinate. -/
def step4aRankOne {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ)
    (v w : V) : ℝ := h v w - lam * u v * u w

theorem step4a_rank_one_unchanged_on_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ)
    (v w : V) (hv : u v = 0) :
    step4aRankOne h u lam v w = h v w := by
  simp [step4aRankOne, hv]

theorem step4a_rank_one_dual_direction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ)
    (e : V) (he : ∀ w, h e w = u w) :
    step4aRankOne h u lam e e = u e * (1 - lam * u e) := by
  unfold step4aRankOne
  rw [he]
  ring

theorem step4a_rank_one_critical_radical {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ)
    (e : V) (he : ∀ w, h e w = u w) (hc : lam * u e = 1) :
    ∀ w, step4aRankOne h u lam e w = 0 := by
  intro w
  unfold step4aRankOne
  rw [he, hc, one_mul]
  exact sub_self _

end MicroMacro

#print axioms MicroMacro.step4a_projective_diagonal_norm_sq
#print axioms MicroMacro.step4a_projective_no_negative_direction
#print axioms MicroMacro.step4a_global_tensor_nonnegative
#print axioms MicroMacro.step4a_real_tensor_phase_invariance
#print axioms MicroMacro.step4a_real_tensor_coordinate_pullback
#print axioms MicroMacro.step4aPullback
#print axioms MicroMacro.step4a_pullback_nonnegative
#print axioms MicroMacro.step4a_kernel_dimension
#print axioms MicroMacro.step4a_nonzero_kernel
#print axioms MicroMacro.step4a_two_dimensional_pullback_degenerate
#print axioms MicroMacro.step4aRankOne
#print axioms MicroMacro.step4a_rank_one_unchanged_on_kernel
#print axioms MicroMacro.step4a_rank_one_dual_direction
#print axioms MicroMacro.step4a_rank_one_critical_radical
