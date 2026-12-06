import Step4ASmoothField
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Fixed internal two-torus: the actual product of two unit circles.
The tangent obstruction applies pointwise, including to differentiable maps.
It does not identify either circle with physical time. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
local notation "E4" => (Fin 4 → ℝ)

theorem step4a_two_model_common_kernel_dim
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = 2)
    (L : E4 →ₗ[ℝ] W) (u : E4 →ₗ[ℝ] ℝ) :
    1 ≤ Module.finrank ℝ (LinearMap.ker (L.prod u)) := by
  have hr : Module.finrank ℝ (LinearMap.range (L.prod u)) ≤ 3 := by
    calc
      _ ≤ Module.finrank ℝ (W × ℝ) := Submodule.finrank_le _
      _ = 3 := by rw [Module.finrank_prod, hdim]; simp
  have h := LinearMap.finrank_range_add_finrank_ker (L.prod u)
  have hd : Module.finrank ℝ E4 = 4 := by simp
  rw [hd] at h
  omega

theorem step4a_two_model_common_kernel_nonzero
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = 2)
    (L : E4 →ₗ[ℝ] W) (u : E4 →ₗ[ℝ] ℝ) :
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
  have hd := step4a_two_model_common_kernel_dim hdim L u
  rw [hk] at hd
  simp at hd

theorem step4a_two_model_rank_one_degenerate
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = 2)
    (L : E4 →ₗ[ℝ] W) (H : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (u : E4 →ₗ[ℝ] ℝ) (lam : ℝ) :
    ∃ v : E4, v ≠ 0 ∧ ∀ w : E4,
      step4aPullback L H v w - lam * u v * u w = 0 := by
  obtain ⟨v,hv,hl,hu⟩ := step4a_two_model_common_kernel_nonzero hdim L u
  refine ⟨v,hv,?_⟩
  intro w
  simp [step4aPullback, hl, hu]

local notation "C1" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
local notation "W1" => (EuclideanSpace ℝ (Fin 1))
local notation "W2" => (W1 × W1)
local notation "T2" => (C1 × C1)
local notation "I1" => (modelWithCornersSelf ℝ W1)
local notation "I2" => (ModelWithCorners.prod I1 I1)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

theorem step4a_torus_product_model_dimension :
    Module.finrank ℝ W2 = 2 := by
  rw [Module.finrank_prod]
  simp

theorem step4a_torus_product_manifold :
    IsManifold I2 (⊤ : WithTop ℕ∞) T2 := by
  infer_instance

/-- The actual manifold derivative, expressed in its model tangent spaces.
The manifold derivative has a totalized zero value outside differentiability;
the rank conclusions in particular apply at all differentiable points. -/
noncomputable def step4aTorusDerivative
    {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    (f : M → T2) (x : M) : E4 →ₗ[ℝ] W2 :=
  (mfderiv (modelWithCornersSelf ℝ E4) I2 f x).toLinearMap

theorem step4a_torus_manifold_pullback_nonnegative
    {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    (f : M → T2) (x : M) (H : W2 →ₗ[ℝ] W2 →ₗ[ℝ] ℝ)
    (hH : ∀ w, 0 ≤ H w w) (v : E4) :
    0 ≤ step4aPullback (step4aTorusDerivative f x) H v v :=
  step4a_pullback_nonnegative _ H hH v

theorem step4a_torus_manifold_rank_one_degenerate
    {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    (f : M → T2) (x : M) (H : W2 →ₗ[ℝ] W2 →ₗ[ℝ] ℝ)
    (u : E4 →ₗ[ℝ] ℝ) (lam : ℝ) :
    ∃ v : E4, v ≠ 0 ∧ ∀ w : E4,
      step4aPullback (step4aTorusDerivative f x) H v w - lam * u v * u w = 0 :=
  step4a_two_model_rank_one_degenerate step4a_torus_product_model_dimension
    (step4aTorusDerivative f x) H u lam

theorem step4a_torus_manifold_pullback_degenerate
    {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    (f : M → T2) (x : M) (H : W2 →ₗ[ℝ] W2 →ₗ[ℝ] ℝ) :
    ∃ v : E4, v ≠ 0 ∧ ∀ w : E4,
      step4aPullback (step4aTorusDerivative f x) H v w = 0 := by
  simpa using step4a_torus_manifold_rank_one_degenerate f x H 0 0

end MicroMacro

#print axioms MicroMacro.step4a_two_model_common_kernel_dim
#print axioms MicroMacro.step4a_two_model_common_kernel_nonzero
#print axioms MicroMacro.step4a_two_model_rank_one_degenerate
#print axioms MicroMacro.step4a_torus_product_model_dimension
#print axioms MicroMacro.step4a_torus_product_manifold
#print axioms MicroMacro.step4aTorusDerivative
#print axioms MicroMacro.step4a_torus_manifold_pullback_nonnegative
#print axioms MicroMacro.step4a_torus_manifold_rank_one_degenerate
#print axioms MicroMacro.step4a_torus_manifold_pullback_degenerate
