import Step4AFiniteState

/-! Actual finite Hilbert-space lift of the normalized exponential
curve, and its projective metric. The parameter is not physical time.
This module concerns directional information, not the complete
determinant-one shape manifold or an infinite lattice. -/
namespace MicroMacro
open scoped BigOperators

noncomputable def step4bTiltHilbert {ι : Type*} [Fintype ι]
    (x a theta b : ι → ℝ) (t : ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => step4bTiltState Finset.univ x a theta b i t)

theorem step4b_tilt_hilbert_component {ι : Type*} [Fintype ι]
    (x a theta b : ι → ℝ) (t : ℝ) (i : ι) :
    step4bTiltHilbert x a theta b t i =
      step4bTiltState Finset.univ x a theta b i t := rfl

theorem step4b_tilt_component_differentiable {ι : Type*} (s : Finset ι)
    (x a theta b : ι → ℝ) (hs : s.Nonempty) (i : ι) (hi : i ∈ s) (t : ℝ) :
    DifferentiableAt ℝ (step4bTiltState s x a theta b i) t := by
  have ha := (step4b_tilt_log_probability_derivative s x a hs i hi t).hasFDerivAt.const_mul (1/2 : ℝ)
  have ht : HasDerivAt (fun u : ℝ => theta i + b i*u) (b i) t := by
    simpa [add_comm] using ((hasDerivAt_id t).const_mul (b i)).add_const (theta i)
  have ha' := Complex.ofRealCLM.hasFDerivAt.comp t ha
  have ht' := Complex.ofRealCLM.hasFDerivAt.comp t ht.hasFDerivAt
  exact (ha'.add (ht'.const_mul Complex.I)).cexp.differentiableAt

theorem step4b_tilt_hilbert_differentiable {ι : Type*} [Fintype ι] [Nonempty ι]
    (x a theta b : ι → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (step4bTiltHilbert x a theta b) t := by
  have hd : DifferentiableAt ℝ
      (fun y : ℝ => fun i : ι => step4bTiltState Finset.univ x a theta b i y) t := by
    apply differentiableAt_pi.2
    intro i
    exact step4b_tilt_component_differentiable Finset.univ x a theta b
      Finset.univ_nonempty i (Finset.mem_univ i) t
  let L : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℂ ι :=
    (PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℝ)
      (β := fun _ : ι => ℂ)).symm
  exact L.differentiableAt.comp t hd

theorem step4b_tilt_hilbert_probability {ι : Type*} [Fintype ι] [Nonempty ι]
    (x a theta b : ι → ℝ) (t : ℝ) (i : ι) :
    (step4bTiltHilbert x a theta b t i).re^2 +
      (step4bTiltHilbert x a theta b t i).im^2 =
        step4bTiltProbability Finset.univ x a i t := by
  rw [step4b_tilt_hilbert_component,
    ← step4b_tilt_state_norm_sq Finset.univ x a theta b Finset.univ_nonempty i t,
    Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem step4b_tilt_hilbert_unit {ι : Type*} [Fintype ι] [Nonempty ι]
    (x a theta b : ι → ℝ) (t : ℝ) :
    inner ℂ (step4bTiltHilbert x a theta b t)
      (step4bTiltHilbert x a theta b t) = 1 := by
  have hr := (finite_inner_re_im (step4bTiltHilbert x a theta b t)
    (step4bTiltHilbert x a theta b t)).1
  have hi := (finite_inner_re_im (step4bTiltHilbert x a theta b t)
    (step4bTiltHilbert x a theta b t)).2
  apply Complex.ext
  · rw [hr, Complex.one_re]
    have he : (∑ i, ((step4bTiltHilbert x a theta b t i).re *
        (step4bTiltHilbert x a theta b t i).re +
        (step4bTiltHilbert x a theta b t i).im *
        (step4bTiltHilbert x a theta b t i).im)) =
        ∑ i, step4bTiltProbability Finset.univ x a i t := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [pow_two] using step4b_tilt_hilbert_probability x a theta b t i
    rw [he]
    exact step4b_tilt_probability_sum Finset.univ x a Finset.univ_nonempty t
  · rw [hi, Complex.one_im]
    apply Finset.sum_eq_zero
    intro i _
    ring

theorem step4b_tilt_hilbert_fderiv {ι : Type*} [Fintype ι] [Nonempty ι]
    (x a theta b : ι → ℝ) (t : ℝ) (i : ι) :
    fderiv ℝ (step4bTiltHilbert x a theta b) t 1 i =
      step4bTiltHilbert x a theta b t i *
        ⟨a i - step4bTiltMean Finset.univ x a t, b i⟩ := by
  let P : EuclideanSpace ℂ ι →L[ℝ] ℂ := PiLp.proj 2 (fun _ : ι => ℂ) i
  have hn := step4b_tilt_hilbert_differentiable x a theta b t
  have hd : HasFDerivAt (step4bTiltState Finset.univ x a theta b i)
      (P.comp (fderiv ℝ (step4bTiltHilbert x a theta b) t)) t :=
    P.hasFDerivAt.comp t hn.hasFDerivAt
  have he : deriv (step4bTiltState Finset.univ x a theta b i) t =
      fderiv ℝ (step4bTiltHilbert x a theta b) t 1 i := by
    rw [← fderiv_deriv, hd.fderiv] <;> rfl
  rw [← he, step4b_tilt_state_derivative Finset.univ x a theta b
    Finset.univ_nonempty i (Finset.mem_univ i) t, step4b_tilt_hilbert_component]
  congr 1 <;> (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im])

theorem step4b_tilt_projective_metric {ι : Type*} [Fintype ι] [Nonempty ι]
    (x a theta b : ι → ℝ) (t : ℝ) :
    (projectiveTensor (step4bTiltHilbert x a theta b) t 1 1).re =
      ∑ i, step4bTiltProbability Finset.univ x a i t *
        ((a i - step4bTiltMean Finset.univ x a t)^2 +
          (b i - ∑ j, step4bTiltProbability Finset.univ x a j t * b j)^2) := by
  have H := projective_tensor_normalized_covariance
    (step4bTiltHilbert x a theta b) t 1 1
    (fun i => step4bTiltProbability Finset.univ x a i t)
    (fun i => a i - step4bTiltMean Finset.univ x a t) b
    (fun i => a i - step4bTiltMean Finset.univ x a t) b 1
    (step4b_tilt_hilbert_differentiable x a theta b t)
    (step4b_tilt_hilbert_unit x a theta b)
    (step4b_tilt_hilbert_fderiv x a theta b t)
    (step4b_tilt_hilbert_fderiv x a theta b t)
    (fun i => by rw [one_mul, step4b_tilt_hilbert_probability])
  dsimp only at H
  simp only [one_mul, step4b_tilt_hilbert_probability] at H
  simpa only [pow_two] using H.1

theorem step4b_tilt_projective_metric_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    (x a theta b : ι → ℝ) (t : ℝ)
    (hne : ∃ i j, a i ≠ a j ∨ b i ≠ b j) :
    0 < (projectiveTensor (step4bTiltHilbert x a theta b) t 1 1).re := by
  rw [step4b_tilt_projective_metric]
  let A := step4bTiltMean Finset.univ x a t
  let B := ∑ j, step4bTiltProbability Finset.univ x a j t * b j
  let F : ι → ℝ := fun i => step4bTiltProbability Finset.univ x a i t *
    ((a i-A)^2+(b i-B)^2)
  change 0 < ∑ i, F i
  have hpos : ∀ i : ι, 0 < step4bTiltProbability Finset.univ x a i t :=
    fun i => step4b_tilt_probability_positive Finset.univ x a Finset.univ_nonempty i t
  have hF : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ F i := by
    intro i _
    exact mul_nonneg (hpos i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_contra h
  have hz : (∑ i, F i) = 0 :=
    le_antisymm (le_of_not_gt h) (Finset.sum_nonneg hF)
  have hall : ∀ i : ι, a i = A ∧ b i = B := by
    intro i
    have hl : F i ≤ ∑ j, F j := Finset.single_le_sum hF (Finset.mem_univ i)
    rw [hz] at hl
    have hzero : F i = 0 := le_antisymm hl (hF i (Finset.mem_univ i))
    change step4bTiltProbability Finset.univ x a i t *
      ((a i-A)^2+(b i-B)^2) = 0 at hzero
    have hsum := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (hpos i))
    constructor
    · by_contra hn
      linarith only [hsum, sq_pos_of_ne_zero (sub_ne_zero.mpr hn), sq_nonneg (b i-B)]
    · by_contra hn
      linarith only [hsum, sq_pos_of_ne_zero (sub_ne_zero.mpr hn), sq_nonneg (a i-A)]
  obtain ⟨i,j,hij⟩ := hne
  exact hij.elim (fun h => h ((hall i).1.trans (hall j).1.symm))
    (fun h => h ((hall i).2.trans (hall j).2.symm))

end MicroMacro

#print axioms MicroMacro.step4bTiltHilbert
#print axioms MicroMacro.step4b_tilt_hilbert_component
#print axioms MicroMacro.step4b_tilt_component_differentiable
#print axioms MicroMacro.step4b_tilt_hilbert_differentiable
#print axioms MicroMacro.step4b_tilt_hilbert_probability
#print axioms MicroMacro.step4b_tilt_hilbert_unit
#print axioms MicroMacro.step4b_tilt_hilbert_fderiv
#print axioms MicroMacro.step4b_tilt_projective_metric
#print axioms MicroMacro.step4b_tilt_projective_metric_strict
