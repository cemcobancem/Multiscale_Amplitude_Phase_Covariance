import Step4ALatticeInformation
import Mathlib.Analysis.Complex.Trigonometric

/-! Finite normalized exponential-family curve, with actual scalar
complex components and derivatives. A curve in the exponent variables
describes a local first jet of the Gaussian family, not yet its
determinant-one shape manifold or its infinite-dimensional lift. -/
namespace MicroMacro
open scoped BigOperators

noncomputable def step4bTiltWeight {ι : Type*} (x a : ι → ℝ)
    (i : ι) (t : ℝ) : ℝ :=
  Real.exp (x i + (2 * a i) * t)

noncomputable def step4bTiltPartition {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (t : ℝ) : ℝ :=
  s.sum (fun i => step4bTiltWeight x a i t)

noncomputable def step4bTiltProbability {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  step4bTiltWeight x a i t / step4bTiltPartition s x a t

noncomputable def step4bTiltMean {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (t : ℝ) : ℝ :=
  (s.sum fun i => step4bTiltWeight x a i t * a i) /
    step4bTiltPartition s x a t

theorem step4b_tilt_partition_positive {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (hs : s.Nonempty) (t : ℝ) :
    0 < step4bTiltPartition s x a t := by
  unfold step4bTiltPartition step4bTiltWeight
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hs

theorem step4b_tilt_probability_positive {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (hs : s.Nonempty) (i : ι) (t : ℝ) :
    0 < step4bTiltProbability s x a i t := by
  unfold step4bTiltProbability step4bTiltWeight
  exact div_pos (Real.exp_pos _) (step4b_tilt_partition_positive s x a hs t)

theorem step4b_tilt_probability_sum {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (hs : s.Nonempty) (t : ℝ) :
    (s.sum fun i => step4bTiltProbability s x a i t) = 1 := by
  unfold step4bTiltProbability
  rw [← Finset.sum_div]
  change step4bTiltPartition s x a t / step4bTiltPartition s x a t = 1
  exact div_self (ne_of_gt (step4b_tilt_partition_positive s x a hs t))

theorem step4b_tilt_mean_eq {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (t : ℝ) :
    step4bTiltMean s x a t =
      s.sum (fun i => step4bTiltProbability s x a i t * a i) := by
  unfold step4bTiltMean step4bTiltProbability
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem step4b_tilt_weight_derivative {ι : Type*} (x a : ι → ℝ)
    (i : ι) (t : ℝ) :
    HasDerivAt (step4bTiltWeight x a i) (2 * step4bTiltWeight x a i t * a i) t := by
  have hd : HasDerivAt (fun u : ℝ => x i + (2*a i)*u) (2*a i) t := by
    simpa [add_comm] using ((hasDerivAt_id t).const_mul (2*a i)).add_const (x i)
  unfold step4bTiltWeight
  convert hd.exp using 1 <;> ring

theorem step4b_tilt_probability_derivative {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (hs : s.Nonempty) (i : ι) (hi : i ∈ s) (t : ℝ) :
    HasDerivAt (step4bTiltProbability s x a i)
      (2 * step4bTiltProbability s x a i t *
        (a i - step4bTiltMean s x a t)) t := by
  exact ensemble_normalized_weight_derivative s
    (step4bTiltWeight x a) a t i hi
    (fun j _ => step4b_tilt_weight_derivative x a j t)
    (ne_of_gt (step4b_tilt_partition_positive s x a hs t))

theorem step4b_tilt_log_probability_derivative {ι : Type*} (s : Finset ι)
    (x a : ι → ℝ) (hs : s.Nonempty) (i : ι) (hi : i ∈ s) (t : ℝ) :
    HasDerivAt (fun u => Real.log (step4bTiltProbability s x a i u))
      (2 * (a i - step4bTiltMean s x a t)) t := by
  have hp := ne_of_gt (step4b_tilt_probability_positive s x a hs i t)
  have h := (step4b_tilt_probability_derivative s x a hs i hi t).log hp
  have he : (2 * step4bTiltProbability s x a i t *
        (a i - step4bTiltMean s x a t)) / step4bTiltProbability s x a i t =
      2 * (a i - step4bTiltMean s x a t) := by
    field_simp [hp]
  rw [he] at h
  exact h

noncomputable def step4bTiltState {ι : Type*} (s : Finset ι)
    (x a theta b : ι → ℝ) (i : ι) (t : ℝ) : ℂ :=
  Complex.exp (((1/2 : ℝ) * Real.log (step4bTiltProbability s x a i t) : ℝ) +
    Complex.I * ((theta i + b i*t : ℝ) : ℂ))

theorem step4b_tilt_state_norm_sq {ι : Type*} (s : Finset ι)
    (x a theta b : ι → ℝ) (hs : s.Nonempty) (i : ι) (t : ℝ) :
    ‖step4bTiltState s x a theta b i t‖^2 = step4bTiltProbability s x a i t := by
  unfold step4bTiltState
  rw [Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  rw [pow_two, ← Real.exp_add]
  have he : (1/2 : ℝ)*Real.log (step4bTiltProbability s x a i t) +
      (1/2 : ℝ)*Real.log (step4bTiltProbability s x a i t) =
      Real.log (step4bTiltProbability s x a i t) := by ring
  rw [he, Real.exp_log (step4b_tilt_probability_positive s x a hs i t)]

theorem step4b_tilt_state_normalized {ι : Type*} (s : Finset ι)
    (x a theta b : ι → ℝ) (hs : s.Nonempty) (t : ℝ) :
    (s.sum fun i => ‖step4bTiltState s x a theta b i t‖^2) = 1 := by
  simp_rw [step4b_tilt_state_norm_sq s x a theta b hs]
  exact step4b_tilt_probability_sum s x a hs t

theorem step4b_tilt_state_derivative {ι : Type*} (s : Finset ι)
    (x a theta b : ι → ℝ) (hs : s.Nonempty) (i : ι) (hi : i ∈ s) (t : ℝ) :
    deriv (step4bTiltState s x a theta b i) t =
      step4bTiltState s x a theta b i t *
        (((a i - step4bTiltMean s x a t : ℝ) : ℂ) + Complex.I * (b i : ℂ)) := by
  have hp := step4b_tilt_probability_derivative s x a hs i hi t
  have ht : HasDerivAt (fun u : ℝ => theta i + b i*u) (b i) t := by
    simpa [add_comm] using ((hasDerivAt_id t).const_mul (b i)).add_const (theta i)
  have h := polar_component_fderiv (step4bTiltProbability s x a i)
    (fun u : ℝ => theta i + b i*u) _ _ t 1
    hp.hasFDerivAt ht.hasFDerivAt (step4b_tilt_probability_positive s x a hs i t)
  have hn := ne_of_gt (step4b_tilt_probability_positive s x a hs i t)
  have he : (1/2 : ℝ) * ((step4bTiltProbability s x a i t)⁻¹ *
      (2 * step4bTiltProbability s x a i t *
        (a i - step4bTiltMean s x a t))) = a i - step4bTiltMean s x a t := by
    field_simp [hn] <;> ring
  -- Evaluate the real derivative maps before simplifying any complex coercions.
  simp only [fderiv_deriv, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, one_smul] at h
  rw [he] at h
  exact h

end MicroMacro

#print axioms MicroMacro.step4bTiltWeight
#print axioms MicroMacro.step4bTiltPartition
#print axioms MicroMacro.step4bTiltProbability
#print axioms MicroMacro.step4bTiltMean
#print axioms MicroMacro.step4b_tilt_partition_positive
#print axioms MicroMacro.step4b_tilt_probability_positive
#print axioms MicroMacro.step4b_tilt_probability_sum
#print axioms MicroMacro.step4b_tilt_mean_eq
#print axioms MicroMacro.step4b_tilt_weight_derivative
#print axioms MicroMacro.step4b_tilt_probability_derivative
#print axioms MicroMacro.step4b_tilt_log_probability_derivative
#print axioms MicroMacro.step4bTiltState
#print axioms MicroMacro.step4b_tilt_state_norm_sq
#print axioms MicroMacro.step4b_tilt_state_normalized
#print axioms MicroMacro.step4b_tilt_state_derivative
