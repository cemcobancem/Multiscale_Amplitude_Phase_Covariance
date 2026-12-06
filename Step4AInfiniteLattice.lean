import Step4ASharpness
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Full integer lattice: coercivity, Gaussian moment summability and
probability normalization. Smoothness and derivative interchange remain
separate obligations. -/
namespace MicroMacro
open scoped BigOperators

theorem step4b_shape_trace_positive (x y : ℝ) (hx : 0 < x) :
    0 < x+step4bShapeLower x y := by
  have h : 0 < step4bShapeLower x y := by
    unfold step4bShapeLower
    exact div_pos (by nlinarith only [sq_nonneg y]) hx
  linarith only [hx,h]

theorem step4b_shape_trace_coercive (x y u v : ℝ) (hx : 0 < x) :
    (u^2+v^2)/(x+step4bShapeLower x y) ≤
      x*u^2+2*y*u*v+step4bShapeLower x y*v^2 := by
  let z := step4bShapeLower x y
  have hd : x*z-y^2 = 1 := step4b_shape_det_one x y hx
  have ht : 0 < x+z := step4b_shape_trace_positive x y hx
  change (u^2+v^2)/(x+z) ≤ x*u^2+2*y*u*v+z*v^2
  apply (div_le_iff₀ ht).2
  have he : (x*u^2+2*y*u*v+z*v^2)*(x+z)-(u^2+v^2) =
      (x*u+y*v)^2+(y*u+z*v)^2 := by
    linear_combination (u^2+v^2)*hd
  nlinarith only [he,sq_nonneg (x*u+y*v),sq_nonneg (y*u+z*v)]

noncomputable def step4bGaussianMoment1 (c : ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  (n.natAbs : ℝ)^k * Real.exp (-c*(n : ℝ)^2)

theorem step4b_gaussian_moment_nat_summable (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ)^k*Real.exp (-c*(n : ℝ)^2)) := by
  apply (Real.summable_pow_mul_exp_neg_nat_mul k hc).of_norm_bounded
  intro n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by
    cases n with
    | zero => norm_num
    | succ j =>
      push_cast
      nlinarith only [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hn _) (Real.exp_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hn _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hc.le)

theorem step4b_gaussian_moment_int_summable (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Summable (step4bGaussianMoment1 c k) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa [step4bGaussianMoment1] using step4b_gaussian_moment_nat_summable c hc k
  · simpa [step4bGaussianMoment1, neg_sq] using step4b_gaussian_moment_nat_summable c hc k

theorem step4b_gaussian_moment_product_summable (c : ℝ) (hc : 0 < c) (k l : ℕ) :
    Summable (fun n : ℤ × ℤ =>
      step4bGaussianMoment1 c k n.1 * step4bGaussianMoment1 c l n.2) := by
  let f : ℤ → ℝ := step4bGaussianMoment1 c k
  let g : ℤ → ℝ := step4bGaussianMoment1 c l
  have hf : Summable f := step4b_gaussian_moment_int_summable c hc k
  have hg : Summable g := step4b_gaussian_moment_int_summable c hc l
  have hpos (j : ℕ) (n : ℤ) : 0 ≤ step4bGaussianMoment1 c j n :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg _)
  change Summable (fun n : ℤ × ℤ => f n.1 * g n.2)
  have hnonneg : 0 ≤ (fun n : ℤ × ℤ => f n.1 * g n.2) :=
    fun n => mul_nonneg (hpos k n.1) (hpos l n.2)
  apply (summable_prod_of_nonneg hnonneg).mpr
  constructor
  · intro n
    exact hg.mul_left (f n)
  · have he : (fun n : ℤ => ∑' m : ℤ, f n * g m) =
        (fun n : ℤ => f n * (∑' m : ℤ, g m)) :=
      funext (fun n => hg.tsum_mul_left (f n))
    rw [he]
    exact hf.mul_right (∑' m : ℤ, g m)

noncomputable def step4bInfiniteWeight (beta x y : ℝ) (n : ℤ × ℤ) : ℝ :=
  Real.exp (-beta*step4bInverseShapeQuadratic x y n)

theorem step4b_infinite_weight_majorant (beta x y : ℝ)
    (hb : 0 < beta) (hx : 0 < x) (n : ℤ × ℤ) :
    step4bInfiniteWeight beta x y n ≤
      Real.exp (-(beta/(x+step4bShapeLower x y))*((n.1 : ℝ)^2+(n.2 : ℝ)^2)) := by
  have H := step4b_shape_trace_coercive x y (n.1 : ℝ) (n.2 : ℝ) hx
  unfold step4bInfiniteWeight step4bInverseShapeQuadratic step4bShapeScore
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -beta*(((n.1 : ℝ)^2+(n.2 : ℝ)^2)/(x+step4bShapeLower x y)) :=
      mul_le_mul_of_nonpos_left H (neg_nonpos.mpr hb.le)
    _ = _ := by ring

theorem step4b_infinite_weight_summable (beta x y : ℝ) (hb : 0 < beta) (hx : 0 < x) :
    Summable (step4bInfiniteWeight beta x y) := by
  let c := beta/(x+step4bShapeLower x y)
  have hc : 0 < c := div_pos hb (step4b_shape_trace_positive x y hx)
  apply (step4b_gaussian_moment_product_summable c hc 0 0).of_norm_bounded
  intro n
  have hw : 0 ≤ step4bInfiniteWeight beta x y n := by
    unfold step4bInfiniteWeight
    exact Real.exp_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hw]
  have H := step4b_infinite_weight_majorant beta x y hb hx n
  change step4bInfiniteWeight beta x y n ≤
    Real.exp (-c*((n.1 : ℝ)^2+(n.2 : ℝ)^2)) at H
  unfold step4bGaussianMoment1
  simp only [pow_zero,one_mul]
  rw [← Real.exp_add]
  have he : -c*(n.1 : ℝ)^2 + -c*(n.2 : ℝ)^2 =
      -c*((n.1 : ℝ)^2+(n.2 : ℝ)^2) := by ring
  rw [he]
  exact H

noncomputable def step4bInfinitePartition (beta x y : ℝ) : ℝ :=
  ∑' n : ℤ × ℤ, step4bInfiniteWeight beta x y n

theorem step4b_infinite_partition_ge_one (beta x y : ℝ) (hb : 0 < beta) (hx : 0 < x) :
    1 ≤ step4bInfinitePartition beta x y := by
  have H := Summable.sum_le_tsum ({(0,0)} : Finset (ℤ × ℤ))
    (fun n _ => show 0 ≤ step4bInfiniteWeight beta x y n from Real.exp_nonneg _)
    (step4b_infinite_weight_summable beta x y hb hx)
  simpa [step4bInfinitePartition,step4bInfiniteWeight,step4bInverseShapeQuadratic,step4bShapeScore] using H

noncomputable def step4bInfiniteProbability (beta x y : ℝ) (n : ℤ × ℤ) : ℝ :=
  step4bInfiniteWeight beta x y n / step4bInfinitePartition beta x y

theorem step4b_infinite_probability_positive (beta x y : ℝ) (hb : 0 < beta) (hx : 0 < x)
    (n : ℤ × ℤ) : 0 < step4bInfiniteProbability beta x y n := by
  unfold step4bInfiniteProbability
  exact div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one
    (step4b_infinite_partition_ge_one beta x y hb hx))

theorem step4b_infinite_probability_summable (beta x y : ℝ) (hb : 0 < beta) (hx : 0 < x) :
    Summable (step4bInfiniteProbability beta x y) := by
  simpa only [step4bInfiniteProbability,div_eq_mul_inv] using
    (step4b_infinite_weight_summable beta x y hb hx).mul_right
      (step4bInfinitePartition beta x y)⁻¹

theorem step4b_infinite_probability_normalized (beta x y : ℝ) (hb : 0 < beta) (hx : 0 < x) :
    (∑' n : ℤ × ℤ, step4bInfiniteProbability beta x y n) = 1 := by
  simp only [step4bInfiniteProbability,div_eq_mul_inv]
  rw [(step4b_infinite_weight_summable beta x y hb hx).tsum_mul_right]
  change step4bInfinitePartition beta x y * (step4bInfinitePartition beta x y)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (step4b_infinite_partition_ge_one beta x y hb hx)))

end MicroMacro

#print axioms MicroMacro.step4b_shape_trace_positive
#print axioms MicroMacro.step4b_shape_trace_coercive
#print axioms MicroMacro.step4bGaussianMoment1
#print axioms MicroMacro.step4b_gaussian_moment_nat_summable
#print axioms MicroMacro.step4b_gaussian_moment_int_summable
#print axioms MicroMacro.step4b_gaussian_moment_product_summable
#print axioms MicroMacro.step4bInfiniteWeight
#print axioms MicroMacro.step4b_infinite_weight_majorant
#print axioms MicroMacro.step4b_infinite_weight_summable
#print axioms MicroMacro.step4bInfinitePartition
#print axioms MicroMacro.step4b_infinite_partition_ge_one
#print axioms MicroMacro.step4bInfiniteProbability
#print axioms MicroMacro.step4b_infinite_probability_positive
#print axioms MicroMacro.step4b_infinite_probability_summable
#print axioms MicroMacro.step4b_infinite_probability_normalized
