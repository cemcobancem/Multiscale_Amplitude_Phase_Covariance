import Step4AActualObstruction

/-! Explicit finite stabilizer-invariant mode supports, with exact
finite permutation invariance of the real quantum information metric.
These supports are not invariant under the whole modular group. -/
namespace MicroMacro
open scoped BigOperators
local notation "V4" => ((ℝ × ℝ) × (ℝ × ℝ))

def step4bSquareModes : Fin 9 → ℤ × ℤ :=
  ![(0,0),(1,0),(0,1),(-1,0),(0,-1),(1,1),(-1,1),(-1,-1),(1,-1)]

def step4bHexModes : Fin 7 → ℤ × ℤ :=
  ![(0,0),(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]

def step4bSquarePerm : Equiv.Perm (Fin 9) where
  toFun := ![0,2,3,4,1,6,7,8,5]
  invFun := ![0,4,1,2,3,8,5,6,7]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

def step4bHexPerm : Equiv.Perm (Fin 7) where
  toFun := ![0,2,3,4,5,6,1]
  invFun := ![0,6,1,2,3,4,5]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

theorem step4b_square_modes_permuted (i : Fin 9) :
    step4bModularMode 0 (-1) 1 0 (step4bSquareModes i) =
      step4bSquareModes (step4bSquarePerm i) := by
  fin_cases i <;> decide

theorem step4b_hex_modes_permuted (i : Fin 7) :
    step4bModularMode 0 (-1) 1 1 (step4bHexModes i) =
      step4bHexModes (step4bHexPerm i) := by
  fin_cases i <;> decide

theorem step4b_chart_probability_reindex {ι : Type*} [Fintype ι]
    (e : Equiv.Perm ι) (n : ι → ℤ × ℤ) (beta : ℝ) (p : V4) (i : ι) :
    step4bExpProbability (step4bChartExponent (fun j => n (e j)) beta) i p =
      step4bExpProbability (step4bChartExponent n beta) (e i) p := by
  change Real.exp (step4bChartExponent n beta (e i) p) /
    (∑ j, Real.exp (step4bChartExponent n beta (e j) p)) =
    Real.exp (step4bChartExponent n beta (e i) p) /
    (∑ j, Real.exp (step4bChartExponent n beta j p))
  rw [Equiv.sum_comp e (fun j => Real.exp (step4bChartExponent n beta j p))]

theorem step4b_chart_real_metric_reindex {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : Equiv.Perm ι) (n : ι → ℤ × ℤ) (beta : ℝ) (p u v : V4)
    (hx : 0 < p.2.1) :
    step4bChartRealMetric (fun i => n (e i)) beta p u v =
      step4bChartRealMetric n beta p u v := by
  let W := fun i => step4bExpProbability (step4bChartExponent n beta) i p
  let A := step4bChartAmplitudeScore n beta p u
  let C := step4bChartAmplitudeScore n beta p v
  let B := step4bChartPhaseScore n u
  let D := step4bChartPhaseScore n v
  have H := (step4b_chart_centered_covariance n beta p u v hx).1
  have J := (step4b_chart_centered_covariance (fun i => n (e i)) beta p u v hx).1
  dsimp only at H J
  simp only [step4b_chart_real_metric_apply]
  rw [J,H]
  simp_rw [step4b_chart_probability_reindex e n beta p]
  change (∑ i, W (e i) *
      ((A (e i)-(∑ j, W (e j)*A (e j))) *
       (C (e i)-(∑ j, W (e j)*C (e j))) +
       (B (e i)-(∑ j, W (e j)*B (e j))) *
       (D (e i)-(∑ j, W (e j)*D (e j))))) =
    ∑ i, W i *
      ((A i-(∑ j, W j*A j))*(C i-(∑ j, W j*C j)) +
       (B i-(∑ j, W j*B j))*(D i-(∑ j, W j*D j)))
  simp_rw [Equiv.sum_comp e (fun j => W j*A j), Equiv.sum_comp e (fun j => W j*C j),
    Equiv.sum_comp e (fun j => W j*B j), Equiv.sum_comp e (fun j => W j*D j)]
  exact Equiv.sum_comp e (fun i => W i *
      ((A i-(∑ j, W j*A j))*(C i-(∑ j, W j*C j)) +
       (B i-(∑ j, W j*B j))*(D i-(∑ j, W j*D j))))

theorem step4b_square_fixed_support_metric_invariant (beta : ℝ) (u v : V4) :
    let p : V4 := ((0,0),(1,0))
    let T := fderiv ℝ (step4bModularChart 0 (-1) 1 0) p
    step4bChartRealMetric step4bSquareModes beta p (T u) (T v) =
      step4bChartRealMetric step4bSquareModes beta p u v := by
  dsimp only
  have H := step4b_modular_real_metric_covariant 0 (-1) 1 0 (by norm_num)
    step4bSquareModes beta (((0,0),(1,0)) : V4) u v (by norm_num)
  dsimp only at H
  rw [step4b_square_chart_fixed] at H
  have he : (fun i => step4bModularMode 0 (-1) 1 0 (step4bSquareModes i)) =
      (fun i => step4bSquareModes (step4bSquarePerm i)) :=
    funext step4b_square_modes_permuted
  rw [he, step4b_chart_real_metric_reindex step4bSquarePerm step4bSquareModes beta _ _ _ (by norm_num)] at H
  exact H

theorem step4b_hex_fixed_support_metric_invariant (x : ℝ) (hx : 0 < x)
    (hs : 3*x^2 = 4) (beta : ℝ) (u v : V4) :
    let p := step4bHexChartPoint x
    let T := fderiv ℝ (step4bModularChart 0 (-1) 1 1) p
    step4bChartRealMetric step4bHexModes beta p (T u) (T v) =
      step4bChartRealMetric step4bHexModes beta p u v := by
  dsimp only
  have H := step4b_modular_real_metric_covariant 0 (-1) 1 1 (by norm_num)
    step4bHexModes beta (step4bHexChartPoint x) u v hx
  dsimp only at H
  rw [step4b_hex_chart_fixed x hx hs] at H
  have he : (fun i => step4bModularMode 0 (-1) 1 1 (step4bHexModes i)) =
      (fun i => step4bHexModes (step4bHexPerm i)) :=
    funext step4b_hex_modes_permuted
  rw [he, step4b_chart_real_metric_reindex step4bHexPerm step4bHexModes beta _ _ _ hx] at H
  exact H

theorem step4b_square_fixed_support_positive (beta : ℝ) (hb : 0 < beta) (u : V4)
    (hu : u ≠ 0) :
    0 < step4bChartRealMetric step4bSquareModes beta ((0,0),(1,0)) u u :=
  step4b_chart_real_metric_positive step4bSquareModes 0 1 2 5
    (by decide) (by decide) (by decide) (by decide) beta hb _ u (by norm_num) hu

theorem step4b_hex_fixed_support_positive (x : ℝ) (hx : 0 < x)
    (beta : ℝ) (hb : 0 < beta) (u : V4) (hu : u ≠ 0) :
    0 < step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x) u u :=
  step4b_chart_real_metric_positive step4bHexModes 0 1 3 2
    (by decide) (by decide) (by decide) (by decide) beta hb _ u hx hu

end MicroMacro

#print axioms MicroMacro.step4bSquareModes
#print axioms MicroMacro.step4bHexModes
#print axioms MicroMacro.step4bSquarePerm
#print axioms MicroMacro.step4bHexPerm
#print axioms MicroMacro.step4b_square_modes_permuted
#print axioms MicroMacro.step4b_hex_modes_permuted
#print axioms MicroMacro.step4b_chart_probability_reindex
#print axioms MicroMacro.step4b_chart_real_metric_reindex
#print axioms MicroMacro.step4b_square_fixed_support_metric_invariant
#print axioms MicroMacro.step4b_hex_fixed_support_metric_invariant
#print axioms MicroMacro.step4b_square_fixed_support_positive
#print axioms MicroMacro.step4b_hex_fixed_support_positive
