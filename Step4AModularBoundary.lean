import Step4ATorus

/-! Option B boundary algebra: explicit modular fixed-point tangent
representations. Shape coordinates are entries of symmetric variations,
not extra physical time coordinates. The full state-space and invariant
Lorentzian-form theorem remain separate obligations. -/
namespace MicroMacro
open scoped Matrix
local notation "V4" => (ℝ × ℝ × ℝ × ℝ)
local notation "M2" => (Matrix (Fin 2) (Fin 2) ℝ)
local notation "S2" => (!![0, -1; 1, 0] : M2)
local notation "A2" => (!![0, -1; 1, 1] : M2)
local notation "Ai2" => (!![1, 1; -1, 0] : M2)

theorem step4b_square_modular_det : Matrix.det S2 = 1 := by
  norm_num [Matrix.det_fin_two]

theorem step4b_hex_modular_det : Matrix.det A2 = 1 := by
  norm_num [Matrix.det_fin_two]

theorem step4b_hex_inverse_matrix : A2 * Ai2 = (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem step4b_square_fixed_metric :
    (Matrix.transpose S2) * (1 : M2) * S2 = (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.transpose_apply]

theorem step4b_hex_fixed_metric (c : ℝ) :
    (Matrix.transpose A2) * (!![2*c, c; c, 2*c] : M2) * A2 =
      (!![2*c, c; c, 2*c] : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem step4b_square_shape_action (a b : ℝ) :
    S2 * (!![a, b; b, -a] : M2) * (Matrix.transpose S2) =
      (!![-a, -b; -b, a] : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem step4b_hex_shape_action (a b : ℝ) :
    (Matrix.transpose Ai2) * (!![a, b; b, b-a] : M2) * Ai2 =
      (!![-b, a-b; a-b, a] : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

def step4bSquareAction (v : V4) : V4 :=
  (-v.2.1, v.1, -v.2.2.1, -v.2.2.2)

def step4bHexAction (v : V4) : V4 :=
  (-v.2.1, v.1 + v.2.1, -v.2.2.2, v.2.2.1 - v.2.2.2)

theorem step4b_square_orbit_sum_zero (v : V4) :
    v + step4bSquareAction v +
      step4bSquareAction (step4bSquareAction v) +
      step4bSquareAction (step4bSquareAction (step4bSquareAction v)) = 0 := by
  rcases v with ⟨a,b,c,d⟩
  apply Prod.ext
  · change a + -b + -a + -(-b) = 0
    ring
  · apply Prod.ext
    · change b + a + -b + -a = 0
      ring
    · apply Prod.ext
      · change c + -c + -(-c) + -(-(-c)) = 0
        ring
      · change d + -d + -(-d) + -(-(-d)) = 0
        ring

theorem step4b_square_invariant_covector_zero
    (u : V4 →ₗ[ℝ] ℝ) (hu : ∀ v, u (step4bSquareAction v) = u v) :
    ∀ v, u v = 0 := by
  intro v
  have H := congrArg (fun w : V4 => u w) (step4b_square_orbit_sum_zero v)
  simp only [map_add, map_zero, hu] at H
  linarith only [H]

theorem step4b_square_invariant_rank_one_unchanged
    (h : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ)
    (u : V4 →ₗ[ℝ] ℝ) (lam : ℝ)
    (hu : ∀ v, u (step4bSquareAction v) = u v) (v w : V4) :
    step4aRankOne h u lam v w = h v w := by
  simp [step4aRankOne, step4b_square_invariant_covector_zero u hu]

theorem step4b_hex_no_real_eigenvector (v : V4) (r : ℝ)
    (hv : step4bHexAction v = r • v) : v = 0 := by
  rcases v with ⟨a,b,c,d⟩
  have h1 := congrArg (fun w : V4 => w.1) hv
  have h2 := congrArg (fun w : V4 => w.2.1) hv
  have h3 := congrArg (fun w : V4 => w.2.2.1) hv
  have h4 := congrArg (fun w : V4 => w.2.2.2) hv
  change -b = r*a at h1
  change a+b = r*b at h2
  change -d = r*c at h3
  change c-d = r*d at h4
  have hp : 0 < r^2-r+1 := by nlinarith [sq_nonneg (r-1/2)]
  have hq : 0 < r^2+r+1 := by nlinarith [sq_nonneg (r+1/2)]
  have ha : (r^2-r+1)*a = 0 := by
    linear_combination h2 + (1-r)*h1
  have hc : (r^2+r+1)*c = 0 := by
    linear_combination h4 - (1+r)*h3
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left (ne_of_gt hp)
  have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_left (ne_of_gt hq)
  have hb0 : b = 0 := by rw [ha0, mul_zero] at h1; linarith only [h1]
  have hd0 : d = 0 := by rw [hc0, mul_zero] at h3; linarith only [h3]
  simp [ha0,hb0,hc0,hd0]

end MicroMacro

#print axioms MicroMacro.step4b_square_modular_det
#print axioms MicroMacro.step4b_hex_modular_det
#print axioms MicroMacro.step4b_hex_inverse_matrix
#print axioms MicroMacro.step4b_square_fixed_metric
#print axioms MicroMacro.step4b_hex_fixed_metric
#print axioms MicroMacro.step4b_square_shape_action
#print axioms MicroMacro.step4b_hex_shape_action
#print axioms MicroMacro.step4bSquareAction
#print axioms MicroMacro.step4bHexAction
#print axioms MicroMacro.step4b_square_orbit_sum_zero
#print axioms MicroMacro.step4b_square_invariant_covector_zero
#print axioms MicroMacro.step4b_square_invariant_rank_one_unchanged
#print axioms MicroMacro.step4b_hex_no_real_eigenvector
