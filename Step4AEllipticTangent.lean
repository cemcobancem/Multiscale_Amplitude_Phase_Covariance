import Step4AModularCovariance
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Identify the actual modular chart derivative at elliptic fixed points.
The chart uses Q = H^{-1}; the earlier hexagonal representation uses
the first two independent entries of H, so the tangent coordinates
must be conjugated, not simply identified. -/
namespace MicroMacro
local notation "V4" => ((ℝ × ℝ) × (ℝ × ℝ))

theorem step4b_modular_mode_left_inverse (a b c d : ℤ)
    (hd : a*d-b*c = 1) (n : ℤ × ℤ) :
    step4bModularMode d (-b) (-c) a (step4bModularMode a b c d n) = n := by
  apply Prod.ext
  · change a*(d*n.1-c*n.2)-(-c)*(-b*n.1+a*n.2) = n.1
    calc
      _ = (a*d-b*c)*n.1 := by ring
      _ = _ := by rw [hd, one_mul]
  · change -(-b)*(d*n.1-c*n.2)+d*(-b*n.1+a*n.2) = n.2
    calc
      _ = (a*d-b*c)*n.2 := by ring
      _ = _ := by rw [hd, one_mul]

theorem step4b_modular_mode_bijective (a b c d : ℤ)
    (hd : a*d-b*c = 1) :
    Function.Bijective (step4bModularMode a b c d) := by
  have hdi : d*a-(-b)*(-c) = 1 := by linarith only [hd, show d*a-(-b)*(-c) = a*d-b*c by ring]
  constructor
  · intro m n hmn
    calc
      m = step4bModularMode d (-b) (-c) a (step4bModularMode a b c d m) :=
        (step4b_modular_mode_left_inverse a b c d hd m).symm
      _ = step4bModularMode d (-b) (-c) a (step4bModularMode a b c d n) :=
        congrArg (step4bModularMode d (-b) (-c) a) hmn
      _ = n := step4b_modular_mode_left_inverse a b c d hd n
  · intro n
    exact ⟨step4bModularMode d (-b) (-c) a n,
      by simpa only [neg_neg] using step4b_modular_mode_left_inverse d (-b) (-c) a hdi n⟩

theorem step4b_modular_chart_direction (a b c d : ℤ) (p u : V4)
    (hx : 0 < p.2.1) :
    let E := step4bModularEntries (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
      u.2.1 u.2.2 (step4bShapeLowerJet p.2.1 p.2.2 u.2.1 u.2.2)
    fderiv ℝ (step4bModularChart a b c d) p u =
      (((a : ℝ)*u.1.1+(b : ℝ)*u.1.2,(c : ℝ)*u.1.1+(d : ℝ)*u.1.2),
        (E.1,E.2.1)) := by
  dsimp only
  have hA : HasDerivAt (fun t : ℝ => p.1.1+t*u.1.1) u.1.1 0 := by
    simpa [add_comm,mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul u.1.1).add_const p.1.1
  have hB : HasDerivAt (fun t : ℝ => p.1.2+t*u.1.2) u.1.2 0 := by
    simpa [add_comm,mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul u.1.2).add_const p.1.2
  have hX : HasDerivAt (fun t : ℝ => p.2.1+t*u.2.1) u.2.1 0 := by
    simpa [add_comm,mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul u.2.1).add_const p.2.1
  have hY : HasDerivAt (fun t : ℝ => p.2.2+t*u.2.2) u.2.2 0 := by
    simpa [add_comm,mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul u.2.2).add_const p.2.2
  have hL : HasDerivAt
      (fun t : ℝ => step4bShapeLower (p.2.1+t*u.2.1) (p.2.2+t*u.2.2))
      (step4bShapeLowerJet p.2.1 p.2.2 u.2.1 u.2.2) 0 := by
    simpa only [mul_comm] using step4b_shape_lower_derivative p.2.1 p.2.2 u.2.1 u.2.2 hx
  have h1 := (hA.const_mul (a : ℝ)).add (hB.const_mul (b : ℝ))
  have h2 := (hA.const_mul (c : ℝ)).add (hB.const_mul (d : ℝ))
  have h3 := ((hX.const_mul ((a : ℝ)^2)).add
    (hY.const_mul (2*(a : ℝ)*(b : ℝ)))).add (hL.const_mul ((b : ℝ)^2))
  have h4 := ((hX.const_mul ((a : ℝ)*(c : ℝ))).add
    (hY.const_mul ((a : ℝ)*(d : ℝ)+(b : ℝ)*(c : ℝ)))).add
      (hL.const_mul ((b : ℝ)*(d : ℝ)))
  have H := chart_line_derivative (step4bModularChart a b c d) p u
    (step4b_modular_chart_differentiable a b c d p hx)
  exact H.unique ((h1.prodMk h2).prodMk (h3.prodMk h4))

theorem step4b_square_chart_fixed :
    step4bModularChart 0 (-1) 1 0 (((0,0),(1,0)) : V4) = ((0,0),(1,0)) := by
  norm_num [step4bModularChart,step4bModularEntries,step4bShapeLower]

theorem step4b_square_chart_direction (u : V4) :
    fderiv ℝ (step4bModularChart 0 (-1) 1 0) (((0,0),(1,0)) : V4) u =
      ((-u.1.2,u.1.1),(-u.2.1,-u.2.2)) := by
  rw [step4b_modular_chart_direction 0 (-1) 1 0 _ u (by norm_num)]
  norm_num [step4bModularEntries,step4bShapeLowerJet] <;> ring

noncomputable def step4bHexChartPoint (x : ℝ) : V4 := ((0,0),(x,-x/2))

theorem step4b_hex_chart_lower (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4) :
    step4bShapeLower x (-x/2) = x := by
  unfold step4bShapeLower
  apply (div_eq_iff (ne_of_gt hx)).2
  nlinarith only [hs]

theorem step4b_hex_chart_jet (x r s : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4) :
    step4bShapeLowerJet x (-x/2) r s = -r-s := by
  have h : 1+(-x/2)^2 = x^2 := by nlinarith only [hs]
  unfold step4bShapeLowerJet
  rw [h]
  field_simp [ne_of_gt hx] <;> ring

theorem step4b_hex_chart_fixed (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4) :
    step4bModularChart 0 (-1) 1 1 (step4bHexChartPoint x) = step4bHexChartPoint x := by
  unfold step4bModularChart step4bHexChartPoint
  dsimp only
  rw [step4b_hex_chart_lower x hx hs]
  apply Prod.ext
  · norm_num
  · apply Prod.ext <;> norm_num [step4bModularEntries] <;> ring

theorem step4b_hex_chart_point_exists : ∃ x : ℝ, 0 < x ∧ 3*x^2 = 4 := by
  refine ⟨Real.sqrt (4/3), Real.sqrt_pos.2 (by norm_num), ?_⟩
  rw [Real.sq_sqrt (by norm_num : 0 ≤ (4/3 : ℝ))]
  norm_num

theorem step4b_hex_chart_direction (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4) (u : V4) :
    fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) u =
      ((-u.1.2,u.1.1+u.1.2),(-u.2.1-u.2.2,u.2.1)) := by
  rw [step4b_modular_chart_direction 0 (-1) 1 1 _ u hx]
  dsimp [step4bHexChartPoint]
  rw [step4b_hex_chart_jet x u.2.1 u.2.2 hx hs]
  apply Prod.ext
  · apply Prod.ext <;> norm_num <;> ring
  · apply Prod.ext <;> norm_num [step4bModularEntries] <;> ring

theorem step4b_hex_chart_intertwines (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4) (u : V4) :
    let v := fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) u
    (v.1.1,v.1.2,-v.2.1-v.2.2,-v.2.2) =
      step4bHexAction (u.1.1,u.1.2,-u.2.1-u.2.2,-u.2.2) := by
  dsimp only
  rw [step4b_hex_chart_direction x hx hs u]
  unfold step4bHexAction
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring

theorem step4b_hex_chart_no_real_eigenvector (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4)
    (u : V4) (r : ℝ)
    (hu : fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) u = r • u) :
    u = 0 := by
  have H := step4b_hex_chart_intertwines x hx hs u
  dsimp only at H
  rw [hu] at H
  have he : step4bHexAction (u.1.1,u.1.2,-u.2.1-u.2.2,-u.2.2) =
      r • (u.1.1,u.1.2,-u.2.1-u.2.2,-u.2.2) := by
    rw [← H]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · change -(r*u.2.1)-r*u.2.2 = r*(-u.2.1-u.2.2)
          ring
        · change -(r*u.2.2) = r*(-u.2.2)
          ring
  have hz := step4b_hex_no_real_eigenvector _ r he
  have h1 := congrArg (fun v : ℝ × ℝ × ℝ × ℝ => v.1) hz
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ × ℝ => v.2.1) hz
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1) hz
  have h4 := congrArg (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.2) hz
  change u.1.1 = 0 at h1
  change u.1.2 = 0 at h2
  change -u.2.1-u.2.2 = 0 at h3
  change -u.2.2 = 0 at h4
  apply Prod.ext
  · exact Prod.ext h1 h2
  · apply Prod.ext
    · change u.2.1 = 0
      linarith only [h3,h4]
    · change u.2.2 = 0
      linarith only [h4]

end MicroMacro

#print axioms MicroMacro.step4b_modular_mode_left_inverse
#print axioms MicroMacro.step4b_modular_mode_bijective
#print axioms MicroMacro.step4b_modular_chart_direction
#print axioms MicroMacro.step4b_square_chart_fixed
#print axioms MicroMacro.step4b_square_chart_direction
#print axioms MicroMacro.step4bHexChartPoint
#print axioms MicroMacro.step4b_hex_chart_lower
#print axioms MicroMacro.step4b_hex_chart_jet
#print axioms MicroMacro.step4b_hex_chart_fixed
#print axioms MicroMacro.step4b_hex_chart_point_exists
#print axioms MicroMacro.step4b_hex_chart_direction
#print axioms MicroMacro.step4b_hex_chart_intertwines
#print axioms MicroMacro.step4b_hex_chart_no_real_eigenvector
