import Step4AProjectiveState

/-! Determinant-one positive inverse-shape chart and its first jets.
The affine exponent curves realize the intended first-order scores;
the nonlinear multiparameter Hilbert lift is a separate target. -/
namespace MicroMacro

noncomputable def step4bShapeLower (x y : ℝ) : ℝ := (1+y^2)/x

noncomputable def step4bShapeLowerJet (x y r s : ℝ) : ℝ :=
  (2*y*s*x-(1+y^2)*r)/x^2

theorem step4b_shape_det_one (x y : ℝ) (hx : 0 < x) :
    x * step4bShapeLower x y - y^2 = 1 := by
  unfold step4bShapeLower
  field_simp [ne_of_gt hx] <;> ring

theorem step4b_shape_positive (x y u v : ℝ) (hx : 0 < x)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < x*u^2 + 2*y*u*v + step4bShapeLower x y*v^2 := by
  have he : x*(x*u^2+2*y*u*v+step4bShapeLower x y*v^2) =
      (x*u+y*v)^2+v^2 := by
    unfold step4bShapeLower
    field_simp [ne_of_gt hx] <;> ring
  have hpos : 0 < (x*u+y*v)^2+v^2 := by
    by_cases hv : v = 0
    · have hu : u ≠ 0 := hne.resolve_right (fun hn => hn hv)
      rw [hv]
      simpa using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hx) hu)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  by_contra h
  have hn := mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt h)
  linarith only [he,hpos,hn]

theorem step4b_shape_lower_derivative (x y r s : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => step4bShapeLower (x+r*t) (y+s*t))
      (step4bShapeLowerJet x y r s) 0 := by
  have hX : HasDerivAt (fun t : ℝ => x+r*t) r 0 := by
    simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul r).add_const x
  have hY : HasDerivAt (fun t : ℝ => y+s*t) s 0 := by
    simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul s).add_const y
  have hN := (hY.pow 2).const_add (1 : ℝ)
  have hd := hN.div hX (by simpa using ne_of_gt hx)
  convert hd using 1 <;> simp [step4bShapeLower, step4bShapeLowerJet] <;> ring

noncomputable def step4bInverseShapeQuadratic (x y : ℝ) (n : ℤ × ℤ) : ℝ :=
  step4bShapeScore x y (step4bShapeLower x y) n

theorem step4b_shape_quadratic_derivative (x y r s : ℝ) (hx : 0 < x)
    (n : ℤ × ℤ) :
    HasDerivAt (fun t : ℝ => step4bInverseShapeQuadratic (x+r*t) (y+s*t) n)
      (step4bShapeScore r s (step4bShapeLowerJet x y r s) n) 0 := by
  have hX : HasDerivAt (fun t : ℝ => x+r*t) r 0 := by
    simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul r).add_const x
  have hY : HasDerivAt (fun t : ℝ => y+s*t) s 0 := by
    simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul s).add_const y
  have hL := step4b_shape_lower_derivative x y r s hx
  have hd := ((hX.mul_const ((n.1 : ℝ)^2)).add
    (((hY.const_mul (2 : ℝ)).mul_const (n.1 : ℝ)).mul_const (n.2 : ℝ))).add
      (hL.mul_const ((n.2 : ℝ)^2))
  convert hd using 1 <;> simp [step4bInverseShapeQuadratic, step4bShapeScore] <;> ring

theorem step4b_lattice_hilbert_direction_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (z theta : ι → ℝ) (a b c d e t : ℝ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) :
    0 < (projectiveTensor
      (step4bTiltHilbert z (fun i => step4bShapeScore c d e (n i))
        theta (fun i => step4bPhaseScore a b (n i))) t 1 1).re := by
  apply step4b_tilt_projective_metric_strict
  by_contra h
  have hall : ∀ i j, step4bShapeScore c d e (n i) = step4bShapeScore c d e (n j) ∧
      step4bPhaseScore a b (n i) = step4bPhaseScore a b (n j) := by
    intro i j
    constructor
    · by_contra hn
      exact h ⟨i,j,Or.inl hn⟩
    · by_contra hn
      exact h ⟨i,j,Or.inr hn⟩
  obtain ⟨hc,ha⟩ := hall i1 i0
  obtain ⟨he,hb⟩ := hall i2 i0
  obtain ⟨hd,_⟩ := hall i3 i0
  norm_num [h0,h1,h2,h3,step4bShapeScore,step4bPhaseScore] at hc ha he hb hd
  have hd0 : d = 0 := by linarith only [hc,he,hd]
  exact hne.elim (fun hn => hn ha) (fun hn =>
    hn.elim (fun hn => hn hb) (fun hn =>
      hn.elim (fun hn => hn hc) (fun hn => hn.elim (fun hn => hn hd0) (fun hn => hn he))))

theorem step4b_shape_hilbert_four_direction_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (x y beta a b r s : ℝ) (hbeta : 0 < beta) (theta : ι → ℝ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) :
    0 < (projectiveTensor (step4bTiltHilbert
      (fun i => -beta*step4bInverseShapeQuadratic x y (n i))
      (fun i => step4bShapeScore (-(beta*r/2)) (-(beta*s/2))
        (-(beta*step4bShapeLowerJet x y r s/2)) (n i))
      theta (fun i => step4bPhaseScore a b (n i))) 0 1 1).re := by
  apply step4b_lattice_hilbert_direction_strict n i0 i1 i2 i3 h0 h1 h2 h3
  rcases hne with ha | hb | hr | hs
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (ne_of_gt hbeta) hr) (by norm_num)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (ne_of_gt hbeta) hs) (by norm_num))))))

end MicroMacro

#print axioms MicroMacro.step4bShapeLower
#print axioms MicroMacro.step4bShapeLowerJet
#print axioms MicroMacro.step4b_shape_det_one
#print axioms MicroMacro.step4b_shape_positive
#print axioms MicroMacro.step4b_shape_lower_derivative
#print axioms MicroMacro.step4bInverseShapeQuadratic
#print axioms MicroMacro.step4b_shape_quadratic_derivative
#print axioms MicroMacro.step4b_lattice_hilbert_direction_strict
#print axioms MicroMacro.step4b_shape_hilbert_four_direction_strict
