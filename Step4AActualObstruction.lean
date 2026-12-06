import Step4AEllipticTangent

/-! Pointwise obstructions on the actual nonlinear state parameter chart.
The hexagonal coordinate representation is the direct-shape tangent
basis transported to the inverse-shape chart. The statements require
invariance under the actual chart derivative, not an assumed action.
They do not identify this parameter chart with physical spacetime. -/
namespace MicroMacro
open scoped Matrix BigOperators
local notation "V4" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "E4" => (Fin 4 → ℝ)
local notation "M4" => (Matrix (Fin 4) (Fin 4) ℝ)
local notation "SqD" => (fderiv ℝ (step4bModularChart 0 (-1) 1 0) (((0,0),(1,0)) : V4))

theorem step4b_square_chart_orbit_sum_zero (v : V4) :
    v + SqD v + SqD (SqD v) + SqD (SqD (SqD v)) = 0 := by
  simp only [step4b_square_chart_direction]
  apply Prod.ext
  · apply Prod.ext
    · change v.1.1 + -v.1.2 + -v.1.1 + -(-v.1.2) = 0
      ring
    · change v.1.2 + v.1.1 + -v.1.2 + -v.1.1 = 0
      ring
  · apply Prod.ext
    · change v.2.1 + -v.2.1 + -(-v.2.1) + -(-(-v.2.1)) = 0
      ring
    · change v.2.2 + -v.2.2 + -(-v.2.2) + -(-(-v.2.2)) = 0
      ring

theorem step4b_square_chart_clock_zero (c : V4 →ₗ[ℝ] ℝ)
    (hc : ∀ v, c (SqD v) = c v) (v : V4) : c v = 0 := by
  have H := congrArg (fun w : V4 => c w) (step4b_square_chart_orbit_sum_zero v)
  simp only [map_add, map_zero, hc] at H
  linarith only [H]

theorem step4b_square_chart_quantum_rank_one_unchanged {ι : Type*} [Fintype ι]
    (n : ι → ℤ × ℤ) (beta lam : ℝ) (c : V4 →ₗ[ℝ] ℝ)
    (hc : ∀ v, c (SqD v) = c v) (v w : V4) :
    step4aRankOne (step4bChartRealMetric n beta ((0,0),(1,0))) c lam v w =
      step4bChartRealMetric n beta ((0,0),(1,0)) v w := by
  exact step4a_rank_one_unchanged_on_kernel _ c lam v w
    (step4b_square_chart_clock_zero c hc v)

theorem step4b_square_chart_quantum_clock_obstruction {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (beta lam : ℝ) (hbeta : 0 < beta) (c : V4 →ₗ[ℝ] ℝ)
    (hc : ∀ v, c (SqD v) = c v) (v : V4) (hv : v ≠ 0) :
    0 < step4aRankOne (step4bChartRealMetric n beta ((0,0),(1,0))) c lam v v := by
  rw [step4b_square_chart_quantum_rank_one_unchanged n beta lam c hc v v]
  exact step4b_chart_real_metric_positive n i0 i1 i2 i3 h0 h1 h2 h3
    beta hbeta ((0,0),(1,0)) v (by norm_num) hv

def step4bHexTangentLift : E4 →ₗ[ℝ] V4 where
  toFun v := ((v 0,v 1),(v 3-v 2,-v 3))
  map_add' v w := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change v 3+w 3-(v 2+w 2) = (v 3-v 2)+(w 3-w 2)
        ring
      · change -(v 3+w 3) = -v 3 + -w 3
        ring
  map_smul' r v := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change r*v 3-r*v 2 = r*(v 3-v 2)
        ring
      · change -(r*v 3) = r*(-v 3)
        ring

theorem step4b_hex_tangent_lift_surjective : Function.Surjective step4bHexTangentLift := by
  intro u
  refine ⟨![u.1.1,u.1.2,-u.2.1-u.2.2,-u.2.2], ?_⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change -u.2.2-(-u.2.1-u.2.2) = u.2.1
      ring
    · change -(-u.2.2) = u.2.2
      ring

theorem step4b_hex_tangent_lift_injective : Function.Injective step4bHexTangentLift := by
  intro v w h
  have h0 := congrArg (fun u : V4 => u.1.1) h
  have h1 := congrArg (fun u : V4 => u.1.2) h
  have h2 := congrArg (fun u : V4 => u.2.1) h
  have h3 := congrArg (fun u : V4 => u.2.2) h
  change v 0 = w 0 at h0
  change v 1 = w 1 at h1
  change v 3-v 2 = w 3-w 2 at h2
  change -v 3 = -w 3 at h3
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · change v 2 = w 2
    linarith only [h2,h3]
  · change v 3 = w 3
    linarith only [h3]

theorem step4b_hex_tangent_lift_intertwines (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4)
    (v : E4) :
    fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)
      (step4bHexTangentLift v) =
        step4bHexTangentLift (step4bHexMatrix.mulVec v) := by
  rw [step4b_hex_chart_direction x hx hs]
  have h0 : (step4bHexMatrix.mulVec v) 0 = -v 1 := by
    simp [step4bHexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : (step4bHexMatrix.mulVec v) 1 = v 0+v 1 := by
    simp [step4bHexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h2 : (step4bHexMatrix.mulVec v) 2 = -v 3 := by
    simp [step4bHexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h3 : (step4bHexMatrix.mulVec v) 3 = v 2-v 3 := by
    simp [step4bHexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]
  change ((-v 1,v 0+v 1),(-(v 3-v 2)-(-v 3),v 3-v 2)) =
    (((step4bHexMatrix.mulVec v) 0,(step4bHexMatrix.mulVec v) 1),
      ((step4bHexMatrix.mulVec v) 3-(step4bHexMatrix.mulVec v) 2,
        -(step4bHexMatrix.mulVec v) 3))
  rw [h0,h1,h2,h3]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> ring

noncomputable def step4bHexChartForm (g : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ) : M4 :=
  fun i j => g (step4bHexTangentLift (Pi.single i 1)) (step4bHexTangentLift (Pi.single j 1))

theorem step4b_hex_chart_form_pair (g : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ) (v w : E4) :
    coordinateMetricPair (step4bHexChartForm g) v w =
      g (step4bHexTangentLift v) (step4bHexTangentLift w) := by
  classical
  have hv (z : E4) : (∑ i : Fin 4, z i • (Pi.single i (1 : ℝ) : E4)) = z := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hl (z : E4) : step4bHexTangentLift z =
      ∑ i : Fin 4, z i • step4bHexTangentLift (Pi.single i 1) := by
    calc
      step4bHexTangentLift z = step4bHexTangentLift (∑ i : Fin 4, z i • (Pi.single i (1 : ℝ) : E4)) :=
        congrArg (fun q : E4 => step4bHexTangentLift q) (hv z).symm
      _ = _ := by simp only [map_sum, map_smul]
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
          v i * (w j * g (step4bHexTangentLift (Pi.single i 1))
            (step4bHexTangentLift (Pi.single j 1))) := by
      unfold coordinateMetricPair step4bHexChartForm
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [hl v, hl w]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem step4b_hex_chart_form_invariant (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4)
    (g : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ)
    (hi : ∀ u v, g
      (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) u)
      (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) v) = g u v) :
    Matrix.transpose step4bHexMatrix * step4bHexChartForm g * step4bHexMatrix =
      step4bHexChartForm g := by
  ext i j
  rw [step4b_frame_congruence_entry]
  have hc (k : Fin 4) : (fun l => step4bHexMatrix l k) =
      step4bHexMatrix.mulVec (Pi.single k (1 : ℝ)) := by
    funext l
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  rw [hc i,hc j,step4b_hex_chart_form_pair,
    ← step4b_hex_tangent_lift_intertwines x hx hs,
    ← step4b_hex_tangent_lift_intertwines x hx hs, hi]
  rfl

theorem step4b_hex_chart_no_invariant_lorentz (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4)
    (g : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, g u v = g v u)
    (hi : ∀ u v, g
      (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) u)
      (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) v) = g u v) :
    ¬ hasLorentzSignature (step4bHexChartForm g) := by
  apply step4b_hex_invariant_no_lorentz
  · intro i j
    exact hsym _ _
  · exact step4b_hex_chart_form_invariant x hx hs g hi

end MicroMacro

#print axioms MicroMacro.step4b_square_chart_orbit_sum_zero
#print axioms MicroMacro.step4b_square_chart_clock_zero
#print axioms MicroMacro.step4b_square_chart_quantum_rank_one_unchanged
#print axioms MicroMacro.step4b_square_chart_quantum_clock_obstruction
#print axioms MicroMacro.step4bHexTangentLift
#print axioms MicroMacro.step4b_hex_tangent_lift_surjective
#print axioms MicroMacro.step4b_hex_tangent_lift_injective
#print axioms MicroMacro.step4b_hex_tangent_lift_intertwines
#print axioms MicroMacro.step4bHexChartForm
#print axioms MicroMacro.step4b_hex_chart_form_pair
#print axioms MicroMacro.step4b_hex_chart_form_invariant
#print axioms MicroMacro.step4b_hex_chart_no_invariant_lorentz
