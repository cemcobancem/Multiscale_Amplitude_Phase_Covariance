import Step4AStabilizerSupport

/-! Quantitative fixed-point obstruction. The reference form is the
actual quantum metric. The defect hypothesis is a squared bilinear
bound; it avoids committing to a library-specific operator norm.
The spectral theorem and norm equivalence are separate obligations. -/
namespace MicroMacro
open scoped Matrix BigOperators
local notation "E4" => (Fin 4 → ℝ)
local notation "V4" => ((ℝ × ℝ) × (ℝ × ℝ))

theorem step4b_hex_quantitative_diagonal (a b : ℝ) (v : E4) :
    coordinateMetricPair (step4bHexInvariantForm a b) v v =
      a*(v 0^2+v 0*v 1+v 1^2)+b*(v 2^2-v 2*v 3+v 3^2) := by
  simp [coordinateMetricPair, step4bHexInvariantForm, Fin.sum_univ_four] <;> ring

theorem step4b_hex_quantitative_correlation (a b : ℝ) (v : E4) :
    2*coordinateMetricPair (step4bHexInvariantForm a b) v (step4bHexMatrix.mulVec v) =
      a*(v 0^2+v 0*v 1+v 1^2)-b*(v 2^2-v 2*v 3+v 3^2) := by
  simp [coordinateMetricPair, step4bHexInvariantForm, step4bHexMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem step4b_hex_quantitative_angle (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (v : E4) :
    2*|coordinateMetricPair (step4bHexInvariantForm a b) v (step4bHexMatrix.mulVec v)| ≤
      coordinateMetricPair (step4bHexInvariantForm a b) v v := by
  have hp : 0 ≤ v 0^2+v 0*v 1+v 1^2 := by
    nlinarith only [sq_nonneg (v 0+v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hq : 0 ≤ v 2^2-v 2*v 3+v 3^2 := by
    nlinarith only [sq_nonneg (v 2-v 3), sq_nonneg (v 2), sq_nonneg (v 3)]
  have H := step4b_hex_quantitative_correlation a b v
  have hA := mul_nonneg ha hp
  have hB := mul_nonneg hb hq
  calc
    _ = |2*coordinateMetricPair (step4bHexInvariantForm a b) v
        (step4bHexMatrix.mulVec v)| := by rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    _ ≤ _ := by
      rw [H, step4b_hex_quantitative_diagonal]
      apply abs_le.mpr
      constructor <;> linarith only [hA,hB]

theorem step4b_hex_gap_squared_scalar (gap c r : ℝ)
    (hc : |c| ≤ 1/2) (hr : gap^2*(1-c^2) ≤ r^2) :
    3*gap^2 ≤ 4*r^2 := by
  have h1 : -(1/2 : ℝ) ≤ c := (abs_le.mp hc).1
  have h2 : c ≤ (1/2 : ℝ) := (abs_le.mp hc).2
  have h3 : 0 ≤ (1/2-c)*(1/2+c) := by
    apply mul_nonneg <;> linarith
  have h4 : 0 ≤ gap^2*((1/2-c)*(1/2+c)) := mul_nonneg (sq_nonneg gap) h3
  nlinarith only [h4, hr]

theorem step4b_hex_chart_invariant_angle (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4)
    (h : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, h u v = h v u)
    (hpos : ∀ u, u ≠ 0 → 0 < h u u)
    (hinv : ∀ u v, h
      (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) u)
      (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) v) = h u v)
    (u : V4) :
    2*|h u (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x) u)| ≤ h u u := by
  let G := step4bHexChartForm h
  have hS : ∀ i j, G i j = G j i := fun i j => hsym _ _
  have hI : Matrix.transpose step4bHexMatrix * G * step4bHexMatrix = G :=
    step4b_hex_chart_form_invariant x hx hs h hinv
  have hC := step4b_hex_form_classification G hS hI
  have hcoeff (i : Fin 4) : 0 < G i i := by
    change 0 < h (step4bHexTangentLift (Pi.single i 1)) (step4bHexTangentLift (Pi.single i 1))
    apply hpos
    intro hz
    have he : (Pi.single i (1 : ℝ) : E4) = 0 :=
      step4b_hex_tangent_lift_injective (by simpa only [map_zero] using hz :
        step4bHexTangentLift (Pi.single i 1) = step4bHexTangentLift 0)
    have hi := congrFun he i
    have hf : (Pi.single i (1 : ℝ) : E4) i = 1 := by simp
    rw [hf] at hi
    exact one_ne_zero hi
  obtain ⟨v, rfl⟩ := step4b_hex_tangent_lift_surjective u
  rw [step4b_hex_tangent_lift_intertwines x hx hs,
    ← step4b_hex_chart_form_pair h v (step4bHexMatrix.mulVec v),
    ← step4b_hex_chart_form_pair h v v]
  change 2*|coordinateMetricPair G v (step4bHexMatrix.mulVec v)| ≤ coordinateMetricPair G v v
  calc
    _ = 2*|coordinateMetricPair (step4bHexInvariantForm (G 0 0) (G 2 2))
        v (step4bHexMatrix.mulVec v)| := by
      exact congrArg (fun K => 2*|coordinateMetricPair K v (step4bHexMatrix.mulVec v)|) hC
    _ ≤ coordinateMetricPair (step4bHexInvariantForm (G 0 0) (G 2 2)) v v :=
      step4b_hex_quantitative_angle _ _ (le_of_lt (hcoeff 0)) (le_of_lt (hcoeff 2)) v
    _ = _ := (congrArg (fun K => coordinateMetricPair K v v) hC).symm

theorem step4b_hex_quantum_angle (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4)
    (beta : ℝ) (hb : 0 < beta) (u : V4) :
    let h := step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x)
    let D := fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)
    2*|h u (D u)| ≤ h u u := by
  dsimp only
  exact step4b_hex_chart_invariant_angle x hx hs _
    (step4b_chart_real_metric_symmetric step4bHexModes beta (step4bHexChartPoint x))
    (fun v hv => step4b_hex_fixed_support_positive x hx beta hb v hv)
    (fun v w => step4b_hex_fixed_support_metric_invariant x hx hs beta v w) u

theorem step4b_hex_chart_derivative_surjective (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4) :
    Function.Surjective (fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)) := by
  intro u
  refine ⟨((u.1.2+u.1.1,-u.1.1),(u.2.2,-u.2.1-u.2.2)), ?_⟩
  rw [step4b_hex_chart_direction x hx hs]
  apply Prod.ext
  · apply Prod.ext <;> dsimp <;> ring
  · apply Prod.ext <;> dsimp <;> ring

theorem step4b_gap_bilinear_defect_squared
    (h g : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ) (D : V4 → V4)
    (hsym : ∀ u v, h u v = h v u)
    (hinv : ∀ u v, h (D u) (D v) = h u v)
    (hsurj : Function.Surjective D)
    (t : V4) (a b r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hunit : h t t = 1)
    (hangle : 2*|h t (D t)| ≤ h t t)
    (heig : ∀ v, g t v = -a*h t v)
    (hgap : ∀ w, h t w = 0 → b*h w w ≤ g w w)
    (hdef : ∀ u v, (g (D u) (D v)-g u v)^2 ≤ r^2*h u u*h v v) :
    3*(a+b)^2 ≤ 4*r^2 := by
  let c := h t (D t)
  let w := D t - c • t
  have hc : |c| ≤ 1/2 := by
    change 2*|c| ≤ h t t at hangle
    rw [hunit] at hangle
    linarith only [hangle]
  have htw : h t w = 0 := by
    dsimp only [w]
    simp only [map_sub, map_smul, smul_eq_mul, hunit, mul_one]
    change c-c = 0
    ring
  have hww : h w w = 1-c^2 := by
    dsimp only [w]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hinv t t, hunit, hsym (D t) t]
    change 1-c*c-c*(c-c*1) = 1-c^2
    ring
  have hbound : 0 ≤ (1/2-c)*(1/2+c) := by
    have hl := (abs_le.mp hc).1
    have hu := (abs_le.mp hc).2
    apply mul_nonneg <;> linarith
  have hwpos : 0 < h w w := by
    nlinarith only [hww,hbound]
  obtain ⟨v,hv⟩ := hsurj w
  have hvv : h v v = h w w := by
    rw [← hinv v v, hv]
  have hdecomp : w+c • t = D t := sub_add_cancel _ _
  have hDw : h (D t) w = h w w := by
    rw [← hdecomp]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, htw, mul_zero, add_zero]
  have htv : h t v = h w w := by
    rw [← hinv t v, hv, hDw]
  have hgw : g t w = 0 := by rw [heig w, htw, mul_zero]
  have hgDw : g (D t) w = g w w := by
    rw [← hdecomp]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hgw, mul_zero, add_zero]
  have H := hdef t v
  rw [hv, hgDw, heig v, htv, hunit, hvv, mul_one] at H
  have hg := hgap w htw
  have hlow : (a+b)*h w w ≤ g w w-(-a*h w w) := by
    calc
      (a+b)*h w w = b*h w w-(-a*h w w) := by ring
      _ ≤ _ := sub_le_sub_right hg _
  have hlpos : 0 ≤ (a+b)*h w w := mul_nonneg (by linarith) (le_of_lt hwpos)
  have hsquare : ((a+b)*h w w)^2 ≤ (g w w-(-a*h w w))^2 := by
    have hp : 0 ≤ (g w w-(-a*h w w)-(a+b)*h w w) *
        (g w w-(-a*h w w)+(a+b)*h w w) := by
      apply mul_nonneg <;> linarith only [hlow,hlpos]
    nlinarith only [hp]
  have hh : ((a+b)^2*h w w)*h w w ≤ r^2*h w w := by
    calc
      _ = ((a+b)*h w w)^2 := by ring
      _ ≤ _ := le_trans hsquare H
  have hcancel : (a+b)^2*h w w ≤ r^2 := (mul_le_mul_right hwpos).mp hh
  rw [hww] at hcancel
  exact step4b_hex_gap_squared_scalar (a+b) c r hc hcancel

theorem step4b_hex_quantum_gap_defect_squared
    (x : ℝ) (hx : 0 < x) (hs : 3*x^2 = 4) (beta : ℝ) (hb : 0 < beta)
    (g : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ) (t : V4) (a b r : ℝ)
    (ha : 0 < a) (hb' : 0 < b)
    (hunit : step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x) t t = 1)
    (heig : ∀ v, g t v = -a*step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x) t v)
    (hgap : ∀ w, step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x) t w = 0 →
      b*step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x) w w ≤ g w w)
    (hdef : ∀ u v, let D := fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)
      let h := step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x)
      (g (D u) (D v)-g u v)^2 ≤ r^2*h u u*h v v) :
    3*(a+b)^2 ≤ 4*r^2 := by
  exact step4b_gap_bilinear_defect_squared _ g _
    (step4b_chart_real_metric_symmetric step4bHexModes beta (step4bHexChartPoint x))
    (step4b_hex_fixed_support_metric_invariant x hx hs beta)
    (step4b_hex_chart_derivative_surjective x hx hs) t a b r ha hb' hunit
    (step4b_hex_quantum_angle x hx hs beta hb t) heig hgap hdef

end MicroMacro

#print axioms MicroMacro.step4b_hex_quantitative_diagonal
#print axioms MicroMacro.step4b_hex_quantitative_correlation
#print axioms MicroMacro.step4b_hex_quantitative_angle
#print axioms MicroMacro.step4b_hex_gap_squared_scalar
#print axioms MicroMacro.step4b_hex_chart_invariant_angle
#print axioms MicroMacro.step4b_hex_quantum_angle
#print axioms MicroMacro.step4b_hex_chart_derivative_surjective
#print axioms MicroMacro.step4b_gap_bilinear_defect_squared
#print axioms MicroMacro.step4b_hex_quantum_gap_defect_squared
