import Step4AActualObstruction

/-! Draft quantitative obstruction algebra. Not part of the certified
inventory. The operator-norm bridge remains a separate obligation. -/
namespace MicroMacro
open scoped Matrix BigOperators
local notation "E4" => (Fin 4 → ℝ)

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
  rw [step4b_hex_quantitative_diagonal]
  have hA := mul_nonneg ha hp
  have hB := mul_nonneg hb hq
  rw [← show |(2 : ℝ)| = 2 by norm_num, ← abs_mul, H]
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

end MicroMacro

#print axioms MicroMacro.step4b_hex_quantitative_diagonal
#print axioms MicroMacro.step4b_hex_quantitative_correlation
#print axioms MicroMacro.step4b_hex_quantitative_angle
#print axioms MicroMacro.step4b_hex_gap_squared_scalar
