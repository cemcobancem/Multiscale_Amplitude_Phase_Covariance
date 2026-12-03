import Step4AModularBoundary

/-! Complete invariant symmetric forms for the explicit hexagonal
phase/shape representation. The proof is algebraic at a fixed point;
the geometric identification with the variable-shape state space is owed. -/
namespace MicroMacro
open scoped Matrix BigOperators
set_option maxHeartbeats 8000000
local notation "M4" => (Matrix (Fin 4) (Fin 4) ℝ)
local notation "E4" => (Fin 4 → ℝ)
local notation "J4" => (!![1,1,0,0; 1,-1,0,0; 0,0,1,-1; 0,0,-1,-1] : M4)

def step4bHexMatrix : M4 :=
  !![0,-1,0,0; 1,1,0,0; 0,0,0,-1; 0,0,1,-1]

noncomputable def step4bHexInvariantForm (a b : ℝ) : M4 :=
  !![a,a/2,0,0; a/2,a,0,0; 0,0,b,-b/2; 0,0,-b/2,b]

theorem step4b_hex_matrix_action (v : E4) :
    ((step4bHexMatrix.mulVec v) 0, (step4bHexMatrix.mulVec v) 1,
      (step4bHexMatrix.mulVec v) 2, (step4bHexMatrix.mulVec v) 3) =
      step4bHexAction (v 0, v 1, v 2, v 3) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    step4bHexMatrix, step4bHexAction] <;> ring

theorem step4b_hex_form_symmetric (a b : ℝ) (i j : Fin 4) :
    step4bHexInvariantForm a b i j = step4bHexInvariantForm a b j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem step4b_hex_form_invariant (a b : ℝ) :
    Matrix.transpose step4bHexMatrix * step4bHexInvariantForm a b *
      step4bHexMatrix = step4bHexInvariantForm a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      step4bHexMatrix, step4bHexInvariantForm] <;> ring

theorem step4b_hex_form_classification (G : M4)
    (hsym : ∀ i j, G i j = G j i)
    (hinv : Matrix.transpose step4bHexMatrix * G * step4bHexMatrix = G) :
    G = step4bHexInvariantForm (G 0 0) (G 2 2) := by
  have h00 := congrFun (congrFun hinv (0 : Fin 4)) (0 : Fin 4)
  have h01 := congrFun (congrFun hinv (0 : Fin 4)) (1 : Fin 4)
  have h02 := congrFun (congrFun hinv (0 : Fin 4)) (2 : Fin 4)
  have h03 := congrFun (congrFun hinv (0 : Fin 4)) (3 : Fin 4)
  have h10 := congrFun (congrFun hinv (1 : Fin 4)) (0 : Fin 4)
  have h11 := congrFun (congrFun hinv (1 : Fin 4)) (1 : Fin 4)
  have h12 := congrFun (congrFun hinv (1 : Fin 4)) (2 : Fin 4)
  have h13 := congrFun (congrFun hinv (1 : Fin 4)) (3 : Fin 4)
  have h20 := congrFun (congrFun hinv (2 : Fin 4)) (0 : Fin 4)
  have h21 := congrFun (congrFun hinv (2 : Fin 4)) (1 : Fin 4)
  have h22 := congrFun (congrFun hinv (2 : Fin 4)) (2 : Fin 4)
  have h23 := congrFun (congrFun hinv (2 : Fin 4)) (3 : Fin 4)
  have h30 := congrFun (congrFun hinv (3 : Fin 4)) (0 : Fin 4)
  have h31 := congrFun (congrFun hinv (3 : Fin 4)) (1 : Fin 4)
  have h32 := congrFun (congrFun hinv (3 : Fin 4)) (2 : Fin 4)
  have h33 := congrFun (congrFun hinv (3 : Fin 4)) (3 : Fin 4)
  have s01 := hsym 0 1
  have s02 := hsym 0 2
  have s03 := hsym 0 3
  have s12 := hsym 1 2
  have s13 := hsym 1 3
  have s23 := hsym 2 3
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    step4bHexMatrix] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  ext i j
  fin_cases i <;> fin_cases j
  · change G 0 0 = G 0 0
    rfl
  · change G 0 1 = G 0 0 / 2
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 0 2 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 0 3 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 1 0 = G 0 0 / 2
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 1 1 = G 0 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 1 2 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 1 3 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 2 0 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 2 1 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 2 2 = G 2 2
    rfl
  · change G 2 3 = -(G 2 2) / 2
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 3 0 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 3 1 = 0
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 3 2 = -(G 2 2) / 2
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]
  · change G 3 3 = G 2 2
    linarith only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, s01, s02, s03, s12, s13, s23]

theorem step4b_hex_form_iff (G : M4) :
    ((∀ i j, G i j = G j i) ∧
      Matrix.transpose step4bHexMatrix * G * step4bHexMatrix = G) ↔
      ∃ a b : ℝ, G = step4bHexInvariantForm a b := by
  constructor
  · rintro ⟨hs,hi⟩
    exact ⟨G 0 0,G 2 2,step4b_hex_form_classification G hs hi⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨step4b_hex_form_symmetric a b,step4b_hex_form_invariant a b⟩

theorem step4b_hex_diagonalizer_square :
    J4 * J4 = Matrix.diagonal (fun _ : Fin 4 => (2 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_four]
  · change (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) = 2
    norm_num
  · change (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) = 0
    norm_num
  · change (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (0 : ℝ) * (1 : ℝ) + (0 : ℝ) * (-1 : ℝ) = 0
    norm_num
  · change (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (0 : ℝ) * (-1 : ℝ) + (0 : ℝ) * (-1 : ℝ) = 0
    norm_num
  · change (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) = 0
    norm_num
  · change (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) = 2
    norm_num
  · change (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (0 : ℝ) * (1 : ℝ) + (0 : ℝ) * (-1 : ℝ) = 0
    norm_num
  · change (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (0 : ℝ) * (-1 : ℝ) + (0 : ℝ) * (-1 : ℝ) = 0
    norm_num
  · change (0 : ℝ) * (1 : ℝ) + (0 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) = 0
    norm_num
  · change (0 : ℝ) * (1 : ℝ) + (0 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) = 0
    norm_num
  · change (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) = 2
    norm_num
  · change (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) = 0
    norm_num
  · change (0 : ℝ) * (1 : ℝ) + (0 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) = 0
    norm_num
  · change (0 : ℝ) * (1 : ℝ) + (0 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) = 0
    norm_num
  · change (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) = 0
    norm_num
  · change (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) = 2
    norm_num

theorem step4b_hex_form_diagonal_congruence (a b : ℝ) :
    Matrix.transpose J4 * step4bHexInvariantForm a b * J4 =
      Matrix.diagonal (![3*a,a,3*b,b] : E4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, step4bHexInvariantForm] <;> ring

theorem step4b_hex_form_determinant (a b : ℝ) :
    Matrix.det (step4bHexInvariantForm a b) = 9*a^2*b^2/16 := by
  have hj := congrArg (fun M : M4 => Matrix.det M) step4b_hex_diagonalizer_square
  change Matrix.det (J4 * J4) = Matrix.det (Matrix.diagonal (fun _ : Fin 4 => (2 : ℝ))) at hj
  rw [Matrix.det_mul, Matrix.det_diagonal] at hj
  norm_num [Fin.prod_univ_four] at hj
  have hd := congrArg (fun M : M4 => Matrix.det M)
    (step4b_hex_form_diagonal_congruence a b)
  change Matrix.det (Matrix.transpose J4 * step4bHexInvariantForm a b * J4) =
    Matrix.det (Matrix.diagonal (![3*a,a,3*b,b] : E4)) at hd
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
  have h0 : (![3*a,a,3*b,b] : E4) 0 = 3*a := rfl
  have h1 : (![3*a,a,3*b,b] : E4) 1 = a := rfl
  have h2 : (![3*a,a,3*b,b] : E4) 2 = 3*b := rfl
  have h3 : (![3*a,a,3*b,b] : E4) 3 = b := rfl
  simp only [Fin.prod_univ_four, h0, h1, h2, h3] at hd
  have hfactor :
      Matrix.det J4 * Matrix.det (step4bHexInvariantForm a b) * Matrix.det J4 =
        16 * Matrix.det (step4bHexInvariantForm a b) := by
    calc
      _ = (Matrix.det J4 * Matrix.det J4) *
          Matrix.det (step4bHexInvariantForm a b) := by ring
      _ = _ := by rw [hj]
  rw [hfactor] at hd
  nlinarith only [hd]

theorem step4b_hex_invariant_det_nonnegative (G : M4)
    (hs : ∀ i j, G i j = G j i)
    (hi : Matrix.transpose step4bHexMatrix * G * step4bHexMatrix = G) :
    0 ≤ Matrix.det G := by
  rw [step4b_hex_form_classification G hs hi, step4b_hex_form_determinant]
  positivity

theorem step4b_hex_form_degenerate_iff (a b : ℝ) :
    Matrix.det (step4bHexInvariantForm a b) = 0 ↔ a = 0 ∨ b = 0 := by
  rw [step4b_hex_form_determinant]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have ha : 0 < a^2 := sq_pos_of_ne_zero hn.1
    have hb : 0 < b^2 := sq_pos_of_ne_zero hn.2
    have hp : 0 < 9*a^2*b^2/16 := by positivity
    linarith only [h,hp]
  · rintro (rfl | rfl) <;> ring

theorem step4b_frame_congruence_entry (G E : M4) (i j : Fin 4) :
    (Matrix.transpose E * G * E) i j =
      coordinateMetricPair G (fun k => E k i) (fun k => E k j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordinateMetricPair,
    Fin.sum_univ_four]
  ring

theorem step4b_minkowski_det :
    Matrix.det (Matrix.of minkowskiMetric) = -1 := by
  have h : Matrix.of minkowskiMetric =
      Matrix.diagonal (![-1,1,1,1] : E4) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [minkowskiMetric, Matrix.diagonal_apply, Fin.ext_iff, Fin.val_natCast]
  rw [h, Matrix.det_diagonal]
  rw [Fin.prod_univ_four]
  change (-1 : ℝ) * 1 * 1 * 1 = -1
  norm_num

theorem step4b_lorentz_det_negative (G : M4) (hs : hasLorentzSignature G) :
    Matrix.det G < 0 := by
  obtain ⟨F,hF⟩ := hs
  let E : M4 := Matrix.of (fun i j => F (Pi.single j (1 : ℝ)) i)
  have hc : Matrix.transpose E * G * E = Matrix.of minkowskiMetric := by
    ext i j
    rw [step4b_frame_congruence_entry]
    change coordinateMetricPair G (F (Pi.single i 1)) (F (Pi.single j 1)) =
      minkowskiMetric i j
    rw [hF, chart_coordinate_pair_basis]
  have hd := congrArg (fun M : M4 => Matrix.det M) hc
  change Matrix.det (Matrix.transpose E * G * E) = Matrix.det (Matrix.of minkowskiMetric) at hd
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, step4b_minkowski_det] at hd
  by_contra hn
  have hG : 0 ≤ Matrix.det G := le_of_not_gt hn
  have hp : 0 ≤ Matrix.det E * Matrix.det G * Matrix.det E := by
    calc
      _ = (Matrix.det E)^2 * Matrix.det G := by ring
      _ ≥ 0 := mul_nonneg (sq_nonneg _) hG
  linarith only [hd,hp]

theorem step4b_hex_invariant_no_lorentz (G : M4)
    (hs : ∀ i j, G i j = G j i)
    (hi : Matrix.transpose step4bHexMatrix * G * step4bHexMatrix = G) :
    ¬ hasLorentzSignature G := by
  intro hl
  exact (not_lt_of_ge (step4b_hex_invariant_det_nonnegative G hs hi))
    (step4b_lorentz_det_negative G hl)

end MicroMacro

#print axioms MicroMacro.step4bHexMatrix
#print axioms MicroMacro.step4bHexInvariantForm
#print axioms MicroMacro.step4b_hex_matrix_action
#print axioms MicroMacro.step4b_hex_form_symmetric
#print axioms MicroMacro.step4b_hex_form_invariant
#print axioms MicroMacro.step4b_hex_form_classification
#print axioms MicroMacro.step4b_hex_form_iff
#print axioms MicroMacro.step4b_hex_diagonalizer_square
#print axioms MicroMacro.step4b_hex_form_diagonal_congruence
#print axioms MicroMacro.step4b_hex_form_determinant
#print axioms MicroMacro.step4b_hex_invariant_det_nonnegative
#print axioms MicroMacro.step4b_hex_form_degenerate_iff
#print axioms MicroMacro.step4b_frame_congruence_entry
#print axioms MicroMacro.step4b_minkowski_det
#print axioms MicroMacro.step4b_lorentz_det_negative
#print axioms MicroMacro.step4b_hex_invariant_no_lorentz
