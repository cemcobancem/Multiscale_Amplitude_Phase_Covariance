import Step4AAdapted

/-! Nonflat regression for the actual Step 4A variable metric.
Coordinates are dimensionless; curvature uses the Step 3D convention.
The benchmark is geometric, not a proposed dynamical solution. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "P1" => (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) : E4 →L[ℝ] ℝ)

noncomputable def step4aLapseSq (x : E4) : ℝ := 1 + x 1 ^ 2

theorem step4a_lapse_sq_positive (x : E4) : 0 < step4aLapseSq x := by
  unfold step4aLapseSq
  positivity

theorem step4a_variable_metric_eval (x : E4) (i j : Fin 4) :
    step4aVariableMetric x i j =
      if i = 0 ∧ j = 0 then -step4aLapseSq x else minkowskiMetric i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [step4aVariableMetric, step4aDiagonalMetric, step4aVariableStrength,
      step4aLapseSq, minkowskiMetric, Fin.ext_iff, Fin.val_natCast] <;> ring

theorem step4a_variable_inverse_eval (x : E4) (i j : Fin 4) :
    coordinateMetricInverse step4aVariableMetric x i j =
      if j = 0 then (if i = j then (-1 : ℝ) else 0) / step4aLapseSq x
      else minkowskiMetric i j := by
  have hw : step4aLapseSq x ≠ 0 := ne_of_gt (step4a_lapse_sq_positive x)
  have H := chart_constructed_inverse_at step4aVariableMetric x
    (step4a_diagonal_lorentz_signature _ (step4a_variable_supercritical x)) i j
  simp only [Fin.sum_univ_four, step4a_variable_metric_eval, minkowskiMetric] at H
  simp only [minkowskiMetric]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, Fin.val_natCast] at H ⊢ <;>
    first
    | exact H
    | exact H.resolve_right hw
    | exact H.resolve_left hw
    | exact (mul_eq_zero.mp H).resolve_right hw
    | exact (mul_eq_zero.mp H).resolve_left hw
    | (apply (eq_div_iff hw).2; nlinarith only [H])
    | (field_simp [hw]; nlinarith only [H])
    | linarith only [H]

theorem step4a_lapse_sq_hasFDerivAt (x : E4) :
    HasFDerivAt step4aLapseSq ((2 * x 1) • P1) x := by
  have hp : HasFDerivAt (fun y : E4 => y 1) P1 x := (P1).hasFDerivAt
  have H := (hasFDerivAt_const (1 : ℝ) x).add (hp.mul hp)
  convert H using 1
  · funext y
    simp [step4aLapseSq, pow_two]
  · ext a
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    <;> ring

theorem step4a_variable_metric_partial (x : E4) (k i j : Fin 4) :
    metricPartial step4aVariableMetric x k i j =
      if k = 1 ∧ i = 0 ∧ j = 0 then -2 * x 1 else 0 := by
  by_cases h : i = 0 ∧ j = 0
  · have hd : HasFDerivAt (fun y => step4aVariableMetric y i j)
        (-((2 * x 1) • P1)) x := by
      simpa only [step4a_variable_metric_eval, if_pos h] using
        (step4a_lapse_sq_hasFDerivAt x).neg
    unfold metricPartial
    rw [hd.fderiv]
    rcases h with ⟨hi,hj⟩
    subst i
    subst j
    fin_cases k <;> norm_num [ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.ext_iff, Fin.val_succ, Fin.val_natCast] <;> ring
  · have hd : HasFDerivAt (fun y => step4aVariableMetric y i j)
        (0 : E4 →L[ℝ] ℝ) x := by
      have hc : HasFDerivAt (fun _ : E4 => minkowskiMetric i j)
          (0 : E4 →L[ℝ] ℝ) x := hasFDerivAt_const (minkowskiMetric i j) x
      simpa only [step4a_variable_metric_eval, if_neg h] using hc
    unfold metricPartial
    rw [hd.fderiv]
    simp [h]

theorem step4a_variable_christoffel_eval (x : E4) (i j k : Fin 4) :
    metricChristoffel step4aVariableMetric (coordinateMetricInverse step4aVariableMetric) x i j k =
      if i = 0 ∧ j = 0 ∧ k = 1 then x 1
      else if ((i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) ∧ k = 0 then
        x 1 / step4aLapseSq x
      else 0 := by
  have hf := ne_of_gt (step4a_lapse_sq_positive x)
  simp only [metricChristoffel, christoffelFromJet, Fin.sum_univ_four,
    christoffelFirst, step4a_variable_inverse_eval, step4a_variable_metric_partial, minkowskiMetric]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.ext_iff, Fin.val_natCast] <;>
    field_simp [hf] <;> ring

theorem step4a_variable_christoffel_origin (i j k : Fin 4) :
    metricChristoffel step4aVariableMetric (coordinateMetricInverse step4aVariableMetric)
      (0 : E4) i j k = 0 := by
  rw [step4a_variable_christoffel_eval]
  simp [step4aLapseSq]

theorem step4a_variable_connection_partial_origin (a i j k : Fin 4) :
    curvatureConnectionPartial
      (metricChristoffel step4aVariableMetric (coordinateMetricInverse step4aVariableMetric))
      (0 : E4) a i j k =
      if a = 1 ∧ i = 0 ∧ j = 0 ∧ k = 1 then 1
      else if a = 1 ∧ ((i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) ∧ k = 0 then 1
      else 0 := by
  let x : E4 := 0
  have hp : HasFDerivAt (fun y : E4 => y 1) P1 x := (P1).hasFDerivAt
  have hw := step4a_lapse_sq_hasFDerivAt x
  have hinv : DifferentiableAt ℝ (fun y : E4 => (step4aLapseSq y)⁻¹) x :=
    hw.differentiableAt.fun_inv (ne_of_gt (step4a_lapse_sq_positive x))
  have hd := hp.fun_mul hinv.hasFDerivAt
  have hpos : fderiv ℝ (fun y : E4 => y 1 / step4aLapseSq y) x = P1 := by
    simp only [div_eq_mul_inv]
    rw [hd.fderiv]
    ext v
    simp [x, step4aLapseSq, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  unfold curvatureConnectionPartial
  simp_rw [step4a_variable_christoffel_eval]
  change fderiv ℝ (fun y : E4 => _) x (Pi.single a (1 : ℝ)) = _
  by_cases h1 : i = 0 ∧ j = 0 ∧ k = 1
  · simp only [if_pos h1]
    rw [hp.fderiv]
    fin_cases a <;> norm_num [h1, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_natCast]
  · by_cases h2 : ((i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) ∧ k = 0
    · simp only [if_neg h1, if_pos h2]
      rw [hpos]
      rcases h2 with ⟨hij, hk⟩
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
        subst i <;> subst j <;> subst k <;> fin_cases a <;>
        norm_num [Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_natCast]
    · simp only [if_neg h1, if_neg h2]
      have hz : fderiv ℝ (fun _ : E4 => (0 : ℝ)) x = 0 :=
        (hasFDerivAt_const (0 : ℝ) x).fderiv
      rw [hz]
      fin_cases a <;> simp [h1, h2]

theorem step4a_variable_riemann_nonzero :
    coordinateRiemann
      (metricChristoffel step4aVariableMetric (coordinateMetricInverse step4aVariableMetric))
      (0 : E4) 1 0 0 1 = 1 := by
  norm_num [coordinateRiemann, step4a_variable_connection_partial_origin,
    step4a_variable_christoffel_origin, Fin.ext_iff, Fin.val_succ, Fin.val_natCast]

theorem step4a_variable_ricci_origin (i j : Fin 4) :
    coordinateRicci
      (metricChristoffel step4aVariableMetric (coordinateMetricInverse step4aVariableMetric))
      (0 : E4) i j = if i = j then (if i = 0 then 1 else if i = 1 then -1 else 0) else 0 := by
  simp only [coordinateRicci, coordinateRiemann, Fin.sum_univ_four,
    step4a_variable_connection_partial_origin, step4a_variable_christoffel_origin,
    zero_mul, sub_self, add_zero]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, Fin.val_natCast]

theorem step4a_variable_scalar_origin :
    coordinateScalarCurvature (coordinateMetricInverse step4aVariableMetric (0 : E4))
      (metricChristoffel step4aVariableMetric (coordinateMetricInverse step4aVariableMetric))
      (0 : E4) = -2 := by
  simp only [coordinateScalarCurvature, Fin.sum_univ_four,
    step4a_variable_inverse_eval, step4a_variable_ricci_origin, step4aLapseSq, minkowskiMetric]
  norm_num [Fin.ext_iff, Fin.val_natCast]

theorem step4a_variable_einstein_origin (i j : Fin 4) :
    coordinateEinstein (step4aVariableMetric (0 : E4))
      (coordinateMetricInverse step4aVariableMetric (0 : E4))
      (metricChristoffel step4aVariableMetric (coordinateMetricInverse step4aVariableMetric))
      (0 : E4) i j = if i = j ∧ (i = 2 ∨ i = 3) then 1 else 0 := by
  simp only [coordinateEinstein, step4a_variable_ricci_origin,
    step4a_variable_scalar_origin, step4a_variable_metric_eval, step4aLapseSq, minkowskiMetric]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff, Fin.val_natCast]

end MicroMacro

#print axioms MicroMacro.step4aLapseSq
#print axioms MicroMacro.step4a_lapse_sq_positive
#print axioms MicroMacro.step4a_variable_metric_eval
#print axioms MicroMacro.step4a_variable_inverse_eval
#print axioms MicroMacro.step4a_lapse_sq_hasFDerivAt
#print axioms MicroMacro.step4a_variable_metric_partial
#print axioms MicroMacro.step4a_variable_christoffel_eval
#print axioms MicroMacro.step4a_variable_christoffel_origin
#print axioms MicroMacro.step4a_variable_connection_partial_origin
#print axioms MicroMacro.step4a_variable_riemann_nonzero
#print axioms MicroMacro.step4a_variable_ricci_origin
#print axioms MicroMacro.step4a_variable_scalar_origin
#print axioms MicroMacro.step4a_variable_einstein_origin
