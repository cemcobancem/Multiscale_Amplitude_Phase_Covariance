import Step3DSymmetry

/-! Ricci trace of the verified pointwise curvature action. The trace is
initially expressed in the canonical model basis. Basis independence and
intrinsic overlap transport are separate subsequent obligations. -/
namespace MicroMacro
open scoped BigOperators
local notation "E4" => (Fin 4 → ℝ)
local notation "Coeff4" => (E4 → E4 →L[ℝ] E4 →L[ℝ] E4)

noncomputable def chartLocalRicci (C : Coeff4) (x v w : E4) : ℝ :=
  ∑ i : Fin 4, chartLocalCurvature C x (Pi.single i (1 : ℝ)) v w i

theorem chart_local_ricci_add_left (C : Coeff4) (x v v' w : E4) :
    chartLocalRicci C x (v + v') w =
      chartLocalRicci C x v w + chartLocalRicci C x v' w := by
  simp only [chartLocalRicci, chart_local_curvature_add_middle, Pi.add_apply,
    Finset.sum_add_distrib]

theorem chart_local_ricci_add_right (C : Coeff4) (x v w w' : E4) :
    chartLocalRicci C x v (w + w') =
      chartLocalRicci C x v w + chartLocalRicci C x v w' := by
  simp only [chartLocalRicci, chart_local_curvature_add_right, Pi.add_apply,
    Finset.sum_add_distrib]

theorem chart_local_ricci_smul_left (C : Coeff4) (x v w : E4) (a : ℝ) :
    chartLocalRicci C x (a • v) w = a * chartLocalRicci C x v w := by
  simp only [chartLocalRicci, chart_local_curvature_smul_middle, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]

theorem chart_local_ricci_smul_right (C : Coeff4) (x v w : E4) (a : ℝ) :
    chartLocalRicci C x v (a • w) = a * chartLocalRicci C x v w := by
  simp only [chartLocalRicci, chart_local_curvature_smul_right, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]

theorem chart_local_ricci_coordinate
    (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : E4)
    (hC : DifferentiableAt ℝ (fun y => chartCoefficientBundle (Γ y)) x)
    (j k : Fin 4) :
    chartLocalRicci (fun y => chartCoefficientBundle (Γ y)) x
      (Pi.single j (1 : ℝ)) (Pi.single k (1 : ℝ)) =
      coordinateRicci Γ x j k := by
  unfold chartLocalRicci coordinateRicci
  apply Finset.sum_congr rfl
  intro i hi
  exact chart_local_curvature_coordinate Γ x hC i j k i

noncomputable def chartLocalScalar (A : Fin 4 → Fin 4 → ℝ)
    (C : Coeff4) (x : E4) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, A j k *
    chartLocalRicci C x (Pi.single j (1 : ℝ)) (Pi.single k (1 : ℝ))

theorem chart_local_scalar_coordinate (A : Fin 4 → Fin 4 → ℝ)
    (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : E4)
    (hC : DifferentiableAt ℝ (fun y => chartCoefficientBundle (Γ y)) x) :
    chartLocalScalar A (fun y => chartCoefficientBundle (Γ y)) x =
      coordinateScalarCurvature A Γ x := by
  simp only [chartLocalScalar, coordinateScalarCurvature, chart_local_ricci_coordinate Γ x hC]

/-- The first Bianchi identity reduces the antisymmetric Ricci part to
the trace of the remaining curvature endomorphism. -/
theorem chart_local_ricci_bianchi (C : Coeff4)
    (hs : ∀ x u v, C x u v = C x v u)
    (x v w : E4) (hC : DifferentiableAt ℝ C x) :
    chartLocalRicci C x v w - chartLocalRicci C x w v =
      - ∑ i : Fin 4, chartLocalCurvature C x v w (Pi.single i (1 : ℝ)) i := by
  unfold chartLocalRicci
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have H := chart_local_first_bianchi C hs x (Pi.single i (1 : ℝ)) v w hC
  rw [chart_local_curvature_skew C x w (Pi.single i (1 : ℝ)) v] at H
  have H' := congrArg (fun z : E4 => z i) H
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at H'
  linarith only [H']

end MicroMacro

#print axioms MicroMacro.chartLocalRicci
#print axioms MicroMacro.chart_local_ricci_add_left
#print axioms MicroMacro.chart_local_ricci_add_right
#print axioms MicroMacro.chart_local_ricci_smul_left
#print axioms MicroMacro.chart_local_ricci_smul_right
#print axioms MicroMacro.chart_local_ricci_coordinate
#print axioms MicroMacro.chartLocalScalar
#print axioms MicroMacro.chart_local_scalar_coordinate
#print axioms MicroMacro.chart_local_ricci_bianchi
