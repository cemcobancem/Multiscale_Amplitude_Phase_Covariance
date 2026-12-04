import Step4ACenteredMetric
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Finite nonlinear quantum metric: exact matrix rank and angular
periodicity on the covering chart. Global quotient charts and modular
shape transformations are separate obligations. -/
namespace MicroMacro
open scoped BigOperators
local notation "V4" => ((ℝ × ℝ) × (ℝ × ℝ))

theorem step4b_chart_dimension_four : Module.finrank ℝ V4 = 4 := by
  simp [Module.finrank_prod]

theorem step4b_chart_real_metric_rank_four {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (beta : ℝ) (hbeta : 0 < beta) (p : V4) (hx : 0 < p.2.1) :
    Module.finrank ℝ (LinearMap.range (step4bChartRealMetric n beta p)) = 4 := by
  have hi := step4b_chart_real_metric_injective n i0 i1 i2 i3 h0 h1 h2 h3 beta hbeta p hx
  have hk : LinearMap.ker (step4bChartRealMetric n beta p) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hi
  have H := LinearMap.finrank_range_add_finrank_ker (step4bChartRealMetric n beta p)
  simpa [hk, step4b_chart_dimension_four] using H

noncomputable def step4bChartMetricMatrix {ι : Type*} [Fintype ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (p : V4)
    (b : Module.Basis (Fin 4) ℝ V4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix b b.dualBasis (step4bChartRealMetric n beta p)

theorem step4b_chart_metric_matrix_rank_four {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (i0 i1 i2 i3 : ι)
    (h0 : n i0 = (0,0)) (h1 : n i1 = (1,0))
    (h2 : n i2 = (0,1)) (h3 : n i3 = (1,1))
    (beta : ℝ) (hbeta : 0 < beta) (p : V4) (hx : 0 < p.2.1)
    (b : Module.Basis (Fin 4) ℝ V4) :
    (step4bChartMetricMatrix n beta p b).rank = 4 := by
  unfold step4bChartMetricMatrix
  rw [Matrix.rank_eq_finrank_range_toLin _ b.dualBasis b, Matrix.toLin_toMatrix]
  exact step4b_chart_real_metric_rank_four n i0 i1 i2 i3 h0 h1 h2 h3 beta hbeta p hx

noncomputable def step4bChartAngularShift (k : ℤ × ℤ) (p : V4) : V4 :=
  ((p.1.1+2*Real.pi*(k.1 : ℝ), p.1.2+2*Real.pi*(k.2 : ℝ)),p.2)

theorem step4b_chart_phase_angular_shift {ι : Type*} (n : ι → ℤ × ℤ)
    (i : ι) (k : ℤ × ℤ) (p : V4) :
    step4bChartPhase n i (step4bChartAngularShift k p) =
      step4bChartPhase n i p +
        2*Real.pi*((k.1*(n i).1+k.2*(n i).2 : ℤ) : ℝ) := by
  unfold step4bChartPhase step4bChartAngularShift step4bPhaseScore
  push_cast
  ring

theorem step4b_chart_probability_angular_shift {ι : Type*} [Fintype ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (i : ι) (k : ℤ × ℤ) (p : V4) :
    step4bExpProbability (step4bChartExponent n beta) i (step4bChartAngularShift k p) =
      step4bExpProbability (step4bChartExponent n beta) i p := rfl

theorem step4b_exp_hilbert_integer_phase_shift {ι V : Type*} [Fintype ι]
    (z theta : ι → V → ℝ) (p q : V) (k : ι → ℤ)
    (hz : ∀ i, z i q = z i p)
    (ht : ∀ i, theta i q = theta i p + 2*Real.pi*(k i : ℝ)) :
    step4bExpHilbert z theta q = step4bExpHilbert z theta p := by
  have hp (i : ι) : step4bExpProbability z i q = step4bExpProbability z i p := by
    unfold step4bExpProbability
    simp only [hz]
  unfold step4bExpHilbert
  congr 1
  funext i
  rw [hp i, ht i]
  have he :
      (((1/2 : ℝ)*Real.log (step4bExpProbability z i p) : ℝ) : ℂ) +
        Complex.I * ((theta i p + 2*Real.pi*(k i : ℝ) : ℝ) : ℂ) =
      (((1/2 : ℝ)*Real.log (step4bExpProbability z i p) : ℝ) : ℂ) +
        Complex.I * (theta i p : ℂ) + (k i : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem step4b_chart_hilbert_angular_periodic {ι : Type*} [Fintype ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (k : ℤ × ℤ) (p : V4) :
    step4bChartHilbert n beta (step4bChartAngularShift k p) =
      step4bChartHilbert n beta p := by
  unfold step4bChartHilbert
  exact step4b_exp_hilbert_integer_phase_shift _ _ p (step4bChartAngularShift k p)
    (fun i => k.1*(n i).1+k.2*(n i).2)
    (fun _ => rfl) (fun i => step4b_chart_phase_angular_shift n i k p)

theorem step4b_chart_tensor_angular_periodic {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (k : ℤ × ℤ) (p u v : V4)
    (hx : 0 < p.2.1) :
    projectiveTensor (step4bChartHilbert n beta) (step4bChartAngularShift k p) u v =
      projectiveTensor (step4bChartHilbert n beta) p u v := by
  have H := step4b_chart_centered_covariance n beta p u v hx
  have J := step4b_chart_centered_covariance n beta (step4bChartAngularShift k p) u v hx
  have ha (w : V4) (i : ι) :
      step4bChartAmplitudeScore n beta (step4bChartAngularShift k p) w i =
        step4bChartAmplitudeScore n beta p w i := rfl
  dsimp only at H J
  apply Complex.ext
  · rw [J.1, H.1] <;>
      simp only [step4b_chart_probability_angular_shift, ha]
  · rw [J.2, H.2] <;>
      simp only [step4b_chart_probability_angular_shift, ha]

theorem step4b_chart_real_metric_angular_periodic {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ι → ℤ × ℤ) (beta : ℝ) (k : ℤ × ℤ) (p u v : V4)
    (hx : 0 < p.2.1) :
    step4bChartRealMetric n beta (step4bChartAngularShift k p) u v =
      step4bChartRealMetric n beta p u v := by
  simp only [step4b_chart_real_metric_apply]
  rw [step4b_chart_tensor_angular_periodic n beta k p u v hx]

end MicroMacro

#print axioms MicroMacro.step4b_chart_dimension_four
#print axioms MicroMacro.step4b_chart_real_metric_rank_four
#print axioms MicroMacro.step4bChartMetricMatrix
#print axioms MicroMacro.step4b_chart_metric_matrix_rank_four
#print axioms MicroMacro.step4bChartAngularShift
#print axioms MicroMacro.step4b_chart_phase_angular_shift
#print axioms MicroMacro.step4b_chart_probability_angular_shift
#print axioms MicroMacro.step4b_exp_hilbert_integer_phase_shift
#print axioms MicroMacro.step4b_chart_hilbert_angular_periodic
#print axioms MicroMacro.step4b_chart_tensor_angular_periodic
#print axioms MicroMacro.step4b_chart_real_metric_angular_periodic
