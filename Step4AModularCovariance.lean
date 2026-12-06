import Step4AChartPeriodicity

/-! Modular covariance of the finite nonlinear state family.
Transform the lattice labels contragrediently, not a fixed finite cutoff.
The tensor identity uses the actual Frechet derivative of the chart map. -/
namespace MicroMacro
open scoped BigOperators Topology
local notation "V4" => ((ℝ × ℝ) × (ℝ × ℝ))

noncomputable def step4bModularEntries (a b c d x y z : ℝ) : ℝ × ℝ × ℝ :=
  (a^2*x+2*a*b*y+b^2*z,
   a*c*x+(a*d+b*c)*y+b*d*z,
   c^2*x+2*c*d*y+d^2*z)

theorem step4b_modular_entries_det (a b c d x y z : ℝ) :
    let E := step4bModularEntries a b c d x y z
    E.1*E.2.2-E.2.1^2 = (a*d-b*c)^2*(x*z-y^2) := by
  dsimp [step4bModularEntries]
  ring

theorem step4b_modular_entries_positive (a b c d x y : ℝ)
    (hd : a*d-b*c = 1) (hx : 0 < x) :
    0 < (step4bModularEntries a b c d x y (step4bShapeLower x y)).1 := by
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨ha,hb⟩
    simp [ha,hb] at hd
  have H := step4b_shape_positive x y a b hx hne
  dsimp [step4bModularEntries]
  linarith only [H, show a^2*x+2*a*b*y+b^2*step4bShapeLower x y =
    x*a^2+2*y*a*b+step4bShapeLower x y*b^2 by ring]

theorem step4b_modular_entries_lower (a b c d x y : ℝ)
    (hd : a*d-b*c = 1) (hx : 0 < x) :
    let E := step4bModularEntries a b c d x y (step4bShapeLower x y)
    step4bShapeLower E.1 E.2.1 = E.2.2 := by
  dsimp only
  let E := step4bModularEntries a b c d x y (step4bShapeLower x y)
  change step4bShapeLower E.1 E.2.1 = E.2.2
  have hp : 0 < E.1 := step4b_modular_entries_positive a b c d x y hd hx
  have H := step4b_modular_entries_det a b c d x y (step4bShapeLower x y)
  dsimp only at H
  change E.1*E.2.2-E.2.1^2 = (a*d-b*c)^2*(x*step4bShapeLower x y-y^2) at H
  rw [hd, step4b_shape_det_one x y hx, one_pow, one_mul] at H
  unfold step4bShapeLower
  apply (div_eq_iff (ne_of_gt hp)).2
  calc
    1+E.2.1^2 = E.1*E.2.2 := by linarith only [H]
    _ = E.2.2*E.1 := mul_comm _ _

def step4bModularMode (a b c d : ℤ) (n : ℤ × ℤ) : ℤ × ℤ :=
  (d*n.1-c*n.2,-b*n.1+a*n.2)

noncomputable def step4bModularChart (a b c d : ℤ) (p : V4) : V4 :=
  let E := step4bModularEntries (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
    p.2.1 p.2.2 (step4bShapeLower p.2.1 p.2.2)
  (((a : ℝ)*p.1.1+(b : ℝ)*p.1.2,(c : ℝ)*p.1.1+(d : ℝ)*p.1.2),
    (E.1,E.2.1))

theorem step4b_modular_chart_positive (a b c d : ℤ)
    (hd : a*d-b*c = 1) (p : V4) (hx : 0 < p.2.1) :
    0 < (step4bModularChart a b c d p).2.1 := by
  have hr : (a : ℝ)*(d : ℝ)-(b : ℝ)*(c : ℝ) = 1 := by exact_mod_cast hd
  exact step4b_modular_entries_positive _ _ _ _ _ _ hr hx

theorem step4b_modular_phase (a b c d : ℤ)
    (hd : a*d-b*c = 1) (n : ℤ × ℤ) (p : V4) :
    step4bChartPhase (fun _ : Unit => step4bModularMode a b c d n) ()
      (step4bModularChart a b c d p) =
    step4bChartPhase (fun _ : Unit => n) () p := by
  have hr : (a : ℝ)*(d : ℝ)-(b : ℝ)*(c : ℝ) = 1 := by exact_mod_cast hd
  unfold step4bChartPhase step4bPhaseScore step4bModularChart step4bModularMode
  dsimp only
  push_cast
  calc
    _ = ((a : ℝ)*(d : ℝ)-(b : ℝ)*(c : ℝ))*
        (p.1.1*(n.1 : ℝ)+p.1.2*(n.2 : ℝ)) := by ring
    _ = _ := by rw [hr, one_mul]

theorem step4b_modular_exponent (a b c d : ℤ)
    (hd : a*d-b*c = 1) (beta : ℝ) (n : ℤ × ℤ) (p : V4) (hx : 0 < p.2.1) :
    step4bChartExponent (fun _ : Unit => step4bModularMode a b c d n) beta ()
      (step4bModularChart a b c d p) =
    step4bChartExponent (fun _ : Unit => n) beta () p := by
  have hr : (a : ℝ)*(d : ℝ)-(b : ℝ)*(c : ℝ) = 1 := by exact_mod_cast hd
  let E := step4bModularEntries (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
    p.2.1 p.2.2 (step4bShapeLower p.2.1 p.2.2)
  have hL : step4bShapeLower E.1 E.2.1 = E.2.2 :=
    step4b_modular_entries_lower _ _ _ _ _ _ hr hx
  change -beta*step4bInverseShapeQuadratic E.1 E.2.1 (step4bModularMode a b c d n) =
    -beta*step4bInverseShapeQuadratic p.2.1 p.2.2 n
  unfold step4bInverseShapeQuadratic step4bShapeScore
  rw [hL]
  unfold step4bModularMode
  dsimp [E, step4bModularEntries]
  push_cast
  calc
    _ = ((a : ℝ)*(d : ℝ)-(b : ℝ)*(c : ℝ))^2*
        (-beta*(p.2.1*(n.1 : ℝ)^2+2*p.2.2*(n.1 : ℝ)*(n.2 : ℝ)+
          step4bShapeLower p.2.1 p.2.2*(n.2 : ℝ)^2)) := by ring
    _ = _ := by rw [hr, one_pow, one_mul]

theorem step4b_modular_hilbert {ι : Type*} [Fintype ι]
    (a b c d : ℤ) (hd : a*d-b*c = 1)
    (n : ι → ℤ × ℤ) (beta : ℝ) (p : V4) (hx : 0 < p.2.1) :
    step4bChartHilbert (fun i => step4bModularMode a b c d (n i)) beta
      (step4bModularChart a b c d p) = step4bChartHilbert n beta p := by
  have hz (i : ι) :
      step4bChartExponent (fun j => step4bModularMode a b c d (n j)) beta i
        (step4bModularChart a b c d p) = step4bChartExponent n beta i p :=
    step4b_modular_exponent a b c d hd beta (n i) p hx
  have ht (i : ι) :
      step4bChartPhase (fun j => step4bModularMode a b c d (n j)) i
        (step4bModularChart a b c d p) = step4bChartPhase n i p :=
    step4b_modular_phase a b c d hd (n i) p
  unfold step4bChartHilbert step4bExpHilbert
  congr 1
  funext i
  simp only [step4bExpProbability, hz, ht]

theorem step4b_modular_chart_differentiable (a b c d : ℤ) (p : V4)
    (hx : 0 < p.2.1) :
    DifferentiableAt ℝ (step4bModularChart a b c d) p := by
  have hn : p.2.1 ≠ 0 := ne_of_gt hx
  unfold step4bModularChart step4bModularEntries step4bShapeLower
  fun_prop (disch := assumption)

theorem step4b_modular_tensor_covariant {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b c d : ℤ) (hd : a*d-b*c = 1)
    (n : ι → ℤ × ℤ) (beta : ℝ) (p u v : V4) (hx : 0 < p.2.1) :
    let F := step4bModularChart a b c d
    let n' := fun i => step4bModularMode a b c d (n i)
    projectiveTensor (step4bChartHilbert n' beta) (F p)
      (fderiv ℝ F p u) (fderiv ℝ F p v) =
    projectiveTensor (step4bChartHilbert n beta) p u v := by
  dsimp only
  let F := step4bModularChart a b c d
  let n' := fun i => step4bModularMode a b c d (n i)
  let g := step4bChartHilbert n' beta
  let f := step4bChartHilbert n beta
  change projectiveTensor g (F p) (fderiv ℝ F p u) (fderiv ℝ F p v) =
    projectiveTensor f p u v
  have hF : DifferentiableAt ℝ F p := step4b_modular_chart_differentiable a b c d p hx
  have hg : DifferentiableAt ℝ g (F p) :=
    step4b_chart_hilbert_differentiable n' beta (F p)
      (step4b_modular_chart_positive a b c d hd p hx)
  have hopen : IsOpen {q : V4 | 0 < q.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hp : p ∈ {q : V4 | 0 < q.2.1} := hx
  have hlocal : f =ᶠ[𝓝 p] g ∘ F := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (step4b_modular_hilbert a b c d hd n beta q hq).symm
  have hder := (hg.hasFDerivAt.comp p hF.hasFDerivAt).congr_of_eventuallyEq hlocal
  have he := hder.fderiv
  have hv : g (F p) = f p := step4b_modular_hilbert a b c d hd n beta p hx
  unfold projectiveTensor projectivePullback
  rw [he, hv] <;> rfl

theorem step4b_modular_real_metric_covariant {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b c d : ℤ) (hd : a*d-b*c = 1)
    (n : ι → ℤ × ℤ) (beta : ℝ) (p u v : V4) (hx : 0 < p.2.1) :
    let F := step4bModularChart a b c d
    let n' := fun i => step4bModularMode a b c d (n i)
    step4bChartRealMetric n' beta (F p) (fderiv ℝ F p u) (fderiv ℝ F p v) =
    step4bChartRealMetric n beta p u v := by
  dsimp only
  simp only [step4b_chart_real_metric_apply]
  exact congrArg Complex.re (step4b_modular_tensor_covariant a b c d hd n beta p u v hx)

end MicroMacro

#print axioms MicroMacro.step4bModularEntries
#print axioms MicroMacro.step4b_modular_entries_det
#print axioms MicroMacro.step4b_modular_entries_positive
#print axioms MicroMacro.step4b_modular_entries_lower
#print axioms MicroMacro.step4bModularMode
#print axioms MicroMacro.step4bModularChart
#print axioms MicroMacro.step4b_modular_chart_positive
#print axioms MicroMacro.step4b_modular_phase
#print axioms MicroMacro.step4b_modular_exponent
#print axioms MicroMacro.step4b_modular_hilbert
#print axioms MicroMacro.step4b_modular_chart_differentiable
#print axioms MicroMacro.step4b_modular_tensor_covariant
#print axioms MicroMacro.step4b_modular_real_metric_covariant
