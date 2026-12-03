import Step4AHexInvariant

/-! Finite lattice information rank certificate. The score coefficients
are independent linear and symmetric quadratic observables. The four
witness modes suffice to detect every coefficient, even with arbitrary
centering. This does not yet establish differentiability of infinite states. -/
namespace MicroMacro
open scoped BigOperators
local notation "N2" => (ℤ × ℤ)

noncomputable def step4bPhaseScore (a b : ℝ) (n : N2) : ℝ :=
  a * (n.1 : ℝ) + b * (n.2 : ℝ)

noncomputable def step4bShapeScore (c d e : ℝ) (n : N2) : ℝ :=
  c * (n.1 : ℝ)^2 + 2*d*(n.1 : ℝ)*(n.2 : ℝ) + e*(n.2 : ℝ)^2

noncomputable def step4bLatticeEnergy (s : Finset N2) (p : N2 → ℝ)
    (a b c d e A B : ℝ) : ℝ :=
  s.sum (fun n => p n * ((step4bPhaseScore a b n - A)^2 +
    (step4bShapeScore c d e n - B)^2))

theorem step4b_lattice_energy_nonnegative (s : Finset N2) (p : N2 → ℝ)
    (a b c d e A B : ℝ) (hp : ∀ n ∈ s, 0 ≤ p n) :
    0 ≤ step4bLatticeEnergy s p a b c d e A B := by
  unfold step4bLatticeEnergy
  exact amplitude_phase_residual_psd s p
    (step4bPhaseScore a b) (step4bShapeScore c d e) A B hp

theorem step4b_lattice_zero_scores_at (s : Finset N2) (p : N2 → ℝ)
    (a b c d e A B : ℝ) (hp : ∀ n ∈ s, 0 ≤ p n)
    (hz : step4bLatticeEnergy s p a b c d e A B = 0)
    (n : N2) (hn : n ∈ s) (hpn : 0 < p n) :
    step4bPhaseScore a b n = A ∧ step4bShapeScore c d e n = B := by
  let F : N2 → ℝ := fun m => p m * ((step4bPhaseScore a b m - A)^2 +
    (step4bShapeScore c d e m - B)^2)
  have hf : ∀ m ∈ s, 0 ≤ F m := by
    intro m hm
    exact mul_nonneg (hp m hm) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hle : F n ≤ s.sum F := Finset.single_le_sum hf hn
  change s.sum F = 0 at hz
  rw [hz] at hle
  have hzero : F n = 0 := le_antisymm hle (hf n hn)
  change p n * ((step4bPhaseScore a b n - A)^2 +
    (step4bShapeScore c d e n - B)^2) = 0 at hzero
  have hsum := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpn)
  constructor
  · by_contra hne
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hq := sq_nonneg (step4bShapeScore c d e n - B)
    linarith only [hsum, hh, hq]
  · by_contra hne
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hq := sq_nonneg (step4bPhaseScore a b n - A)
    linarith only [hsum, hh, hq]

theorem step4b_lattice_four_witness_rank (s : Finset N2) (p : N2 → ℝ)
    (a b c d e A B : ℝ) (hp : ∀ n ∈ s, 0 < p n)
    (h0 : (0,0) ∈ s) (h1 : (1,0) ∈ s)
    (h2 : (0,1) ∈ s) (h3 : (1,1) ∈ s)
    (hz : step4bLatticeEnergy s p a b c d e A B = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ A = 0 ∧ B = 0 := by
  have hn : ∀ n ∈ s, 0 ≤ p n := fun n hn => (hp n hn).le
  have z0 := step4b_lattice_zero_scores_at s p a b c d e A B hn hz _ h0 (hp _ h0)
  have z1 := step4b_lattice_zero_scores_at s p a b c d e A B hn hz _ h1 (hp _ h1)
  have z2 := step4b_lattice_zero_scores_at s p a b c d e A B hn hz _ h2 (hp _ h2)
  have z3 := step4b_lattice_zero_scores_at s p a b c d e A B hn hz _ h3 (hp _ h3)
  rcases z0 with ⟨za,zb⟩
  rcases z1 with ⟨z1a,z1b⟩
  rcases z2 with ⟨z2a,z2b⟩
  rcases z3 with ⟨z3a,z3b⟩
  norm_num [step4bPhaseScore, step4bShapeScore] at za zb z1a z1b z2a z2b z3a z3b
  exact ⟨by linarith only [za,z1a], by linarith only [za,z2a],
    by linarith only [zb,z1b], by linarith only [zb,z1b,z2b,z3b],
    by linarith only [zb,z2b], by linarith only [za], by linarith only [zb]⟩

theorem step4b_lattice_energy_strict (s : Finset N2) (p : N2 → ℝ)
    (a b c d e A B : ℝ) (hp : ∀ n ∈ s, 0 < p n)
    (h0 : (0,0) ∈ s) (h1 : (1,0) ∈ s)
    (h2 : (0,1) ∈ s) (h3 : (1,1) ∈ s)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) :
    0 < step4bLatticeEnergy s p a b c d e A B := by
  have hn := step4b_lattice_energy_nonnegative s p a b c d e A B
    (fun n hn => (hp n hn).le)
  by_contra h
  have hz : step4bLatticeEnergy s p a b c d e A B = 0 :=
    le_antisymm (le_of_not_gt h) hn
  obtain ⟨ha,hb,hc,hd,he,_,_⟩ :=
    step4b_lattice_four_witness_rank s p a b c d e A B hp h0 h1 h2 h3 hz
  exact hne.elim (fun h => h ha) (fun h =>
    h.elim (fun h => h hb) (fun h =>
      h.elim (fun h => h hc) (fun h => h.elim (fun h => h hd) (fun h => h he))))

noncomputable def step4bFiniteInformation (s : Finset N2) (p : N2 → ℝ)
    (a b c d e : ℝ) : ℝ :=
  step4bLatticeEnergy s p a b c d e
    (s.sum fun n => p n * step4bPhaseScore a b n)
    (s.sum fun n => p n * step4bShapeScore c d e n)

theorem step4b_finite_information_strict (s : Finset N2) (p : N2 → ℝ)
    (a b c d e : ℝ) (hp : ∀ n ∈ s, 0 < p n)
    (h0 : (0,0) ∈ s) (h1 : (1,0) ∈ s)
    (h2 : (0,1) ∈ s) (h3 : (1,1) ∈ s)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) :
    0 < step4bFiniteInformation s p a b c d e := by
  unfold step4bFiniteInformation
  exact step4b_lattice_energy_strict s p a b c d e _ _ hp h0 h1 h2 h3 hne

theorem step4b_square_four_direction_strict (s : Finset N2) (p : N2 → ℝ)
    (a b c d beta : ℝ) (hbeta : 0 < beta)
    (hp : ∀ n ∈ s, 0 < p n)
    (h0 : (0,0) ∈ s) (h1 : (1,0) ∈ s)
    (h2 : (0,1) ∈ s) (h3 : (1,1) ∈ s)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    0 < step4bFiniteInformation s p a b (beta*c/2) (beta*d/2) (-(beta*c/2)) := by
  apply step4b_finite_information_strict s p _ _ _ _ _ hp h0 h1 h2 h3
  rcases hne with ha | hb | hc | hd
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl (div_ne_zero (mul_ne_zero (ne_of_gt hbeta) hc) (by norm_num))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (div_ne_zero (mul_ne_zero (ne_of_gt hbeta) hd) (by norm_num)))))

theorem step4b_finite_gaussian_weight_positive (beta : ℝ) (q : N2 → ℝ)
    (s : Finset N2) (hs : s.Nonempty) (n : N2) :
    0 < Real.exp (-beta*q n) / (s.sum fun m => Real.exp (-beta*q m)) := by
  apply div_pos (Real.exp_pos _)
  exact Finset.sum_pos (fun m _ => Real.exp_pos _) hs

end MicroMacro

#print axioms MicroMacro.step4bPhaseScore
#print axioms MicroMacro.step4bShapeScore
#print axioms MicroMacro.step4bLatticeEnergy
#print axioms MicroMacro.step4b_lattice_energy_nonnegative
#print axioms MicroMacro.step4b_lattice_zero_scores_at
#print axioms MicroMacro.step4b_lattice_four_witness_rank
#print axioms MicroMacro.step4b_lattice_energy_strict
#print axioms MicroMacro.step4bFiniteInformation
#print axioms MicroMacro.step4b_finite_information_strict
#print axioms MicroMacro.step4b_square_four_direction_strict
#print axioms MicroMacro.step4b_finite_gaussian_weight_positive
