import Step4ACurvature

/-! General coordinate fields: no supplied adapted frame or inverse.
The positive form, covector, scalar strength and their regularity are
mathematical hypotheses; no physical clock or dynamics is derived. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
local notation "E4" => (Fin 4 → ℝ)
local notation "H4" => (E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ)
local notation "U4" => (E4 →ₗ[ℝ] ℝ)
local notation "b4" => (fun i : Fin 4 => (Pi.single i (1 : ℝ) : E4))

def step4aFieldMetric (h : E4 → H4) (u : E4 → U4) (lam : E4 → ℝ)
    (x : E4) (i j : Fin 4) : ℝ :=
  step4aRankOne (h x) (u x) (lam x) (b4 i) (b4 j)

theorem step4a_standard_expansion (v : E4) :
    v = v 0 • b4 0 + v 1 • b4 1 + v 2 • b4 2 + v 3 • b4 3 := by
  funext k
  fin_cases k <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Fin.ext_iff, Fin.val_natCast] <;>
    first | rfl | (congr 1 <;> decide)

theorem step4a_field_metric_pair (h : E4 → H4) (u : E4 → U4) (lam : E4 → ℝ)
    (x v w : E4) :
    coordinateMetricPair (step4aFieldMetric h u lam x) v w =
      step4aRankOne (h x) (u x) (lam x) v w := by
  have hv := step4a_standard_expansion v
  have hw := step4a_standard_expansion w
  calc
    coordinateMetricPair (step4aFieldMetric h u lam x) v w =
      step4aRankOne (h x) (u x) (lam x)
        (v 0 • b4 0 + v 1 • b4 1 + v 2 • b4 2 + v 3 • b4 3)
        (w 0 • b4 0 + w 1 • b4 1 + w 2 • b4 2 + w 3 • b4 3) := by
      simp only [coordinateMetricPair, step4aFieldMetric, step4aRankOne,
        Fin.sum_univ_four, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := congrArg₂ (step4aRankOne (h x) (u x) (lam x)) hv.symm hw.symm

theorem step4a_field_metric_symmetric (h : E4 → H4) (u : E4 → U4)
    (lam : E4 → ℝ) (hs : ∀ x v w, h x v w = h x w v) (x : E4)
    (i j : Fin 4) :
    step4aFieldMetric h u lam x i j = step4aFieldMetric h u lam x j i :=
  step4a_rank_one_symm (h x) (u x) (lam x) (hs x) (b4 i) (b4 j)

theorem step4a_field_metric_signature (h : E4 → H4) (u : E4 → U4)
    (lam : E4 → ℝ) (x : E4)
    (hs : ∀ v w, h x v w = h x w v)
    (hp : ∀ v, v ≠ 0 → 0 < h x v v)
    (e : E4) (he : ∀ v, h x e v = u x v)
    (hc : 1 < lam x * u x e) :
    hasLorentzSignature (step4aFieldMetric h u lam x) := by
  have hu : u x ≠ 0 := by
    intro hz
    rw [hz] at hc
    norm_num at hc
  obtain ⟨F,hF⟩ := step4a_general_rank_one_lorentz_frame (h x) (u x)
    (lam x) hs hp hu e he hc
  refine ⟨F,?_⟩
  intro v w
  rw [step4a_field_metric_pair]
  exact hF v w

theorem step4a_field_metric_regular_at (h : E4 → H4) (u : E4 → U4)
    (lam : E4 → ℝ) (x : E4) (n : WithTop ℕ∞)
    (hh : ∀ i j, ContDiffAt ℝ n (fun y => h y (b4 i) (b4 j)) x)
    (hu : ∀ i, ContDiffAt ℝ n (fun y => u y (b4 i)) x)
    (hl : ContDiffAt ℝ n lam x) (i j : Fin 4) :
    ContDiffAt ℝ n (fun y => step4aFieldMetric h u lam y i j) x := by
  unfold step4aFieldMetric step4aRankOne
  exact (hh i j).sub ((hl.mul (hu i)).mul (hu j))

theorem step4a_field_metric_regular (h : E4 → H4) (u : E4 → U4)
    (lam : E4 → ℝ) (n : WithTop ℕ∞)
    (hh : ∀ i j, ContDiff ℝ n (fun y => h y (b4 i) (b4 j)))
    (hu : ∀ i, ContDiff ℝ n (fun y => u y (b4 i)))
    (hl : ContDiff ℝ n lam) (i j : Fin 4) :
    ContDiff ℝ n (fun y => step4aFieldMetric h u lam y i j) := by
  unfold step4aFieldMetric step4aRankOne
  exact (hh i j).sub ((hl.mul (hu i)).mul (hu j))

theorem step4a_field_constructed_data (h : E4 → H4) (u : E4 → U4)
    (lam : E4 → ℝ)
    (hs : ∀ x v w, h x v w = h x w v)
    (hp : ∀ x v, v ≠ 0 → 0 < h x v v)
    (hc : ∀ x, ∃ e : E4, (∀ v, h x e v = u x v) ∧ 1 < lam x * u x e)
    (hh : ∀ i j, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y => h y (b4 i) (b4 j)))
    (hu : ∀ i, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y => u y (b4 i)))
    (hl : ContDiff ℝ (⊤ : WithTop ℕ∞) lam) :
    lorentzCoordinateData (step4aFieldMetric h u lam)
      (coordinateMetricInverse (step4aFieldMetric h u lam)) := by
  apply lorentz_data_from_metric
  · exact step4a_field_metric_symmetric h u lam hs
  · exact step4a_field_metric_regular h u lam _ hh hu hl
  · intro x
    obtain ⟨e,he,ht⟩ := hc x
    exact step4a_field_metric_signature h u lam x (hs x) (hp x) e he ht

/-- Smooth open-domain result, not restricted to analytic fields.
The symmetry requirement is global because the existing chart interface
uses a globally defined symmetric coefficient field. -/
theorem step4a_field_open_conservation (h : E4 → H4) (u : E4 → U4)
    (lam : E4 → ℝ) (s : Set E4) (ho : IsOpen s)
    (hs : ∀ x v w, h x v w = h x w v)
    (hp : ∀ x ∈ s, ∀ v, v ≠ 0 → 0 < h x v v)
    (hc : ∀ x ∈ s, ∃ e : E4, (∀ v, h x e v = u x v) ∧ 1 < lam x * u x e)
    (hh : ∀ x ∈ s, ∀ i j, ContDiffAt ℝ ∞ (fun y => h y (b4 i) (b4 j)) x)
    (hu : ∀ x ∈ s, ∀ i, ContDiffAt ℝ ∞ (fun y => u y (b4 i)) x)
    (hl : ∀ x ∈ s, ContDiffAt ℝ ∞ lam x) (x : E4) (hx : x ∈ s) :
    ∃ F : E4 ≃ₗ[ℝ] E4,
      (∀ v w, coordinateMetricPair (step4aFieldMetric h u lam x) (F v) (F w) =
        coordinateMetricPair minkowskiMetric v w) ∧
      ∀ v, chartBilinearDivergenceInFrame
        (chartLocalEinsteinActual (step4aFieldMetric h u lam)
          (chartConstructedCoefficients (step4aFieldMetric h u lam)))
        (chartConstructedCoefficients (step4aFieldMetric h u lam)) x F v = 0 := by
  have hsig : ∀ y ∈ s, hasLorentzSignature (step4aFieldMetric h u lam y) := by
    intro y hy
    obtain ⟨e,he,ht⟩ := hc y hy
    exact step4a_field_metric_signature h u lam y (hs y) (hp y hy) e he ht
  obtain ⟨F,hF⟩ := hsig x hx
  refine ⟨F,hF,?_⟩
  intro v
  exact chart_constructed_einstein_conservation (step4aFieldMetric h u lam)
    s ho x v hx (step4a_field_metric_symmetric h u lam hs) hsig
    (fun y hy => step4a_field_metric_regular_at h u lam y ∞ (hh y hy) (hu y hy) (hl y hy))
    F hF

/-- Compatibility under simultaneous pullback of both fields. -/
theorem step4a_rank_one_pullback_natural
    (L : E4 →ₗ[ℝ] E4) (h h' : H4) (u u' : U4) (lam : ℝ)
    (hh : ∀ v w, h' v w = h (L v) (L w))
    (hu : ∀ v, u' v = u (L v)) (v w : E4) :
    step4aRankOne h' u' lam v w = step4aRankOne h u lam (L v) (L w) := by
  simp only [step4aRankOne, hh, hu]

end MicroMacro

#print axioms MicroMacro.step4aFieldMetric
#print axioms MicroMacro.step4a_standard_expansion
#print axioms MicroMacro.step4a_field_metric_pair
#print axioms MicroMacro.step4a_field_metric_symmetric
#print axioms MicroMacro.step4a_field_metric_signature
#print axioms MicroMacro.step4a_field_metric_regular_at
#print axioms MicroMacro.step4a_field_metric_regular
#print axioms MicroMacro.step4a_field_constructed_data
#print axioms MicroMacro.step4a_field_open_conservation
#print axioms MicroMacro.step4a_rank_one_pullback_natural
