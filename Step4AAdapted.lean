import Step4AGeneral

/-! General positive-form adapted frames. The auxiliary inner product is
constructed from the supplied form itself, with local norm instances.
No adapted basis or physical time direction is assumed. -/
namespace MicroMacro
open scoped BigOperators
local notation "E4" => (Fin 4 → ℝ)

theorem step4a_positive_form_basis_extension
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ v w, h v w = h w v)
    (hp : ∀ v, v ≠ 0 → 0 < h v v)
    (hdim : Module.finrank ℝ V = 4)
    (a : V) (ha : h a a = 1) :
    ∃ B : Module.Basis (Fin 4) ℝ V, B 0 = a ∧
      ∀ i j, h (B i) (B j) = if i = j then 1 else 0 := by
  classical
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun v w => h v w
      conj_inner_symm := by
        intro v w
        change h w v = h v w
        exact hs w v
      re_inner_nonneg := by
        intro v
        change 0 ≤ h v v
        by_cases hv : v = 0
        · simp [hv]
        · exact (hp v hv).le
      add_left := by
        intro v w z
        change h (v + w) z = h v z + h w z
        simp only [map_add, LinearMap.add_apply]
      smul_left := by
        intro v w r
        change h (r • v) w = r * h v w
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := by
        intro v hv
        change h v v = 0 at hv
        by_contra hn
        exact (ne_of_gt (hp v hn)) hv }
  letI : InnerProductSpace.Core ℝ V := core
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : NormedSpace ℝ V := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core
  let S : Set (Fin 4) := {0}
  let v : Fin 4 → V := fun _ => a
  have ho : Orthonormal ℝ (S.restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := Set.mem_singleton_iff.mp
      (show i.val ∈ ({0} : Set (Fin 4)) from i.property)
    have hj : j.val = 0 := Set.mem_singleton_iff.mp
      (show j.val ∈ ({0} : Set (Fin 4)) from j.property)
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp only [if_pos rfl]
    change h a a = 1
    exact ha
  have hc : Module.finrank ℝ V = Fintype.card (Fin 4) := by simpa using hdim
  obtain ⟨B,hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc ho
  refine ⟨B.toBasis, ?_, ?_⟩
  · change B 0 = a
    exact hB 0 (by simp [S])
  · intro i j
    change h (B i) (B j) = _
    exact B.inner_eq_ite i j

theorem step4a_normalized_dual
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (e : E4) (he : ∀ v, h e v = u v) (hd : 0 < u e) :
    h ((Real.sqrt (u e))⁻¹ • e) ((Real.sqrt (u e))⁻¹ • e) = 1 := by
  have hn : Real.sqrt (u e) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  have hsq : Real.sqrt (u e) ^ 2 = u e := Real.sq_sqrt hd.le
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he]
  field_simp <;> nlinarith only [hsq]

theorem step4a_adapted_positive_basis
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (hs : ∀ v w, h v w = h w v) (hp : ∀ v, v ≠ 0 → 0 < h v v)
    (hu : u ≠ 0) :
    ∃ e : E4, (∀ v, h e v = u v) ∧ 0 < u e ∧
      ∃ B : Module.Basis (Fin 4) ℝ E4,
        e = Real.sqrt (u e) • B 0 ∧
        (∀ i j, h (B i) (B j) = if i = j then 1 else 0) ∧
        (∀ i, u (B i) = if i = 0 then Real.sqrt (u e) else 0) := by
  obtain ⟨e,he,_⟩ := step4a_positive_form_dual_exists_unique h u hp
  have he0 := step4a_nonzero_dual h u hu e he
  have hd := step4a_dual_positive h u e hp he he0
  have hn : Real.sqrt (u e) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  obtain ⟨B,hB,horth⟩ := step4a_positive_form_basis_extension h hs hp
    (by simp : Module.finrank ℝ E4 = 4)
    ((Real.sqrt (u e))⁻¹ • e) (step4a_normalized_dual h u e he hd)
  have hde : e = Real.sqrt (u e) • B 0 := by
    rw [hB, smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨e,he,hd,B,hde,horth,?_⟩
  intro i
  calc
    u (B i) = h e (B i) := (he (B i)).symm
    _ = Real.sqrt (u e) * h (B 0) (B i) := by
      calc
        h e (B i) = h (Real.sqrt (u e) • B 0) (B i) :=
          congrArg (fun z => h z (B i)) hde
        _ = _ := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [horth]
      by_cases hi : i = 0
      · subst i
        simp
      · simp [hi, Ne.symm hi]

theorem step4a_adapted_basis_modified_entries
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (lam : ℝ) (e : E4) (hd : 0 < u e)
    (B : Module.Basis (Fin 4) ℝ E4)
    (horth : ∀ i j, h (B i) (B j) = if i = j then 1 else 0)
    (hu : ∀ i, u (B i) = if i = 0 then Real.sqrt (u e) else 0)
    (i j : Fin 4) :
    step4aRankOne h u lam (B i) (B j) =
      step4aDiagonalMetric (lam * u e) i j := by
  unfold step4aRankOne step4aDiagonalMetric
  rw [horth, hu i, hu j]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simp only [if_pos rfl]
      have hsq := Real.sq_sqrt hd.le
      calc
        1 - lam * Real.sqrt (u e) * Real.sqrt (u e) =
            1 - lam * (Real.sqrt (u e)) ^ 2 := by ring
        _ = 1 - lam * u e := by rw [hsq]
    · simp [hi]
  · by_cases hi : i = 0
    · have hj : j ≠ 0 := fun q => hij (hi.trans q.symm)
      simp [hij, hi, hj, Ne.symm hj]
    · simp [hij, hi]

theorem step4a_basis_modified_pair
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (lam : ℝ) (B : Module.Basis (Fin 4) ℝ E4) (v w : E4) :
    step4aRankOne h u lam (B.equivFun.symm v) (B.equivFun.symm w) =
      coordinateMetricPair (fun i j => step4aRankOne h u lam (B i) (B j)) v w := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
  simp only [step4aRankOne, coordinateMetricPair, Fin.sum_univ_four,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem step4a_general_rank_one_adapted_frame
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (lam : ℝ) (hs : ∀ v w, h v w = h w v)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (hu : u ≠ 0) :
    ∃ e : E4, (∀ v, h e v = u v) ∧ 0 < u e ∧
      ∃ E : E4 ≃ₗ[ℝ] E4, ∀ v w,
        step4aRankOne h u lam (E v) (E w) =
          coordinateMetricPair (step4aDiagonalMetric (lam * u e)) v w := by
  obtain ⟨e,he,hd,B,_,horth,huB⟩ := step4a_adapted_positive_basis h u hs hp hu
  refine ⟨e,he,hd,B.equivFun.symm,?_⟩
  intro v w
  rw [step4a_basis_modified_pair]
  have hm : (fun i j => step4aRankOne h u lam (B i) (B j)) =
      step4aDiagonalMetric (lam * u e) := by
    funext i j
    exact step4a_adapted_basis_modified_entries h u lam e hd B horth huB i j
  rw [hm]

theorem step4a_general_rank_one_lorentz_frame
    (h : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (u : E4 →ₗ[ℝ] ℝ)
    (lam : ℝ) (hs : ∀ v w, h v w = h w v)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (hu : u ≠ 0)
    (e : E4) (he : ∀ v, h e v = u v) (hc : 1 < lam * u e) :
    ∃ F : E4 ≃ₗ[ℝ] E4, ∀ v w,
      step4aRankOne h u lam (F v) (F w) =
        coordinateMetricPair minkowskiMetric v w := by
  obtain ⟨e',he',_,E,hE⟩ := step4a_general_rank_one_adapted_frame h u lam hs hp hu
  obtain ⟨z,_,hz⟩ := step4a_positive_form_dual_exists_unique h u hp
  have heq : e' = e := (hz e' he').trans (hz e he).symm
  subst e'
  obtain ⟨F,hF⟩ := step4a_diagonal_lorentz_signature (lam * u e) hc
  refine ⟨F.trans E,?_⟩
  intro v w
  change step4aRankOne h u lam (E (F v)) (E (F w)) = _
  rw [hE]
  exact hF v w

end MicroMacro

#print axioms MicroMacro.step4a_positive_form_basis_extension
#print axioms MicroMacro.step4a_normalized_dual
#print axioms MicroMacro.step4a_adapted_positive_basis
#print axioms MicroMacro.step4a_adapted_basis_modified_entries
#print axioms MicroMacro.step4a_basis_modified_pair
#print axioms MicroMacro.step4a_general_rank_one_adapted_frame
#print axioms MicroMacro.step4a_general_rank_one_lorentz_frame
