import Step4A

/-! Pointwise rank-one signature classification. The positive form and
the dual covector are hypotheses, not a physical clock derivation. -/
namespace MicroMacro

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem step4a_rank_one_symm
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ)
    (hs : ∀ v w, h v w = h w v) (v w : V) :
    step4aRankOne h u lam v w = step4aRankOne h u lam w v := by
  unfold step4aRankOne
  rw [hs v w]
  ring

theorem step4a_dual_positive
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (e : V)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (he : ∀ w, h e w = u w)
    (he0 : e ≠ 0) : 0 < u e := by
  rw [← he e]
  exact hp e he0

theorem step4a_covector_decompose
    (u : V →ₗ[ℝ] ℝ) (e v : V) (he : u e ≠ 0) :
    ∃ a : ℝ, ∃ w : V, v = a • e + w ∧ u w = 0 := by
  refine ⟨u v / u e, v - (u v / u e) • e, ?_, ?_⟩
  · abel
  · rw [map_sub, map_smul, smul_eq_mul]
    field_simp

theorem step4a_rank_one_split
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam a : ℝ)
    (e w : V) (hs : ∀ v z, h v z = h z v)
    (he : ∀ z, h e z = u z) (hw : u w = 0) :
    step4aRankOne h u lam (a • e + w) (a • e + w) =
      a^2 * (u e * (1 - lam * u e)) + h w w := by
  have hwe : h w e = 0 := by rw [hs w e, he, hw]
  unfold step4aRankOne
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, he, hwe, hw]
  ring

theorem step4a_rank_one_subcritical
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ) (e : V)
    (hs : ∀ v w, h v w = h w v) (hp : ∀ v, v ≠ 0 → 0 < h v v)
    (he : ∀ w, h e w = u w) (he0 : e ≠ 0) (hc : lam * u e < 1) :
    ∀ v, v ≠ 0 → 0 < step4aRankOne h u lam v v := by
  intro v hv0
  have hd := step4a_dual_positive h u e hp he he0
  have hpos : 0 < u e * (1 - lam * u e) := mul_pos hd (sub_pos.mpr hc)
  obtain ⟨a,w,hv,hw⟩ := step4a_covector_decompose u e v (ne_of_gt hd)
  rw [hv, step4a_rank_one_split h u lam a e w hs he hw]
  by_cases hw0 : w = 0
  · have ha : a ≠ 0 := by
      intro ha
      apply hv0
      rw [hv, ha, hw0]
      simp
    rw [hw0]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
    exact mul_pos (sq_pos_of_ne_zero ha) hpos
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg a) hpos.le) (hp w hw0)

theorem step4a_rank_one_critical_psd
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ) (e : V)
    (hs : ∀ v w, h v w = h w v) (hp : ∀ v, v ≠ 0 → 0 < h v v)
    (he : ∀ w, h e w = u w) (he0 : e ≠ 0) (hc : lam * u e = 1) :
    ∀ v, 0 ≤ step4aRankOne h u lam v v := by
  intro v
  have hd := step4a_dual_positive h u e hp he he0
  obtain ⟨a,w,hv,hw⟩ := step4a_covector_decompose u e v (ne_of_gt hd)
  rw [hv, step4a_rank_one_split h u lam a e w hs he hw]
  simp only [hc, sub_self, mul_zero, zero_add]
  by_cases hw0 : w = 0
  · simp [hw0]
  · exact (hp w hw0).le

theorem step4a_rank_one_supercritical_negative
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ) (e : V)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (he : ∀ w, h e w = u w)
    (he0 : e ≠ 0) (hc : 1 < lam * u e) :
    step4aRankOne h u lam e e < 0 := by
  rw [step4a_rank_one_dual_direction h u lam e he]
  exact mul_neg_of_pos_of_neg (step4a_dual_positive h u e hp he he0) (sub_neg.mpr hc)

theorem step4a_rank_one_kernel_positive
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (v : V) (hv : u v = 0) (hv0 : v ≠ 0) :
    0 < step4aRankOne h u lam v v := by
  rw [step4a_rank_one_unchanged_on_kernel h u lam v v hv]
  exact hp v hv0

theorem step4a_rank_one_offcritical_nondegenerate
    (h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ) (lam : ℝ) (e : V)
    (hs : ∀ v w, h v w = h w v) (hp : ∀ v, v ≠ 0 → 0 < h v v)
    (he : ∀ w, h e w = u w) (hc : lam * u e ≠ 1)
    (v : V) (hrad : ∀ w, step4aRankOne h u lam v w = 0) : v = 0 := by
  have hve : step4aRankOne h u lam v e = (1 - lam * u e) * u v := by
    unfold step4aRankOne
    rw [hs v e, he v]
    ring
  have hz := hrad e
  rw [hve] at hz
  have huv : u v = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hc))
  have hh : h v v = 0 := by
    simpa [step4aRankOne, huv] using hrad v
  by_contra hv
  exact (ne_of_gt (hp v hv)) hh

theorem step4a_covector_kernel_dim_three
    (u : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (e : Fin 4 → ℝ) (he : u e ≠ 0) :
    Module.finrank ℝ (LinearMap.ker u) = 3 := by
  have hs : Function.Surjective u := by
    intro r
    refine ⟨(r / u e) • e, ?_⟩
    rw [map_smul, smul_eq_mul]
    field_simp
  have hr := LinearMap.finrank_range_add_finrank_ker u
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at hr
  have hd : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  rw [hd] at hr
  omega

end MicroMacro

#print axioms MicroMacro.step4a_rank_one_symm
#print axioms MicroMacro.step4a_dual_positive
#print axioms MicroMacro.step4a_covector_decompose
#print axioms MicroMacro.step4a_rank_one_split
#print axioms MicroMacro.step4a_rank_one_subcritical
#print axioms MicroMacro.step4a_rank_one_critical_psd
#print axioms MicroMacro.step4a_rank_one_supercritical_negative
#print axioms MicroMacro.step4a_rank_one_kernel_positive
#print axioms MicroMacro.step4a_rank_one_offcritical_nondegenerate
#print axioms MicroMacro.step4a_covector_kernel_dim_three
