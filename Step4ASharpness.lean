import Step4AQuantitativeObstruction

/-! Sharpness of the squared bilinear defect estimate. Construct a
rank-one perturbation of the actual invariant quantum metric. No
operator norm library or extra physical assumption is required. -/
namespace MicroMacro
local notation "V4" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "B4" => (V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ)

theorem step4b_positive_pair_nonnegative (h : B4)
    (hp : ∀ u, u ≠ 0 → 0 < h u u) (u : V4) : 0 ≤ h u u := by
  by_cases hu : u = 0
  · subst u
    simp
  · exact (hp u hu).le

theorem step4b_positive_pair_cauchy (h : B4)
    (hs : ∀ u v, h u v = h v u)
    (hp : ∀ u, u ≠ 0 → 0 < h u u) (u v : V4) :
    (h u v)^2 ≤ h u u*h v v := by
  by_cases hv : v = 0
  · subst v
    simp
  · let p := h v v
    let c := h u v
    have hpp : 0 < p := hp v hv
    have H := step4b_positive_pair_nonnegative h hp (p • u-c • v)
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at H
    rw [hs v u] at H
    change 0 ≤ p*(p*h u u-c*c)-c*(p*c-c*p) at H
    have H' : 0 ≤ p*(p*h u u-c^2) := by nlinarith only [H]
    change c^2 ≤ h u u*p
    by_contra! Hbad
    have Hneg : p*h u u-c^2 < 0 := by linarith only [Hbad]
    exact (not_lt_of_ge H') (mul_neg_of_pos_of_neg hpp Hneg)

theorem step4b_half_angle_projection_difference (h : B4)
    (hsym : ∀ u v, h u v = h v u)
    (hpos : ∀ u, u ≠ 0 → 0 < h u u)
    (t s u v : V4) (ht : h t t = 1) (hs : h s s = 1)
    (hc : h t s = 1/2) :
    4*(h t u*h t v-h s u*h s v)^2 ≤ 3*h u u*h v v := by
  let X := h t u
  let Y := h s u
  let A := X • t-Y • s
  let z := (3 : ℝ) • u-(4*X-2*Y) • t-(4*Y-2*X) • s
  have hA : h A A = X^2+Y^2-X*Y := by
    dsimp only [A]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym s t, ht, hs, hc]
    ring
  have hz : h z z = 9*h u u-12*(X^2+Y^2-X*Y) := by
    dsimp only [z]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym u t, hsym u s, hsym s t, ht, hs, hc]
    dsimp only [X,Y]
    ring
  have hzn := step4b_positive_pair_nonnegative h hpos z
  rw [hz, ← hA] at hzn
  have hAu : 4*h A A ≤ 3*h u u := by linarith only [hzn]
  have hAv : h A v = h t u*h t v-h s u*h s v := by
    dsimp only [A,X,Y]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have H := step4b_positive_pair_cauchy h hsym hpos A v
  rw [hAv] at H
  have hv := step4b_positive_pair_nonnegative h hpos v
  calc
    _ ≤ 4*(h A A*h v v) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = (4*h A A)*h v v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAu hv

def step4bSharpForm (h : B4) (t : V4) (a b : ℝ) : B4 :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℝ) (RingHom.id ℝ)
    (fun u v => b*h u v-(a+b)*h t u*h t v)
    (by
      intro u v w
      simp only [map_add, LinearMap.add_apply]
      ring)
    (by
      intro r u v
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
      ring)
    (by
      intro u v w
      simp only [map_add]
      ring)
    (by
      intro r u v
      simp only [map_smul, RingHom.id_apply, smul_eq_mul]
      ring)

theorem step4b_sharp_form_apply (h : B4) (t : V4) (a b : ℝ) (u v : V4) :
    step4bSharpForm h t a b u v = b*h u v-(a+b)*h t u*h t v := rfl

theorem step4b_sharp_form_defect (h : B4) (D : V4 → V4)
    (hsym : ∀ u v, h u v = h v u)
    (hpos : ∀ u, u ≠ 0 → 0 < h u u)
    (hinv : ∀ u v, h (D u) (D v) = h u v)
    (hsurj : Function.Surjective D)
    (t : V4) (ht : h t t = 1) (hc : h t (D t) = 1/2)
    (a b : ℝ) (u v : V4) :
    4*(step4bSharpForm h t a b (D u) (D v)-step4bSharpForm h t a b u v)^2
      ≤ 3*(a+b)^2*h u u*h v v := by
  obtain ⟨s,hDs⟩ := hsurj t
  have hs : h s s = 1 := by rw [← hinv s s,hDs,ht]
  have hts : h t s = 1/2 := by
    rw [← hinv t s,hDs,hsym (D t) t,hc]
  have hpre (w : V4) : h t (D w) = h s w := by
    simpa only [hDs] using hinv s w
  have H := step4b_half_angle_projection_difference h hsym hpos t s u v ht hs hts
  simp only [step4b_sharp_form_apply, hinv, hpre]
  have he : b*h u v-(a+b)*h s u*h s v-(b*h u v-(a+b)*h t u*h t v) =
      (a+b)*(h t u*h t v-h s u*h s v) := by ring
  rw [he]
  calc
    _ = (a+b)^2*(4*(h t u*h t v-h s u*h s v)^2) := by ring
    _ ≤ (a+b)^2*(3*h u u*h v v) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
    _ = _ := by ring

theorem step4b_hex_quantum_half_angle_unit (x : ℝ) (hx : 0 < x)
    (hs : 3*x^2 = 4) (beta : ℝ) (hb : 0 < beta) :
    let h := step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x)
    let D := fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)
    ∃ t : V4, h t t = 1 ∧ h t (D t) = 1/2 := by
  dsimp only
  let h := step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x)
  let D := fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)
  let e : V4 := ((1,0),(0,0))
  have he : e ≠ 0 := by
    intro heq
    have H := congrArg (fun w : V4 => w.1.1) heq
    norm_num [e] at H
  have hp : 0 < h e e := step4b_hex_fixed_support_positive x hx beta hb e he
  have hinv (u v : V4) : h (D u) (D v) = h u v :=
    step4b_hex_fixed_support_metric_invariant x hx hs beta u v
  have hsym (u v : V4) : h u v = h v u :=
    step4b_chart_real_metric_symmetric step4bHexModes beta (step4bHexChartPoint x) u v
  have hd2 : D (D e) = D e-e := by
    dsimp only [D]
    simp only [step4b_hex_chart_direction x hx hs]
    apply Prod.ext
    · apply Prod.ext
      · change -(e.1.1+e.1.2) = -e.1.2-e.1.1
        ring
      · change -e.1.2+(e.1.1+e.1.2) = e.1.1+e.1.2-e.1.2
        ring
    · apply Prod.ext
      · change -(-e.2.1-e.2.2)-e.2.1 = (-e.2.1-e.2.2)-e.2.1
        norm_num [e]
      · change -e.2.1-e.2.2 = e.2.1-e.2.2
        norm_num [e]
  have H := hinv e (D e)
  rw [hd2,map_sub,hinv e e,hsym (D e) e] at H
  have hc : 2*h e (D e) = h e e := by linarith only [H]
  let k := Real.sqrt (h e e)
  have hk : k ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hks : k^2 = h e e := Real.sq_sqrt hp.le
  refine ⟨k⁻¹ • e, ?_, ?_⟩
  · change h (k⁻¹ • e) (k⁻¹ • e) = 1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hk] <;> nlinarith only [hks]
  · change h (k⁻¹ • e) (D (k⁻¹ • e)) = 1/2
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hk] <;> nlinarith only [hks,hc]

theorem step4b_hex_quantum_sharp_defect_exists (x : ℝ) (hx : 0 < x)
    (hs : 3*x^2 = 4) (beta : ℝ) (hb : 0 < beta) (a b : ℝ)
    (ha : 0 < a) (hb' : 0 < b) :
    let h := step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x)
    let D := fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)
    ∃ (t : V4) (g : B4),
      h t t = 1 ∧
      (∀ u v, g u v = g v u) ∧
      (∀ v, g t v = -a*h t v) ∧
      (∀ w, h t w = 0 → g w w = b*h w w) ∧
      (∀ u v, 4*(g (D u) (D v)-g u v)^2 ≤ 3*(a+b)^2*h u u*h v v) := by
  dsimp only
  let h := step4bChartRealMetric step4bHexModes beta (step4bHexChartPoint x)
  let D := fderiv ℝ (step4bModularChart 0 (-1) 1 1) (step4bHexChartPoint x)
  obtain ⟨t,ht,hc⟩ := step4b_hex_quantum_half_angle_unit x hx hs beta hb
  have hsym (u v : V4) : h u v = h v u :=
    step4b_chart_real_metric_symmetric step4bHexModes beta (step4bHexChartPoint x) u v
  have hpos (u : V4) (hu : u ≠ 0) : 0 < h u u :=
    step4b_hex_fixed_support_positive x hx beta hb u hu
  have hinv (u v : V4) : h (D u) (D v) = h u v :=
    step4b_hex_fixed_support_metric_invariant x hx hs beta u v
  refine ⟨t,step4bSharpForm h t a b,ht,?_,?_,?_,?_⟩
  · intro u v
    simp only [step4b_sharp_form_apply]
    rw [hsym u v]
    ring
  · intro v
    rw [step4b_sharp_form_apply,ht]
    ring
  · intro w hw
    rw [step4b_sharp_form_apply,hw]
    ring
  · exact step4b_sharp_form_defect h D hsym hpos hinv
      (step4b_hex_chart_derivative_surjective x hx hs) t ht hc a b

end MicroMacro

#print axioms MicroMacro.step4b_positive_pair_nonnegative
#print axioms MicroMacro.step4b_positive_pair_cauchy
#print axioms MicroMacro.step4b_half_angle_projection_difference
#print axioms MicroMacro.step4bSharpForm
#print axioms MicroMacro.step4b_sharp_form_apply
#print axioms MicroMacro.step4b_sharp_form_defect
#print axioms MicroMacro.step4b_hex_quantum_half_angle_unit
#print axioms MicroMacro.step4b_hex_quantum_sharp_defect_exists
