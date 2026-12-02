import Step3DClosure

/-! A concrete nonflat metric regression: ds² = -dt² + dx² + dy² +
(1+x²)² dz². All coefficients use the actual constructed inverse and
actual Frechet derivatives. This is a mathematical benchmark, not a
proposed physical solution of Einstein's equations. -/
namespace MicroMacro
open scoped BigOperators Topology Manifold ContDiff
open Filter Set Bundle
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
local notation "E4" => (Fin 4 → ℝ)
local notation "P1" => (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) : E4 →L[ℝ] ℝ)

noncomputable def benchmarkWarp (x : E4) : ℝ := 1 + x 1 ^ 2

noncomputable def benchmarkMetric (x : E4) (i j : Fin 4) : ℝ :=
  if i = 3 ∧ j = 3 then benchmarkWarp x ^ 2 else minkowskiMetric i j

theorem benchmark_warp_positive (x : E4) : 0 < benchmarkWarp x := by
  unfold benchmarkWarp
  positivity

theorem benchmark_metric_symmetric (x : E4) (i j : Fin 4) :
    benchmarkMetric x i j = benchmarkMetric x j i := by
  by_cases h : i = 3 ∧ j = 3
  · have h' : j = 3 ∧ i = 3 := ⟨h.2, h.1⟩
    simp only [benchmarkMetric, if_pos h, if_pos h']
  · have h' : ¬ (j = 3 ∧ i = 3) := fun q => h ⟨q.2, q.1⟩
    simp only [benchmarkMetric, if_neg h, if_neg h']
    exact minkowski_symmetric i j

theorem benchmark_metric_regular (x : E4) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => benchmarkMetric y i j) x := by
  by_cases h : i = 3 ∧ j = 3
  · simp only [benchmarkMetric, if_pos h, benchmarkWarp]
    fun_prop
  · simp only [benchmarkMetric, if_neg h]
    exact contDiffAt_const

/-- The explicit pseudo-orthonormal frame scales only the z slot. -/
noncomputable def benchmarkFrame (x : E4) : E4 ≃ₗ[ℝ] E4 where
  toFun u i := if i = 3 then u i / benchmarkWarp x else u i
  invFun u i := if i = 3 then u i * benchmarkWarp x else u i
  left_inv u := by
    funext i
    by_cases h : i = 3
    · simp [h, ne_of_gt (benchmark_warp_positive x)]
    · simp [h]
  right_inv u := by
    funext i
    by_cases h : i = 3
    · simp [h, ne_of_gt (benchmark_warp_positive x)]
    · simp [h]
  map_add' u v := by
    funext i
    by_cases h : i = 3 <;> simp [h, add_div]
  map_smul' k u := by
    funext i
    by_cases h : i = 3 <;> simp [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem benchmark_frame_pair (x u v : E4) :
    coordinateMetricPair (benchmarkMetric x) (benchmarkFrame x u) (benchmarkFrame x v) =
      coordinateMetricPair minkowskiMetric u v := by
  have hf := ne_of_gt (benchmark_warp_positive x)
  simp [coordinateMetricPair, benchmarkMetric, benchmarkFrame, minkowskiMetric,
    Fin.sum_univ_succ]
  field_simp
  <;> ring

theorem benchmark_metric_signature (x : E4) : hasLorentzSignature (benchmarkMetric x) :=
  ⟨benchmarkFrame x, benchmark_frame_pair x⟩

/-- Explicit values of the actual matrix inverse, not a separately
assumed inverse field. -/
theorem benchmark_inverse_eval (x : E4) (i j : Fin 4) :
    coordinateMetricInverse benchmarkMetric x i j =
      if j = 3 then (if i = j then (1 : ℝ) else 0) / benchmarkWarp x ^ 2
      else minkowskiMetric i j := by
  have hw : benchmarkWarp x ≠ 0 :=
    ne_of_gt (benchmark_warp_positive x)
  have hf : benchmarkWarp x ^ 2 ≠ 0 :=
    pow_ne_zero _ hw
  have H := chart_constructed_inverse_at benchmarkMetric x
    (benchmark_metric_signature x) i j
  -- Expand the dimension-four sum once, before numerical evaluation.
  -- Do not recursively simplify Fin.sum_univ_succ.
  simp only [Fin.sum_univ_four, benchmarkMetric, minkowskiMetric] at H
  simp only [minkowskiMetric]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, Fin.val_natCast] at H ⊢ <;>
    first
    | exact H
    -- norm_num has already factored the zero product into a disjunction.
    | exact H.resolve_right hw
    | exact (mul_eq_zero.mp H).resolve_right hf
    -- Handle the diagonal even if norm_num has rewritten division as inverse.
    | exact (eq_div_iff hf).2 H
    | simpa only [one_div] using (eq_div_iff hf).2 H
    | linarith only [H]

theorem benchmark_warp_hasFDerivAt (x : E4) :
    HasFDerivAt benchmarkWarp ((2 * x 1) • P1) x := by
  have hp : HasFDerivAt (fun y : E4 => y 1) P1 x := (P1).hasFDerivAt
  have H := (hasFDerivAt_const (1 : ℝ) x).add (hp.mul hp)
  convert H using 1
  · funext y
    simp [benchmarkWarp, pow_two]
  · ext a
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    <;> ring

/-- Actual metric partials from differentiation of the warp factor. -/
theorem benchmark_metric_partial (x : E4) (k i j : Fin 4) :
    metricPartial benchmarkMetric x k i j =
      if k = 1 ∧ i = 3 ∧ j = 3 then 4 * benchmarkWarp x * x 1 else 0 := by
  by_cases h : i = 3 ∧ j = 3
  · have H := (benchmark_warp_hasFDerivAt x).mul (benchmark_warp_hasFDerivAt x)
    have hd : HasFDerivAt (fun y => benchmarkMetric y i j)
        (benchmarkWarp x • ((2 * x 1) • P1) +
          benchmarkWarp x • ((2 * x 1) • P1)) x := by
      simpa only [benchmarkMetric, if_pos h, pow_two] using H
    unfold metricPartial
    rw [hd.fderiv]
    rcases h with ⟨hi,hj⟩
    subst i
    subst j
    fin_cases k <;> norm_num [ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_natCast] <;> ring
  · have hd : HasFDerivAt (fun y : E4 => benchmarkMetric y i j)
        (0 : E4 →L[ℝ] ℝ) x := by
      have hc : HasFDerivAt (fun _ : E4 => minkowskiMetric i j)
          (0 : E4 →L[ℝ] ℝ) x := hasFDerivAt_const (minkowskiMetric i j) x
      simpa only [benchmarkMetric, if_neg h] using hc
    unfold metricPartial
    rw [hd.fderiv]
    simp [h]

/-- Closed-form coordinate connection for the actual constructed
inverse, from the verified Christoffel construction. -/
theorem benchmark_christoffel_eval (x : E4) (i j k : Fin 4) :
    metricChristoffel benchmarkMetric (coordinateMetricInverse benchmarkMetric) x i j k =
      if i = 3 ∧ j = 3 ∧ k = 1 then -2 * benchmarkWarp x * x 1
      else if ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∧ k = 3 then
        2 * x 1 / benchmarkWarp x
      else 0 := by
  have hf := ne_of_gt (benchmark_warp_positive x)
  simp only [metricChristoffel, christoffelFromJet, Fin.sum_univ_four,
    christoffelFirst, benchmark_inverse_eval, benchmark_metric_partial, minkowskiMetric]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.ext_iff, Fin.val_natCast] <;>
    field_simp [hf] <;> ring

theorem benchmark_christoffel_origin (i j k : Fin 4) :
    metricChristoffel benchmarkMetric (coordinateMetricInverse benchmarkMetric)
      (0 : E4) i j k = 0 := by
  rw [benchmark_christoffel_eval]
  simp [benchmarkWarp]

/-- Actual coefficient derivatives at the origin. The first
derivative of f is zero there, but its second derivative is not. -/
theorem benchmark_connection_partial_origin (a i j k : Fin 4) :
    curvatureConnectionPartial
      (metricChristoffel benchmarkMetric (coordinateMetricInverse benchmarkMetric))
      (0 : E4) a i j k =
      if a = 1 ∧ i = 3 ∧ j = 3 ∧ k = 1 then -2
      else if a = 1 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∧ k = 3 then 2
      else 0 := by
  let x : E4 := 0
  have hp : HasFDerivAt (fun y : E4 => y 1) P1 x := (P1).hasFDerivAt
  have hw := benchmark_warp_hasFDerivAt x
  have hm2 : HasFDerivAt (fun _ : E4 => (-2 : ℝ)) (0 : E4 →L[ℝ] ℝ) x :=
    hasFDerivAt_const (-2 : ℝ) x
  have hp2 : HasFDerivAt (fun _ : E4 => (2 : ℝ)) (0 : E4 →L[ℝ] ℝ) x :=
    hasFDerivAt_const (2 : ℝ) x
  have hn := (hm2.fun_mul hw).fun_mul hp
  have hinv : DifferentiableAt ℝ (fun y : E4 => (benchmarkWarp y)⁻¹) x :=
    hw.differentiableAt.fun_inv (ne_of_gt (benchmark_warp_positive x))
  have hd := (hp2.fun_mul hp).fun_mul hinv.hasFDerivAt
  have hneg : fderiv ℝ (fun y : E4 => -2 * benchmarkWarp y * y 1) x =
      (-2 : ℝ) • P1 := by
    rw [hn.fderiv]
    ext v
    simp [x, benchmarkWarp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hpos : fderiv ℝ (fun y : E4 => 2 * y 1 / benchmarkWarp y) x =
      (2 : ℝ) • P1 := by
    simp only [div_eq_mul_inv]
    rw [hd.fderiv]
    ext v
    simp [x, benchmarkWarp, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  unfold curvatureConnectionPartial
  simp_rw [benchmark_christoffel_eval]
  change fderiv ℝ (fun y : E4 => _) x (Pi.single a (1 : ℝ)) = _
  by_cases h1 : i = 3 ∧ j = 3 ∧ k = 1
  · simp only [if_pos h1]
    rw [hneg]
    fin_cases a <;> norm_num [h1, ContinuousLinearMap.smul_apply,
      Pi.single_apply, smul_eq_mul, Fin.ext_iff, Fin.val_succ, Fin.val_natCast]
  · by_cases h2 : ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∧ k = 3
    · simp only [if_neg h1, if_pos h2]
      rw [hpos]
      rcases h2 with ⟨hij, hk⟩
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
        subst i <;> subst j <;> subst k <;> fin_cases a <;>
        norm_num [ContinuousLinearMap.smul_apply, Pi.single_apply,
          smul_eq_mul, Fin.ext_iff, Fin.val_succ, Fin.val_natCast]
    · simp only [if_neg h1, if_neg h2]
      have hz : fderiv ℝ (fun _ : E4 => (0 : ℝ)) x = 0 :=
        (hasFDerivAt_const (0 : ℝ) x).fderiv
      rw [hz]
      fin_cases a <;> simp [h1, h2]

theorem benchmark_riemann_nonzero :
    coordinateRiemann
      (metricChristoffel benchmarkMetric (coordinateMetricInverse benchmarkMetric))
      (0 : E4) 1 3 3 1 = -2 := by
  norm_num [coordinateRiemann, benchmark_connection_partial_origin,
    benchmark_christoffel_origin, Fin.ext_iff, Fin.val_succ, Fin.val_natCast]

theorem benchmark_ricci_origin (i j : Fin 4) :
    coordinateRicci
      (metricChristoffel benchmarkMetric (coordinateMetricInverse benchmarkMetric))
      (0 : E4) i j = if i = j ∧ (i = 1 ∨ i = 3) then -2 else 0 := by
  simp only [coordinateRicci, coordinateRiemann, Fin.sum_univ_four,
    benchmark_connection_partial_origin, benchmark_christoffel_origin,
    zero_mul, sub_self, add_zero]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, Fin.val_natCast]

theorem benchmark_scalar_origin :
    coordinateScalarCurvature (coordinateMetricInverse benchmarkMetric (0 : E4))
      (metricChristoffel benchmarkMetric (coordinateMetricInverse benchmarkMetric))
      (0 : E4) = -4 := by
  simp only [coordinateScalarCurvature, Fin.sum_univ_four,
    benchmark_inverse_eval, benchmark_ricci_origin, benchmarkWarp, minkowskiMetric]
  norm_num [Fin.ext_iff, Fin.val_natCast]

theorem benchmark_einstein_nonzero :
    coordinateEinstein (benchmarkMetric (0 : E4))
      (coordinateMetricInverse benchmarkMetric (0 : E4))
      (metricChristoffel benchmarkMetric (coordinateMetricInverse benchmarkMetric))
      (0 : E4) 0 0 = -2 := by
  norm_num [coordinateEinstein, benchmark_ricci_origin,
    benchmark_scalar_origin, benchmarkMetric, minkowskiMetric, Fin.ext_iff, Fin.val_succ, Fin.val_natCast] <;> norm_num

/-- Actual chart Einstein tensor, not merely an independent component
array, satisfies the verified divergence identity on this metric. -/
theorem benchmark_constructed_conservation (x v : E4) :
    chartBilinearDivergenceInFrame
      (chartLocalEinsteinActual benchmarkMetric (chartConstructedCoefficients benchmarkMetric))
      (chartConstructedCoefficients benchmarkMetric) x (benchmarkFrame x) v = 0 := by
  exact chart_constructed_einstein_conservation benchmarkMetric Set.univ isOpen_univ
    x v (Set.mem_univ x) benchmark_metric_symmetric
    (fun y _ => benchmark_metric_signature y) (fun y _ => benchmark_metric_regular y)
    (benchmarkFrame x) (benchmark_frame_pair x)

end MicroMacro

#print axioms MicroMacro.benchmarkWarp
#print axioms MicroMacro.benchmarkMetric
#print axioms MicroMacro.benchmark_warp_positive
#print axioms MicroMacro.benchmark_metric_symmetric
#print axioms MicroMacro.benchmark_metric_regular
#print axioms MicroMacro.benchmarkFrame
#print axioms MicroMacro.benchmark_frame_pair
#print axioms MicroMacro.benchmark_metric_signature
#print axioms MicroMacro.benchmark_inverse_eval
#print axioms MicroMacro.benchmark_warp_hasFDerivAt
#print axioms MicroMacro.benchmark_metric_partial
#print axioms MicroMacro.benchmark_christoffel_eval
#print axioms MicroMacro.benchmark_christoffel_origin
#print axioms MicroMacro.benchmark_connection_partial_origin
#print axioms MicroMacro.benchmark_riemann_nonzero
#print axioms MicroMacro.benchmark_ricci_origin
#print axioms MicroMacro.benchmark_scalar_origin
#print axioms MicroMacro.benchmark_einstein_nonzero
#print axioms MicroMacro.benchmark_constructed_conservation
