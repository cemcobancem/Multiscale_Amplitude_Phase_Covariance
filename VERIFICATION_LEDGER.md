# Paper I verification ledger

## Step 3D checkpoint — 1 December 2026

Source 8cafe63b142fd1b00590827539e06a488ea02d81 passed [push #247](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46719986999) and [PR #248](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46720001624). 508 explicit targets (423 theorems, 85 definitions), exact cross-run dependency agreement, 26 prior ledgers passed. [508 ledger](STEP3D_508_AXIOM_AUDIT.tsv); [checkpoint](STEP3D_508_CHECKPOINT.md); [scope review](STEP3D_FINAL_REVIEW.md). Main remains at Step 3C. Final nonflat/representative/tensoriality closure and consolidation pending. No new physics claim.

## Step 3C checkpoint — 27 November 2026

Commit 9f174c8fde55d87b76eb8faa3861d153d22f8b90 passed push [46048362407](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46048362407) and PR [46048372589](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46048372589). All 323 explicit targets (268 theorems, 55 definitions) audited; zero forbidden dependencies, exact cross-run agreement and all four prior ledgers matched. See [baseline](STEP3C_BASELINE_V1.0.md), [permanent ledger](STEP3C_AXIOM_AUDIT.tsv) and [mathematical review](STEP3C_MATHEMATICAL_REVIEW.md). Source verified; documentation consolidation only; not merged. No Step 3D.

## Step 3B checkpoint — 27 November 2026

Commit 968fcced30d9d075f43086e5853e88fca9915356 passed runs [45971179929](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45971179929) and [45971186228](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45971186228). All 217 declarations (179 theorems, 38 definitions) audited; all 198 prior dependencies preserved. See [baseline](STEP3B_BASELINE_V1.0.md) and [permanent ledger](STEP3B_AXIOM_AUDIT.tsv). Integration runs 45975511940 and 45975520822 passed all 217 dependencies. Owner-approved PR #19 was merged at 5305cade10937f07f1d6650a2f74687e63e10ef9. Fresh main verification: [45977563890](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45977563890).

## Step 3A checkpoint — 27 November 2026

Commit 998ba9d458368e983eec67dfe66226ff88e24009 passed runs [45957818623](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45957818623) and [45957824531](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45957824531). All 198 declarations (162 theorems, 36 definitions) audited, all 174 Step 2 dependencies unchanged. See [baseline](STEP3A_BASELINE_V1.0.md) and [expanded ledger](STEP3A_AXIOM_AUDIT.tsv). Integration runs 45963972578 and 45963979722 passed all 198 dependencies. Owner-approved PR #18 was merged at 74579c4d78c6adc37a507e20b111ef279056be20. Fresh main verification: [45968623539](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45968623539).

## Step 2 checkpoint — 27 November 2026

146 theorems and 28 definitions at ad2cf37bae34970a403d5782f8b613bd6c446828 passed both push and PR verification. See [baseline and evidence](STEP2_BASELINE_V1.0.md) and [individual dependencies](STEP2_AXIOM_AUDIT.tsv). Both consolidation runs (45948547155 and 45948556704) also passed with identical declaration dependencies. Owner-approved PR #17 was merged at 8bd9a1bcaeb2f297a890f364d75ede9ac9fb5c1a. Fresh main verification: [45955201543](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45955201543).

## Historical ledger (26 November 2026; superseded status)

The 30-theorem geometry extension passed at commit 5d98659ed9d562a86d4cb5219eda2483c631817f (run 45882532312). The 34-theorem extension passed at bbdeef2a585abb02c926049b08eda8dd9586b45b (run 45882680413). Both used Lean 4.24.0 and Mathlib v4.24.0; all theorem dependencies were restricted to propext, Classical.choice, Quot.sound. No Lean errors or warnings were reported. The proof-verification artifacts contain the axiom logs and resolved manifest.

## Manuscript-to-proof correspondence

| Claim | Verified 34-theorem checkpoint | New extension (pending CI) | Remaining scope |
|---|---|---|---|
| Weighted covariance and nested coarse-graining | weighted_covariance, weighted_cross_covariance, nested_shift, nested_monotonicity, amplitude_phase_tensor | — | Package as intrinsic tensors / arbitrary partitions |
| Projective geometry and Fisher score | projective_block_gram, fisher_quarter_split, ensemble_normalized_weight_derivative | normalized_log_score | Construct normalized smooth projective map and differential intrinsically |
| Phase curvature and bound | finite_complex_gram_bound, finite_curvature_bound, phase_curvature_line_derivative | — | Compose the horizontal Gram and actual exterior derivative into manifold theorem |
| Residual stress and energy conditions | stress_reconstruction, residual_null_energy, ensemble_energy_flux_causal | — | Coordinate-free tensor and observer formulation |
| Conservation | flat_scalar_divergence_jet, flat_scalar_on_shell_jet | covariant_scalar_divergence_jet, covariant_ensemble_on_shell_jet | Establish product-rule expansion for Levi-Civita connection on Lorentzian manifold |
| Closure obstruction | no_mean_only_closure | affine_plane_wave_derivatives, plane_wave_mass_shell, plane_wave_kinetic_component, counterpropagating_stress_witness | Integrate explicit fields, mean inputs and stress into a single universal counterexample theorem |
| Arithmetic heat-trace benchmark | not formalized | finite_heat_trace_tail, laplace_remainder_interval | Prime counting, summation by parts, infinite limits, RH implication, asymptotic remainder |

The new extension has nine candidate declarations, for 43 total. Verification is pending. The verified baseline does not prove the physical hypothesis, spacetime emergence, or Riemann Hypothesis. The arithmetic theorem in the manuscript is conditional on the RH prime-counting estimate and remains separate from the scalar-field results. No unpublished manuscript is included in this public repo.
