# Paper I — Lean verification

## Current checkpoint — 1 December 2026

508 explicit targets (423 theorems, 85 definitions) verified at 8cafe63b142fd1b00590827539e06a488ea02d81. Both [#247](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46719986999) and [#248](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/46720001624) passed; 508/508 matching dependencies, 26 historical ledgers passed, no unauthorized reported axioms. [Permanent ledger](STEP3D_508_AXIOM_AUDIT.tsv), [source manifest](STEP3D_508_CHECKPOINT.md), [scope review](STEP3D_FINAL_REVIEW.md). New freeze workflow CI pending. Build: lake update; lake exe cache get; lake build; lake env lean Step3DDerivativeTransport.lean. Historical instructions below apply to their original checkpoints. No final Step 3D release or physical proof yet.

## Step 3B certified mathematical checkpoint

[Step 3B v1.0](STEP3B_BASELINE_V1.0.md): 179 theorems and 38 definitions passed both corrected runs. Full regression against both prior ledgers; [217-declaration permanent ledger](STEP3B_AXIOM_AUDIT.tsv). Both consolidation runs passed and owner-approved PR #19 was merged into main. See the baseline for fresh main CI.

## Step 3A certified mathematical checkpoint

See [Step 3A v1.0](STEP3A_BASELINE_V1.0.md): 162 theorems and 36 definitions passed both corrected runs, with full Step 2 regression. The [198-declaration ledger](STEP3A_AXIOM_AUDIT.tsv) records exact dependencies. Both consolidation runs passed, and owner-approved PR #18 was merged. See the baseline for fresh main verification.

## Step 2 checkpoint

See [Step 2 v1.0 baseline](STEP2_BASELINE_V1.0.md) for the frozen source, reproducibility details and both successful 174-declaration audits. [Declaration-level dependencies](STEP2_AXIOM_AUDIT.tsv) are preserved in version control. Both integration audits passed and PR #17 was merged with owner approval. The baseline document links the fresh main verification run.

## Historical notes (superseded by the current checkpoint)

Companion formal algebra for the research manuscript on multiscale amplitude–phase covariance.

## Verified baseline (14 theorems)
Commit `27ba94aa7ab2bf9df44ece5fe239adb028d82fd7` passed both the push and pull-request workflows on 2026-11-26. Actual Lean 4.24.0 logs confirm all 14 declarations and the axiom audit, with only `propext`, `Classical.choice`, `Quot.sound`. See [run 45881278544](https://github.com/cemcobancem/Multiscale_Amplitude_Phase_Covariance/actions/runs/45881278544) and its proof-verification artifact.

## Extension (9 additional statements; verification pending)
The candidate additions formalize finite amplitude/phase tensor reconstruction and positivity, pointwise trace reversal, null energy, real and imaginary horizontal Gram components, the summed projective block identity, the Fisher splitting algebra and a conditional curvature inequality. Their precise hypotheses are in the source. The last result assumes the Gram bound and the curvature identification; it does not formally prove those differential-geometric steps.

Full differential geometry, covariant conservation, the on-shell field construction, and the analytic RH heat-trace theorem are still outside the verified scope. These are mathematical identities for classical scalar-field ensembles, not a proof of physical unification. The unpublished manuscript is not in this public repository.

## Reproduce
```sh
lake update
lake exe cache get
lake build
lake env lean Covariance.lean
lake env lean Step3A.lean
lake env lean Step3B.lean
```
CI audits every listed theorem against standard Lean axioms and archives the resolved manifest and logs. The extension is verified only when its own commit passes.
