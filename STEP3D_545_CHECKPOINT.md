# Step 3D — final verified 545-declaration checkpoint (2026-12-02)
Source beecb48fac48e47af6363d962289b705faa954df; push #267 (46840896677) and PR #268 (46840906634) passed. 545/545 exact dependency agreement, 455 theorems, 90 definitions, 526 preceding entries unchanged, all 28 preceding ledgers passed. Allowed axioms: Classical.choice, Quot.sound, propext. No unauthorized reported axioms or sorryAx. [Final audit ledger](STEP3D_545_AXIOM_AUDIT.tsv).

All 19 nonflat benchmark declarations verified. Actual constructed inverse, Christoffel coefficients and connection derivatives are used. Coordinate Riemann/Ricci/scalar/Einstein values at origin are nontrivial; actual chart Einstein divergence is zero on the full domain. Full analytic curvature profiles in the benchmark document are not all separately formalized.

## Frozen source and prior ledger manifest
| File | Git blob SHA |
|---|---|
| Covariance.lean | 8481ef5c36f41b016b9fe5d99c9747fea0cbb71e |
| STEP2_AXIOM_AUDIT.tsv | 039482d1eaae0d6291a31bc582f3b20dafda11cb |
| STEP3A_AXIOM_AUDIT.tsv | bb169a74488b7b0c92621c2b95657d6a9e08074d |
| STEP3B_AXIOM_AUDIT.tsv | 8b22fb8748dcd7961442873bd93a6cdf62ac4aa1 |
| STEP3C_309_AXIOM_AUDIT.tsv | 2b2420015eb8d7a24e2c11369a58d0e2a14ef7c2 |
| STEP3C_AXIOM_AUDIT.tsv | 38e99b63b53e93bf18b1cae44640a8da043a8273 |
| STEP3D_335_AXIOM_AUDIT.tsv | 552b4e921b8ba1c6e22f6b5cab809be11614a76d |
| STEP3D_341_AXIOM_AUDIT.tsv | 4a58084e642d1035d70ff7661de2b3455a062ee6 |
| STEP3D_358_AXIOM_AUDIT.tsv | 714b0e108ee73fd28f26d2236372659244f43fd0 |
| STEP3D_379_AXIOM_AUDIT.tsv | cb1745914bf7112493e4a0bfa7af5fd07d46d872 |
| STEP3D_393_AXIOM_AUDIT.tsv | 20eddd6d61e65e6dc3ce15d059d4b6888b3f3f68 |
| STEP3D_402_AXIOM_AUDIT.tsv | d00c7f77e78b628cbc3e223eddd3b128f21f2552 |
| STEP3D_412_AXIOM_AUDIT.tsv | 3773209104941a4afb9f2ca8443165ae1bf611dd |
| STEP3D_421_AXIOM_AUDIT.tsv | bc1c23c4856e977f1c3a5c9d83cf378cc4024c96 |
| STEP3D_427_AXIOM_AUDIT.tsv | 22e1125a3ef8487d1963533ca26093b74a34725c |
| STEP3D_432_AXIOM_AUDIT.tsv | 10b6df435ecf1b2d9ef998840977d3c71227055e |
| STEP3D_436_AXIOM_AUDIT.tsv | ad625a408439c5e4185972b0067d4110d12e29df |
| STEP3D_439_AXIOM_AUDIT.tsv | 58a39c2452fa353c80ddd6496cd751c66eb0332c |
| STEP3D_444_AXIOM_AUDIT.tsv | 14c1ad0eb57f28ad36e8ad8937fe0f9ce041668a |
| STEP3D_448_AXIOM_AUDIT.tsv | c7296e384e2c48555312a98cff1c9331e257ba78 |
| STEP3D_458_AXIOM_AUDIT.tsv | 883d80e6e665df7ea81673630990c7b41c699a28 |
| STEP3D_467_AXIOM_AUDIT.tsv | b79262c7646efdf2119dcca3062f9a6fb2136294 |
| STEP3D_472_AXIOM_AUDIT.tsv | 95c4a9636274b29bedf0b6a0d410f056d3240c62 |
| STEP3D_478_AXIOM_AUDIT.tsv | 7aad22abbdf9155310bd98c7562603520c37da03 |
| STEP3D_486_AXIOM_AUDIT.tsv | e4dc4159fc21628c8e9104494e3c191b13aebe6d |
| STEP3D_490_AXIOM_AUDIT.tsv | 3d886f891ecf7fd51b1b0b7a8f3028e1a87ac8e6 |
| STEP3D_501_AXIOM_AUDIT.tsv | 0df290e463f0ab67c736887d8c0df15988bf328c |
| STEP3D_508_AXIOM_AUDIT.tsv | 53281bc55d36743dfa722e6677a6b9e044717d98 |
| STEP3D_526_AXIOM_AUDIT.tsv | 5f586c757b008a7cee57166219f90666a206c857 |
| Step3A.lean | c3ff5a4b4a4f23ee79bfa2342a68d35780fae98e |
| Step3B.lean | c68a9e0892b80328c265a69d10e2ce3d00ceccef |
| Step3C.lean | 25b402a6b02162e40eb0be70c58259c8327d7822 |
| Step3CAtlas.lean | 7064bd7cd8094e191a6a710e16c3b0fbb930a340 |
| Step3CIntrinsic.lean | 31b3505564fbba2a52d77e9d64e453a70103ee96 |
| Step3CLeviCivita.lean | a4ce60ffff2f7619d04c4a4ccffa61ded28883a4 |
| Step3CManifold.lean | 4121d3efe10ccb38f62e8f20f008bc505ebfa006 |
| Step3CSmooth.lean | 62085d8fb1b7ddc790d45db32426d6da6868b50c |
| Step3D.lean | 4ebb428a44a86474559a781ed1ff7a0086f0ecea |
| Step3DBianchi.lean | 0dac2ab381a1d6c4dc6adb4027922639301cec5f |
| Step3DBianchiIntrinsic.lean | 4ae548558d1f63f59ebab784d09442946c9174b8 |
| Step3DBianchiMetric.lean | 361fdf34b5105474f7d9c9162d13fa9ca011fe3c |
| Step3DBianchiTensor.lean | 352f71ab5a37314060e2eae8b6f66446487286e3 |
| Step3DClosure.lean | c04e19c9d98bc5477002b2d80a9043d8a47cf5fc |
| Step3DContractedBianchi.lean | 7455ce427a5c8367e0448485e04cdf61a7c5f2ac |
| Step3DContractionAlgebra.lean | e68d80e36c6d5724856743bd2592b01e88e2fedf |
| Step3DDerivativeTransport.lean | 975480071e46adddc46ae9f3b15499130dd78783 |
| Step3DDifferentialBianchi.lean | c4c205d8f91c3b5148f4c7c081964d15d1f6c75c |
| Step3DEinsteinConservation.lean | 82d9d6ba9a16bee0f6d648ddbd1c6bdbf004847a |
| Step3DIntrinsic.lean | 1d5527c0652bd7e47e2b1328b3bdf7e307c420b1 |
| Step3DLoweredDerivative.lean | 7f2e86f24e5755b530ea55ee095bd3fce37020d8 |
| Step3DNonflatBenchmark.lean | c2559d91f48ad38e5384f4f2bd00eb9acd054170 |
| Step3DRealization.lean | 859a7aef85b21275bce33e73547fc153e30cf2fa |
| Step3DRicci.lean | 740bddff728a20f027c814c3efc7ae37e0fa0e61 |
| Step3DRicciAtlas.lean | d665904413a6e666bbb0b4f02968613379c69983 |
| Step3DRicciDerivative.lean | 729d99897099b00772df0f3dfc24437790216498 |
| Step3DRicciIntrinsic.lean | 9e31f9e8dfa2882827987a86a3dd057e703a562a |
| Step3DScalar.lean | 0e496de1d5a61b33749c759c6e4567aa266ffe9f |
| Step3DScalarAtlas.lean | 39f66ec63dc3369b39a84fdcfa15658601a2d638 |
| Step3DScalarDerivative.lean | f5b489ee34123dda48a2b1ca2fa55d7bdf6f5155 |
| Step3DSymmetry.lean | d339d285b5e33b3e6385dd6b8075493b19462738 |
| Step3DTensor.lean | f079a229c295a32d1cccbab7409b4fdbf9f77145 |
| lakefile.toml | 6f4d9a7ce057cd70076bbd92573062049f3283bc |
| lean-toolchain | c00a53503cc3cc776c290056ed21ce7e5d80b083 |

The new workflow compares all 545 dependencies with the final ledger and freezes mathematical source and prior ledgers by hash. Its own successful CI and PR merge remain release gates.
