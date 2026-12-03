# Option B — exact invariant-form classification at the hexagonal fixed point

Status: analytical derivation, independently checked with exact symbolic matrix algebra; not yet formalized in Lean. This refines the previous spectral-theorem proof plan without adding assumptions. The current 643 declarations must pass before implementing it.

Let D=diag(P,Q) on the four-dimensional tangent representation (phase, shape), with P=[[0,-1],[1,1]] and Q=[[0,-1],[1,-1]]. These are exactly the two blocks of step4bHexAction. D^3=diag(-I2,I2). If a real symmetric matrix G satisfies D^T G D=G, then invariance under D^3 forces the mixed 2×2 blocks to vanish: each equals its own negative. Solving the two remaining symmetric 2×2 congruences gives the entire invariant family
G(a,b)=[[a,a/2,0,0],[a/2,a,0,0],[0,0,b,-b/2],[0,0,-b/2,b]].
Conversely every such matrix is invariant. The eigenvalues are a/2, 3a/2, b/2, 3b/2, and det G=9 a² b²/16. Therefore nondegenerate invariant forms have positive determinant and exactly zero, two or four negative eigenvalues. In particular neither index one nor index three is possible. Degeneracy occurs exactly when a or b is zero. This is stronger than just absence of a real invariant tangent line: it explicitly classifies all invariant symmetric forms in this representation and avoids an additional spectral existence lemma.

Exact symbolic verification: solve the ten independent scalar equations in D^T G D-G=0 for a generic symmetric 4×4 G with ten variables. The solution leaves two independent parameters with off-diagonal entries as above; determinant and eigenvalues agree. Reproduce independently in Lean using explicit finite matrices, entry extraction, linear combinations, converse and determinant evaluation. Connect to Step 3A hasLorentzSignature using determinant congruence and the negative determinant of the Minkowski metric. Do not assume a negative eigenline or metric ansatz in the theorem.

Scope: this is an obstruction at the specified isotropy representation, not a proof of actual Lorentzian spacetime emergence, global topology, a physical clock or a novel fundamental law. The tangent identification for the actual variable-shape toroidal manifold, invariant positive QGT and literature originality comparison remain outstanding. The result follows from familiar finite-group representation algebra; originality of this application is unestablished.

## Implementation candidate
The 643 entry gate passed. See Step4AHexInvariant.lean for the new candidate proof, including the actual Step 3A signature obstruction. Certification requires paired CI.
