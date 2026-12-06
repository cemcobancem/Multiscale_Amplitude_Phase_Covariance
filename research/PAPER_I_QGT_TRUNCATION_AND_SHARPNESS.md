# Paper I — explicit normalized QGT truncation bound and sharpness certificate
6 December 2026. Analytical research note, not Lean certified. The active Step 4A branch and its candidate inventory are not modified by this note.

## 1. Normalized moment errors on the infinite lattice
For beta>0 and positive-definite Q let w_n=exp(-beta n^T Q n), Z=sum w_n, S_L={n: ||n||_infty<=L}, Z_L=sum_{S_L} w_n. The zero mode gives Z>=Z_L>=1 for L>=0. Let E and E_L denote the corresponding normalized expectations. For any real or complex score f define N_f,L=sum_{S_L} w_n f(n), T_f=sum_{outside S_L} w_n |f(n)|, M_f=sum_all w_n |f(n)|, and T_0=Z-Z_L. Assume the moments are absolutely summable. The exact identity
 E f - E_L f = (sum_{outside} w_n f(n) - T_0 E_L f)/Z
implies
 |E f - E_L f| <= (T_f+T_0 |E_L f|)/Z <= T_f+T_0 M_f =: e_f.
No lower estimate for Z besides the zero mode is required; the first bound is more useful numerically if the finite expectation is known.

## 2. Error for the complex quantum geometric tensor
For a tangent direction u define A_u(n)=-(beta/2)n^T (dQ[u]) n and B_u(n)=n^T dtheta[u]. Set s_u=A_u+i B_u, with the convention that the inner product is conjugate-linear in its first argument. The centered tensor is
 QGT(u,v)=E(conj(s_u)s_v)-conj(E s_u) E s_v.
Its finite-support counterpart is the same expression using E_L. For the product score f=conj(s_u)s_v, the identity above and product subtraction give
 |QGT(u,v)-QGT_L(u,v)| <= e_f + M_{s_v} e_{s_u} + M_{s_u} e_{s_v}.
Indeed, normalized means are bounded by their corresponding M because Z,Z_L>=1. This estimate also bounds each real and imaginary tensor component. It does not assume that the rectangular cutoff is modular invariant.

On a compact chart set K, Q>=m I for some m>0. For beta fixed positive, c=beta*m; for beta in a compact positive interval use its positive lower endpoint in c and its upper endpoint in score bounds. For unit coordinate directions on K, |s_u(n)| <= C_2(1+||n||)^2 and |conj(s_u)s_v| <= C_2^2(1+||n||)^4. Define for each r the finite constant J_r=sup_{t>=0}(1+t)^r exp(-c t^2/2). Then the tail of any score bounded by C_r(1+||n||)^r is bounded by
 B_r(L)=8 C_r J_r exp(-c(L+1)^2/2) [(L+1)/(1-q)+q/(1-q)^2],
 q=exp(-c(L+1)/2).
This follows by counting 8k lattice sites on each max-norm shell k>=1 and using k^2 >= (L+1)^2+(L+1)j for k=L+1+j. For the total moments one may use M_f<=C_r+B_r(0). Apply the same estimate with r=0 and C_0=1 to T_0. Substituting into e_f and the covariance estimate yields a computable uniform QGT entry bound decaying as O((L+1) exp(-c(L+1)^2/2)) on K for fixed c and score constants. No claim about uniformity on the noncompact full shape space is made.

For the real 4x4 coordinate metric, if every entry error is bounded by epsilon, its Euclidean matrix operator error is at most 4 epsilon (via the Frobenius norm). Weyl's inequality then bounds each eigenvalue error by 4 epsilon. A numerically certified positive lower eigenvalue bound for the finite matrix exceeding 4 epsilon implies strict positivity of the limiting matrix at the chosen point. Independently, positivity at every chart point follows from the four witness modes using the centered variance identity and strictly positive lattice weights. This is an analytical argument until the infinite expectations and convergence are formalized. The error bound is for the QGT itself, not the physical spacetime metric.

## 3. Exact sharpness in the bilinear formulation
Let h be the positive invariant quantum metric at the hexagonal point, D its h-orthogonal stabilizer derivative, and t an h-unit vector entirely in the phase rotation plane. Write s=D^{-1}t, c=h(t,s)=1/2, d=sqrt(1-c^2)=sqrt(3)/2, and e=(s-c t)/d. Then (t,e) is an h-orthonormal pair. For arbitrary a,b>0 choose g(u,v)=b h(u,v)-(a+b)h(t,u)h(t,v). This gives negative eigenvalue -a in the t direction and positive eigenvalue b on its complement. Define F(u,v)=g(Du,Dv)-g(u,v). Its representative is (a+b)(P_t-P_s), where P_t and P_s are h-orthogonal rank-one projectors. On span(t,e), P_t-P_s has matrix [[d^2,-cd],[-cd,-d^2]], whose square is d^2 I. It vanishes on the orthogonal complement. Consequently
 |F(u,v)|^2 <= (a+b)^2 d^2 h(u,u)h(v,v).
Equality is attained by u=t and v=(t-c s)/d, both unit vectors, since (P_t-P_s)t=t-c s has norm d. Thus the least nonnegative r satisfying the squared bilinear bound is exactly sqrt(3)/2 (a+b). This directly proves sharpness in the same bilinear formulation as the candidate Lean theorem, without requiring a specific norm API.

For a general bilinear form F on a finite-dimensional h-inner product space, Riesz representation gives a unique operator A with F(u,v)=h(Au,v). The least nonnegative bound r for |F(u,v)|^2<=r^2 h(u,u)h(v,v) equals ||A||_h: Cauchy–Schwarz proves one direction, and testing with v=Au gives the other (the zero case is immediate). This supplies the analytical norm-equivalence bridge.

## 4. Formalization and publication gates
The next formal tasks are (i) certify the 807 candidate before extending it, (ii) express the sharpness witness and least-bound equivalence, (iii) establish the lattice summability/derivative convergence and normalized moment estimates, (iv) prove modular quotient compatibility, and (v) validate novelty against prior work. This note does not add any axiom or Lean declaration. Spectral perturbation, moment normalization, and Gaussian tail techniques are standard mathematical methods; the model-specific application requires originality review. There is no claim of a new physical law or experimental confirmation.
