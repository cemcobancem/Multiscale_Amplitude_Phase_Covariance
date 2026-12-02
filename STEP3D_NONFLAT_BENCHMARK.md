# Nonflat regression — verified benchmark (2 December 2026)

Consider the smooth Lorentzian warped product on $\mathbb R^4$, coordinates $(t,x,y,z)$, in dimensionless reference-length units,

$$
ds^2=-dt^2+dx^2+dy^2+f(x)^2dz^2,\qquad f(x)=1+x^2.
$$

For dimensionful coordinates use $f=1+(x/L)^2$ and restore curvature factors $L^{-2}$. Since $f>0$, the inverse is diagonal $(-1,1,1,f^{-2})$; $(\partial_t,\partial_x,\partial_y,f^{-1}\partial_z)$ is pseudo-orthonormal. Smoothness and nondegeneracy hold everywhere.

The only potentially nonzero Christoffel symbols are

$$
\Gamma^x_{zz}=-ff',\qquad\Gamma^z_{xz}=\Gamma^z_{zx}=f'/f.
$$

In the repository convention,

$$
R(\partial_x,\partial_z)\partial_z=-ff''\partial_x,\qquad R(\partial_x,\partial_z)\partial_x=(f''/f)\partial_z.
$$

Then $R_{xx}=-f''/f$, $R_{zz}=-ff''$, all other Ricci components vanish, and $\mathcal R=-2f''/f$. At $x=0$, $f=1,f'=0,f''=2$, so the $x$ component of $R(\partial_x,\partial_z)\partial_z$ is $-2$, $R_{xx}=R_{zz}=-2$, and $\mathcal R=-4$. Einstein components $G_{tt}=-f''/f,\ G_{yy}=f''/f,\ G_{xx}=G_{zz}=0$ are nonzero but divergence-free. This is a geometric benchmark, not a vacuum Einstein solution. For $f\equiv1$, all curvature vanishes.

## Formal acceptance — passed
Step3DNonflatBenchmark.lean, source beecb48fac48e47af6363d962289b705faa954df, passed #267 and #268. Verified smooth Lorentz metric, orthonormal frame, actual constructed inverse, metric partials, Christoffel coefficients, connection derivatives at the origin, Riemann/Ricci/scalar/Einstein origin values, and actual chart Einstein divergence everywhere. No expected curvature value is a hypothesis. Full analytic curvature profiles away from the origin above are not separately formalized as full-domain component formulas. No external experiment or physical field equation is claimed.
