# A partial overlap with a sharper constant

[Summary](../bending.md) · [Compact experiment](ball.md) · [Tests](results.md)

## 1. Exact transverse momentum law

Let $X_t$ be the reflected Hilbert state created by $B=f*\partial_1T^E_{11}$ at time $t/2$ and let $P_\perp=(P_2,P_3)$. Its squared norm is $D(t)$. The characteristic function of its normalized transverse momentum measure is $D(\sqrt{t^2+|z|^2})/D(t)$ by [the exact rotation identity](ball.md). Write $d\mu_t(E)=e^{-tE}d\mu(E)/D(t)$.

For any $k>0$ the precise fraction of the squared norm above transverse momentum $k$ is
$$
p_t(k)=\int\frac{E}{\sqrt{E^2+k^2}}\,
\exp[-t(\sqrt{E^2+k^2}-E)]\,d\mu_t(E). \tag{1}
$$
This is a mixture identity. Its integration variable need not be the joint energy of a state conditioned on the transverse momentum.

To verify it, first fix $E>0$. The two-dimensional Fourier transform in $z$ of $e^{-Er}/r$ for $r=\sqrt{t^2+|z|^2}$ is $2\pi e^{-t\omega}/\omega$, $\omega=\sqrt{E^2+|k|^2}$. Indeed $e^{-Er}/(4\pi r)$ solves $(-\Delta+E^2)G=\delta_0$ in three variables by the radial equation and the unit flux at zero. Fourier transforming the two transverse coordinates leaves a one-dimensional Green function $e^{-|t|\omega}/(2\omega)$. Take the negative derivative in $E$ and normalize at $z=0$. Polar integration gives the radial momentum density
$$
k E (1+t\omega)\omega^{-3}e^{-t(\omega-E)}
=-\frac{d}{dk}\left(\frac E\omega e^{-t(\omega-E)}\right).
$$
This is nonnegative with mass one. Integrating the probability laws gives (1) without a spatial integrability assumption at the lower energy edge.

For $c>0$ the scaled tail has the limit
$$
\boxed{p_t(c/\sqrt t)\longrightarrow
\begin{cases}
\exp[-c^2/(2\Gamma)]&\Gamma>0,\\
0&\Gamma=0 .
\end{cases}} \tag{2}
$$
Under $\mu_t$, $E\to\Gamma$ in probability. Rationalize the exponent as $-c^2/(\sqrt{E^2+c^2/t}+E)$. For zero edge this tends to minus infinity in probability, with prefactor at most one. For a positive edge use continuity. Both integrands are bounded by one. Equivalently $\sqrt t\,P_\perp$ converges in law to a two-dimensional normal with covariance $\Gamma I$, degenerate at zero if necessary.

## 2. A certificate using any one trial

Take a nonzero state $Y_t$ with transverse momentum support $|P_\perp|\ge c/\sqrt t$ and let
$$
\alpha_t=\frac{|\langle X_t,Y_t\rangle|^2}{D(t)\|Y_t\|^2}.
$$
Cauchy–Schwarz after projecting the first argument gives $\alpha_t\le p_t(c/\sqrt t)$. Therefore, under the [Ward assumptions](../recovery/ward.md),
$$
\boxed{\limsup_{t\to\infty}\alpha_t\ge p,\quad 0<p<1
\quad\Longrightarrow\quad m\ge\frac{c^2}{4\log(1/p)}.} \tag{3}
$$
For example a squared overlap of at least $1\%$ with $c=1/\sqrt b$ gives the lower bound $1/(4b\log 100)$, approximately $0.0543/b$. This is a target, with no such estimate established for continuum Yang–Mills. A finite annulus gives the tighter implicit test
$$
p\le e^{-c^2/(2\Gamma)}-e^{-C^2/(2\Gamma)},\qquad C>c .
$$
For a mixture interpret the lower mass bound as in [the earlier single-label argument](../recovery/test.md). The bound on a fraction of norm uses no rate of convergence to the limiting momentum law. The need to estimate the fraction in the interacting theory remains.

## 3. The constructive trial from the earlier free-field calculation

For the real massive scalar at Euclidean time $s=t/2$ the kernel of the time-zero prediction of $B$ is, by [the Wick calculation](../recovery/free.md),
$$
i(p_1+q_1)A_{11}(p,q)F(E_p+E_q,p+q)e^{-s(E_p+E_q)}.
$$
Here $A_{11}(0,0)=-m^2$ and $F$ is the smearing multiplier, or one for a separated point insertion. The corresponding trial at the reference plane, up to scale, is
$$
Y_t^0=\partial_1:\!\left(e^{(t/4m)\Delta}\phi_0\right)^2\!:(0).
$$
After multiplying by $-m^2 F(2m,0)e^{-mt}$ the relative error tends to zero by the same rescaling $p=u/\sqrt t$, $q=v/\sqrt t$ as in [Free](../recovery/free.md). The extra factor $i(u_1+v_1)/\sqrt t$ is common to both kernels and has finite, nonzero squared norm in the rescaled Gaussian integral. A projection onto a transverse annulus therefore captures asymptotically exactly the probability from (2) with $\Gamma=2m$. In particular $m=1$, $c=1$, $C=3$ gives
$$
e^{-1/4}-e^{-9/4}=0.6734015\ldots
$$
This number differs from the earlier three-dimensional radial band because the two transverse components alone are filtered. The formula can also be obtained from the two independent Gaussian momenta in the matched trial, since the extra derivative weight is longitudinal.

For Yang–Mills there is no elementary gauge-invariant scalar field $\phi_0$ specified by this calculation. A trial family to test would use spatially smoothed renormalized gauge-invariant scalars and centered products of two such smoothings, with a derivative in direction 1. Use distinct, separated Euclidean insertions within the positive half for products to avoid coincident-point definitions. Vary the widths as fixed multiples of $\sqrt{tb}$, apply smooth transverse Fourier filters supported away from zero, and retain the actual reflected Gram norm and cross correlations. Choosing the width via a measured mass without proving the overlap would be circular. An absent overlap for one family can arise from its quantum numbers or a missing light sector.

## 4. A direct use of the earlier Einstein inverse on a quantum-valued source

There is also a way to dispense with the trial family at the cost of controlling a different norm. Equip the Euclidean unit three-ball with probability volume. Define a Hilbert-valued scalar source in the auxiliary coordinates $\xi=(\xi_1,z)$,
$$
\rho_t(\xi)=U(\sqrt{bt}\,z)X_t,\qquad
\|\rho_t\|_{L^2}^2=D(t).
$$
Let $P$ denote the **orthogonal** projection onto the affine functions of $\xi$ with coefficients in the state space. Its kernel is the space of sources with the four scalar moments zero. For $g_t=(I-P)\rho_t$, the projection of [the Lean flat solver](../../../constraints/lean/gromov/physics/einstein/flat_correction/projection.lean#L528) vanishes. It is an oblique projection onto dual bumps and is generally different from $P$.

Apply [the bounded scalar solver](../../../constraints/lean/gromov/physics/einstein/flat_correction/solver.lean#L130) coefficientwise to $g_t$. To justify this extension, first use a finite orthonormal expansion in the realified state space. Sum the scalar squared Hilbert norm bounds, then pass to the limit by completeness. The translates lie in a separable closed span by strong continuity. Thus
$$
\mathcal L h_t=g_t,\qquad
\|\mathcal L\|^{-1}\|g_t\|\le\|h_t\|_{H^2_0}\le C_H\|g_t\|.
$$
Use the same volume normalization on both sides, or absorb the constant normalization into both bounds. This Hilbert-valued extension is a paper argument here. The real scalar theorem is the prior result. The source varies with $t$, so the fixed-source cost classification alone would not justify a uniform bound.

The fraction $\mathcal R_t=\|g_t\|^2/D(t)$ has an exact limit. For a plane wave of dimensionless frequency length $s$ on the unit ball, projection onto the orthonormal basis $1,\sqrt5\,\xi_j$ leaves squared residual
$$
K(s)=1-\varphi(s)^2-5\varphi'(s)^2,\qquad
\varphi(s)=3(\sin s-s\cos s)/s^3 .
$$
The ball Fourier integral gives $\varphi$, and differentiating gives the linear coefficients. At zero take the continuous limit. Since a nonconstant plane wave cannot equal an affine function on a ball, $K(s)>0$ for every $s>0$. Also $0\le K\le1$. Spectral calculus followed by (2) gives
$$
\lim \mathcal R_t=\mathbb E\,K(\sqrt{b\Gamma}|Z|),\qquad Z\sim N(0,I_2).
$$
Thus the full positive spectrum is gapped in a single phase exactly when a nonzero fraction of these translated data remains correctable by the flat constraint under the stated assumptions. Every time admits a correction of the projected part. It is the size of that part relative to the source that distinguishes the cases.

A quantitative bound uses the affine interpolant of $e^{isu}$ at $u=\pm 1/\sqrt5$, where $u$ is the ball coordinate along the frequency. The pointwise error is at most $s^2|u^2-1/5|/2$ by the second divided-difference integral, also valid for complex values. Orthogonal projection does at least as well. Since $\mathbb E u^2=1/5$ and $\mathbb E u^4=3/35$,
$$
K(s)\le (2/175)s^4,\qquad
\limsup\mathcal R_t\ge p>0\quad\Longrightarrow\quad
m\ge \frac{\sqrt{175p}}{8b}.
$$
Here $\mathbb E|Z|^4=8$. In contrast, using the oblique projection directly in the norm could leave a spurious signal even for a constant source, because the bump representatives do not reproduce the constant function pointwise.
