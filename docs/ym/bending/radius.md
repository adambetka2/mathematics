# How large a region contains half the correctable signal?

[Overview](../bending.md) · [Earlier Einstein test](trial.md) · [Numerical verification](results.md)

This note makes the projected fraction into a measurement with a unique calibration. There is a potential problem. Even a single plane wave can move in and out of a finite-dimensional polynomial fit as the observation region grows. Here the exact rotation symmetry of one stress component supplies enough averaging to give strict monotonicity.

## The statement

Keep the single field, assumptions and two transverse translation directions of [the compact test](ball.md). For radius $R>0$ form the translated source $\rho_{t,R}(\xi)=U(Rz)X_t$ on the unit three-ball, $\xi=(\xi_1,z)$. Use probability volume. Let $P_L$ be orthogonal projection in the ball variable onto scalar polynomials through degree $L$ tensored with the reflected Hilbert space, and put
$$
\mathcal R_{t,L}(R)=\frac{\|(I-P_L)\rho_{t,R}\|^2}{D(t)}.
$$
For $L=1$ the four polynomial modes are exactly the lapse obstructions of the [flat Einstein inverse](trial.md#4-a-direct-use-of-the-earlier-einstein-inverse-on-a-quantum-valued-source). The higher degrees are an extension of the measurement, with no assertion of a corresponding Einstein cokernel.

For every fixed separated time with nonzero signal, and every fixed integer $L\ge0$, $\mathcal R_{t,L}$ increases strictly and continuously from zero to one. Thus for $0<p<1$ there is exactly one $R_{p,L}(t)$ giving fraction $p$. There is a dimensionless number $a_{p,L}>0$, independent of the theory, such that
$$
\boxed{\displaystyle
\lim_{t\to\infty}\frac{t}{R_{p,L}(t)^2}=\frac{\Gamma}{a_{p,L}}.} \tag{1}
$$
This includes $\Gamma=0$. In the affine case $a_{1/2,1}\simeq 7.08791482$. The constant is a numerical evaluation of a defined integral, with no physical fit. Under the [Ward hypotheses](../recovery/ward.md), proving $R_{1/2,1}(t)^2\le Kt$ along unbounded times would give $m\ge a_{1/2,1}/(2K)$. If $R^2/t$ becomes arbitrarily large along a sequence, the channel is gapless. No upper bound on this radius in continuum Yang–Mills is currently supplied.

## 1. What a plane wave leaves behind

Write $s$ for the dimensionless wave number and $N=L+1$. Let $j_n$ denote the spherical Bessel functions. For one plane wave the residual squared is
$$
K_L(s)=1-\frac32\sum_{n=1}^N n(n+1)(2n+1)\frac{j_n(s)^2}{s^2}. \tag{2}
$$

To see this, condition the uniform ball on its coordinate $u$ along the wave. The conditional mean of a polynomial of degree at most $L$ is a polynomial in $u$ of at most the same degree. Indeed transverse odd moments vanish and moments of even degree $2h$ are constants times $(1-u^2)^h$. Therefore the best polynomial fit reduces to the one-variable law $\tfrac34(1-u^2)\,du$ on $[-1,1]$.

Write $P_n^{\rm Leg}$ for the Legendre polynomial normalized at one. The derivatives $(P_n^{\rm Leg})'$ for $1\le n\le N$ form an orthogonal basis by integration by parts in the Legendre equation. Their squared norms are $\frac32 n(n+1)/(2n+1)$. The same equation gives
$$
\int_{-1}^1(1-u^2)(P_n^{\rm Leg})'(u)e^{isu}\,du
=\frac{2 n(n+1)i^{n-1}}s j_n(s).
$$
Here one can define $j_n$ by $\int_{-1}^1 P_n^{\rm Leg}(u)e^{isu}\,du=2i^n j_n(s)$. Combining the coefficient norms gives (2). The values at zero are continuous limits. For $L=1$ this agrees with the direct affine calculation.

Using $j_n'=n j_n/s-j_{n+1}$ and $(2n+1)j_n/s=j_{n-1}+j_{n+1}$, the sum differentiates by cancellation of all internal terms,
$$
K_L'(s)=3N(N+1)(N+2)\,\frac{j_N(s)j_{N+1}(s)}{s^2}. \tag{3}
$$
Both recurrences follow by integrating the Legendre recurrence and derivative identities in the preceding Fourier formula. The product in (3) changes sign. Monotonicity of each isolated wave would be false.

## 2. Why the actual signal is monotone

By [the transverse law](trial.md), the radial probability density of $|P_\perp|$ is $k w_t(k)$ with
$$
w_t(k)=\int\frac{E(1+t\omega)}{\omega^3}e^{-t(\omega-E)}\,d\mu_t(E),\qquad \omega=\sqrt{E^2+k^2}.
$$
For $k>0$ this weight is positive, smooth and decreasing. This follows termwise by writing the factor as $E(\omega^{-3}+t\omega^{-2})e^{-t(\omega-E)}$. On compact positive $k$ intervals the integrands and their derivatives are bounded uniformly in $E\ge0$. There is no zero-energy atom because we differentiated the stress. The same argument below works for any nonzero integrable radial density $k w(k)$ with positive, smooth decreasing $w$.

Spectral calculus gives $\mathcal R_{t,L}(R)=\int_0^\infty K_L(Rk)\,k w_t(k)\,dk$. Differentiation in $\log R$ is legitimate since $sK_L'(s)$ is bounded by the small- and large-argument bounds $j_n(s)=O(s^n)$ at zero and $O(1/s)$ at infinity. These follow from polynomial orthogonality and integration by parts. With $A_N=3N(N+1)(N+2)$,
$$
R\frac{d}{dR}\mathcal R_{t,L}(R)
=\frac{A_N}{R^2}\int_0^\infty w_t(s/R)\,j_N(s)j_{N+1}(s)\,ds .
$$
Use $j_N=j_{N+1}'+(N+2)j_{N+1}/s$. Integration by parts changes the integral to
$$
\int_0^\infty j_{N+1}(s)^2
 \left(\frac{N+2}{s}w_t(s/R)-\frac1{2R}w_t'(s/R)\right)ds>0. \tag{4}
$$
There is no boundary term. At zero, monotonicity and integrability of $k w_t(k)$ give $k^2w_t(k)\to0$. At infinity the Bessel functions decay and the weight is bounded. Dominated convergence using $0\le K_L\le1$ gives the limits at zero and infinity, since $K_L(0)=0$ and $K_L(s)\to1$. This proves the claimed finite-time invertibility in the continuum. A finite periodic lattice need not be monotone.

## 3. Calibrate once

Define
$$
F_L(a)=\int_0^\infty K_L(\sqrt a\,k)\,k e^{-k^2/2}\,dk,\qquad
a_{p,L}=F_L^{-1}(p).
$$
The Gaussian radial weight satisfies (4), so the inverse exists for all $0<p<1$. By [the momentum limit](trial.md), for each fixed $b>0$,
$$
\lim_{t\to\infty}\mathcal R_{t,L}(\sqrt{bt})=F_L(b\Gamma).
$$
For $\Gamma>0$, bracket the desired $b=a_{p,L}/\Gamma$ by slightly smaller and larger fixed numbers. Strict monotonicity and pointwise convergence trap $R_{p,L}(t)^2/t$ between them eventually. If $\Gamma=0$ every fixed $b$ eventually gives a fraction below $p$, so this quotient tends to infinity. This proves (1).

The condition is independent of the arbitrary displacement parameter in the earlier probe. A nonzero fraction at a single finite time is automatic in **both** regimes. It is the growth of the radius needed to maintain that fraction that carries the spectral information.
