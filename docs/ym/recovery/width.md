# A sideways measurement of the gap

[Overview](../recovery.md) · [Why stress sees light states](ward.md) · [A solvable field](free.md) · [Box test](test.md)

Here is the route we would try first. A positive energy threshold forces a precise spatial width for a response observed after a long Euclidean time. In the gapless case that response spreads on a larger scale. The statement below works with continuous spectra and with arbitrarily small spectral weight near the bottom.

## The observable

Use relativistic units. In four Euclidean dimensions choose a real nonnegative radial smooth function $f$ of integral one supported in a ball of radius $a_0$. Use the full collection
$$
B_{\alpha\mu\nu}(z)=(f*\partial_\alpha T^E_{\mu\nu})(z),\qquad \alpha,\mu,\nu=0,1,2,3.
$$
One can implement the derivative on the test. The full collection ensures covariance under rotations. Use ordered indices, counting both orders of the symmetric tensor. Write $R$ for reflection of the time coordinate, $J=R^{\otimes3}$ for its action on the indices. Thus each index equal to zero contributes a factor $-1$. Use real Hermitian field conventions with the corresponding Euclidean reflection parities. Define
$$
K_{ij}(z)=\langle B_i(0) B_j(z)\rangle,\qquad
C(t,x)=\operatorname{tr}[J K((t,x))],\qquad D(t)=C(t,0),\qquad t>2a_0.
$$
Here $i,j$ are tensor multi-indices. Both insertions are separated. Reflection about the midpoint makes $A(t)=J K((t,0))$ a positive semidefinite matrix. Derivatives remove constant expectations in **every** phase. The trace here sums reflected correlations of the components. Taking the trace of the stress tensor before measuring its two-point function would give a different observable.

Assume Euclidean rotation covariance, reflection positivity with the ordered two-point spectral representation, and the hypotheses of [the threshold argument](ward.md) for the corresponding time translation density in each phase. We assume a nontrivial signal. The field theory and the mass bound are separate issues.

## The width formula

Write $\Gamma$ for the lower edge of the positive energy measure in $D$. For any fixed spatial vector $y$, in units where $y$ has square-root length dimension,
$$
\boxed{\displaystyle\lim_{t\to\infty}
\frac{C(t,\sqrt t\,y)}{D(t)}=\exp(-\Gamma |y|^2/2).} \tag{1}
$$
In a single phase, the full positive energy threshold $m$ satisfies
$$
\boxed{\Gamma/2\le m\le\Gamma.} \tag{2}
$$
For a mixture $\Gamma$ is the essential infimum of the component thresholds of this measurement. The lower bound on $m_\xi$ then holds almost everywhere, and everywhere with continuity and full support as in [the box test](test.md). The upper bound $m_\xi\le \Gamma$ need not hold in every phase.

### Proof of (2)

Every diagonal term at separation $t$ is a Laplace integral of a positive measure. Radial smearing multiplies the vacuum spectral amplitude by
$$
F(E,k)=\int f(u,x)e^{Eu-ik\cdot x}\,du\,d^3x .
$$
For $E\ge|k|$, this equals $\int f(u,x)e^{\sqrt{E^2-|k|^2}\,u}\,du\,d^3x>0$. To see this expand the entire exponential. Rotational symmetry makes each even moment a constant times $(E^2-|k|^2)^j$ by polynomial continuation, and odd moments vanish. In particular there are no zeros on the light cone. In the reflected product one obtains the squared factor. Summing over the derivative index gives $E^2+|k|^2$. The signs in $J$ are essential for this sum.

Thus $D$ sees every positive energy seen by $T_{00}$, with no atom at zero. In a phase, $\Gamma$ is at least the full spectral edge and no larger than the energy-density edge. The latter is at most $2m$ by [the Ward proof](ward.md). Positivity carries the common lower edge through a mixture. This proves (2).

### Proof of (1)

Let $r=\sqrt{t^2+|x|^2}$ and $\theta=\arctan(|x|/t)$. A rotation $O$ by angle $\theta$ in the time and displacement plane sends $(r,0)$ to $(t,x)$. Write $U=O^{\otimes3}$. Then
$$
C(t,x)=\operatorname{tr}(U^\top J U J A(r)).
$$
The matrix $U^\top J U J$ is orthogonal. In the one-index representation it is a rotation through twice the angle on a two-plane and the identity elsewhere. On the third tensor power the largest eigenangle in absolute value is at most $6\theta$ for $\theta\le\pi/6$. Since $A(r)\ge0$ and the scalar correlation is real,
$$
|C(t,x)|\le D(r),\qquad
\cos(6\theta)D(r)\le C(t,x)\le D(r)\quad(\theta\le\pi/6). \tag{3}
$$
This avoids dividing by a particular tensor component whose share of the total can vanish.

Fix $t_0>2a_0$. The representation $D(t)=\int e^{-(t-t_0)E}d\mu(E)$ for $t\ge t_0$ has finite positive $\mu$. Under the probability proportional to $e^{-(t-t_0)E}d\mu$, the energy converges in probability to its lower edge $\Gamma$. For any $\epsilon>0$, compare the tail above $\Gamma+\epsilon$ with the positive mass below $\Gamma+\epsilon/2$. Therefore $D(t+c_t)/D(t)\to e^{-\Gamma c}$ whenever $c_t\ge0$ tends to finite $c$. For $x=\sqrt t\, y$, $r-t\to |y|^2/2$ and $\theta\to0$. Apply (3).

## Equivalent tests and explicit constants

In a field theory satisfying these hypotheses, any of the following estimates would suffice. All of them remain to be shown for the physical Yang–Mills correlations.

**One displacement.** Find $y\ne0$, $\delta>0$ and arbitrarily large physical times $t$ with $C(t,\sqrt t\,y)\le(1-\delta)D(t)$, $0<\delta<1$. Then
$$
m_\xi\ge-\frac{\log(1-\delta)}{|y|^2}.
$$
The limiting ratio exists by (1), which is why a subsequence suffices. For example a 10% loss at displacement $\sqrt{tb}$ would give $m_\xi\ge0.10536\ldots/b$. This is an illustration of the inequality.

**Spatial volume.** Define $V(t)=\int_{\mathbb R^3}|C(t,x)/D(t)|^2\,d^3x$. Then
$$
\lim_{t\to\infty}t^{-3/2} V(t)=
\begin{cases}
(\pi/\Gamma)^{3/2}&\Gamma>0,\\
+\infty&\Gamma=0 .
\end{cases} \tag{4}
$$
For $\Gamma>0$ use (3) and $D(r)/D(t)\le e^{-\Gamma(r-t)}$. In the scaled variable $x=\sqrt t\,y$, $r-t=|y|^2/(\sqrt{1+|y|^2/t}+1)$ is increasing with $t$. At any positive starting time this gives an integrable exponential majorant at infinity. Integrate (1) squared. For zero edge apply Fatou's lemma on arbitrarily large scaled balls. Thus a bound $\liminf t^{-3/2}V(t)\le K<\infty$ would give $m_\xi\ge\pi/(2K^{2/3})$.

**Spatial momentum.** The function $C(t,x)/D(t)$ is the characteristic function of the joint spatial momentum distribution of the reflected states summed over the indices. By (1) the momentum multiplied by $\sqrt t$ converges in law to a centered normal distribution with covariance $\Gamma I$, with a point mass at zero allowed. It suffices to show a fixed positive fraction of the norm at $|k|\ge c/\sqrt t$ along unbounded times, for some $c>0$. This is a relative estimate. An absolute error larger than $D(t)$ would say very little.

## What to estimate in a Wilson box

Use the renormalized representatives, smear by derivatives of the same radial test and translate by $t/2$ into the reflected half. For the finite-dimensional array of observables $\mathcal B_t$ let $X_t$ be its conditional expectation on the two separating planes as in [the slab argument](slabs.md). Let $\tau_x$ translate the spatial links. Conditional independence gives the exact identity
$$
1-\frac{C_{\rm box}(t,x)}{D_{\rm box}(t)}
=\frac{\|\tau_x X_t-X_t\|^2}{2\|X_t\|^2}. \tag{5}
$$
Define the finite-box left side by reflection with translated probes, using lattice reflections including the tensor signs in the reflected insertion. Only the continuum proof uses continuous rotations. The spatial translations on the right are unitary. Both planes are retained. The geometry allows any time separation with the two supports inside their respective halves.

A useful sufficient condition is approximation by a trial vector $v_t$ on the planes. If
$$
\|\tau_x v_t-v_t\|\ge\eta\|v_t\|,\qquad
\|X_t-v_t\|\le\epsilon\|v_t\|,\qquad 0\le 2\epsilon<\eta,
$$
then the right side of (5) is at least $(\eta-2\epsilon)^2/[2(1+\epsilon)^2]$. This follows by two triangle inequalities. The second requirement can be bounded by a bulk divergence residual as in [the slab argument](slabs.md), taking the differentiated links off both planes. The first can be computed as a spatial structure function of the trial field. A different sufficient condition is a small fraction of power in near-zero spatial momenta, using the discrete spatial Fourier transform of $X_t$.

For each fixed $t$ take the mesh limit and the specified physical volume limit **before** sending $t$ to infinity. A uniform positive right side for arbitrarily large fixed $t$ that survives these successive limits suffices. Estimates at one moving separation per box require extra relative convergence information here. The [backwards contraction test](test.md) avoids that requirement for its own observable.

This formulation changes what we can try to bound. A common tiny multiplicative amplitude of the response cancels. Its spatial spread remains. Establishing that spread uniformly in the long-time regime is precisely the unsolved dynamical question.

## A cheaper way to try to prove the width bound

It is enough for one trial state to capture a nonvanishing **fraction** of the long-time response. There is no need to approximate that state with relative error tending to zero.

In the direct sum of reflected Hilbert spaces over the tensor indices let $X_t$ denote the state created by the tests centered at Euclidean time $t/2$. Its norm squared is $D(t)$. The same notation is used above for the conditional-plane representation at finite cutoff, which has identical inner products for these observations. Take any other reflected trial $Z_t$ and project it onto the spatial Fourier annulus
$$
c/\sqrt t\le |k|\le C/\sqrt t,\qquad 0<c<C .
$$
Call the result $Y_t$. For an actual finite box this is a finite linear combination of spatial translates. The trial can also be constructed using a smooth multiplier supported strictly inside this annulus, allowing spatial truncation by ordinary Hilbert norm approximation in the continuum. For $D(t)>0$, $Y_t\ne0$, measure the squared normalized overlap
$$
p_t=\frac{|\langle X_t,Y_t\rangle|^2}{D(t)\|Y_t\|^2}.
$$
If $\limsup_{t\to\infty}p_t\ge p>0$, Cauchy–Schwarz bounds the fraction of $X_t$ in the annulus from below by $p_t$. The momentum limit of (1) gives
$$
p\le \Pr\{c\le |N(0,\Gamma I_3)|\le C\}\le\frac{3\Gamma}{c^2},
\qquad \boxed{m_\xi\ge p c^2/6}. \tag{6}
$$
This uses only the second moment of the **limiting normal law**. No uniform integrability of the approximating momenta is needed. The inner products can be computed as reflected correlations, without explicit conditional sampling. One must still control the denominator and obtain a positive lower bound at unbounded physical times, in the order of limits described above.

For the free field in [Free](free.md), use the heat-smoothed square from (1) there with the overall coefficient omitted and restrict its total momentum to this band. Its squared overlap tends to the Gaussian annular probability with covariance $2m I_3$. Thus a trial capturing only part of the spectrum suffices, even if its normalization is unknown. A trial with vanishing overlap is inconclusive.

A different version needs only displaced copies of a trial. If
$$
\frac{|\langle \tau_x X_t-X_t,Z_t\rangle|}{\|X_t\|\|Z_t\|}\ge\eta>0,\qquad x=\sqrt t\, y,
$$
then the relative loss in (5) is at least $\eta^2/2$. No Fourier cutoff is needed. This is the least demanding direct target we found for a chosen family of approximate states.

## What finite times can tell us

There is also a local curvature identity with a controlled finite-time error. In one spatial direction $e$ put $r=(t^2+h^2)^{1/2}$ and apply (3) at $x=he$. Expand at $h=0$. Smoothness at separated points and spatial rotational invariance give
$$
-\frac{D'(t)}{D(t)}\ \le\
-\frac{t\,\Delta_x C(t,0)}{3D(t)}
\ \le\ -\frac{D'(t)}{D(t)}+\frac{36}{t}.
$$
The first expression is the mean energy in the exponentially tilted measure, and decreases to $\Gamma$ by the same concentration argument as above, with the exponential tail controlling its first moment. Thus any one exact time gives an **upper** bound on the measured edge. To obtain a lower bound from this curvature requires control at arbitrarily late times.
