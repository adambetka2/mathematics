# Time filters and information across a physical collar

20 December 2026 · [Energy estimate](gtg_energy.md) · [Time averaging](gtg_charge.md) · [Transverse charge](stress_transverse.md)

**Paper consequences of the energy estimate.** Assume the spatially averaged fourth-moment estimate from the [energy calculation](gtg_energy.md) for the reconstructed stress of the pinned Wilson hierarchy. A compact time filter spending the same amount of support on each dyadic frequency range improves the logarithm in the late-time estimate. With the notation of [the transverse note](stress_transverse.md), write
$$
 H(t)=t^8 D(t),\qquad \ell(t)=1+\log_+(t/H(t)),\qquad
 b(t)=1+\log\ell(t).
$$
For a phase and for the unselected reading, at every sufficiently large physical time,
$$
             \boxed{\quad A(t)\gtrsim\frac{H(t)}{t^3 b(t)^4}.\quad}        \tag{1}
$$
In the presence of a null stress pole, the spin-two term alone satisfies $A_2(t)\gtrsim t^{-3}(1+\log\log t)^{-4}$ at all late times. In this case two stress measurements separated by an empty region of width comparable to their size retain a strictly positive amount of mutual information in every joint measurement model reproducing the moments below. No pole has been assumed in (1). These bounds do not establish a positive limiting slope.

## 1. The input from the local energy calculation

Take a real even nonnegative smooth unit-integral product test of $T_{00}$ with fixed time width and spatial width $cR$ in each coordinate, with $c>0$ small. The spatial normalization is $R^{-3}$ times a fixed smooth profile evaluated at $x/R$. Include the convolution with an extra fixed spatial test of the same kind used in the energy estimate. Denote the field at center $x e_1$ by $S_x$. Use $h=R/32$ and
$$
                X=S_0-S_{-h},\qquad Y=S_R-S_{R+h}.
$$
Each difference has zero mean within every phase. With the common scale $R$ used in all four tests, [the energy estimate](gtg_energy.md) gives
$$
           \|XY\Omega\|\le C R^{-6},\qquad
           \|X\Omega\|^2=\|Y\Omega\|^2\le C R^{-6}.                   \tag{2}
$$
Equivalently apply the product estimate to the four pairs of centered fields. The separations are $R,R+h,R+2h$ and the spatial profiles relative to those separations are fixed. For the product profiles used here, take the auxiliary convolution in the energy proof to be a fixed even product profile. Its integral is one and its first moments vanish, exactly the two properties used in the local translation and boost identities. All Fourier estimates there use only smooth compact support, and the spatial tests here may be taken inside the same ball as in that proof. The second estimate follows directly by integrating the $|\mathbf p|^4$ spectral weight with $1/E\le1/|\mathbf p|$, rapid decay of the spatial transform at scale $1/R$ and that of the fixed time transform in the mass.

Let $Q_R$ be the divergence-free translation charge from [§2 of the transverse note](stress_transverse.md#2-a-spatial-translation-that-sees-only-spin-two), with any real smooth unit-integral time test $f_R$ supported in $|s|<R/8$. The small fixed $c$ leaves the near supports inside its translation region and the far supports spacelike to the full charge. Apply the Ward identity with $X$ and $Y$. The two relevant lower bounds are
$$
  \langle XY\rangle\gtrsim R^{-6}\nu([0,1/R]),\qquad
  |\langle YD_1X\rangle|\gtrsim R^{-7}\nu([0,1/R]).                    \tag{3}
$$
To check the component and the signs, on a mass shell $T_{00}$ has spectral weight $(p_1^2+p_2^2+p_3^2)^2$. Exchange spatial axis $1$ with Euclidean time as in [the spacelike shell formula](stress_transverse.md#3-a-lower-bound-on-the-other-side-of-the-commutator). Write $\omega^2=m^2+q_0^2+q_2^2+q_3^2$. The new factor is $(m^2+q_0^2)^2$ since $p_1^2$ becomes $-\omega^2$. The other factors in the positive integral against $d\nu\,d^3q/(2\omega)$ are
$$
    e^{-R\omega}(1-e^{-h\omega})^2
       L_{g_0}(q_0)^2 L_{g_{1,R}}(\omega)^2
                  |\widehat g_{\perp,R}(q_2,q_3)|^2 .
$$
Here $g_0$ is the fixed time test, $g_{1,R},g_{\perp,R}$ are the longitudinal and transverse spatial tests and $L_g(z)=\int e^{sz}g(s)ds$. Differentiation adds $\omega$ in magnitude. The real Laplace factors are at least one, and the transverse factor is bounded below for $R|q_\perp|$ small. Restrict to $1\le Rq_0\le 2$, small $R|q_\perp|$ and $0\le Rm\le1$ to get (3). The displaced supports remain strictly spacelike, so the scalar continuation with these tests is valid.

The right side of the commutator bound is $2\|Q_R\Omega\|\|XY\Omega\|$. If $|\widehat f_R(E)|^2\le w(m)$ for $E\ge m$, then [the spin-two charge formula](stress_transverse.md#2-a-spatial-translation-that-sees-only-spin-two) gives $\|Q_R\Omega\|^2\lesssim R^2\int w\,d\sigma$, where $d\sigma=m^2 d\nu_2$. Thus
$$
                    \nu([0,1/R])^2\lesssim R^4\int w\,d\sigma.       \tag{4}
$$
The phase average follows by integrating the commutator inequality before squaring and applying Cauchy. It suffices that (2) hold in phase-averaged squared norms.

## 2. A compact filter for the weighted integral

Put $a=\sqrt{t^2+1}$. Recall
$$
         J_2(a)=a^{-4}\int I_4(1,am)\,d\sigma(m),\qquad
         I_4(1,u)\ge c_0 e^{-2u}\quad (u\ge0).
$$
The latter follows by restricting $1\le |\mathbf p|\le2$ and using $\sqrt{u^2+4}\le u+2$. We estimate the weighted integral directly.

For an integer $J\ge0$ put $K=2^J$. Start with a fixed even smooth probability density supported in $[-1,1]$. For each $0\le j\le J$ convolve with $M2^j$ independent uniform laws on $[-a/2^j,a/2^j]$, taking $M$ a sufficiently large fixed integer. The total support radius is at most $1+Ma(J+1)$. Choose $R=16(M+1)a(J+1)$. The resulting $f_R$ is admissible and its transform is the original transform multiplied by
$$
          \prod_{j=0}^J \operatorname{sinc}(aE/2^j)^{M2^j}.
$$
Let $\rho=\sup_{u\ge1}|\operatorname{sinc}(u)|<1$. For $1\le aE<K$ retain the block $j=\lfloor\log_2(aE)\rfloor$. Its squared absolute value is at most $\rho^{M aE}\le e^{-2aE}$ by choice of $M$. For $aE\ge K$ retain the last block and the original bump. This gives, for any fixed sufficiently large $N$ and all $E\ge m$,
$$
      |\widehat f_R(E)|^2
       \le C_N\big(e^{-2am}+e^{-c_1 K}(1+m)^{-N}\big).
$$
The constant also covers $aE<1$. The inverse-power tail integrates by the short-distance growth of the stress measure. Hence
$$
        \nu([0,1/R])^2\lesssim R^4
                    \big(a^4 J_2(a)+e^{-c_1 K}\big).                \tag{5}
$$
In contrast to a sharp energy cutoff this filter pays support only proportional to $a$ per dyadic range. It retains the full spin-two weight in $J_2$.

## 3. From the filter to the late-time bound

Choose $K$ to be the smallest power of two at least $C_0\ell(t)$, with $C_0$ fixed sufficiently large. Then $R\asymp t b(t)$ and $R^4 e^{-c_1K}=o(H(t)^2)$, since $H(t)$ is bounded above at late times and $t/H(t)\to\infty$.

Use $F(t)=t^6 P(t)$ and $u(t)=U(t)/P(t)$ from [the transverse estimate, §7](stress_transverse.md#7-a-bound-at-every-late-separation-from-the-original-wilson-reading). If $u(t)\ge\epsilon/b(t)^2$, then $A(t)\gtrsim u(t)/t$ already suffices. Otherwise $F(t)\gtrsim H(t)$ and $\nu([0,1/R])\gtrsim F(t)$. To recall the latter implication, choose $d>1$ fixed such that $d^6e^{-(d-1)}<1/4$. The estimate
$$
    F(t)-F(dR)\le\tfrac12((dR/t)^2-1)u(t) F(t)
$$
gives $F(dR)\ge F(t)/2$ for $\epsilon$ sufficiently small. The masses above $1/R$ contribute at most $F(R)/4$ to $F(dR)$ by $I_4(1,dz)\le d^6 e^{-(d-1)z} I_4(1,z)$. This proves the claimed cumulative bound. From (5),
$$
        a^4 J_2(a)\gtrsim H(t)^2/R^4.
$$
Now $A(t)\ge A_2(t)\ge2J_2(a)/(a^3D(t))$ by [the positive invariant-mass transform](stress_invariant.md#7-a-local-wilson-reading-for-both-spin-channels). This gives (1). In the pole case the left side of (5) stays bounded below without any split on $u$, and $H(t)$ stays between positive constants. This proves the stated all-time spin-two estimate.

There is also a recurring estimate without either logarithm in the pole case. Take $f_R$ to be a fixed smooth probability bump dilated to width $R/16$. By (4), for every fixed sufficiently large $N$,
$$
              \int (1+Rm)^{-N}d\sigma(m)\gtrsim_N R^{-4}.
$$
If $\sigma((0,x])=o(x^4)$, integration by parts on a small fixed interval and the polynomial growth of the tail contradict this inequality. Hence $\limsup_{x\downarrow0}\sigma((0,x])/x^4>0$. Using $a^4J_2(a)\gtrsim\sigma((0,1/a])$ yields $\limsup_{t\to\infty} t^3 A_2(t)>0$. Without a pole the divergence of $\int_1^\infty A(t)\,dt$ gives $\limsup t^3 A(t)=\infty$. The bounds pass to integer times by the bounded ratios of the positive Laplace transforms over intervals of length one.

## 4. A mutual information obstruction

Set $v=\langle X^2\rangle=\langle Y^2\rangle$, $d=\langle XY\rangle$, $q=\langle X^2Y^2\rangle$. These can all be unselected readings of the reconstructed fields. The two supports are spacelike, so $q$ is a squared norm. Equations (2) and (3) give
$$
             v^2+q\lesssim R^{-12},\qquad
             d^2\gtrsim R^{-12}\nu([0,1/R])^2.
$$
For every classical pair of outcomes with these means and moments, [the variational bound](gtg_charge.md#a-relative-entropy-bound-from-three-numbers) implies
$$
  I(X:Y)\ \ge\ d^2\int_0^1\frac{ds}{(1+s)^2(v^2+s q)}
     \ \ge\ \frac{d^2}{2(v^2+q)}
     \ \gtrsim\ \nu([0,1/R])^2 .                                  \tag{6}
$$
The same lower bound applies by data processing to quantum mutual information in any implementation admitting those local measurements. The finite moment comparison is nonempty by the explicit realizations in the linked note. The moment ratio in (6) is unconditional given the energy bound. An identification with the mutual information of specified continuum von Neumann algebras would require a compatible local measurement construction.

In the pole case (6) stays bounded below by a strictly positive constant. The unused collar here has width proportional to the size of the regions in physical units. An argument claiming that such widely separated stress tests have vanishing mutual information would already exclude the null pole. This is a lower bound on information between the regions with the collar omitted. It gives no lower bound after conditioning on the collar and does not exclude a gapless continuum without a pole.
