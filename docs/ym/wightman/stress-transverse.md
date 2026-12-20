# A lower bound from the spatial translation charge

20 December 2026 · [Invariant term](stress-invariant.md) · [Local translation law](shift-charge.md) · [Full target](../status.md)

Use the reconstructed stress of the same Wilson hierarchy and the notation of [the tensor calculation](stress-invariant.md). Here $A(t)=\langle (E^2-|p|^2)/E\rangle_t$ includes the actual one-unit difference. The integral weight is positive, with the phase average taken before normalizing.

**Result on paper.** For a phase and also for the unselected reading,
$$
 \boxed{\qquad \limsup_{t\to\infty} t^{15} A(t)>0. \qquad}                 \tag{1}
$$
This holds on integer times as well. There is a stronger dichotomy.

* In the absence of a massless pole in the stress measure, $\int_1^\infty A(t)\,dt=\infty$. Consequently $\limsup t\log^2 t\,A(t)=\infty$.
* If the pole is present, the spin-two part alone satisfies (1). In fact at every sufficiently large time $A_2(t)\ge c\,t^{-15}(\log t)^{-16}$, using the full denominator.

At every sufficiently late separation [equation (9)](#7-a-bound-at-every-late-separation-from-the-original-wilson-reading) gives a lower bound in terms of $D(t)$ in both cases.

The second case uses a property absent from a conserved improvement tensor. The spatial charge generates translations of the fields. A compact divergence-free extension of a local translation makes the charge insensitive to the entire scalar sector and to the null pole. A nonzero pole then **forces** timelike spin-two weight near zero. This also decides which sector can see the bottom of the stress spectrum. These are polynomial estimates and do not give a fixed positive mass.

## 1. The pole-free case

Keep $P,U,J$ from [§§6–7](stress-invariant.md#7-a-local-wilson-reading-for-both-spin-channels). In particular $U=-Y'/t$, $J=K+4U$ and $U=-(t\partial_t+6)P$. The last identity follows by differentiating $I_4$. The scaling formula
$$
 t^6 P(t)=\int I_4(1,tm)\,d\nu(m)\ \downarrow\ I_4(1,0)\nu(\{0\})
$$
follows by dominated convergence at any starting time, also after averaging. Thus with no pole, $\int_1^\infty U(t)/(t P(t))\,dt=\infty$ by logarithmic differentiation.

Here is a quantitative comparison. Write $u=U/P$, $j=J/P$. We have $4u\le j$ and $u\le1+\sqrt j$. For the latter apply the [radial boost identity](stress-radial.md) without the difference, i.e. weight one, or integrate by parts in $r$ on each shell. With brackets weighted by the undifferenced energy reading,
$$
 u=\langle m^2/E^2+t m^2/E\rangle,\qquad j=t^2\langle m^2\rangle.
$$
Hence $u(6+u)\le 4j$ by splitting at $u=2$. Also
$$
 D(t)\le\tfrac13\int I_6(t,m)\,d\nu=\frac{7}{3t^2}(6P+U).
$$
Since $J(a)/a^3$ divided by $J(t)/t^3$ tends to one for $a=\sqrt{t^2+1}$, the local lower bound (7) there gives eventually
$$
 A(t)\ge \frac{3}{7t}\frac{j}{6+u}\ge\frac{3u}{28t}.
$$
This proves the integral assertion. It also shows why the pole is special. Conversely if the pole is present, $D(t)\gtrsim t^{-8}$ by its contribution. The upper bound (7) gives $A(t)\lesssim t^5 J(t)$. Since $J=-(t\partial_t)U$ and $\int_1^\infty t^5 U(t)dt<\infty$, integration by parts proves integrability of $A$ in this case.

## 2. A spatial translation that sees only spin two

Work first in a single phase. Choose a smooth compact real vector field $v$ supported in the ball of radius $1/3$, equal to $e_1$ on the ball of radius $1/4$, with zero divergence. For example take the curl of $\chi(x)(e_1\times x)/2$ for a smooth cutoff with these radii. Let $v_R(x)=v(x/R)$. For any real smooth unit-integral $f_R$ supported in $|s|<R/8$ put
$$
 Q_R=\sum_{i=1}^3 T_{0i}(f_R\otimes v_R^i).
$$
Let $B$ be a fixed compact test of $T_{11}$ near zero and $B_R$ its translate by $R e_1$. For large $R$,
$$
 i\langle[Q_R,B_R B]\rangle=\langle B_R D_1B\rangle,\qquad
 |\langle B_R D_1B\rangle|\le C_B\|Q_R\Omega\|.                    \tag{2}
$$
Indeed use [ContinuedStress.implements](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L65-L87) for a translation along axis 1, with a scalar spatial cutoff one on the inner ball. Replacing that cutoff times $e_1$ by $v_R$ costs a field supported spacelike to $B$. The whole charge is spacelike to $B_R$. The uniform product norm follows by commuting the separated factors in the squared norm and applying Cauchy–Schwarz as in [the charge proof](shift-charge.md#2-a-constant-on-a-long-interval). Choose $B$ Hermitian. The vacuum mean of $T_{0i}$ is zero.

Write $d\sigma=m^2 d\nu_2$ on $m>0$. With the time and space Fourier conventions of [the boost calculation](stress-boost-bound.md),
$$
 \|Q_R\Omega\|^2=\frac34\int d\sigma(m)\int\frac{d^3p}{2E}\,
       r^2 |\widehat v_R(p)|^2 |\widehat f_R(E)|^2 .               \tag{3}
$$
To verify this, $p\cdot\widehat v_R=0$. In a frame with $p$ along axis 1 the transverse entries of $T_{0i}$ are, up to sign, $(r/m)H_{1i}$ for the rest spatial tensor $H$, $i=2,3$. Both scalar and null tensors give zero. In the traceless symmetric rotation projector the $12,12$ entry is $1/2$ and the $11,11$ entry is $2/3$, giving the ratio $3/4$ in our longitudinal normalization. This proves (3) including complex transverse tests. In particular with $f_R(s)=R^{-1}f(s/R)$, $f$ a fixed smooth bump, for every $N$,
$$
 \|Q_R\Omega\|^2\le C_N R^2\int (1+Rm)^{-N}d\sigma(m).             \tag{4}
$$
Use $p=q/R$, $1/E\le1/r$ and rapid decay of the two test transforms. The factor $R^2$ is important. The charge is a spatial integral, with no division by the spatial volume.

## 3. A lower bound on the other side of the commutator

Take the test of $B$ to be a product of nonnegative real even smooth unit-integral bumps $b_0,b_1,b_\perp$ in time, direction 1 and the remaining two directions. Write $L_b(z)=\int b(x)e^{zx}dx$ for a one-dimensional bump. The magnitude on the right of the identity in (2) is exactly
$$
 \int d\nu(m)\int\frac{d^3q}{2\omega}\,
 \omega |q|^4 e^{-R\omega}
 L_{b_0}(q_1)^2 L_{b_1}(\omega)^2 |\widehat b_\perp(q_\perp)|^2,
 \qquad \omega=\sqrt{m^2+|q|^2}.                                 \tag{5}
$$
Here $q_1$ denotes momentum in the old Euclidean time direction after exchanging axes. The derivative $D_1$ contributes $\omega$.

For a direct derivation the $11,11$ shell density before smearing is $(m^2+p_1^2)^2$ times the scalar shell measure. Indeed the spatial vector pulled back to the rest frame has squared length $1+p_1^2/m^2$, and the null formula agrees at $m=0$. Apply $(m^2-\partial_1^2)^2$ to the scalar two-point function. At imaginary time the scalar Schwinger integral depends only on squared Euclidean distance. Take direction 1 as the new positive time. Its exponential is now $e^{-x_1\omega}$ and the differential operator gives $|q|^4$. Continue the old Euclidean time to real Minkowski time. This integral is analytic while the magnitude of the imaginary part of the old Euclidean time is less than $x_1$, which holds on the separated test supports. Exponential damping justifies all differentiations and mass integrals there. Uniqueness from positive old Euclidean times gives the required spacelike boundary value. Smearing and differentiating the separation now give (5). The disconnected term is constant.

In particular both $L$ factors are at least one, and $|\widehat b_\perp|$ is bounded below near zero. Restrict $1\le R|q|\le 2$ to obtain
$$
 |\langle B_R D_1B\rangle|\ge c R^{-7}\nu([0,1/R]).                \tag{6}
$$

## 4. How much timelike weight is forced by a pole?

Suppose $\nu(\{0\})>0$. From (2), (4) and (6),
$$
 \int(1+Rm)^{-N}d\sigma(m)\ge c_N R^{-16}.                       \tag{7}
$$
In particular $\limsup_{x\downarrow0}\sigma((0,x])/x^{16}>0$. Otherwise integrate by parts on a small fixed interval, bounding the cumulative mass there by $\epsilon x^{16}$. The result is at most $C_N\epsilon R^{-16}$ plus $o(R^{-16})$ from the remainder by tempered growth, taking $N$ sufficiently large.

For a bound at **all** small $x$, take a fixed unit-integral smooth time bump of bounded support and convolve it with the probability law of the sum of $k$ independent uniforms on $[-1/x,1/x]$. Put $k=\lceil C\log(1/x)\rceil$, $R=16k/x$. The resulting $f_R$ satisfies the support and smoothness conditions. For $E\ge x$ its transform has the extra factor at most $\rho^k$, with $\rho=\sup_{y\ge1}|\sin(y)/y|<1$. Use (3) and the spatial scaling in (4), keeping the fixed bump for decay as $m\to\infty$. This gives
$$
 c R^{-14}\le\|Q_R\Omega\|^2\le C'R^2(\sigma((0,x])+\rho^{2k}).
$$
Choose $C$ large enough to absorb the tail. Hence $\sigma((0,x])\gtrsim (x/\log(1/x))^{16}$ for all sufficiently small $x$.

Let $J_2$ denote (8) of [the tensor note](stress-invariant.md) restricted to spin two. Since $I_4(1,y)$ is bounded below for $0\le y\le1$,
$$
 J_2(a)=a^{-4}\int I_4(1,am)\,d\sigma(m)
       \gtrsim a^{-4}\sigma((0,1/a]).
$$
Use $A_2(t)\ge 2J_2(a)/(a^3D(t))$ and $D(t)\lesssim t^{-8}$ from the radial estimate. Thus $A_2(t)\gtrsim t\,\sigma((0,1/a])$. This proves both asserted bounds in a phase. For integer times one can round $t$ down using the monotonicity of the cumulative measure. More generally $A(t+\delta)/A(t)$ for $0\le\delta\le1$ is bounded above and below by positive constants at late times, since numerator and denominator are positive Laplace transforms.

## 5. Averaging the phases

One must not exchange a limsup with the phase average. Here is a way to avoid it. The joint mass measure of the mixture is obtained by integrating the phase measures. For clarity, measurability on the timelike cone follows by taking compact smooth spectral tests of the tensor measures as in [§2](stress-invariant.md#2-positive-shell-measures). Contracting $K$ and $X$ on this cone isolates $15m^4d\nu_2$ by subtraction. Use a fixed smooth spatial annulus normalized against the orbit measure to recover mass tests. The same annulus with the $00$ pair divided by $r^4$ works up to the null cone for $\nu$. Positive approximation then gives measurable cumulative masses. The averaged measures have at most polynomial growth, for example by $P(1/M)\gtrsim M^6\nu([0,M])$ and the short-distance bound for $P$.

If the averaged pole weight is positive, a positive measure set of phases has a pole. Equation (7) for the averaged $\sigma$ follows by Fatou applied to $R^{16}$ times its left side along every sequence tending to infinity. The pointwise cumulative lower bound with the logarithm passes by the same argument. The proof in §4 therefore applies to the average without any uniform choice of the phase constants. In the convolution argument one may use the same fixed $C$ in all phases since only $\rho$ and the power 16 determine it.

## 6. Which sector sees the lower edge?

Write $\Gamma=\inf\operatorname{supp}\nu$ and $\Gamma_2=\inf\operatorname{supp}\sigma$. In each phase,
$$
                         \Gamma\le\Gamma_2\le 2\Gamma.           \tag{8}
$$
For the upper bound assume $0<M<\Gamma_2$. Use the [finite Chebyshev time filter](shift-charge.md#3-a-finite-frequency-filter) on a fixed unit-integral time bump. In (2) one can choose any $L=\lambda R$ with $\lambda<1/2$ by choosing the inner and outer radii of the cutoff strictly between $\lambda$ and $1-\lambda$, and taking $R$ large. All translates of the bump by $|s|\le L$ implement the same commutator. Equation (3) has no energies below $M$, so the filtered norm in the limit of the Chebyshev order is at most $C R/\cosh(ML)$ by the spatial scaling and decay of the fixed bump. Formula (5) is a positive Laplace integral with edge $\Gamma$, hence $\Gamma\ge \lambda M$. Send $\lambda$ to $1/2$ and then $M$ to $\Gamma_2$. This also rules out an empty spin-two measure. The lower bound is inclusion of supports. Taking essential infima gives the same comparison for the mixture.

The full translation law matters in §§2–6. Conservation and positive shell data alone permit a null pole followed by an arbitrarily large empty interval. The argument rules this out for the realized stress. It still permits a gapless timelike continuum. The polynomial lower bounds above fall short of the positive constant needed in the [full proof](../status.md).

## 7. A bound at every late separation from the original Wilson reading

The method also gives a bound without deciding whether there is a pole. In the fixed physical units of the hierarchy set
$$
 H(t)=t^8 D(t),\qquad \ell(t)=1+\log_+(t/H(t)).
$$
There is a constant $c>0$ depending on the realized theory such that for every sufficiently large $t$,
$$
 \boxed{\qquad A(t)\ge c\,\frac{H(t)}{t^{15}\ell(t)^{16}}.\qquad}      \tag{9}
$$
This strengthens the fixed-reading exponential estimate when $H$ decays slowly. The proof uses the translation law and works on the unselected reading itself.

For the average, $C_B$ in (2) is bounded uniformly in the phases. Its square is bounded by a constant times a fixed smeared four-point function by commuting the separated factors. Use [the tensor identity and characterContinuity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L133-L150) and compactness of the character space. Consequently one can square (6), use (2) and integrate, applying Jensen to the squared cumulative mass. In particular with $x=1/a$, $k$ a positive integer and $R=16ka$, the filter of §4 gives
$$
 \nu([0,1/R])^2\le C R^{16}\big(\sigma((0,1/a])+\rho^{2k}\big).          \tag{10}
$$
Here and below the measures are the averaged ones in the unselected case.

Put $F(t)=t^6P(t)$. For $s\ge t$,
$$
 F(t)-F(s)=\int_t^s v^5U(v)\,dv
 \le \tfrac12((s/t)^2-1)u(t)F(t),
$$
since $v^4U(v)=\int_v^\infty y^3 K(y)dy$ decreases. Choose $k=\lceil C_0\ell(t)\rceil$. If $u(t)\ge \epsilon/k^2$ then §1 gives $A(t)\gtrsim 1/(tk^2)$, sufficient since $H$ stays bounded. Otherwise $H(t)\le(7/3)(6+u)F(t)$ by §1. For $b>1$,
$$
 I_4(1,bz)=b^6 I_4(b,z)\le b^6 e^{-(b-1)z} I_4(1,z).
$$
Choose a fixed $b$ with $b^6 e^{-(b-1)}<1/4$ and take $s=bR$ above. Choosing $\epsilon$ sufficiently small gives $F(bR)\ge F(t)/2$. Then the contribution to $F(bR)$ from $m>1/R$ is at most $F(R)/4$. Thus $\nu([0,1/R])\ge F(t)/(4I_4(1,0))\gtrsim H(t)$.

In (10) the error $R^{16}\rho^{2k}=o(H(t)^2)$ for fixed sufficiently large $C_0$, because $H$ stays bounded and $\ell$ controls both $\log t$ and $\log(1/H)$ from above up to constants. Thus $\sigma((0,1/a])\gtrsim H(t)^2/R^{16}$. The lower bound for $J_2$ in §4 and $A(t)\ge 2J_2(a)/(a^3D(t))$ prove (9). In this small-$u$ case the bound comes entirely from spin two. The other case uses the full invariant-mass response.
