# Tests of the quantum rigidity criterion

16 December 2026 · [Derivation and assumptions](quantum-rigidity.md) · [Total charge argument](prior-art.md)

The examples distinguish a true lower spectral edge from a very convincing signal at finite times. When we specify just a pair of positive stress spectral measures, we test two-point kinematics. Such data alone need not generate translations on a local quantum theory.

## 1. Two free fields

**Maxwell.** Write $h=1/(\pi^2t^4)$. On the time axis Wick contraction gives $D=3h^2$, the trace vanishes and $Y=8$. Thus $A=\mathcal Q=L=0$, $B=4$, $x=2$, $V=8$, $K/D=8$. The total criterion requires $V-6\le c<x(T)$. Here $V-6=x(T)=2$ exactly. The strict inequality fails, as required for a massless field.

**Free massless scalar with the canonical, unimproved stress.** This example has a nonzero trace. Let $d_a=\partial_a\phi$. The separated contractions are $h_s\,\mathrm{diag}(1,1,1,-3)$ with $h_s=1/(2\pi^2t^4)$. Use $T_{44}=(d_4^2-\sum_i d_i^2)/2$ and $\Theta=-\sum_a d_a^2$. Direct Wick contraction gives

$$
D=6h_s^2,\qquad C=-6h_s^2,\qquad X=24h_s^2 .
$$

Hence $A=1$, $B=3$, $\mathcal Q=3$, $L=1$. The equality $L=A$ cancels the growth exactly. There is a genuine physical trace response for that stress choice and zero gap. Its trace can be changed by improvement. This example tests the equations, without reproducing the Yang–Mills anomaly.

## 2. A single invariant mass

At fixed $\mu$, changing variables from spatial momentum to energy gives

$$
I_4(t,\mu)=2\pi\int_\mu^\infty (E^2-\mu^2)^{5/2} e^{-tE}dE
=30\pi\frac{\mu^3}{t^3}K_3(\mu t).
$$

For example the constant follows from the massless limit $I_4(t,0)=240\pi/t^6$. Set $z=\mu t$. The Bessel derivative identity gives $x_\mu=z K_2(z)/K_3(z)$. To check monotonicity use the integral $K_j(z)=\int_0^\infty e^{-z\cosh r}\cosh(jr)dr$. The ratio $K_2/K_3$ averages the decreasing function $\cosh(2r)/\cosh(3r)$ against the normalized $K_3$ integrand. Its derivative is minus the covariance with the increasing function $\cosh r$, hence positive for $z>0$. The ratio tends to one as the weight concentrates at $r=0$.

Thus $x_\mu/t$ increases to $\mu$, $V\le6$, and the projected mass speed in equation (11) vanishes. On a scalar shell $A=3x_\mu/5$ and $L\le0$. The bound for the detector is $\Gamma\ge\mu K_2(\mu T)/K_3(\mu T)$ for every $T>0$, approaching $\mu$ as $T$ grows. On a spin-two shell $A=0$ while the total test is unchanged. The factor of two for a physical gap enters only if the total translation argument applies.

### Why the bound can fail even in a gapped model

Use two masses $0<\mu_1<\mu_2$ with positive weights chosen so that their contributions to $D$ are equal at a prescribed large $T$. Then $\operatorname{Var}_{q_T}x_\mu=(x_{\mu_2}-x_{\mu_1})^2/4$ grows like $T^2(\mu_2-\mu_1)^2/4$ as the prescribed crossing moves out. The one-shell variances are nonnegative, so $V(T)$ is at least this large. The mean $x(T)$ grows only linearly. A fixed bound $V-6\le c<x(T)$ can fail near the crossing although the true detector edge remains $\mu_1$. This demonstrates the extra content of the sufficient estimate.

## 3. Unbounded trace growth with a zero edge

Take only a scalar channel with $d\nu_0=\mu e^{-a/\mu}d\mu$, $a>0$. There is support at every positive mass. Consequently $\Gamma=0$ and $A/t\to0$. Yet $A$ tends to infinity.

Indeed under the normalized joint measure proportional to
$|\mathbf p|^4 e^{-tE}\mu e^{-a/\mu}d\mu\,d^3p/(2E)$, integrate the $\mu$ derivative of the density at fixed momentum. Both boundary terms vanish. This gives

$$
a\langle \mu^{-2}\rangle
=t\langle\mu/E\rangle-\langle 1/\mu-\mu/E^2\rangle\le t .
$$

Jensen's inequality gives $\langle E\rangle\ge\langle\mu\rangle\ge\sqrt{a/t}$. Hence

$$
A(t)=\tfrac35(t\langle E\rangle-6)\ \ge\ \tfrac35(\sqrt{at}-6).
$$

A large dimensionless response or even unlimited growth can therefore coexist with arbitrarily cheap excitations. A uniform estimate on how rapidly the state can redistribute its weight is essential for the proposed argument.

## 4. The finite-measurement obstruction

Here is a test of rigidity using the same right-inverse construction on the space of positive spectral measures. A finite set of exact readings can miss an entire low-mass component.

Start with positive stress spectra having a gap and with one spin channel carrying a measure $\nu$ of full support on a bounded open mass interval $I$ strictly above zero and above the edge. For definiteness take a continuous positive density there. Fix any finite set of linear separated stress readings from (6), including any finite collection of time derivatives at positive times. With the other channel held fixed, the readings vary as $\int F(\mu)d\nu(\mu)$ for a vector $F$ real analytic on $(0,\infty)$. Analyticity follows from the shell integrals at positive time. Linear dependencies among the readings are allowed.

Let $\mathcal L b=\int_I F b\,d\nu$ for real bounded $b$, taking $I$ with compact closure in the positive axis. The range is finite dimensional. Any vector orthogonal to the range annihilates $F$ almost everywhere on $I$, hence by continuity and analytic continuation on the whole positive axis. Therefore every $F(\mu)$ lies in the range of $\mathcal L$. Choose a bounded linear right inverse $R$ on that range by lifting a basis.

Take any finite positive measure $\eta$ supported below the old gap with support accumulating at zero, for instance a bounded density on $(0,\epsilon_0)$. The shell kernels used here are bounded near zero. Set $b=R\int Fd\eta$ and extend $b$ by zero outside $I$. Then

$$
d\nu_\epsilon=(1-\epsilon b)d\nu+\epsilon d\eta,\qquad
0<\epsilon<1/(1+\|b\|_\infty).
$$

This is positive. Its change in *every* chosen reading is exactly zero. All ratios and Gram entries calculated from those readings agree as well. The new detector edge is zero. One can choose the added component in the scalar channel when that is the channel with the interval. The construction respects the two-point conservation identities. It does not assert existence of a second full Yang–Mills theory with those correlators.

**Where positivity helps.** If the population of a whole low-energy band is certified to vanish, positivity forces the cross terms to vanish as well. In a block decomposition with projection $P$ and positive normalized state $\sigma$, Cauchy–Schwarz bounds the off-diagonal trace norm by $\sqrt{p(1-p)}$, $p=\operatorname{tr}(P\sigma)$. This follows by factoring $P\sigma(1-P)$ through $\sqrt\sigma$ and using Hilbert–Schmidt norms. At $p=0$ the state lies entirely on the complementary subspace.

For the energy band $0<E<s$ and $y_t$ the population is
$\int_{(0,s)} e^{-tE}d\rho(E)/D(t)$. A zero at a single time certifies absence of that band. Any positive population, however small, can eventually dominate the response if it occurs below the old edge. In the example above the right inverse exactly compensates the added population in finitely many readings. Those readings do not certify a zero band.

## 5. A sufficient condition on the low-energy density

This route uses one finite-time signal and a separate assumption about the *shape* of the continuum density. It is independent of any estimate at high energies beyond convergence of the two indicated correlators.

By §2 the point density of $D$ is

$$
w(E)=2\pi\int_{[0,E]}(E^2-\mu^2)^{5/2}d\nu(\mu),\qquad
D(t)=\int_0^\infty e^{-tE}w(E)dE.
$$

Fix an energy cutoff $E_*>0$ and $k>0$. Suppose $w^{1/k}$ is concave on the interval **where $w>0$ below $E_*$**. This assumption mentions no proposed value of the edge. At smooth points the test is $w w''\le(1-1/k)(w')^2$.

If the interval is nonempty, its left endpoint is $\Gamma$, and concavity with a zero left value gives $(E-\Gamma)w'\le k w$. Integrate the derivative of $(E-\Gamma)w(E)e^{-TE}$ up to $E_*$. The upper boundary term is nonnegative, giving

$$
T\int_\Gamma^{E_*}(E-\Gamma)w e^{-TE}dE
\le(k+1)\int_\Gamma^{E_*}w e^{-TE}dE.
$$

For the omitted tail use $T\int_{E_*}^\infty E e^{-TE}w\,dE\le T e^{-TE_*/2}[-D'(T/2)]$. The estimate also works if all weight lies above the cutoff. Thus, with $R_*=Te^{-TE_*/2}[-D'(T/2)]/D(T)$,

$$
\boxed{\displaystyle
2m\ge\Gamma\ge \frac{Y(T)-(k+1)-R_*}{T}
\ge \frac{6+\frac53 A(T)-(k+1)-R_*}{T}.}
$$

The first inequality uses the total-charge hypotheses. The test allows a zero edge. For example $w\propto E^7$ has $k=7$ and $Y=8$, with no positive conclusion. For one mass shell $k=5$ works since $\sqrt{E^2-\mu^2}$ is concave above threshold. The density of §3 decays faster than any power at zero, ruling out finite $k$ there by the secant inequality. New spectral contributions can also spoil concavity. We have no proof of the shape assumption for Yang–Mills.

## 6. A test using only overlaps at four times

There is a way to ask for a uniform quantum rigidity estimate without reconstructing the mass distribution, differentiating noisy data or measuring the trace. The following algebra also works for a positive transfer operator at integer multiples of the time step.

Write $r(t)=\log[D(t)/D(2t)]$. For the normalized vectors of the main note,

$$
O_{a,b}(t)=\langle y_{at},y_{bt}\rangle
=\frac{D((a+b)t/2)}{\sqrt{D(at)D(bt)}}\in(0,1].
$$

The invisible fraction of the second vector relative to the first is $\|P_{at}y_{bt}\|^2=1-O_{a,b}^2$. Direct cancellation gives

$$
b(t)=-\log\big[O_{1,3}(t)^2 O_{2,4}(t)\big]
=r(t)-\tfrac12r(2t)\ \ge0 .
$$

Since $r(t)/t\to\Gamma$, iteration gives the exact identity

$$
\Gamma=\frac{1}{T}\left[r(T)-\sum_{n=0}^\infty 2^{-n} b(2^nT)\right].
$$

In particular, if $O_{1,3}(t)^2 O_{2,4}(t)\ge\eta>0$ at the dyadic times $t=2^nT$, then

$$
\boxed{\displaystyle
2m\ge\Gamma\ge \frac1T\log\!\left[\eta^2\frac{D(T)}{D(2T)}\right].}
$$

The overlap product is unchanged by $D(t)\mapsto e^{-\delta t}D(t)$, so an overlap bound alone cannot impose a positive energy scale. For $D(t)=d\,t^{-p}e^{-\delta t}$ the product equals $2^{-p/2}$ and the bound with that value returns $\Gamma=\delta$ exactly, including $\delta=0$.

For a proposed physical application, first establish a lower bound $\eta$ independently from dynamics. Then check whether $D(2T)/D(T)<\eta^2$ at some physical $T$ from which the bound holds. Both parts matter. A finite list of successful overlap tests cannot replace the bound for all later times. The linear readings in §4 can include that entire finite list of raw correlators.

## 7. Two stress spectra with the same leading Yang–Mills anomaly

Can the positive response at short distances in the [main calculation](quantum-rigidity.md) remove the ambiguity in §4? We can test that directly. The following two spectra have identical leading short-distance predictions for $D$, $X/D$ and $A$. They can also agree exactly on a prescribed finite set of the readings of §4. One satisfies the large-time trace criterion. The other has zero detector edge despite unbounded trace growth.

**Common high masses.** Choose a scale $\Lambda>0$ and $M>e\Lambda$. For $\mu\ge M$ set

$$
d\nu=b\,\mu\,d\mu,\qquad
d\nu_0=f(\mu)d\nu,\qquad d\nu_2=(1-f(\mu))d\nu,\qquad
f(\mu)=\frac{5}{24\log^2(\mu/\Lambda)},\quad
b=\frac{d_G}{480\pi^5}.
$$

These are positive measures. Extending just the total $b\mu\,d\mu$ to zero would give $w(E)=2\pi b E^7/7$ and $D=1440\pi b/t^8$ exactly. A finite change on a bounded mass interval contributes at most $O(t^{-6})$ to $D$, $O(t^{-4})$ to $C$ and $O(t^{-2})$ to $X$. Consequently $D\sim 3d_G/(\pi^4t^8)$ and $x\to2$, $K/D\to8$ as $t\downarrow0$.

For the scalar integrals, replace $f(\mu)$ by $f(1/t)$ to leading order. To justify this, put $u=t\mu$ in (6) of the main note and write $\ell=\log(1/(t\Lambda))$. For each fixed $u>0$ the ratio $f(u/t)/f(1/t)$ tends to one. For $u\ge e^{-\ell/2}$ it is bounded by four. On the remaining part with $u\ge tM$ it is $O(\ell^2)$ and the dimensionless integration kernels for $-C$ and $X$ vanish at least as $u^3$ near zero. The large-$u$ tails decay exponentially. Dominated convergence on the first region and direct estimation on the second prove the substitution.

If the entire measure were scalar, the formulas would give $A=3x/5$ and $X/D=3K/(5D)$. With the stated fraction this yields

$$
A\sim\tfrac65 f(1/t)=\frac{1}{4\ell^2},\qquad
\frac XD\sim\tfrac{24}{5} f(1/t)=\frac{1}{\ell^2}.
$$

These are precisely the leading short-distance coefficients of §6 in the main note when $g(1/t)^2\sim1/(2b_0\ell)$. We chose the high-mass fraction to match these coefficients. This is a controlled comparison, with no claim to reproduce the full perturbative expansion.

**First completion.** Below $M$, put a single scalar atom at $0<\mu_0<M$ with nonzero weight. Then $\Gamma=\mu_0$. At late times all ratios and the derivatives in (8) agree with the one-shell formulas up to exponentially small corrections times powers of $t$. In particular $A$ grows linearly and $L$ is bounded above by a quantity tending to zero, so the trace criterion holds for sufficiently late $T$ with any fixed $c>0$.

**Second completion.** Apply §4 to a bounded interval above $M$ in the scalar channel. Add a small amount of $\mu e^{-a/\mu}d\mu$ on $0<\mu<\mu_0/2$, with $a>0$, and compensate the prescribed finite readings exactly in that interval above $M$. The compensator preserves positivity and leaves the leading short-distance behavior unchanged. Now $\Gamma=0$. At large $t$ the added measure dominates. The part omitted from the example in §3 has mass at least $\mu_0/2$ and is exponentially suppressed relative to a measure with edge zero. The same holds for the first time derivative and the trace integrals. Thus $A$ grows without bound while $A/t\to0$.

The order of choices matters. For **each** finite list there is such a second completion. Agreement for *all* positive times would determine the Laplace measure and make this impossible. The test shows exactly which inputs still leave the gap undecided. These are positive conserved two-point spectra with chosen ultraviolet coefficients. We have imposed neither the full translation identity on local words nor the interacting Yang–Mills field equations on higher correlations.
