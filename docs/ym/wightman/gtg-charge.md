# A stronger late-time estimate from a time-averaged stress probe

20 December 2026 · [Transverse charge](stress-transverse.md) · [Invariant mass](stress-invariant.md) · [Physical target](../status.md)

**Paper calculation for review.** On the same reconstructed Wilson stress, temporal averaging and spacelike locality improve the powers in the transverse charge estimate. No bounded field operators, uniform estimates in the number of fields or scattering hypotheses are needed. The test uses a physical spacetime region growing with the separation. This is separate from the [fixed lattice patch calculation](gtg-cleaning.md).

Write $A(t),A_2(t),D(t),P(t),J_2(t),\nu,\sigma$ as in the two stress notes. Here $A$ is the mean of $m^2/E$ in the actual one-unit differenced stress reading, and $A_2$ uses the spin-two numerator and the same full denominator. Put
$$
 H(t)=t^8 D(t),\quad F(t)=t^6 P(t),\quad
 \ell(t)=1+\log_+(t/H(t)).
$$
For each fixed positive integer $n$, put $\alpha=1-1/n$ and $p=16-6\alpha=10+6/n$. In a phase and in the unselected reading, at every sufficiently large physical time,
$$
 \boxed{\quad A(t)\ \ge\ c_n\,
       \frac{H(t)^{1/n}}{t^{p-1}\ell(t)^p} .\quad}                       \tag{1}
$$
In particular for each $\delta>0$,
$$
                   \limsup_{t\to\infty}t^{9+\delta}A(t)=\infty .         \tag{2}
$$
If the stress has a null pole then $t^{9+\delta}A_2(t)\to\infty$ at **all** late times. Both assertions also apply to integer times. The constants may depend on the realized theory. These results still allow a gapless interacting theory.

## 1. Smoothing a local stress measurement

Use the compact real even product test with nonnegative unit-mass factors from [the transverse calculation, §3](stress-transverse.md#3-a-lower-bound-on-the-other-side-of-the-commutator) on $T_{11}$. Denote the field minus its phase mean by $B$. Write $B(s)$ for its translate by $s$ in time and $B_R$ for its translate by $R e_1$ in space. Given a real even smooth probability density $g$ supported on $|s|<R/16$, put
$$
                       B_g=\int g(s)B(s)\,ds.
$$
This means a single smeared field minus the constant. Take the divergence-free translation charge $Q_R$ of [§2 there](stress-transverse.md#2-a-spatial-translation-that-sees-only-spin-two). The profile is one in direction $1$ on radius $R/4$, vanishes outside $R/3$, and the unit-mass time test is supported in $|s|<R/8$. The extra support $R/16$ for $B_g$ leaves $R/16$ of spacelike separation from the part of the charge where its spatial profile changes, up to the fixed radius of $B$. The charge is spacelike to $B_R$, and $B_R$ is spacelike to $B_g$. Thus the local Ward identity gives
$$
  c R^{-7}\nu([0,1/R])
     \le |\langle B_R D_1B_g\rangle|
     = |\langle i[Q_R,B_R B_g]\rangle|
     \le 2\|Q_R\Omega\|\,\|B_R B_g\Omega\| .                         \tag{3}
$$
For the lower bound apply the positive spacelike shell formula (5) there. The additional factor is $\int g(s)e^{s q_1}ds\ge1$. The original proof by continuation is valid on the enlarged supports since the relative time is less than the spatial distance. Restriction to $1\le R|q|\le2$ and $0\le Rm\le1$ gives the same constant. Centering has no effect on the derivative, and the commuting Hermitian fields give a symmetric product on the common domain.

## 2. Interpolation using only spacelike products

For every fixed $n\ge1$, uniformly in $g$, $R$ sufficiently large and the phase,
$$
                  \|B_R B_g\Omega\|
                       \le C_n \|B_g\Omega\|^{1-1/n}.                 \tag{4}
$$
For $n=1$ the right side is simply $C_1$. Here is the full domain and moment argument.

* The pinned [field system and W1–W3](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Wightman.lean#L63-L97) have a common invariant domain containing $\Omega$ and preserved by every smeared field. The [stress adjoint, tensor identification and character continuity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L90-L143) imply that $B$ is symmetric there and that $\|B^j\Omega\|^2$ is a continuous function of the phase for every fixed $j$. Indeed it is the vacuum expectation of $B^{2j}$, a finite polynomial in fixed smeared moments and the one-point mean. The character space is compact. This bounds all needed moments, in particular those of order $4n$. Translation covariance gives the same bounds at every translate.
* On the indicated time support, spacelike commutation on the domain gives
$$
 \|B_R^n B(s)\Omega\|^2
       =\langle B_R^{2n}\Omega,B(s)^2\Omega\rangle
       \le \|B^{2n}\Omega\|\,\|B^2\Omega\|.
$$
Integrating against $g$ gives $\|B_R^n B_g\Omega\|\le C'_n$. To justify the integration one can pair against a domain bra and move $B_R^n$ to that bra. W1 continuity on the vacuum identifies the integral with the smeared test, and density gives the norm estimate. This avoids applying an unbounded operator to a Hilbert-space integral.
* With $\xi=B_g\Omega$ write $a_j=\|B_R^j\xi\|$. By symmetry and Cauchy, $a_j^2\le a_{j-1}a_{j+1}$. Log convexity gives $a_1\le a_0^{1-1/n}a_n^{1/n}$, with zeros handled directly. No self-adjoint extension or strong commutation theorem is used.

Only the number $n$ fixed before the large-distance limit enters the proof. Sending $n$ to infinity at one fixed cutoff would need additional growth estimates.

## 3. Comparing only the relevant frequencies

Denote $a=\sqrt{t^2+1}$. Let $k$ be a positive integer and $R=64ka$. Use the following two time filters.

1. For the charge take a fixed even nonnegative smooth unit-mass compact bump convolved with $k$ copies of the uniform law on $[-a,a]$.
2. For $B_g$ take a fixed such smooth bump rescaled to width $R/64$ and convolve with the same $k$ copies. Choose the original bump supported in $[-1,1]$.

The support conditions hold for large $t$. Both Fourier transforms acquire a factor of absolute value at most $\rho^k$ for $E\ge1/a$, where $\rho=\sup_{u\ge1}|\sin(u)/u|<1$. By [the charge shell formula (3)](stress-transverse.md#2-a-spatial-translation-that-sees-only-spin-two) and spatial scaling,
$$
 \|Q_R\Omega\|^2\le C R^2(\sigma((0,1/a])+\rho^{2k}).
$$
Indeed, the spatial integral with $1/E\le1/|q|$ costs $C R^2$ and the fixed time bump controls the large masses. For the second probe the timelike $11,11$ density is $(m^2+q_1^2)^2\,d^3q/(2E)$ times $d\nu$, also valid at $m=0$. The fixed test's Fourier transform has absolute value at most one. For every sufficiently large $N$,
$$
 \begin{split}
 \|B_g\Omega\|^2
 &\le C_N\int d\nu(m)\int E^4(1+R E)^{-N}
         \big({\bf1}_{m\le1/a}+\rho^{2k}\big)\frac{d^3q}{2E}\\
 &\le C R^{-6}\left(\nu([0,1/a])+\rho^{2k}\right)
 \le C'R^{-6}\left(F(t)+\rho^{2k}\right).                           \tag{5}
 \end{split}
$$
For the second inequality use $q=u/R$, retaining enough powers of $(1+Rm)^{-1}$ to integrate the tail. For the third, $F(t)=\int I_4(1,tm)d\nu$ and $I_4(1,\cdot)$ has a positive minimum on $[0,1]$.

These bounds also hold after averaging squared norms over phases, now with the averaged measures and common finite constants. The large-mass integrals of the averaged measures are finite against sufficiently many inverse powers by the short-distance bound on $P$ and $\sigma\le m^2\nu$. The measurability and averaging argument is [§5 of the transverse note](stress-transverse.md#5-averaging-the-phases). Integrate (3) **before squaring**, use (4), Cauchy over phases and Jensen on the concave power $\alpha$ of the squared norm. Thus in either case
$$
 \boxed{\quad
   \nu([0,1/R])^2\le
      C_n R^{p}\big(\sigma((0,1/a])+\rho^{2k}\big)
                         \big(F(t)+\rho^{2k}\big)^\alpha .
       \quad}                                                       \tag{6}
$$
The square of the lower estimate costs $R^{14}$, the charge costs $R^2$, and the probe saves $R^{6\alpha}$.

## 4. Every late separation

Take $k=\lceil C_0\ell(t)\rceil$ with $C_0$ sufficiently large. The radial bound gives $0<H(t)\le C$ eventually. Thus
$$
                 \rho^{2k}=o\big(H(t)^2 R^{-16}\big).
$$
For instance, $t/H(t)$ tends to infinity, $\rho^{2k}$ is at most an arbitrarily large inverse power of this ratio by the choice of $C_0$, and $R^{16}/H(t)^2\lesssim (t/H(t))^{16}\ell(t)^{16}$ for large $t$.

Use $u=U/P$ of [the transverse note, §§1,7](stress-transverse.md#7-a-bound-at-every-late-separation-from-the-original-wilson-reading). Its estimates give
$$
 A(t)\gtrsim u(t)/t,\qquad
 H(t)\le\tfrac73(6+u(t))F(t),\qquad
 F(t)-F(s)\le \tfrac12((s/t)^2-1)u(t)F(t)\quad(s\ge t).
$$
If $u(t)\ge\epsilon/k^2$, the first bound suffices for (1). Otherwise $F(t)\gtrsim H(t)$. Choose $b>1$ fixed such that $b^6e^{-(b-1)}<1/4$. For sufficiently small fixed $\epsilon$ the third bound gives $F(bR)\ge F(t)/2$. The contribution of $m>1/R$ to $F(bR)$ is at most $F(R)/4$ since $I_4(1,bz)\le b^6e^{-(b-1)z}I_4(1,z)$. Consequently $\nu([0,1/R])\ge F(t)/(4I_4(1,0))$. Equation (6) now yields
$$
                  \sigma((0,1/a])\gtrsim_n R^{-p}H(t)^{2-\alpha}.
$$
By the positive transform bound of [the invariant-mass note, §7](stress-invariant.md#7-a-local-wilson-reading-for-both-spin-channels) restricted to spin two,
$$
 A(t)\ge A_2(t)\ge\frac{2J_2(a)}{a^3D(t)}
      \gtrsim\frac{t\,\sigma((0,1/a])}{H(t)} .
$$
Here $J_2(a)=a^{-4}\int I_4(1,am)d\sigma$. This proves (1).

In the presence of a pole use (6) directly. Its left side stays bounded below, $F(t)$ stays bounded above and $H(t)$ stays between positive constants. Thus $A_2(t)\gtrsim_n t^{1-p}(\log t)^{-p}$. Choose $6/n<\delta$. In the absence of a pole, $\int_1^\infty A(t)dt=\infty$ by [§1 there](stress-transverse.md#1-the-pole-free-case), so (2) follows as well. The integer-time statement follows by the bounded ratios of the numerator and denominator at times differing by at most one, since each is a nonzero positive Laplace transform.

## 5. What a second smoothing can establish

The same argument permits an independent copy of the $g$ filter on the distant probe. The right side of the positive spacelike formula gains another factor at least one. For the upper bound apply (4) at each distant translate, and then integrate. This gives exactly the estimate already proved. Distinct timelike translates of a single measurement need not commute. Moreover the small vacuum norm of each averaged measurement separately gives no product of the two small norms.

An elementary obstruction to that last inference is a perfectly correlated pair of commuting projections $X,Y$ on a common probability space, both equal to the indicator of an event of probability $R^{-6}$. After subtracting the means, each vacuum norm is asymptotic to $R^{-3}$, every fixed power has bounded vacuum norm, and the product still has norm asymptotic to $R^{-3}$. This example tests only the moment inference. It does not impose stress covariance, the Ward identity or any Wilson dynamics. An additional gain would require a bound on the joint fluctuations of the two smoothed fields. Equation (1) does not give a nonzero limiting stress slope.

## 6. Information retained by the two separated regions

Here are consequences of smoothing **both** ends. They use a finite list of moments of Hermitian probes. They apply without knowing the vacuum means in individual phases.

Write $S_x$ for the original uncentered $T_{11}$ measurement at spatial center $x e_1$, convolved in time with $g$. Take $h=R/32$ and
$$
          X=S_0-S_{-h},\qquad Y=S_R-S_{R+h}.
$$
Their supports are spacelike separated with an unused region of width comparable to $R$ between them. Translation invariance makes both means zero, also before phase selection. For the joint vacuum moments put
$$
       v=\langle X^2\rangle=\langle Y^2\rangle,\qquad
       d=\langle XY\rangle,\qquad q=\langle X^2Y^2\rangle.
$$
The fields commute on the common domain, so $q=\|XY\Omega\|^2$ in a phase. The notation also includes the phase average. The positive shell integral of [the transverse note, §3](stress-transverse.md#3-a-lower-bound-on-the-other-side-of-the-commutator) without the derivative now has two extra factors,
$$
             (1-e^{-h\omega})^2
             \left(\int g(s)e^{s q_1}ds\right)^2 .
$$
Here $q_1$ is the old time momentum in the rotated integral. The first is bounded below on $1\le R|\mathbf q|\le2$, and the second is at least one. In particular $0<d\le v$ and
$$
 d\gtrsim R^{-6}\nu([0,1/R]),\qquad
 v\lesssim R^{-6}(F(t)+\rho^{2k}),\qquad
 d^2\le q\le C_n v^\alpha.                                         \tag{7}
$$
The variance bound uses (5) twice. For the last bound apply the interpolation of §2 to $X\Omega$ with each *unsmoothed* distant translate in $Y$. Every pair of unsmoothed local and distant translates in the averages remains spacelike. The same Cauchy estimate controls the high power against $X\Omega$ after the two averages and subtractions, with at most a fixed factor. Integrate the distant translate after interpolation. The phase average uses concavity as before.

In the small-$u$ case of §4 put $z=R^{-6} F(t)$. Then
$$
                       d\asymp v\asymp z .
$$
This also holds for a pole at all late times by its direct contribution to (7). Thus the normalized correlation is bounded below, independently of how small the raw stress fluctuations have become. In a classical joint realization the chi-squared divergence from the product of the marginals is at least $d^2/v^2$, by testing the likelihood ratio minus one against $XY$ in the product law.

### A relative entropy bound from three numbers

For any classical pair of real outcomes reproducing these means and $v,d,q$, its mutual information in nats obeys
$$
  I(X:Y)\ge \mathcal I(v,d,q)
       :=d^2\int_0^\infty\frac{ds}{(1+s)^2(v^2+s q)}.                \tag{8}
$$
One derivation uses [Kosaki's variational formula](https://www.theta.ro/jot/archive/1986-016-002/1986-016-002-010.pdf) in [the normalization of Hollands, equation (8)](https://link.springer.com/article/10.1007/s11005-021-01474-2). Write $P$ for the joint law and $Q$ for its product comparison. In the quadratic minimization of
$$
             P(x^2)+s^{-1}Q((1-x)^2)
$$
try $x=1/(1+s)+r\,XY$. The expression equals
$$
        \frac1{1+s}+\frac{2rd}{1+s}+r^2(q+v^2/s).
$$
Optimize $r$ and integrate the saving against $ds/s$. The scalar baseline contributes zero in the entropy limit since $\log N-\int_{1/N}^\infty ds/[s(1+s)]\to0$. For rigor use the test first over a compact positive $s$ interval with $XY$ truncated, approximating the coefficient functions by step functions. Outside the interval use the scalar optimizer, approximated similarly on compact intervals and then replaced by zero at large $s$ with vanishing cost. Remove the truncation by the two finite second moments of $XY$ and exhaust the positive axis. This proves (8). It also applies to the quantum mutual information of any bipartite implementation admitting the indicated two local measurements, by data processing.

No spectral theorem for a pair of unbounded Wightman fields has been assumed here. The number $\mathcal I$ is directly defined from the reconstructed moments. The class of classical pairs matching just the specified numbers is nonempty. If $q\ge v^2$, take $Z=q/v$ with probability $v^2/q$ and zero otherwise. Let $X$ be a fair independent sign times $\sqrt Z$ and $Y$ a further independent sign of mean $d/v$ times $X$. If $q<v^2$, take $X^2,Y^2$ to be the two numbers $v\pm\sqrt{v^2-q}$ in random order. Use a fair sign for $X$ and give $Y$ the same sign multiplied by an independent sign of mean $d/\sqrt q$. These examples certify feasibility of the finite moment comparison only. They need not realize the other Wightman moments. Strong commutation of self-adjoint field realizations and existence of a normal product state on particular continuum local algebras are separate issues.

In the small-$u$ or pole case, (7) and integration from $s=z^{2-\alpha}$ to $1$ in (8) give
$$
                   \mathcal I(v,d,q)\gtrsim_n
                         z^{1+1/n}\log(1/z).                         \tag{9}
$$
This holds on the unselected moments themselves. The information retained across the empty collar is mutual information between the two probes. It is not a bound after conditioning on observations inside that collar.

### Exponential rate for fixed physical probes

Keep $h>0$ and the smooth probability $g$ fixed instead, and increase only $R$. Now $v>0$ is fixed, $q$ is bounded by the spacelike estimate, and $d$ is a positive Laplace transform in $R$ with edge $\Gamma=\inf\operatorname{supp}\nu$. Indeed the shell weights are positive on a neighborhood of arbitrarily small nonzero spatial momenta on every shell, and the integral is finite at a sufficiently large starting separation. These statements also hold after phase averaging. Since $d^2\le q\le C$, the integral in (8) is bounded below by a positive constant and above by $C'(1+|\log d|)$ as $d\downarrow0$, by splitting at $s=1$ and $s=v^2/d^2$. Therefore
$$
                  \lim_{R\to\infty}
                    -R^{-1}\log\mathcal I(v,d,q)=2\Gamma .           \tag{10}
$$
The formula concerns the explicit witness. A general mutual information can be larger. An exponential upper bound on the mutual information of a matching physical realization would force a positive stress edge. The calculation does not supply such an upper bound.
