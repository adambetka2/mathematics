# The invariant-mass contribution of the Wilson stress difference

20 December 2026 · [Radial identity](stress-radial.md) · [Rigidity and flexibility](../bending/quantum-rigidity.md) · [Numerical check](../../../ym/experiments/stress_invariant.py)

This paper calculation uses the same realized Wilson hierarchy as the stress test. It gives a **strict lower bound at every finite positive separation**, a two-sided estimate with asymptotically vanishing relative uncertainty, and the short-distance coefficient due to the trace anomaly. The lower bound obtained here can go to zero at large separation. A mass gap remains unproved.

For a bound from just two nearby tensor readings and the original difference, see [equation (7)](#7-a-local-wilson-reading-for-both-spin-channels).

## 1. Quantities and results

Use the positive stress spectral measure $\mu$ of [the boost calculation](stress-boost-bound.md) for the $00$ component in a phase. Use $E$ for energy, $r$ for spatial momentum magnitude, $s=E^2-r^2$, $w(r)=1-\sin(r)/r$ and $w(0)=0$. Write
$$
 D(t)=2\int e^{-tE}w\,d\mu,\qquad
 N(t)=\int e^{-tE}w\,\frac{s}{E}\,d\mu,\qquad A(t)=2N(t)/D(t).
$$
The integrands vanish at the origin. $A$ is exactly the first term in the radial identity. For the unselected reading average the two integrals separately before dividing. Then $D(n+2)=D_n$ of the [status note](../status.md). In this note $D$ includes the difference, unlike $D$ in the earlier bending notes.

Write $X$ for the connected trace two-point function along Euclidean time. Let $K$ be the connected contraction of trace times trace plus twice the full Minkowski tensor contraction, evaluated at that same imaginary time, using metric signs on **both** indices. Equivalently use (4) below. All vacuum subtractions are within each phase. Set $a=\sqrt{t^2+1}$ and
$$
 \mathcal L_K(t)=\frac{7K(t)}{6t^3}
 +\int_t^\infty \left(\frac{4v^3}{t^7}-\frac{1}{2v^4}\right) K(v)\,dv .
$$
For each phase and for the mixture,
$$
 \boxed{\quad 0<\frac{35 X(a)}{9a^3D(t)}
 \le \frac{2\mathcal L_K(a)}{D(t)}\le A(t)
 \le \frac{2\mathcal L_K(t)}{D(t)}.\quad}                 \tag{1}
$$
In fact the scalar contribution alone is squeezed by replacing $K$ with $5X/3$ in the two transform bounds, keeping the full denominator. The kernel in the integral is positive. Both transform bounds have ratio tending to one as $t\to\infty$, even if the answer tends to zero. No isolated lightest mass, spectral density at threshold or lower spectral cutoff is used.

For the pinned normalization the short-distance laws are
$$
 A(t)\sim\frac{16}{9t},\qquad
 A_{\rm scalar}(t)\sim\frac{10}{27t\log^2(1/t)}.            \tag{2}
$$
The second coefficient uses the nonzero Wilson trace anomaly. The leading total includes the Maxwell contribution, which also occurs without non-Abelian interactions. The two effects must be distinguished.

## 2. Positive shell measures

Here is the measure argument behind the shell formulas in [the earlier quantum calculation](../bending/quantum-rigidity.md#4-what-part-of-the-freedom-is-forced-by-relativity). Use the positive matrix measure for the ten symmetric components, after removing the atom at zero momentum. The [pinned tensor law and conservation](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L50-L64) give equivariance by tensor congruence and transversality. Use the sign convention of the boost note. Spatial signs do not affect the squared longitudinal component.

On the timelike cone disintegrate over mass $m=\sqrt{s}$. To see why the conditional matrix has the invariant orbit measure, move its indices to rest by a standard boost depending on momentum and take the ordinary matrix trace there. This is a positive scalar measure independent of the chosen boost, since the stabilizer acts by rotations. It is invariant and locally finite away from the light cone. Invariant scalar measure on each hyperboloid is proportional to $d^3p/(2E)$ by uniqueness of invariant measure on a homogeneous space. One can first restrict mass to compact intervals in $(0,\infty)$, normalize the disintegration on a common bounded momentum patch and impose invariance on a countable dense set of boosts and rotations before using continuity on compact tests. The rest-frame matrix density is rotation invariant and constant along each orbit in the transported frame. For example, lift the density to Lorentz frames and undo the tensor action of the frame. The lift is essentially constant by left invariance and Fubini against Haar. Right stabilizer invariance gives the rotation constraint. This avoids evaluating a measure at a rest point.

At rest the tensor is spatial. Split its covariance into scalar and traceless symmetric parts. For each normalize a measure $d\nu_i(m)$ by its squared longitudinal amplitude divided by $m^4$, absorbing the normalization of orbit measure. Boosting gives $r^4 d\nu_i$ for the $00$ measure. The scalar trace contributes $9m^4 d\nu_0$. The identity
$$
 15\,\operatorname{avg}_{|u|=1}|u_i u_j T_{ij}|^2
 =|\operatorname{tr} T|^2+2\sum_{ij}|T_{ij}|^2
$$
gives $15m^4(d\nu_0+d\nu_2)$ for $K$.

On the nonzero light cone the same frame argument applies to the equivariant matrix measure. More explicitly, lift the matrix measure to frames by integration over the stabilizer with Haar and undo the tensor action before taking its matrix entries. Each entry is locally finite and left invariant, hence a multiple of Haar. The stabilizer is unimodular, so the resulting positive matrix is invariant under it. Its range carries a finite-dimensional unitary action for the inverse covariance metric. The null rotations are unipotent, so act trivially on that range. In a null frame $q,e_1,e_2,\tilde q$, transversality leaves tensors built from $q,e_1,e_2$. Invariance under $e_i\mapsto e_i+c_i q$ eliminates the transverse and mixed terms. Only $q\otimes q$ remains. It gives a possible $m=0$ atom in $\nu$, with zero trace and zero contraction. The vacuum atom contributes to none of the connected quantities.

Put $d\nu=d\nu_0+d\nu_2$ with the possible null atom added, and
$$
 I_j(t,m)=\int r^j e^{-tE}\frac{d^3p}{2E},\qquad
 I_{j,w}(t,m)=\int w(r)r^j e^{-tE}\frac{d^3p}{2E}.
$$
Thus
$$
 D/2=\int I_{4,w}\,d\nu,\qquad
 N(t)=\int_t^\infty\int m^2 I_{4,w}(u,m)\,d\nu\,du,             \tag{3}
$$
$$
 X=9\int m^4 I_0\,d\nu_0,\qquad K=15\int m^4 I_0\,d\nu\ge5X/3. \tag{4}
$$
Near zero, local finiteness of $\nu$ follows by testing the $00$ measure on a fixed spatial annulus. At large masses one can use temperedness on successive annuli. Alternatively all the positive integrals below can first be restricted to compact mass bands and then increased. The angular calculation and every comparison are phasewise. Measurability of the separated tensor readings suffices for $K,X,D$. The numerator $N$ can also be integrated over phases, as a positive spectral integral obtained by increasing continuous cutoffs away from infinity. The fixed smooth joint spectral tests are measurable by [PhaseSource and characterContinuity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L90-L143).

## 3. Keeping the spatial step exactly one

Use the positive integral representation
$$
 \frac{e^{-uE}}{2E}=\frac1{2\sqrt\pi}\int_0^\infty
 \lambda^{-1/2} e^{-\lambda E^2-u^2/(4\lambda)}d\lambda.
$$
After integrating $r^4$ against the three-dimensional Gaussian, inserting $w$ multiplies the integrand by
$$
 f(z)=1-(1-4z/3+4z^2/15)e^{-z},\qquad z=1/(4\lambda).
$$
This follows by differentiating the shifted Gaussian integral twice in $\lambda$. Inserting $r^2/6$ instead multiplies it by $7z/3$. The pointwise bound $w\le r^2/6$ gives the upper estimate. For the lower one use $e^z\ge1+z+z^2/2$ to get $f(z)\ge (7z/3)e^{-z}$. The extra exponential changes **squared** separation by exactly one. Hence
$$
 I_6(\sqrt{u^2+1},m)/6\le I_{4,w}(u,m)\le I_6(u,m)/6.
$$
The change of variable $v=\sqrt{u^2+1}$ has $du/dv\ge1$. Consequently $L(a)\le N(t)\le L(t)$ for
$$
 L(t)=\frac16\int_t^\infty\int m^2 I_6(v,m)\,d\nu\,dv .
$$

## 4. Positive inversion of the stress contraction

On a positive mass shell, radial integration by parts gives $I_{j+2}=-(j+3)I_j'/v$ and $I_0''=m^2I_0-3I_0'/v$. In particular
$$
 I_6=105\left[-\frac{m^2 I_0'}{v^3}+\frac{6m^2 I_0}{v^4}-\frac{24 I_0'}{v^5}\right].
$$
Write $Y=15\int m^2 I_0\,d\nu$. The identity $(v^3Y')'=v^3K$ gives
$-Y'(v)=v^{-3}\int_v^\infty u^3K(u)\,du$ by integrating first on positive shells. Combining terms,
$$
 L(t)=\frac76\left[\frac{K(t)}{t^3}+3\int_t^\infty\frac{K(v)}{v^4}dv
       +24\int_t^\infty\frac{-Y'(v)}{v^5}dv\right]=\mathcal L_K(t).
$$
The last equality exchanges positive integrations. The null shell contributes zero throughout this step. This proves the non-strict bounds in (1). $L$ is a positive Laplace transform by its original definition. Once nonzero, its logarithmic slope on $[t_0,\infty)$ is bounded by the secant on $[t_0/2,t_0]$ in magnitude. Since $a-t\le1/(2t)$, $L(a)/L(t)\to1$. This argument works for each nonzero channel separately and after phase averaging.

## 5. Where the non-Abelian Wilson input enters

Use the construction's [TraceTest.shortDistance](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L177-L199) on the selected phase. Its coefficient is $C=3\dim\mathfrak g/\pi^4>0$. Apply [PhaseBound](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FieldMeasurements.lean#L17-L22) to the same fixed grade-four centered trace twice with $\delta=1/2$. Phase differences after multiplication by $t^8\log^2(1/t)$ cost at most $2\sqrt t\log^2(1/t)$. Subtracting the phase's own constant vacuum expectation squared changes no leading term, since one-point functions are continuous on the compact character space. Consequently, uniformly in the phases,
$$
 X(t)\sim C t^{-8}/\log^2(1/t).                                  \tag{5}
$$
This uses the trace from the Wilson construction, not a local mean commutator or a perturbative extrapolation through the crossover. The nonzero coefficient is essential. The free Maxwell trace alone would give zero.

By (4) and (5), $X(t)>0$ for every finite $t>0$. For an explicit lower bound involving only fixed readings, take $0<b<c$ and write $\lambda=\log[X(b)/X(c)]/(c-b)$. Log convexity gives $X(a)\ge X(c)e^{-\lambda(a-c)}$ for $a\ge c$. Combining (1) with the [radial bound](stress-radial.md), for $t\ge c$,
$$
 A(t)\ge\frac{35 X(c)}{9a^3 D(c)}
          \left(\frac{t+1}{c+1}\right)^8 e^{-\lambda(a-c)}.        \tag{6}
$$
For an unselected finite-moment version, replace $X$ everywhere in (6) by $X_h(v)=X(v)-X(v+h)$ for any fixed $h>0$. This is a smaller positive Laplace transform and the unknown phase subtraction cancels. Its two readings are differences of ordinary unselected trace pairs. On the Wilson refinement they are obtained by lifting the grade-four trace label and taking the prescribed separated-point limits. Strict inequalities with slack at fixed positions persist eventually on the ordered filter. The exponential in (6) can decay, so it cannot be dropped.

## 6. The high-energy normalization and the two coefficients

For the undifferenced connected time-axis energy reading $P(t)=\int I_4(t,m)\,d\nu$, the [Maxwell comparison with both slots marked](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L97-L110) gives $P(t)\sim C t^{-8}$. The six electric and magnetic free contractions per color have magnitudes $1/(\pi^2t^4)$ and the energy weights have magnitude $1/2$, giving $6\cdot2/4=3$. The mixed bound includes derivatives. Equivalently differentiate by squeezing secants of the positive Laplace transform. Since $(t\partial_t+4)(t\partial_t+6)I_4=15m^4 I_0$, it follows that $K(t)\sim 8C t^{-8}$.

For the numerator without the spatial weight use $I_4=15(m^2 I_0/t^2-4 I_0'/t^3)$ and integrate as in §4. This gives
$$
 N_{\rm raw}(t)=\int_t^\infty\int m^2 I_4(v,m)\,d\nu\,dv
 =\frac15\int_t^\infty K(v)v^{-2}dv+\frac4{5t^5}\int_t^\infty v^3K(v)dv .
$$
If the input is $K(v)\sim c v^{-8}\ell(v)$ with $\ell=1$ or $\log^{-2}(1/v)$, the result is asymptotic to $(2c/9)t^{-9}\ell(t)$ by elementary integration or l'Hôpital. Use first $K$, then $5X/3$ for the scalar channel. Restoring the spatial weight changes both raw numerators by bounded errors at zero, and $D/2=P+O(1)$. Indeed $|1-f(z)|\le C_1 e^{-z/2}$ in §3, so each discarded Fourier term costs at most the corresponding raw integral with $u$ replaced by $\sqrt{u^2+1/2}$ times $C_1$. For the numerators split the $u$ integral at one and use monotonicity on the tail. This proves (2). In particular $A_{\rm scalar}/A\sim 5/(24\log^2(1/t))$.

## 7. A local Wilson reading for both spin channels

One can dispense with the unknown phase constants **and** the infinite integral in the estimates. Write $[F,G]_t$ for the real symmetrized two-point function of the Euclidean Ward labels at $(0,t e_0)$, without centering. Use time index zero and write $S_{ab}$ for that Euclidean tensor, $S=\sum_a S_{aa}$. Define
$$
 R_a=[S,S_{aa}]_t+2\sum_b [S_{ab},S_{ab}]_t,\qquad
 J(t)=\sum_{a=1}^3 R_a-3R_0.
$$
This is a finite linear combination of the ordinary unselected Wilson insertion limits at **one separation**. The spatial and temporal directions use the same normalization. The result is
$$
 \boxed{\quad
 0<\max\left\{\frac{2J(a)}{a^3D(t)},\frac{7J(a)}{3a^3D(t)}-\frac1a\right\}
 \le A(t)\le \frac{7J(t)}{3t^3D(t)},\qquad a=\sqrt{t^2+1}.
 \quad}                                                        \tag{7}
$$
The width of this interval is $O(1/t)$ at infinity. The first lower bound divided by the upper tends to $6/7$ even if both decay. All statements apply to a phase as well as the mixture.

**Proof of the cancellation.** The one-point tensor is proportional to the Euclidean metric by vacuum covariance and continuation. Hence its disconnected contribution to every $R_a$ is the same. Apply the [Wick signs](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L35-L40) in each slot. On connected pairs $\sum_a R_a=K$ and $R_0$ is the contraction of the Minkowski trace with $T_{00}$ plus twice $\sum_b\eta_{bb}[T_{0b},T_{0b}]_t$, with $\eta=\operatorname{diag}(1,-1,-1,-1)$.

For a rest-frame spatial amplitude $H$, boost along $u$ with squared hyperbolic sine $k=r^2/m^2$. The contribution to $R_0$ is
$$
 -k\left(\operatorname{Re}(\overline{\operatorname{tr}H}\,u^\top H u)+2|Hu|^2\right).
$$
Indeed $T_{00}=k u^\top H u$ and contracting the other index of the zeroth row against itself uses Lorentz invariance. Angular averaging gives $-k(|\operatorname{tr}H|^2+2\|H\|^2)/3$. Both contractions vanish on $q\otimes q$ with $q$ null. Thus, with $Y$ from §4,
$$
 R_0^{\rm conn}=-5\int m^2 I_2\,d\nu=Y'/t,\qquad
 J=K-4Y'/t=t^2\int m^2 I_4\,d\nu.                             \tag{8}
$$
The last step uses §6. In particular $J\ge K\ge5X/3>0$. This proof does not assume that the signed expression for $J$ is pointwise positive in the bare link variables.

**Bounds.** By $I_6=-7 I_4'/t$,
$$
 L(t)=\frac76\left(\frac{J(t)}{t^3}-\int_t^\infty\frac{J(v)}{v^4}\,dv\right).
$$
Put $U=-Y'/t\ge0$. Then $tU'=-J$ and $(t^4J)'=t^4K'\le0$. The integral is at most $J(t)/(7t^3)$ by the latter identity. It is also at most $U(t)/t^3$ by the former. By §4, $7U(t)\le t^2\int I_6(t,m)\,d\nu$. At $a$ the last integral is at most $3D(t)$ by §3. Apply these two estimates at $a$ and discard the integral at $t$ to prove (7).

For the width, $J(t)/t^3$ is a positive Laplace transform by (8), so its ratio at $a,t$ is $1+O(1/t)$ by the secant estimate of §4. Also $A(t)\le -D'(t)/D(t)$ stays bounded at late times and the first lower bound in (7) then bounds the upper endpoint up to a bounded factor. This proves the claimed additive accuracy. In particular the ratio $7J(t)/(3t^3 D(t))$ tends to the energy edge seen by the differenced stress, by the radial identity. A positive value of $J(t)$ at one time does not fix that edge.

At fixed $t=n+2$, [the separated-point limit](../../../ym/lean/wightman/shift_hierarchy.lean#L63-L149) applies to each summand of $J(t)$ and $J(a)$ with rounded positions. Use the same Wilson hierarchy and refinement as for $D_n$. The denominator is eventually positive. The resulting endpoints converge before $n$ is increased. This makes (7) available without a phase selector, large-time extrapolation of a vacuum expectation or differentiation of the lattice readings.

## 8. Check and limitations

Run `uv run python ym/experiments/stress_invariant.py`. The program integrates the actual unit-displacement numerator in the momentum variable and compares it with both ends of (1). Independently it checks the positive transform against the direct $r^2/6$ insertion. It also tests (7), the Wick signs, the spin-two transverse projector and the scale-invariant normalization. These checks use explicit spectral examples. They do not simulate the Wilson law.

Equation (6) needs no long-distance hypothesis. Its exponential factor is the loss from transporting a fixed trace response to late times. For example, an extra light continuum of spin-two weight with measure proportional to $m\,dm$ near zero can dominate the energy reading without entering the trace. Even the scalar term can have spectral weight arbitrarily close to zero. The [earlier controls](../bending/quantum-tests.md) illustrate that problem. Statements about arbitrary positive spectral measures alone cannot exclude it. The [spatial translation charge](stress-transverse.md) gives a recurring polynomial lower bound and restricts which light tails are possible. A uniform positive lower bound for the actual running Wilson law remains open.

### A control with the same leading anomaly

Extend the total measure $b m\,dm$ of [the earlier anomaly control](../bending/quantum-tests.md#7-two-stress-spectra-with-the-same-leading-yangmills-anomaly) all the way to zero. Assign everything below its cutoff $M$ to spin two and keep the high-mass scalar fraction $5/(24\log^2(m/\Lambda))$. The earlier note uses the letter $A$ for a different ratio. The present $A$ retains both UV equivalents in (2), has no pole, and satisfies
$$
                         A(t)\sim\frac{20}{11t}\qquad(t\to\infty).
$$
Indeed in coordinates $E,x=r/E$ the undifferenced energy reading has measure proportional to $E^7 x^6\,dE\,dx$. After $y=tE$ the spatial weight $t^2 w(yx/t)$ tends to $y^2x^2/6$ and is bounded above by it. Thus the limiting mean of $t m^2/E=y(1-x^2)$ is $10(1-9/11)$. This passes the divergent-integral test and the lower-edge comparison for spin two. It is a two-point control, with no assertion that it realizes the commutator on a field algebra or the Wilson action. It identifies exactly why retaining the leading anomaly in a spectral argument is insufficient.
