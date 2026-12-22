# Can a local disturbance use the cheap change of sign?

16 December 2026 · [Origin of the sign](weak_box.md#5-why-the-full-gap-is-much-smaller) · [Pairs](escape.md) · [Balanced signs](balanced_signs.md) · [Counting momenta](sparse_spectrum.md) · [Checks](local_flux.md)

**Answer for the eight regions.** In pure periodic SU(2) the seven relative signs are exactly orthogonal to the local vacuum sector at every cutoff. A pair can cancel its charge. But every operation made solely from the eight orbit distances and homogeneous time evolution still leaves the state unchanged under spatial translations. A normalized, vacuum-subtracted state of this kind has vanishing overlap with every fixed local state in a relativistic infinite-volume limit. The second assertion works even for a rare residual left over after the signs cancel. Neither argument uses the estimates on the sizes of the wells.

These are paper proofs. The infinite-volume statement assumes a specified vacuum limit. It does not construct Yang–Mills theory or prove a lower bound for all its neutral excitations. A zero-momentum state in a finite box can be one member of a whole family of moving states. That family is the essential remaining issue.

## 1. What a local measurement can do

Take a periodic spatial lattice of side $N$, spacing $a$, physical side $L=Na$. Use the [continuous-time Hamiltonian](self_interaction.md) or the [Wilson transfer matrix](../../quantum/wilson_slabs.md), with energy measured above the vacuum. A seam operation $Z_i$ changes the sign of each link crossing one cut perpendicular to axis $i$. Use the same change at every Euclidean time. Every elementary face acquires sign $+1$, including a temporal face. The electric Laplacian, Haar measure and gauge constraint are invariant. The three commuting involutions fix the positive finite-volume vacuum and commute with time propagation. Moving a cut is a vertex gauge transformation on the intervening slab. Thus on physical states translations commute with the flips.

Write $Z_g$ for their products, $g\in G=(\mathbb Z/2)^3$. For a support graph $B$ it suffices that every cycle have **even** winding around each axis. This holds eventually for every bounded spacetime support in expanding boxes, including a region straddling a chosen seam. On each component choose a root. Multiply the seam signs along a path from the root to vertex $v$ to define $s_v$. Path independence follows from the cycle assumption. On an edge $vw$ the sign is $s_v s_w^{-1}$. These central vertex values extend arbitrarily outside $B$.

Consequently any gauge-invariant function of the links there is fixed. For a bounded local operator lifted to the link Hilbert space, conjugation on its factors is the same as conjugation by the extended vertex gauge transformation. Compression by the physical gauge projection removes that conjugation. This includes bounded functions of electric fields with gauge-invariant contractions. Unbounded insertions require a domain or a limit of such vectors. In the Euclidean formulation the change of variables preserves reflection and the reflected inner product, hence acts on the reconstructed Hilbert space.

Each individually gauge-invariant local insertion preserves the symmetry. Their product does too, even if a common remote cut cannot be chosen. This argument would fail for open colored pieces joined to make one winding line. For a vector $x$ prepared from the vacuum with these insertions and arbitrary time evolutions,
$$
 P_\chi=\tfrac18\sum_g\chi(g)Z_g,\qquad
 P_\chi x=0\quad(\chi\ne1).                                      \tag{1}
$$
This is the electric center [one-form symmetry](https://arxiv.org/abs/1412.5148) in link variables. It needs no assumption of confinement. Center-breaking matter or a group with trivial center changes its scope.

**No tunneling approximation.** For any profile $u$ the projection of $\sum_g c_g Z_gu$ on the neutral sector is $(\sum_g c_g)P_1u$. Its invariant part has rank at most one as the coefficients vary. Profiles need not be orthogonal or disjoint. The seven independent zero-sum coefficient patterns of the eight wells therefore have exactly zero local amplitude, even if their tails overlap. This says nothing about a second independent profile in the same well. For a trial state $y=\sum c_g Z_gu+r$ with zero sum and $\|x\|=1$, the normalized amplitude is at most $\|r\|/\|y\|$. Small absolute error before normalization is insufficient.

**Passing to a limit.** Between any two local vacuum vectors the entire charged spectral measure vanishes, at every regularization. Inserting $P_1$ on both sides of any bounded energy filter leaves their matrix element unchanged. One can first center, smear, propagate, subtract counterterms built from such words and normalize by any nonzero norm. The identities stay exact. Taking limits of the local reflected inner products gives the same vacuum representation after deleting the charged sectors. If only positive time separations are available, first prepare at positive time. The moments at multiples of a fixed time determine the measure of $e^{-tH}$ on $[0,1]$ for the prepared vector. A joint limit containing charged vectors places them orthogonally to the closed local span. There is no need to define a seam at infinity on $\mathbb R^3$. For approximate local representatives the required approximation is in the physical norm **after** normalization.

## 2. Why a neutral pair is a different question

Multiplication of two observables of one character is neutral. Pairs of wrapping flux tubes (torelons) can mix with glueballs in finite volume, as in [Meyer's study](https://arxiv.org/abs/hep-lat/0412021). No charge selection rule excludes the pair. For the actual sign profiles there is a second, independent symmetry.

* Each of the eight central flat orbits is specified by its three central holonomies. Translation shifts the cut representatives by a gauge transformation. Since product distance is translation invariant, the eight labeled distances $d_g(U)$ to the orbits are **each** invariant. This holds far away from all the tubes as well. The sign cutoffs in [the box construction](weak_box.md#5-why-the-full-gap-is-much-smaller) are functions of these distances. Any measurable function of them, including a normalized rare layer where they vanish or change, is spatially invariant.
* A traced straight winding along axis 1 at fixed transverse position is unchanged by a one-link translation in direction 1. The matrix factors undergo a cyclic permutation. Every function of the entire array of these traces, including products of two traces at arbitrary transverse separation, has the same invariance. The same applies to a thicker operator if its construction preserves this translation. A path with a marked defect need not have it.
* In either case the invariance persists through arbitrary words of such insertions preserving a common direction, linear combinations, centering, time propagation, spectral filtering, norm closure and normalization. The times and the number of insertions can depend on the cutoff. The order of evolution and multiplication does not matter for this symmetry. An actual simple energy level in a sector fixed by translations is also a momentum eigenstate. No assertion identifying it with a particular trial profile is needed.

This complements the [bare path estimate](thin_loops.md). Here even an exponentially small remainder normalized after arbitrarily long propagation is covered if it still has the symmetry. The conclusion concerns overlap with local probes in the limiting vacuum. It gives no lower bound for the energy of that remainder in its box.

## 3. A proof in infinite space

Let $a\to0$, $L\to\infty$ in any relation. Assume convergence of inner products of centered local probe vectors $x_a$ and their fixed physical spatial translates to those of $x$ in a strongly continuous, positive-energy Poincaré vacuum representation with forward spectrum and unique vacuum. Translations can be rounded to lattice points. Assume the limiting probe span is dense in the centered vacuum sector when making a sector-wide statement. There is no hypothesis on the rate of decay of correlations.

**No atoms of one component.** Let $P=(H,\mathbf P)$ have joint spectral measure $\mathsf E$. For every $c\in\mathbb R$,
$$
 \mathsf E\{p_1=c,\ p^0>0\}=0.                                    \tag{2}
$$
Indeed, on a nonzero forward four-vector the function $p_1\cosh u+p^0\sinh u$ is strictly increasing in rapidity $u$. Its derivative is at least $p^0e^{-|u|}$. For any vector, integrate the scalar spectral measure of the boosted set over a finite rapidity interval containing zero. Tonelli gives zero since each momentum contributes at most one rapidity. Covariance and strong continuity make the measure of the boosted set continuous in $u$, hence zero at zero. The only possible remainder at zero energy is the vacuum. This works on a light cone as well as a massive shell.

**A bound before taking limits.** Let $y_a$ be any centered unit vector invariant in one direction. For a fixed physical step $\ell>0$ take $U_a$ to translate by the nearest number of sites to $\ell/a$. For every fixed integer $J>0$,
$$
 |\langle x_a,y_a\rangle|
 \le\left\|\frac1J\sum_{j=0}^{J-1} U_a^j x_a\right\| .             \tag{3}
$$
First take the upper limit in the cutoffs. The right side converges by a finite Gram matrix calculation. Its continuum square is
$$
 \int \left|J^{-1}\sum_{j=0}^{J-1}e^{ij\ell p_1}\right|^2
             d\langle x,\mathsf E(p)x\rangle .
$$
Let $J\to\infty$. The integrand is bounded by one and tends to zero except on $p_1\in 2\pi\mathbb Z/\ell$. Equation (2) and centering give zero. This proves
$$
 \boxed{\quad\sup_{\|y_a\|=1,\ y_a\perp\Omega_a,\ U_a y_a=y_a}
                 |\langle x_a,y_a\rangle|\longrightarrow0.\quad} \tag{4}
$$
Approximate invariance in norm after normalization suffices, with error at most $(J-1)\|x_a\|\,\|(U_a-I)y_a\|/2$ for fixed $J$. For an arbitrary eigenphase of $U_a$, demodulate the translates by its inverse and take a converging subsequence of phases. The exceptional set is another countable set of planes. Hence (4) holds uniformly for any one longitudinal momentum, even a cutoff-dependent one of arbitrarily high multiplicity. A bounded number of such momenta follows by orthogonality. For the sum of families invariant along different axes use the union of their commuting momentum projections.

A shorter check for a bounded number of exceptional **states** is available even without translation invariance of individual eigenvectors. If the range of a translation-invariant projection has bounded dimension it uses at most that many longitudinal momenta. For growing families see the [reflection argument](sparse_spectrum.md).

There is no conflict with putting a physical particle at rest. A delta function of its momentum is a generalized vector. A local wave packet requires an increasing collection of momenta as the volume grows. At fixed physical torus size equation (2) is inapplicable and the second exclusion need not hold.

## 4. Can one attach the sign to a local packet?

A local decoration can break the translation symmetry. There is still a quantitative statement for a *common* slow sign. In the [ground-state representation](escape.md) write $T_t$ for the stationary Markov evolution, $S$ for multiplication by a real sign $\sigma=\pm1$ and
$$
 d_t=1-\langle\sigma,T_t\sigma\rangle
     =2\Pr(\sigma(X_0)\ne\sigma(X_t)).
$$
Use a sign with $d_t\to0$ at every fixed physical $t$. A sufficient test is $\|\sigma-u\|_2\to0$ and $Q(u)\to0$ in physical units, since $\sqrt{d_t}\le\|\sigma-u\|_2+\sqrt{tQ(u)}$ by the contraction $(I-T_t)^{1/2}$. The sign itself may have discontinuities. No assertion that this test holds on a physical refinement trajectory is needed in §§1–3.

Conditional Jensen gives, for any slice packet $f$,
$$
 \|(T_tS-ST_t)f\|_2^2
 \le 4\,\mathbb E[|f(X_t)|^2\,\mathbf1_{\sigma(X_t)\ne\sigma(X_0)}]
 \le 2K^2d_t+4\int_{|f|>K}|f|^2d\rho .                         \tag{5}
$$
Thus for families with uniformly integrable squared amplitudes the sign can be moved through a fixed time interval with vanishing error. Two copies cancel since $S^2=1$. In particular the energy laws of $Sf$ and $f$ have the same limits on continuous functions of $e^{-tH}$, by applying (5) at all fixed multiples of $t$. A sign can copy a preexisting packet into another flux sector at negligible extra cost. It supplies no new energy reduction for that packet. A level of vanishing spectral weight can still have arbitrarily small energy.

For a fixed finite number of bounded slice decorations and time intervals one can move paired copies together by (5), since multiplication and the Markov semigroup preserve a common sup bound up to the product of the operator bounds. If the resulting norms vanish, compare the error with the **final** norm. Equation (5) alone gives no uniform control of rare, highly amplified insertions. Pure distance profiles and translation-invariant pairs already have (4) regardless of this issue.

**An exact check on centering.** Consider two independent fair signs $z,\sigma$ at equilibrium. Let $z$ flip at rate $r>0$ and $\sigma$ at rate $\delta(1+z/2)$. The generator is reversible, with symmetry $\sigma\mapsto-\sigma$. At fixed $t>0$,
$$
 S T_t S\,1
 =\mathbb E_z \exp\left(-2\delta\int_0^t(1+z_s/2)\,ds\right)
 =1-2\delta t-\delta z\frac{1-e^{-2rt}}{2r}+O(\delta^2).
$$
Condition first on the path of $z$ and use the parity of the Poisson number of flips. The centered result is a multiple of $z$ exactly, since $z$ has only two values. Its normalization gives $-z$ for small $\delta>0$. This recovers the preexisting energy $2r$ even as the unnormalized change tends to zero. The [four-state calculation](../../../ym/experiments/bending/local_flux.py) checks this loss of information. The example has no spatial symmetry forcing the remainder away.

## 5. Even a marked remainder on rare sets

There is a useful version requiring no spatial symmetry of the remainder. Take eight disjoint cells $W_{g,a}=Z_g W_{1,a}$ of total probability tending to one. Let $y_a$ be unit in the ground-state representation. Assume it approaches *some* constants $c_{g,a}$ on these cells in vacuum probability, with arbitrary exceptional sets of vanishing probability. No $L^2$ convergence to the constants is assumed. The constants stay bounded since each cell has probability tending to $1/8$. Define $v_a$ to equal $c_{g,a}$ on its cell and the average of the eight constants on the complement. Then $P_1v_a$ is constant everywhere. For a centered neutral probe $x_a$, $\langle x_a,v_a\rangle=0$.

For $R_a=\{|y_a-v_a|>\epsilon\}$,
$$
 |\langle x_a,y_a\rangle|
 \le\epsilon\|x_a\|_2+(1+\|v_a\|_2)\|\mathbf1_{R_a}x_a\|_2 .
$$
If $|x_a|^2$ is uniformly integrable, the amplitude tends to zero. This includes conditional slice expectations of uniformly bounded path probes. It even allows all of the residual norm to concentrate on a marked rare set. If such probes are dense in the limit it excludes a surviving normalized state of this form. A second moment bound alone does not ensure uniform integrability. This argument requires a cell partition with the stated coverage. The equal-weight tubular localization in the weak-box calculation is not assumed to persist under continuum tuning.

## 6. Where a physical escape would have to live

Two independent flux patterns can leave a neutral shape after multiplication. A longitudinally modulated shape may have enough momenta for a local wave packet. Charge symmetry and Lorentz symmetry are consistent with a gapless neutral sector. For example tensor a system with these flips with a neutral free massless field. The selection rule persists and compactly smeared excitations in the second factor see energies arbitrarily close to zero. This logical check uses an extra field absent in pure Yang–Mills.

There are now two routes to a sufficient gap inequality. The [balanced sign argument](balanced_signs.md) shows under a spatial averaging assumption that a gapless local sector would require a neutral sign predictable over a fixed time but nearly balanced within each translation orbit on average. The [momentum count](sparse_spectrum.md) shows that even a growing set of exceptional momenta is insufficient unless it fills a positive physical momentum volume. It gives a test in one nonzero longitudinal momentum sector under stated reconstruction hypotheses. The missing inequality must come from the dynamics of nonuniform, neutral modes.

## Checks on the local flux argument

16 December 2026 · [Selection and signs](local_flux.md) · [Balanced signs](balanced_signs.md) · [Counting momenta](sparse_spectrum.md) · [Code](../../../ym/experiments/bending/local_flux.py) · [Run output](../../../ym/data/bending/local-flux.txt)

### Precisely what is proved where

| Statement | Status and hypotheses |
|---|---|
| The seven relative signs have zero local weight | Exact finite-cutoff symmetry argument for pure SU(2), preserved by local vacuum reconstruction. The energy of the signs need never be estimated. |
| Neutral states fixed under one continuous direction disappear from centered local overlaps | Paper proof using convergence of fixed translates to a relativistic infinite-space vacuum sector. Applies after normalization, even for arbitrarily long prior evolution. A marked path need not have this symmetry. |
| Pure plateaus with rare marked exceptions disappear | Paper proof for probes with uniformly integrable squared amplitudes and a covering by symmetry-related cells up to vanishing probability. |
| Gaplessness requires nearly deterministic, spatially balanced signs | Paper reduction with the additional averaging input in [§2](balanced_signs.md#2-inputs-and-order-of-limits). The slice functions can depend on arbitrarily distant links. |
| A positive-energy interval with a local signal needs many distinct momenta | Paper proof using the coordinate reflection forms and their separated correlation bounds. Counting in a prescribed longitudinal slice also uses rotated probe representatives. |
| An interacting four-dimensional continuum theory exists and has a positive gap | Open here. Neither a uniform bound for the balanced functions nor a strict excess in a nonzero momentum slice has been obtained for physical Yang–Mills refinement. See the [Jaffe–Witten problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6). |

### Scope of the formal result

| Theorem roots | Covered calculation |
|---|---|
| `selection`, `relative_sign`, `leakage`, `translates` | Orthogonality under a flip, cancellation for an orbit of profiles, norm error and finite translated-probe bound |
| `diff_hankel`, `double_identity`, `double`, `dyadic`, `interior`, `midpoint` | The translated second-difference Gram identities, norm amplification, iteration, interior constant 16 and diagonal convexity step |
| `projection`, `sparse`, `excess` | A phase-adjusted finite Gram estimate, summing over sectors and the last algebraic mass inequality |
| `full_average`, `correlations`, `select_sign`, `bounded_test` | Finite averaging and correlation estimates, selecting a low-disagreement sign and the last quantitative cost implication |

The checks do not formalize the lattice measure construction, spectral or boost arguments, conditional expectation, limiting procedures, Gaussian angular calculation or the application of the estimates to Yang–Mills.

### Independent finite tests

* On a periodic $6^3$ lattice with four time sites, random SU(2) links check all eight seam changes, temporal and spatial faces, a patch straddling three seams, and traced straight versus marked windings. A one-plaquette detour changes the longitudinal range of a neutral pair from about $10^{-16}$ to $0.2221$ on this sample. The Haar draw tests exact transformations only.
* The four-state process in [§4](#4-can-one-attach-the-sign-to-a-local-packet) uses $r=0.3$. At flip scale $10^{-6}$ the centered norm is about $7.52$ times $10^{-7}$, with normalized overlap $-1$ with $z$. This illustrates why small absolute error cannot settle the normalized question.
* A periodic reflected Gram model with both signs of exponential slope checks the dyadic identity in 976 cases. The maximum absolute residual was below $3$ times $10^{-16}$.
* For $n$ independent fair spins with time correlation $0.9$, take every cyclic translate of the first spin. Conditional on $j$ disagreeing spins the Gaussian angular disagreement is $\arccos(1-2j/n)/\pi$. In time, $j$ is binomial with success probability $0.05$. For a nontrivial spatial shift on a prime ring, the signs of successive spin products around the single cycle are uniform subject to product one, so $j$ is binomial at probability $1/2$ conditioned to be even. Summing these exact laws at $n=4099$ gives mean squared spatial average $0.0002440$ and time disagreement $0.1434859$, approaching $\arccos(0.9)/\pi=0.1435663$.
* For a free scalar with nearest-neighbor spatial dispersion, use $L=2\pi j$, $N=4j^2$ and an infrared mass $1/L$ for the massless test. At $M=2$, $k=1$ the massless ball and disk counts per physical volume and area are $0.1351039$ and $0.2385661$ at $j=64$, versus the limiting $0.1350949$ and $0.2387324$. The minimum energy in the slice tends to $1$ in this test and to $1.280625$ at mass $0.8$. A separate real-space difference and Fourier inversion test checks the factors of $a,L$ and the squared difference multiplier with a positive time buffer. These examples test that a massless theory passes the necessary conditions. They do not measure interacting vacuum correlations.

To reproduce from the math directory, run

```sh
./verify.sh local-flux
uv run python ym/experiments/bending/local_flux.py
```

The Python checks use NumPy and SciPy. No stored simulation data or downloads are required.
