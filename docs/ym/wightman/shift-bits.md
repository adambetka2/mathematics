# What would a gapless vacuum let us read?

20 December 2026 · [Proof status](../status.md) · [Hidden shift](../../../ym/lean/wightman/shift_bits.lean) · [Stress register](../../../ym/lean/wightman/shift_register.lean)

**The gap remains open.** There are two distinct experiments. In the first, the receiver sees two entire slices and tries to recognize a translation. In the second, a randomized local detector writes one fair sign and the receiver sees two pins. Both use the ordinary Euclidean Wilson law. Neither is a protocol for sending a message in real time.

The [December 19 Birch and Swinnerton-Dyer rank preprint](https://github.com/openai/math/tree/82134501e62799757b9ca899d24403885c3dd1bf/preprints/The-rank-conjecture-of-Birch-and-Swinnerton-Dyer-for-elliptic-curves-over-Q-December-19-2026) motivated checking the two inequalities separately. Here that check tells us which direction requires new dynamics.

## 1. Sample complexity of one hidden shift

Fix a physical period $R=R_p$, denominator $D_N$, time half-length $t=RD_N/2$ and the construction's coupling. Write $K$ for its ordinary half-slab kernel, $S$ for the spatial shift by $D_N$ links and $Z=\int K^2$. A fair bit chooses the density of each of $m$ conditionally independent samples, using the same bit throughout,

$$
 P(x,y)=K(x,y)^2/Z,\qquad Q(x,y)=K(Sx,y)^2/Z .
$$

These densities are relative to product Haar. The [shift identity](shift.md#the-test) gives affinity $a=\int\sqrt{PQ}=Z_{D_N}/Z$ and seam cost $d=2(1-a)$. For the optimal average error $e_m$,

$$
 \boxed{\frac{1-md}{4}\le e_m=\tfrac12\int\min(P^{\otimes m},Q^{\otimes m})
 \le \tfrac12 e^{-md/2}.}
$$

The optimal decision selects the larger likelihood. Randomization cannot improve the pointwise minimum. For the square roots $u,v$ of the two product densities,
$uv-(u^2+v^2)/4\le\min(u^2,v^2)\le uv$.
Integrate, use $\int uv=a^m$ and apply Bernoulli's inequality and $1-x\le e^{-x}$. For $d>0$, error below $1/8$ requires $m>1/(2d)$ and $m>2\log(4)/d$ suffices. For $d=0$ the two laws coincide.

[RegisterMeasurable](../../../ym/lean/ym_mass_gap/quantum_rigidity/register_measurable.lean) treats the entire sample as one point in a measurable space. It proves that the likelihood decision attains the minimum over measurable randomized rules, derives the two sample thresholds from the bounds, and proves almost-everywhere equality of normalized densities at zero cost.

[Bits.hard_iff](../../../ym/lean/wightman/shift_bits.lean) proves that for $\gamma>0$ the existing seam test is **equivalent** to
$$
 \exists b>0\quad\exists^\infty p\quad\exists^\infty N\quad
 \forall m\le b e^{\gamma R_p},\qquad e_m\ge1/8 .
$$

Here each infinity means arbitrarily large with the preceding indices fixed. Rounding the sample budget costs a constant. Given the pinned realization, `bit_edge` gives the sharp edge at least $\gamma$ on a selected refinement. Conversely `decode` says that if **every** available refinement has spectral weight in $(0,\gamma)$, then for every fixed $b>0$, the error at $\lceil b e^{\gamma R_p}\rceil$ tends to zero in the ordered limits. No converse from mere failure of the seam estimate to gaplessness follows.

This is a statistical lower bound against all measurable tests. A running-time lower bound for evaluating the likelihood or simulating a Wilson sample would leave it unproved.

## 2. A fair bit from the actual stress insertion

[Bit readout in Lean](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_bit.lean) checks the conditional coin probabilities, fairness for centered means, the chi-square formula, and the conversion from one normalized comparison to the finite inequalities in §3. It uses [independent reflected halves](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_pins.lean).

[WilsonPins](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_pins.lean) proves the factorization for continuous real marks on the actual finite tape, tested against any continuous function of both pins. It divides each marked half integral by the strictly positive empty half integral. The pin density is the square of the empty integral divided by the partition function. The theorem `midpoint` uses translation of the full tape to identify the mixed reading. [WilsonCoins](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_coins.lean) proves centering for spatial differences, the posterior coin probabilities and the equality of the reflected sign correlation with the information score after averaging over the public component.

Here is the identification using the [finite quartet](../../../ym/lean/wightman/shift_read.lean) and [reflection and translation](../../../ym/lean/wightman/shift_signal.lean). Take the stress token supplied on the chosen refinement. Let $A_j$ be its complex spatial difference at the placement for reading $B_{2j}$ in the [status note](../status.md). Consecutive placements differ by exactly $D_N$ links, since $\lceil(2j)D_N/2\rceil=jD_N$. The one extra padding link is common. Keep all used stencils strictly inside the positive half. Pin the spatial links at times zero and half-period, denoting these pins by $Y$.

The open halves are conditionally independent reflected copies given $Y$. Put $F_j=\mathbb E[A_j\mid Y]$. The spatial difference has mean zero. Translation and reflection give
$$
 u_j=B_{2j}=\|F_j\|_2^2,\qquad
 \operatorname{Re}\langle F_j,F_{j+2}\rangle=u_{j+1}.
$$
Indeed, the second product pairs a reflected mark at height $-h_j$ and a mark at $h_j+2D_N$. A common time translation by $-D_N$ puts them at the symmetric heights for $j+1$. The argument uses the even readings to avoid a rounding error. It translates the full unconditioned pair after integrating the pins.

Take a single positive bound $M$ for the absolute values of both components on this box. Continuity and compactness give one, and translations preserve it. Let $H$ be a public independent fair choice of real or imaginary component. Write a sign $X_j$ by an independent coin with conditional mean $A_j^{(H)}/M$. It is fair even conditional on $H$. Its squared prediction by a receiver who sees $(Y,H)$ is
$$
 I_j=\mathbb E\left[\mathbb E[X_j\mid Y,H]^2\right]
 =\chi^2(P_{X_j,Y,H}\Vert P_{X_j}P_{Y,H})
 =\frac{u_j}{2M^2}.
$$
For a fair sign with posterior mean $s$ the likelihood ratios against independence are $1\pm s$, giving the middle equality. The normalization may diverge with the cutoff. It cancels **exactly** in any relative comparison on the same box. If the receiver instead makes a conditionally independent reflected copy of the sign using the same component, the sign correlation is also $I_j$. With $H$ averaged out, the two fair signs have mutual information
$[(1+I_j)\log(1+I_j)+(1-I_j)\log(1-I_j)]/2$ in nats. [SignInformation](../../../ym/lean/ym_mass_gap/quantum_rigidity/sign_information.lean) derives this expression from the four joint probabilities and bounds it between zero and $I_j^2$, including the cases with zero probabilities.

## 3. One comparison per good box

For $w=e^{2\gamma}$ the preceding identities give the finite inequalities
$$
 u_j-2w u_{j+1}+w^2 u_{j+2}=\|F_j-wF_{j+2}\|_2^2\ge0 .
$$
Suppose at just one index $m$ we have $wI_{m+1}\le I_m$. It follows that $w u_{m+1}\le u_m$. Whenever the inequality holds at $j+1$, the displayed square gives it at $j$. Thus the comparison propagates **backwards** to every $0\le j\le m$.

[WilsonDetector](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_detector.lean) proves the component square identities, normalization and propagation. [WilsonWindow](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_window.lean) checks even rounding, padding, a common scale and the exact sum of the two `Stack.reading` terms used in `Frame.reading`. Its `finite_window` theorem assumes a final comparison of sign correlations and that the stencils fit. It gives the earlier comparisons on that box. [Register.identify and window_drops](../../../ym/lean/wightman/shift_window.lean) avoid an identification at a moving index. On each good box they propagate the sign comparison back to a fixed $K$. Only the two placements $K$ and $K+1$ need eventual identification with the quartet. The proof uses the actual lifted stress mark, width two in physical units, both padding links and the iterated filter. The theorem `sign_edge` gives the sharp edge bound under the continuum and lift hypotheses once the sign comparisons in `SignWindows` are supplied. Those comparisons remain open.

[Register.moving_edge](../../../ym/lean/wightman/shift_register.lean) checks this propagation and the implication to the sharp edge $\ge\gamma/2$, taking the finite inequalities as explicit hypotheses. It is enough that for every $K$ there are arbitrarily large refined periods and, there, arbitrarily fine meshes with some $m\ge K$ satisfying the comparison and all preceding squares. [Register.eighth_fits and eighth_edge](../../../ym/lean/wightman/shift_eighth.lean) check the candidate $m=\lfloor R/8\rfloor$. For $R\ge 8K+16$ the window reaches $K$ and the padded marks fit at every mesh denominator. Compactness supplies a common scale. This leaves one comparison between the sign correlations at $m$ and $m+1$ on an iterated cofinal family of boxes, in addition to the continuum and token hypotheses. The time placement can grow with the box. The two outer cutoff quantifiers stay nested. A lone diagonal through period and mesh is insufficient.

To see the last step, failure of the existing finite drop test would give
$B_n<e^\gamma B_{n+1}$ at all sufficiently late fixed $n$, eventually in the iterated filter. Use this at $2K$ and $2K+1$ on the same box. It contradicts the comparison propagated back to $K$. This uses the finite squares before any continuum limit and avoids a uniform convergence rate in the separation.

**Remaining dynamical question.** Can one bound $I_{m+1}/I_m$ away from one on such boxes? A bound on the number of bits on the pins controls an absolute quantity. Here both readings may be very small.

## 4. Fixed detectors and rare events

A different formulation uses the bounded replacements in [the prediction argument, §4](shift-resolvent.md#4-from-predictions-to-the-sharp-edge). For a paired readout of the two signs just described, let $\rho_k(n)$ denote correlation at spacing $n$ for replacement $k$ after the ordered limits. Assume the rescaled correlations converge pointwise to the stress readings, $a_k\rho_k(n)\to D_n$ with $a_k>0$, and $e^{\gamma n}\rho_k(n)$ has nondecreasing first differences by reflection positivity. These are the explicit `Matched` hypotheses. Matching bounded replacements to the chosen continuum run is an extra input on this route.

[Register.persistent](../../../ym/lean/wightman/shift_register.lean) gives, if that selected theory has spectral weight in $(0,\gamma/2)$,
$$
 \forall k\text{ sufficiently large},\qquad
 \lim_{n\to\infty} e^{\gamma n}\rho_k(n)=+\infty .
$$
A single strict upward step for the tilted limiting sequence survives for all sufficiently large $k$. Each tilted approximant then grows at least linearly. The detector is fixed before $n$ grows. The index threshold can depend on $\gamma$. The unscaled correlation may still vanish. Conversely, bounded tilted values at arbitrarily late separations for arbitrarily large $k$, with a different bound for each $k$, suffice by `Register.edge`.

There is also a way to amplify the rare pin events in [§7 of that argument](shift-resolvent.md#7-a-simultaneous-obstruction-on-arbitrarily-long-sequences). Write $D>0$ for the average disagreement of the first event under a uniform spatial translation. Suppose the chance of any disagreement across the window is $\le\epsilon D$. Take $k=\lceil L/D\rceil$ independent replicas and report the parity at each time. The probability of any parity error is at most $(L+1)\epsilon$. For independent uniform translations in each replica the mean orbit disagreement is exactly
$$
 D_k=\tfrac12[1-(1-2D)^k]\ge\tfrac12(1-e^{-2L}).
$$
Indeed, if the original event probability is $q$, then $D\le 2q(1-q)\le1/2$ by conditioning on the translation orbit. The parity bias $|1-2q|^k$ is at most $e^{-L}$. For a common translation across replicas the formula instead averages $[1-(1-2d_j)^k]/2$ over shifts $j$ with individual disagreements $d_j$. The two experiments differ. The replica budget grows as $1/D$ and there is no uniform bound on that cost. This amplification supplies no free communication capacity.

[Replica](../../../ym/lean/ym_mass_gap/quantum_rigidity/replica.lean) proves the parity identity on the product probability space, the window error and bias estimates, and the two translation formulas. [ReplicaOrbit](../../../ym/lean/ym_mass_gap/quantum_rigidity/replica_orbit.lean) derives the orbit moments and disagreement bound for a finite group acting by measure-preserving measurable equivalences. For two replicas, the shared-shift expression is strictly smaller whenever $D>0$, since the identity shift has zero disagreement.

## 5. Two controls for the complexity claim

* **One moving register.** Take a lazy walk with step probabilities $(1,2,1)/4$ on a ring of $R+2$ sites, even time period $R$, and shift one site. Its half-period transition matrix plays the role of $K$. The full-period return and one-step probabilities have ratio $\binom{2R}{R-1}/\binom{2R}{R}=R/(R+1)$, since no other lift can reach either endpoint. Thus $d=2/(R+1)$ and only order $R$ samples are needed. The elementary error bounds also hold with zero entries. The register needs only $\lceil\log_2(R+2)\rceil$ bits.
* **One bit per site.** On a ring with independent fair spins $s_x=\pm1$, each edge swaps neighbors at rate one. Detailed balance holds. The generator on $s_x$ is the discrete Laplacian, so the two-time spin covariance is the heat kernel by the linear evolution equation and identity initial covariance. Use independent sign coins with conditional means $(s_0-s_1)/2$ at times zero and $n$. After the infinite-ring limit their correlation is
$$
 \rho(n)=\int_{-\pi}^{\pi}\sin^2(\theta/2)e^{-4n\sin^2(\theta/2)}\,\frac{d\theta}{2\pi}
 \sim \frac{1}{16\sqrt\pi}\,n^{-3/2}.
$$
The asymptotic follows by rescaling $\theta=z/\sqrt n$ and bounding the rescaled integrand by $z^2 e^{-4z^2/\pi^2}/4$. The difference kills the constant mode. Long-wavelength fluctuations of the conserved density remain. The integral is a positive mixture of exponentials, hence it obeys all the tilted square inequalities. Yet $\rho(n+1)/\rho(n)\to1$. [SpinCoins.squares_insufficient](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_obstruction.lean) proves that even a positive nonincreasing correlation tending to zero and satisfying all tilted squares can lack both an eventual exponential upper bound and arbitrarily late drops by a fixed fraction. Neither control is a Wilson gauge theory. They isolate why locality, finite registers and reflection inequalities alone cannot finish the proof.

[MovingRegister](../../../ym/lean/ym_mass_gap/quantum_rigidity/moving_register.lean) derives the counts and defect from the walk. [RegisterRisk](../../../ym/lean/ym_mass_gap/quantum_rigidity/register_risk.lean) proves the risk bounds for nonnegative finite amplitudes, including zero entries, and applies them to both observed endpoints. At error $1/8$, every randomized rule needs at least $(R+1)/4$ samples and a rule with $2(R+1)$ samples exists. The theorem `bits` gives the exact storage threshold for the site.

[SpinRing](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_ring.lean) proves detailed balance, the generator identity, centering and the initial covariance under uniform weights. [SpinControl](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_control.lean) starts at the displayed Fourier integral and proves the exact asymptotic, the ratio limit and the tilted squares. [SpinHeat](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_heat.lean) checks that the finite Fourier sum solves the discrete heat equation with periodic boundary conditions on even rings and the delta initial condition. Its detector difference converges to the same integral by [SpinMesh](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_mesh.lean). [SpinHeat.unique](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_unique.lean) identifies any periodic solution with these initial data and the stated time derivative on the whole real line at nonnegative times.

[SpinProcess](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_process.lean) constructs the rate-one exchange semigroup by summing sequences of swaps with Poisson weights. It proves positivity for nonnegative time, conservation of probability and stationarity. [SpinCovariance](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_covariance.lean) derives the equation for the two-time correlation and applies uniqueness. [SpinCoins](../../../ym/lean/ym_mass_gap/quantum_rigidity/spin_coins.lean) constructs the joint law of the independent conditional signs and proves the power law, ratio limit and tilted squares for their correlation after taking the even-ring limit at fixed time.

## Reproduction

Run from the repository root. The [control script](../../../ym/experiments/shift_bits.py) checks the finite counts, the generator on all eight-site states and the scaled correlations. The Lean checks audit the conditional theorems against the pinned interfaces. The spin experiment is checked independently. The upstream existence proof is outside these checks. The finite Wilson results assume no uniform rate of decay.

```sh
uv run python ym/experiments/shift_bits.py
./verify.sh detector-bit
./verify.sh ym-wilson-pins
./verify.sh ym-wilson-detector
./verify.sh ym-wilson-coins
./verify.sh ym-wilson-window
./verify.sh ym-sign-information
./verify.sh ym-replica
./verify.sh ym-replica-orbit
./verify.sh ym-moving-register
./verify.sh ym-register-risk
./verify.sh ym-register-measurable
./verify.sh ym-spin-ring
./verify.sh ym-spin-control
./verify.sh ym-spin-mesh
./verify.sh ym-spin-heat
./verify.sh ym-spin-unique
./verify.sh ym-spin-process
./verify.sh ym-spin-covariance
./verify.sh ym-spin-coins
./verify.sh ym-spin-obstruction
CHECK_SHIFT=bits sh checks/openai_continuum.sh
CHECK_SHIFT=register sh checks/openai_continuum.sh
CHECK_SHIFT=window sh checks/openai_continuum.sh
```
