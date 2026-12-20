# A two-slice test without a polynomial cutoff

[Lean endpoint and inequalities](../../../ym/lean/wightman/shift_resolvent.lean) · [Earlier exterior approach](shift-simon.md) · [Unselected word theorem](shift-mean.md)

Work on one Wilson torus of time length $RD$ in lattice units, with $D$ links per physical unit. Use product probability Haar, density proportional to $e^{-\beta S}$, compact connected simple matrix group and the metric of the signed form. Let $S_1$ translate one physical unit in space and $P$ average over the finite cyclic group it generates. Everything below uses the periodic measure, including derivatives at the pins. Write $L=d_\mu^*d$ on functions. This is the generator with positive sign on configuration space. Physical time is a different variable.

**Scope.** The finite prediction estimate (1) is unconditional. Either of the uniform bounds (2) or (3) would suffice for the matched external construction. Section 7 proves a necessary consequence of a gapless limit. The elementary Wilson estimate in §3 does not rule it out.

## 1. Localizing a screened response

Let $F$ be real on two spatial slices, $PF=0$, and $G$ its conditional expectation on two new spatial slices, at least $r$ link-graph steps from both old ones. In applications the new interval grows by one physical unit on each side, so $r=D$ works on sufficiently large tori. Link adjacency means sharing a plaquette. Define
$$
 m=C_G(1+\beta)/r^2,\quad h=d(L+m)^{-1}F,\qquad
 s=\langle F,L(L+m)^{-1}F\rangle .
$$
Choose $C_G$ at least the maximum over links of half the sum of mixed Hessian block bounds of $S$ in its row. With the round fundamental $SU(2)$ metric, 9 suffices. For smooth $F$, the weighted one-form energy satisfies
$$
 W(h,k)+m\langle h,k\rangle=\langle dF,k\rangle,\qquad
 W(h)+m\|h\|^2=s .
$$
Multiply components by $\chi=(1-\mathrm{dist}(\cdot,\mathrm{old})/r)_+$. The [unordered pair identity](shift-simon.md#2-only-the-transition-layers-are-charged) gives
$$
 W(\chi h)\le s-m\|\chi h\|^2+C_G\beta\|h\|^2/r^2\le 2s .
$$
Set $Z=d_\mu^*(\chi h)/2$. Integration by parts gives $\langle F,Z\rangle=s/2$ and $\langle G,Z\rangle=0$ since $\chi$ vanishes on the new slices. Also $\|Z\|^2\le s/2$. Expanding $\|F-G-Z\|^2$ yields
$$
 \boxed{\|G\|^2\le\|F\|^2-s/2.}                                      \tag{1}
$$
This extends to square-integrable pin functions by density at fixed cutoff, bounded spectral calculus and contractivity of conditional expectation. Smooth approximation may be averaged under gauge transformations and projected by $1-P$. No bounds on the inverse of $L$, sources' derivatives, or local representation degrees enter (1).

## 2. A sufficient geometric inequality

For a gauge-invariant event $A$ in the full configuration space put
$$
 D(A)=\operatorname{avg}_j\mu(A\triangle S_1^j A),\quad
 E(A)=\inf_{B\text{ on old pins}}\mu(A\triangle B).
$$
Use weighted perimeter in the product metric. Consider the following inequality, which is an **input** at running coupling:
$$
 D(A)\le C\left[E(A)+\operatorname{Per}_\mu(A)/\sqrt m\right],\qquad C\ge1.          \tag{2}
$$
Only regular level sets of the following smooth functions are needed. Normalize $\|F\|=1$, take $\phi=m(L+m)^{-1}F$ and $t=\sqrt{s}$. Then $P\phi=0$, $\|\phi\|\le1$, $\langle F,\phi\rangle=1-t^2$ and
$$
 \|F-\phi\|^2+m^{-1}\|d\phi\|^2=t^2.
$$
Apply (2) to all upper levels of $J(\phi)=\phi|\phi|$ and integrate in the threshold over the real line. Since $|J(a)-J(b)|\ge(a-b)^2/2$, the integrated left side is at least $\|\phi\|^2\ge(1-t^2)^2$. Using the corresponding levels of $J(F)$ bounds the integrated pin error by $2t$, by $|J(a)-J(b)|\le(|a|+|b|)|a-b|$. Weighted coarea and Schwarz bound the integrated scaled perimeter by $2t$. Equivalently apply coarea separately on the two signs to the smooth $\phi$, with weight $2|\phi|$. Thus $(1-t^2)^2\le4Ct$, giving $s\ge1/(64C^2)$. By (1) the squared prediction contracts by a factor at most $q=1-1/(128C^2)$.

In particular failure of a uniform score produces events with both error and scaled perimeter arbitrarily small **relative to their orbit disagreement**, by the same averaging argument. Translation-invariant slow modes alone cannot give this obstruction.

## 3. Direct binary version and a Wilson bound

A separate sufficient condition dispenses with derivatives. For arbitrary gauge-invariant events $A$ on the old pair and $B$ on the new pair require
$$
 D(A)\le K\mu(A\triangle B).                                      \tag{3}
$$
Integrate again, now using $J(F)$ and $J(G)$ directly. The result is $1\le2K\|F-G\|$ for normalized $F$. Thus $q=1-1/(4K^2)$ works. Conversely if $\|G\|^2\le q\|F\|^2$ uniformly on the gauge-invariant $P$-complement then use $F=(1-P)1_A$. The best prediction error is at least $(1-q)D(A)/2$ and at most $\|(1-P)(1_A-1_B)\|^2\le\mu(A\triangle B)$. This proves (3) with $K=2/(1-q)$.

At finite cutoff (3) follows explicitly by comparing the joint density of the two pin sets to the product. A sharper elementary comparison than resampling the whole volume follows by cutting the circle between every consecutive unlike pair of pins. Remove only the temporal plaquettes crossing each selected cut. There are at most four cuts and $M\le12(RD)^3$ deleted terms. Time links at the cuts may be integrated independently. The uncut components carrying the two types are independent in the modified law $\nu$, and its old marginal is invariant under simultaneous spatial translation. Hence
$$
 D_\nu(A)\le2\nu(A)(1-\nu(A))\le2\nu(A\triangle B).
$$
For the first inequality use $\|P1_A\|^2\ge\nu(A)^2$. For the second minimize the independent disagreement over $\nu(B)$. The ratio of the maximum to minimum of $d\mu/d\nu$ is at most $e^{2\beta M}$ in normalized real trace conventions. Therefore $K=2e^{2\beta M}$ works. The resulting rate degenerates on the physical trajectory. Neither independence after cutting nor local strict positivity makes (3) uniform.

## 4. From predictions to the sharp edge

Take a bounded spatial difference of a positively padded word on a fixed time interval. Place its reflected copy across a gap of $n$ physical units. Start with pins enclosing the first copy and enlarge the interval at both ends by one unit per step. Padding permits the final front pin to lie before the second copy. At fixed $n$, take the period sufficiently large that the other end also stays clear. The conditional mean $F_j$ of the first copy given the pins equals its conditional mean given the entire exterior by nearest-neighbor separation. These exterior sigma fields decrease, so $F_{j+1}$ is the prediction of $F_j$ on the next pins. Gauge invariance and $PF_j=0$ persist. The full time extent needed is fixed before the period limit.

Let $X_j$ sum the squared norms for the real and imaginary parts. For a common bound $B$ on both endpoint squared norms, the reflected reading $c$ obeys $c^2\le B X_n$, $X_0\le B$. A uniform $q<1$ therefore gives $|c|\le B e^{-\gamma n}$ with $\gamma=-\log(q)/2$. Only the pin pairs and functions generated in this procedure need the contraction.

For the bounded replacements use [Continuum Yang–Mills Theory, Lemma 33.1 and its proof, pp. 336–340](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). This is an external mathematical input, beyond the definition of the Lean interface. On each fixed compatible fine grid replace the finitely many real reference fields by its bounded gauge-invariant cylinders. Use reflection for the other half. For any fixed integer gap, distinct centers occupy distinct cells on a sufficiently fine grid. The single-factor replication estimate on p. 340 and the telescoping product argument there apply also to different reflected labels. The finite family includes conjugates. Choose the grid below the minimum time spacing and padding. Spatial shifts by one and translations by integer times preserve the grid. In taking reflection squares one can use even mesh denominators or a compatible half-unit grid so the reflection plane is allowed. At fixed approximation level $k$ the diameter can be made smaller than the padding and $B_k$ is finite independently of the cutoff and period.

Extract simultaneous subsequential limits of these bounded readings at all integer gaps, first in the mesh then the period, preserving the prescribed original limits. Denote the resulting sequences by $f_k$. Reflection positivity applied to the difference of the word and $e^\gamma$ times its unit time translate gives
$$
 f_k(n)-2e^\gamma f_k(n+1)+e^{2\gamma}f_k(n+2)\ge0 .
$$
Thus the increments of $e^{\gamma n}f_k(n)$ are nondecreasing. Its upper bound $B_k$ forces every increment to be nonpositive. This improves the bound to $f_k(0)$ **before** sending $k$ to infinity. Pointwise convergence at fixed gaps suffices. Approximate arbitrary positions by compatible grids using continuity at separated points, and use linearity for complex labels. This step uses the matching of the chosen run's unselected fields to the paper's reference-field limits. For such a realization the [unselected diagonal theorem](shift-mean.md) gives the sharp edge at least $\gamma$.

The [Lean file](../../../ym/lean/wightman/shift_resolvent.lean) checks the prediction algebra, integrated inequality implication, finite chain bound and pointwise closure into the realized edge. In the definition of Chain one can use $X_j=B_ke^{-2\gamma j}$ after passing to the limit. The analytic estimates, event hypothesis and identification of the external construction are outside that verification.

## 5. Control calculation

[Exact Fourier sums](../../../ym/experiments/collar_resolvent.py) · [Output](../../../ym/data/collar-resolvent.txt)

For a Gaussian chain obtained from one nonzero spatial Fourier mode on a periodic free lattice, take $a=M^2/D^2+4\sin^2(\pi/(RD))$ and $m=D^{-2}$. With the normalized plane value as source, linear functions diagonalize $L$. Its score is $g(a+m)/g(a)$ where $g(z)$ is the site Green function of the chain with precision $z-\Delta$. The exact prediction from the two neighbors at distance $D$ follows by solving the difference equation with fixed endpoints. The script compares the Fourier and closed expressions and verifies (1). In the continuum followed by large volume the score tends to $M/\sqrt{M^2+1}$ for $M>0$ and zero for $M=0$. This tests the scale and the direction of the estimate. It is not Wilson evidence.

## 6. Spatial blocks and a necessary signature of failure

A uniform bound for arbitrarily rare events in (3) is stronger than needed. One may add a common error $o(1)$ to its right side at fixed period as the mesh tends to zero, uniformly in the chosen events. Indeed for bounded replaced marks all conditional means are bounded by the same $B_k^{1/2}$ at fixed $k$. Apply the level argument **without** normalizing $F$. The integrated error is at most $2B_k o(1)$. For $X=\|F\|^2$, $Y=\|G\|^2$ this gives
$$
 X\le 2K\sqrt{X(X-Y)}+2B_k o(1)
 \le X/2 + 2K^2(X-Y)+2B_k o(1).
$$
For each fixed $n$ only a finite number of errors are added before the mesh limit.

This permits use of the [spatial wall calculation, §§3 and 7](../walls.md). Here is a consequence for the actual event test. Write $a=\mu(A\triangle B)$ for old and new pin events. For each translated wall array $Y_v$ take $p_v=\mu(A\mid Y_v)$ and $q_v=\mu(B\mid Y_v)$. The pin sets are four ordered planes with gaps at least $D$ for fixed words with sufficient initial padding and large period. They need not alternate colors. Conditional on the walls only kernels joining unlike colors contribute to the cross ratio. All these intervals contain a full collar. On acceptable walls the log cross ratio is at most $\lambda\le (RD)^4\varepsilon_{1/D}$ by the wall estimate. Hence the joint conditional density dominates $e^{-\lambda}$ times the independent product. Pointwise the independent disagreement
$$
 p_v(1-q_v)+q_v(1-p_v)\ge\min(p_v,1-p_v).
$$
The wall event $H_v=\{p_v\ge 1/2\}$ thus satisfies
$$
 \sup_v\mu(A\triangle H_v)\le e^\lambda a+o(1).
$$
The additive error is bounded by the worst single-grid exceptional probability, with no union bound over translates. This estimate uses the written Wilson wall bounds. It shows what conditioning actually buys: a hypothetical almost perfectly predicted spatially varying event is readable on **each** wall array with small relative error whenever $o(1)\ll D(A)$. It does not imply the translated wall events themselves agree after spatial translation of the configuration.

A control shows why including more grids alone cannot finish this argument. For a massless Gaussian field on a periodic four-torus with the constant mode removed, take the normalized real first spatial Fourier mode on one time slice. Choose an even physical period. Translation by half the period reverses its sign, so its positive event has mean orbit disagreement $1/2$. Take the old pins at times 0 and 1, ignoring the latter. Use the outer pins at times −1 and 2. A predictor from the nearer outer pin alone already suffices since the unit-time correlation tends to one. For the symmetric single-source experiment use the two slices a unit of time away. The exact variance loss tends to zero as the period grows, as in §5. For a centered bivariate Gaussian the sign disagreement is the angle between the two normalized linear forms divided by $\pi$ (rotate in their two-dimensional standard normal plane). Thus this event violates every uniform (3).

It is also readable on each grid of parallel spatial walls perpendicular to the second spatial direction. Take spacing $b$ dividing $RD$ and average the Fourier statistic only on these walls with the obvious factor $b$. The additional modes have transverse indices $jRD/b$, $1\le j<b$, with unit-modulus phases depending on the offset. The extra variance relative to the original is
$$
 \sum_{j=1}^{b-1}g(a+4\sin^2(\pi j/b))/g(a)
     =O(b\log(2b)/(RD)).
$$
Indeed $g(a)\ge c RD$, and the numerator terms are at most $Cb/\min(j,b-j)$ by the periodic Green function. This works for arbitrarily sparse fractions $1/b$ with $b\log(2b)=o(RD)$, uniformly in offset. One can give the field a positive mass parameter $1/R$ in physical units for the entire field instead, retaining the same estimates and avoiding any global constraint. This control is not a counterexample for compact simple Yang–Mills. It demonstrates the need for an estimate sensitive to the interaction of the walls.


## 7. A simultaneous obstruction on arbitrarily long sequences

Here is a stronger necessary consequence of a gapless realization, under the matching assumptions of §4. Fix any number $l\ge 1$ of enlargements and $0<\epsilon<1$. Then there must be a fixed bounded approximating word component, a fixed finite window of $l+1$ successive pairs and gauge-invariant events $A_i$ on those respective pairs, such that on arbitrarily large periods and arbitrarily fine meshes there,
$$
 D(A_0)\ge c_{l,\epsilon}>0,\qquad
 \mu(\exists i\le l:\ 1_{A_i}\ne1_{A_0})\le\epsilon D(A_0).            \tag{4}
$$
The events can depend on the cutoff. The constant may also depend on the chosen word and window. In particular this obstruction cannot be carried solely by events disappearing in the mesh limit at each fixed period.

To prove this choose $0<\delta<1$ with $8\sqrt\delta+16\delta\le\epsilon/2$. Suppose every bounded approximant and its real and imaginary predictions at every fixed window satisfied
$$
 \limsup_R\limsup_N\big(\|F_{j+l}\|^2-(1-\delta)\|F_j\|^2\big)\le0
$$
on the prescribed refinement, for each fixed $j$. For any fixed gap $n$ iterate on the $\lfloor n/l\rfloor$ disjoint windows and use ordinary contractivity on the remainder. The finite number of positive-part errors vanishes in the ordered limits. This proves an exponential bound with rate $-\log(1-\delta)/(2l)$ and prefactor increased by $(1-\delta)^{-1/2}$. The reflection argument of §4 removes this prefactor. A gapless limit therefore supplies a fixed window and a positive excess $c$ on cofinal tails (arbitrarily large outer indices with arbitrarily large inner indices at each). Renumber this window from zero. Write $X=\|F_0\|^2$, so $X\ge c$, and $\|F_0-F_l\|^2\le\delta X$.

The $F_i$ are reverse martingale predictions. Apply the finite $L^2$ maximal inequality to the reversed martingale $F_i-F_l$ to get
$$
 \mathbb E\max_i |F_i-F_l|^2\le4\delta X .
$$
For completeness, stopping at the first magnitude exceeding $a$ gives $a\Pr(M>a)\le \mathbb E[|F_0-F_l|1_{M>a}]$ for the maximum $M$. Integrate against $2\,da$ and use Schwarz. The disagreement of all upper levels of $J(F_i)$ integrated in the threshold is the range of these signed squares. Since $|J(u)-J(v)|\le (|u|+|v|)|u-v|$, its expectation is at most
$$
 4\mathbb E[M(|F_l|+M)]\le (8\sqrt\delta+16\delta)X .
$$
This coefficient is at most $\epsilon/2$ by construction. The integrated $D(A_0)$ is at least $X$. Thresholds giving relative disagreement greater than $\epsilon$ use at most half that integral. All predictions have magnitude at most a fixed $B_*$, so the remaining thresholds include one with $D(A_0)\ge c/(4B_*^2)$, proving (4). The same event is predictable from any intermediate separator between the end pairs: given that separator the end events are conditionally independent, so the best binary error for the first is at most their disagreement. This holds for separators that cut both time arcs. With the estimates of §6 it is also readable from every translated wall system up to the stated errors.

The proof also gives a geometric witness. At the first step of this window (1) gives $s/X\le2\delta$. For $\phi=m(L+m)^{-1}F_0$ the two integrated errors in §2 sum to at most $4\sqrt{2\delta}X$, while integrated orbit disagreement is at least $(1-2\delta)^2 X$ for $\delta<1/2$. These bounds follow for bounded nonsmooth predictions by smooth positive averaging on the pin group, gauge averaging and taking the limit in the estimates. To retain smooth regular levels take sufficiently accurate approximants at each finite pair instead. Their supremum stays bounded. Thus bounded window information would have to coexist with a vanishing ratio of scaled perimeter plus prediction error to orbit disagreement as $\delta$ decreases. The numerical lower bound on orbit disagreement is for fixed $\delta$, not uniform as $\delta$ decreases.

For the Gaussian control choose at every step the positive sign of the first real spatial mode on the advancing front pin. For an even period each event has orbit disagreement $1/2$. Writing $u=2\operatorname{arsinh}(\sin(\pi/(RD)))$, the adjacent correlation is
$$
 \rho=\frac{e^{-Du}+e^{-(R-1)Du}}{1+e^{-RDu}}.
$$
The probability of any disagreement over $l$ enlargements is at most $l\arccos(\rho)/\pi=O(l/\sqrt R)$. This reproduces the simultaneous readout for every fixed window in the Gaussian control. In particular growth of the number of intermediate readouts alone is insufficient to exclude the obstruction.

[ResolventAngle](../../../ym/lean/ym_mass_gap/quantum_rigidity/resolvent_angle.lean) integrates the sign disagreement over the standard Gaussian plane. From the displayed correlation formula it bounds disagreement over the window by $l\sqrt{\pi/R}$ uniformly for $D\ge1$. It proves mean disagreement $1/2$ under a permutation pairing each event with its complement almost surely. Identifying the lattice Fourier mode with these pair laws and this symmetry remains separate.

## Reproduction

Run `./verify.sh ym-resolvent-angle` to check the Gaussian calculation.

Run `CHECK_SHIFT=collar sh checks/openai_continuum.sh` from the repository root to rebuild against the pinned interface. Run `uv run python ym/experiments/collar_resolvent.py` for the Gaussian controls. The kernel replay checks the six listed roots. It does not formalize the external construction, the analytic derivations or a uniform Wilson estimate.
