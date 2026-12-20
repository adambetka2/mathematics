# Can a Wilson block detect a fixed fraction of the stress signal?

20 December 2026 · [Exact target](../status.md) · [Lean](../../../ym/lean/wightman/shift_block.lean) · [Numerical control](../../../ym/data/stress-block.txt)

**Open problem.** The most promising GTG calculation here is to bound the signed response of a single, spatially differenced stress insertion to changes of the spatial links on a time slice. Integrate the nearby time slabs before charging the variance of that change. A positive late-time fraction would prove a gap. The lower bound on that fraction is missing.

The [pinned Yang–Mills comparators](https://github.com/yang-mills-group/OpenAI-YM-20261104#what-the-comparators-verify) leave the mass gap open. Throughout, assume their realizing run, use its own stress token, periods, couplings and refinements, and take the selected spectrum as in [the local adapter](../../../ym/lean/wightman/shift_closure.lean). Write $j$ for the refined period index and $N$ for the mesh index. At a successful separation we need arbitrarily large $j$ and, for each such $j$, arbitrarily large $N$. A cofinal diagonal of pairs is insufficient.

## 1. Which number to estimate first

Pin the spatial links at times zero and half-period, denoted together by $Y$. Put the prescribed stress difference $A_n$ at physical height tending to $t/2$ with $t=n+2$. Its spatial difference is along the first axis with unit spacing. Conditional independence of the two reflected halves gives
$$
 F_n=\mathbb E[A_n\mid Y],\qquad B_n=\|F_n\|^2
       =\mathbb E[\overline{\theta A_n}\,A_n]\longrightarrow D_n>0 .
$$
Only the number $B_n$ needs a continuum limit here. The repository's [one-pair theorem](../../../ym/lean/wightman/shift_stress.lean#L102) suffices once $D_n/D_{n+1}$ exceeds some fixed number greater than one at arbitrarily late $n$. An arbitrarily small fixed excess works. A bound for the unnormalized numerator of a trial would be inconclusive because $B_n$ can itself be exponentially small.

**First choice.** Pick odd trials $W_i$ supported at physical times $[-1,1]$, odd about zero. Let $G_{ij}=\mathbb E[\bar W_i W_j]$ and $r_i=\mathbb E[\bar W_i A_n]$ in the ordinary Wilson law. Target
$$
                  \boxed{\quad 2r^*G^\dagger r\ge\eta B_n>0.\quad}        \tag{1}
$$
Here $\eta>0$ is fixed, the list may change on every box, and $\dagger$ means pseudoinverse. These are complex linear combinations. The [finite reflection proof](stress-innovation.md#1-one-trial-in-a-fixed-slab) applied after translating one unit backwards bounds the limiting left side by $D_{n-2}-D_n$. Thus (1) at arbitrarily late separations with the above nested quantifiers yields
$$
                         m\ge\tfrac14\log(1+\eta).
$$
No spatial diameter restriction applies. There is no need to observe a single exponential at large times or estimate the full spectrum of the transfer matrix.

* **[Disjoint spatial patches](stress-packing.md)** give the first estimate I would try. The only required matrix inversion is within one patch. The key dynamical target is a lower bound on a sum of squared mixed responses. A second Gaussian control there shows why to start with an undifferenced scalar on a fixed patch.
* [One-slice response](stress-response.md) optimizes (1) over arbitrary changes of the middle slice paired against the difference of the two one-unit transfer forces. Its last section gives two estimates to attempt, a bound on the Gram matrix and a lower bound on the sum of squared responses.
* [Wilson divergences](stress-divergence.md) gives explicit gauge-equivariant fields, an exact minimum-variance extension by conditional integration, and the same odd test starting with a full weighted divergence $Z$. In this normalization $\alpha=|\langle F_n,Z\rangle|^2/(B_n\|Z\|^2)$ bounded below by $a\in(0,1)$ yields (1) with $\eta=2a/(1-a)$.
* [Spatial localization](#2-a-second-route-using-transverse-translates) allows long time support if a probe remains localized across space. [Directional purity](physical-purity.md) instead aims at the original shifted partition ratio and would supply that estimate directly.

### A finite variant with a moving separation

One can combine [the finite odd inequality](stress-innovation.md#proof-of-1) and [the register argument](../../../ym/lean/wightman/shift_register.lean#L76). Here use a trial odd about **minus one**, supported in $[-2,0]$, paired with $A_n$ at even $n=2m'$. For example take $K=256$, $q=65536$. Require the finite size and support conditions in the odd inequality, including $2(q+2K+1)<R/2$ for physical period $R$. Sufficient readings on that same box are
$$
 B_n>0,\quad B_{n+2q}\le 2B_n,\qquad
 2|\mathbb E[\bar W A_n]|^2\ge B_n\|W\|^2/16,\qquad \|W\|>0.
$$
Indeed if $B_{n+2}/B_n\ge0.97$, division of the finite inequality by $\sqrt{B_n}$ after normalizing $W$ would imply
$$
 1/4\le \sqrt{(1+1/256)(0.03+2/65536)}
            +1/16+\sqrt{512}/65536 <0.237 .
$$
Set $w=100/97$. For all earlier $k<m'$ the square $\|F_{2k}-w F_{2k+4}\|^2$ equals $B_{2k}-2w B_{2k+2}+w^2 B_{2k+4}$ by reflection and exact integral-unit translations. Require all these stencils to fit. This propagates the final ratio backwards. Thus for every lower cutoff on $m'$ it suffices to find arbitrarily large periods with arbitrarily fine successful meshes and **one** such $m'$ per box above that cutoff. The index may depend on the mesh. The conclusion by `moving_edge` is $m\ge\frac14\log(100/97)$. This example uses deliberately loose constants. The remote reading is a separate hypothesis because fixed-time convergence need not apply to a moving index.

## 2. A second route using transverse translates

Let $b>0$. Translate transversely by a lattice approximation to $b\sqrt t\,e_2$, writing $\tau$ for that translation. In the realification of the path space put $x=F_n$, $y=\tau^{-1}x$. Suppose a unit vector $z$ has $K+1$ orthonormal translates $z_i=\tau^i z$ for $0\le i\le K$. A complex scalar of modulus one on the trial makes the overlap with $x$ real. Two ways to get orthogonality are

* Use the divergence trial on [disjoint blocks including the action collars](stress-divergence.md#3-two-ways-to-use-the-fraction). Integration by parts against each other trial gives zero.
* Let $P$ be a block of spatial pin links. For a function $J$ of these links and a collar, subtract $\mathbb E[J\mid\text{all other lattice links outside }P]$. Nearest-neighbor locality makes the residual depend only on $P$ and its collar. A translated residual supported outside $P$ is orthogonal to it. In this example the collar includes time links. Subtracting a mean conditional only on the remaining **pin** links would require another argument for locality.

If $|\langle z,x\rangle|^2\ge(a+1/K)\|x\|^2$ with $a>0$, then
$$
                       \|x-y\|^2\ge a^2\|x\|^2.                        \tag{2}
$$
For a short proof, write $c_i=\langle z_i,x\rangle_{\mathbb R}^2$. By Bessel some $1\le l\le K$ has $c_l\le\|x\|^2/K$. Telescope $c_0-c_l$, using $\langle z_i,y\rangle_{\mathbb R}=\langle z_{i+1},x\rangle_{\mathbb R}$. Cauchy and Bessel bound the result by $\|x-y\|\|x+y\|\le2\|x-y\|\|x\|$. To get the full constant, apply Bessel to $a(x+y)+2(x-y)$ and use $(s+t)^2\ge4st$ at every coefficient. This gives
$$
 8a(c_0-c_l)\le4a^2\|x\|^2+4\|x-y\|^2,
$$
since $x+y$ and $x-y$ are orthogonal. This proves (2).

The [transverse boost argument](stress-boost-bound.md) gives
$$
 \lim_{\mathcal F}\|x-y\|^2
    \le 3b^2 D_n\log(D_{n-1}/D_n).
$$
The key tensor factor is $1+4p_2^2/|p|^2$, bounded by 3 after averaging about the first axis. Thus (2) on arbitrarily late successful separations implies
$$
                            m\ge a^2/(6b^2).
$$
A fixed captured fraction $\alpha>0$ with disjoint translates for every fixed $K$ permits $a\uparrow\alpha$. The quantifiers allow the minimum successful period to depend on $K$ and $n$.

[Lean](../../../ym/lean/wightman/shift_block.lean) checks (2) and the transfer from matched norms, convergence and the boost inequality to the sharp edge. Its `block_edge` uses the reading at $n+1$, hence time $n+3$, to infer the drop starting at $n$. It takes the boost bound and the existence of successful abstract trials as hypotheses. The Wilson construction of the trials and the analytic boost proof are on paper.

## 3. A massless control that wins at short separation

Use a free scalar $\phi$ on Euclidean four-space with covariance $(-\Delta_4+\mu^2)^{-1}$. The improvement tensor $(\partial_\alpha\partial_\beta-\delta_{\alpha\beta}\Delta_4)\phi$ is identically conserved, with $00$ component $-\Delta_x\phi$. It tests the kinematics only. This tensor does not generate translations and does not satisfy the full stress assumptions.

For $\omega=\sqrt{\mu^2+|p|^2}$ write $a(p)=2i\sin(p_1/2)|p|^2$, the spatial multiplier of the centered unit difference. Predict the mark at height $t/2$ from the slice at zero. The time covariance $e^{-|s|\omega}/(2\omega)$ gives the prediction multiplier $a(p)e^{-t\omega/2}$. Put $f(u)=(1-|u|^2/4)_+^3$, $g_t(x)=(\partial_1 f)(x/\sqrt t)$ and $v(s,x)=(1-|s|)_+g_t(x)$. The Gaussian divergence is $Z=\phi((-\Delta_4+\mu^2)v)$, defined by completion in the covariance norm. With $dp$ including $(2\pi)^{-3}$,
$$
 \begin{aligned}
 B&=\int |a(p)|^2 e^{-t\omega}\frac{dp}{2\omega},&
 \langle Z,F\rangle&=\int \overline{\widehat g_t(p)}a(p)e^{-t\omega/2}\,dp,\\
 \|Z\|^2&=(2+2\mu^2/3)\|g_t\|_2^2+(2/3)\|\nabla g_t\|_2^2,&
 \alpha&=|\langle Z,F\rangle|^2/(B\|Z\|^2).
 \end{aligned}
$$

| Separation $t$ | $\alpha$ at $\mu=0$ | $\alpha$ at $\mu=1$ |
|---:|---:|---:|
| 16 | 0.417887 | 0.380335 |
| 256 | 0.000783 | 0.491112 |
| 65536 | $4.00\cdot10^{-12}$ | 0.498288 |

At zero mass substitute $p=k/t$. Then $B\asymp t^{-8}$ and $\langle Z,F\rangle=O(t^{-5})$ since $\widehat{\partial_1 f}$ vanishes linearly at zero. As $\|Z\|^2\asymp t^{3/2}$ the fraction is $O(t^{-7/2})$. At positive mass substitute $p=k/\sqrt t$. The corresponding scales are $e^{-\mu t}t^{-9/2}$ and $e^{-\mu t/2}t^{-3/2}$, allowing a nonzero limiting fraction. The [script](../../../ym/experiments/stress_block.py) checks two quadrature cutoffs, the variance bounds, and an independent position-space limit of 0.498315887 at unit mass. These are [Gaussian calculations](../../../ym/data/stress-block.txt). No numerical Wilson evidence is claimed.

## 4. Which recent techniques transfer?

* [OpenAI's release history](https://github.com/openai/math/blob/main/history.md) through December 19 lists arithmetic applications in the latest releases. The [Euclidean tensor paper](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), [arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) and [simultaneous comparison](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) suggest tracking the cost of changing bases across many contractions. The [local GTG result](../rigidity/gauge-tensor-geometry.md) controls a normalized cyclic tensor on product inputs. A Wilson exterior can join those inputs, sum representation labels and transmit a singlet. Even the two-leg matrices $\operatorname{diag}(1,r)$ with $0<r<1$ are all equivalent under invertible changes of one leg while the normalized decay rate $-\log r$ varies. An invariant of unrestricted tensor equivalence alone cannot give this rate. Keeping $G$ and $r_i$ together in (1) preserves the physical norm.
* [OpenAI's two-dimensional O(4) paper](https://github.com/openai/math/blob/main/preprints/Sharp-mass-bounds-for-the-two-dimensional-O4-model-September-23-2026/paper.pdf) combines commutator estimates with controls of conditional spin means and a terminal-scale comparison. Its usefulness here is the separation of these tasks. The spin correlation inequalities do not automatically hold for a signed gauge stress response. [Their O(3) construction, §1.4](https://github.com/openai/math/blob/main/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026/massive-continuum-o3.pdf) suggests proving rough mixing on a reference box first, then paying for the residual effective density on that box. For a uniform log-density error $\delta$ per coarse site in four dimensions, direct comparison costs $O(M^4\delta)$ on side $M$. A useful implementation must control the mixing scale and the error together, and match the mark as well as the law.
* [Anthropic's index](https://hexagonmath.org/organizations/anthropic) and [formal mathematics repository](https://github.com/anthropics/formal-math) were checked. The [spinless modular bootstrap](https://hexagonmath.org/2611.00174v1) suggests searching for signed linear functionals positive on unwanted spectra. Its gap bound has the other direction and relies on two-dimensional modular constraints. The [Hawking–Page analysis](https://hexagonmath.org/2611.00175v1) concerns a different theory and regime. I found no physical Wilson estimate there.
* For a direct attack on the shifted ratio, [the Haldane argument](https://github.com/openai/math/blob/main/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026/paper.pdf), [Grover](https://arxiv.org/abs/2611.07400), and [Francescato's three-dimensional preprint](https://hexagonmath.org/2612.03348v1) motivate [a four-dimensional rectangular test](physical-purity.md). At the same running coupling it suffices to have $2\log Z(2A,4A,4A,4A)-\log Z(4A,4A,4A,4A)\le\log(2601/2501)$ for some fixed positive integer $A$ on the required nested indices. These lengths are **physical**, so multiply by $D_N$ for link counts. The resulting contrast bound is $4e^{-R/(5A)}$. The missing step is the initial inequality at physical size. This route controls all excited trace contributions, while (1) uses a single channel.

## Reproduce

From the repository root run

~~~sh
CHECK_SHIFT=block sh checks/openai_continuum.sh
uv run python -B ym/experiments/stress_block.py
~~~

The block mode checks four theorem roots against the pinned interfaces. It assumes the upstream realization data. The paper calculations and the Gaussian quadrature are separate from that kernel check.
