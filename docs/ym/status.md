# Which Yang–Mills estimates actually meet?

20 December 2026 · [Overview](../../ym/readme.md) · [Continuum interface](wightman.md) · [Single stress pair](../../ym/lean/wightman/shift_stress.lean)

**The gap remains open.** Given the pinned continuum run, the energy-density argument and the finite Wilson insertion argument now meet. They reduce the required dynamical estimate to a comparison of two successive readings of one observable on ordinary periodic boxes. No estimate for other words, partition function ratio or phase uniqueness is needed on this route.

## What “supply Wilson” means in the full proof

The [end-to-end Lean check](../../ym/lean/wightman/shift_closure.lean) connects two alternatives to a common conclusion. Fix a compact matrix group with simple Lie algebra.

| Input | Where it comes from | Is it enough? |
|---|---|---|
| A construction and reference satisfying `run.Realizes B` | [Upstream jointExistence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Existence/Solution.lean#L27-L29) | Gives the continuum run. The local adapter takes this theorem's output as an input. |
| Identification of Wilson insertions | [Gluing](../../ym/lean/wightman/shift_glue.lean#L149) and [stress_limit](../../ym/lean/wightman/shift_stress.lean#L157) | Determines which finite integrals converge to which continuum correlations. No exponential rate occurs in this conclusion. |
| A positive rate for the shifted partition ratio on that run | [Test](../../ym/lean/wightman/shift_wilson.lean#L201) and [Pass](../../ym/lean/ym_mass_gap/shift/trajectory.lean#L22) | **Sufficient** by [seam_edge](../../ym/lean/wightman/shift_edge.lean#L34), with the full rate. Still open. |
| A recurring fixed fractional drop for the ordinary stress pair on one realized refinement | [FiniteDrops](../../ym/lean/wightman/shift_stress.lean#L153) | **Sufficient** by [finite_stress_edge](../../ym/lean/wightman/shift_stress.lean#L167), with half the rate. Still open. |

The shifted test asks for $\gamma>0$ and finite $A$ such that
$$
2(1-Z_{D_N}/Z)\le A e^{-\gamma R_p}
$$
for arbitrarily large periods $R_p$ and, at each such period, arbitrarily fine meshes $1/D_N$. The physical shift is one. The [weak-region calculation](wightman/shift-exponential.md) allows exponentially large sides in **links**. The range claimed in the paper calculation with $\log(3L)\le c\beta$ and $c\sigma<1/2$, where $\beta/\log D_N\to\sigma$, gives $L/D_N\to0$. The sign of the interaction correction alone gives no such physical-period estimate.

[on_run and all_pinned](../../ym/lean/wightman/shift_closure.lean#L45) use a disjunction. **Either estimate on the same realizing run suffices.** The conclusion supplies a selected Wightman theory on a refinement with a finite sharp positive edge for each group. The rate may depend on the group. A separate existential claim about a different family of Wilson boxes would leave the match unproved.

[local_problem](../../ym/lean/wightman/shift_closure.lean#L95) also checks the repository's [literal target](../../ym/lean/ym_mass_gap/shared/target.lean#L30). For this separate translation the proof takes a local theory with the prescribed reference data and matching time autocorrelations on a dense family of local vectors. [receive](../../ym/lean/wightman/shift_closure.lean#L71) only needs density on the local side to transfer the lower bound. It makes no claim that the sharp edges coincide without the reverse density. The theorem asks for this conversion on every candidate refinement so it can be used after selection. This is a sufficient formulation. Only the successful refinement is used. The Lean statement does not enforce a group isomorphism between the two presentations. Physical identification of the presentations and justification of the reference tables remain external. None of these local conversions is a further hypothesis of `seam_edge`.

## One physical measurement

Fix a group, an increasing sequence of periods and the construction's own subrefinement. Put a single energy density at spatial zero and Euclidean height one. Reflect its adjoint and move the second insertion forward by another $n$ physical units. Write $C(t,s)$ for the **unselected** pair at time separation $t$ and first spatial displacement $s$. Use the stress label of the reconstructed theory, including its prescribed normalization. Define

$$
D_n=\operatorname{Re}\big[2C(n+2,0)-C(n+2,1)-C(n+2,-1)\big].
$$

[Lean proves](../../ym/lean/wightman/shift_stress.lean) $0<D_{n+1}\le D_n$ at every finite $n$. Define the cost per unit step $c_n=\log(D_n/D_{n+1})$. The following suffices for a sharp mass $m\ge\gamma/2$ in the selected phase.

$$
\exists\gamma>0\quad\forall N\quad\exists n\ge N,\qquad c_n\ge\gamma.
$$

The distinction between positivity of $D_n$ and a floor for $c_n$ matters. Even a strict decrease at every step could leave $c_n\to0$. In fact reflection positivity gives $D_{n+1}^2\le D_n D_{n+2}$ by integrating [the quadratic inequality](../../ym/lean/wightman/shift_diagonal.lean) over phases and minimizing in its real coefficient. Hence $c_n$ decreases weakly. A finite list of measured costs supplies upper bounds on its limit. [Lean now checks](../../ym/lean/wightman/shift_gtg.lean) log-convexity, monotonicity of the costs, convergence to $c_*=\inf_n c_n\ge 0$, and the equivalence of the recurring drop test at rate $\gamma$ with $\gamma\le c_*$. The strict inequality $c_*>0$ remains open.

### Exactly what to prove at finite cutoff

[The formula](../../ym/lean/wightman/shift_read.lean) uses one fixed microscopic token $v$ representing the stress label and the construction's reflected token $v^*$. Let $B_n(j,N)$ be the real part of its four Wilson moments with spatial shift pairs $(1,1),(0,0),(1,0),(0,1)$ and coefficients $+1,+1,-1,-1$. Here $j$ indexes the refined periods and $N$ the mesh. Use the actual positions in [stressPair](../../ym/lean/wightman/shift_stress.lean), including lattice rounding. Both readings use the same torus and coupling. The test is

$$
\exists\gamma>0\quad\exists^\infty n\quad\exists^\infty j\quad\exists^\infty N,
\qquad e^\gamma B_{n+1}(j,N)\le B_n(j,N).
$$

Each quantifier means arbitrarily large, with all earlier indices fixed. A single sequence of triples can miss the iterated limit. The token can be chosen once before choosing $\gamma$. The theorem supplies its existence by label surjectivity. It does not identify a bare plaquette with the renormalized energy density.

**Falsification criterion.** If the selected projection on $0<E<\gamma/2$ is nonzero, `finite_plateau` proves that for all sufficiently late $n$, then all sufficiently large $j$, then all sufficiently fine $N$,

$$
B_n(j,N)>0,\qquad e^{-\gamma}<\frac{B_{n+1}(j,N)}{B_n(j,N)}<e^\gamma.
$$

For a gapless phase this holds for every $\gamma>0$. Thus the obstruction is an almost unchanged **relative** reading in this specific channel, even if its absolute size tends to zero. This implication does not assert that a slow unselected mixture forces the selected phase to be gapless.

### One bit and a separation that can grow with the box

The [register calculation](wightman/shift-bits.md#3-one-comparison-per-good-box) uses the even readings $u_j=B_{2j}$. Randomize a component of the spatial difference to a fair sign using the same scale throughout one torus. Its squared prediction from the pins and the component choice is proportional to $u_j$. Finite reflection squares propagate a single comparison $e^{2\gamma}u_{m+1}\le u_m$ backwards. Hence $m$ can grow with the box, provided the stencils fit and the period and mesh quantifiers remain nested. [moving_edge](../../ym/lean/wightman/shift_register.lean) checks the implication with the finite squares as hypotheses. Their pin interpretation is a paper calculation. The required fractional loss is open.

The separate [hidden shift experiment](wightman/shift-bits.md#1-sample-complexity-of-one-hidden-shift) has an exponential sample lower bound exactly when the Wilson seam test holds. A limit on computation time or register size does not establish that lower bound.

### A proved scale-dependent cost

The [radial boost calculation](wightman/stress-radial.md) gives $D_{n+l}\le ((n+3)/(n+l+3))^8D_n$ on paper, using the stress tensor identities in each phase. In particular $D_{2n+3}\le D_n/256$. Its one-step cost bound $8\log(1+1/(n+3))$ goes to zero. A massless control attains the power eight for the identities used. The [finite time-odd estimate](wightman/stress-odd-finite.md) separately removes the need to bound a remote reading by pairing the two adjoint orientations. It leaves the positive fractional response at late separations open. Both notes specify which parts were checked in Lean.

### The invariant-mass term

Write $t=n+2$ and $A(t)=\langle(E^2-|p|^2)/E\rangle_t$ with the positive spectral weight of the differenced stress, averaging before division. On paper the [tensor calculation](wightman/stress-invariant.md#7-a-local-wilson-reading-for-both-spin-channels) gives
$$
 0<\frac{2J(\sqrt{t^2+1})}{(t^2+1)^{3/2}D_n}\le A(t)\le\frac{7J(t)}{3t^3 D_n}.
$$
$J$ is a sum of unselected stress pairs with the vacuum constants canceled. A second lower bound there gives additive accuracy $O(1/t)$. The Wilson trace anomaly supplies a strictly positive scalar contribution at every finite time. Its short-distance asymptotic is $10/(27t\log^2(1/t))$.

The [spatial translation charge](wightman/stress-transverse.md) forces $\limsup_{n\to\infty} t^{15}A(t)>0$. Without a massless pole the integral of $A$ diverges. With a pole the translation law forces a separate timelike spin-two contribution arbitrarily near zero. These results use the realized hierarchy. Neither alternative yet gives $\limsup A(t)>0$, the fixed rate needed above.

The [two-probe calculation](wightman/gtg-energy.md) strengthens the recurring bound to $\limsup t^3 A(t)>0$ on paper, including a possible null pole. A free scalar with a conserved stress improvement attains that power. [Lean](../../ym/lean/ym_mass_gap/shift/gtg_energy.lean) checks the commutator algebra and numerical implications under explicit analytic bounds. The [GTG search record](wightman/gtg-search.md) separates these results from the remaining uniform positive rate.

## Proof dependencies

1. [stress_limit](../../ym/lean/wightman/shift_stress.lean) uses [quartet_value](../../ym/lean/wightman/shift_glue.lean) and [Formula.limit](../../ym/lean/wightman/shift_hierarchy.lean). A strict violation in the limit persists eventually on the finite boxes.
2. [point_dips and pair_pure](../../ym/lean/wightman/shift_point.lean) use convexity of $e^{\gamma n}D_n$, full support of the phase measure, and positivity of the reflected two-by-two matrix. For a single insertion, both diagonal entries at arbitrary spatial sites equal the one at the origin by common translation. Unequal imaginary heights only shift the time parameter by a constant. This is the step that removes the quantifier over all words.
3. [Boundary continuation](../../ym/lean/wightman/shift_surface.lean) now applies to that label pair alone. It excludes low energy for the first spatial difference of the [fixed smeared vector](../../ym/lean/wightman/shift_sensor.lean). In `remove_step`, translation preserves the kernel of the spectral projection. The projected vector is fixed by one spatial step, hence by all time translations via [boosts](../../ym/lean/wightman/shift_boost.lean). The positive-energy projection kills it.
4. [The local stress charge](wightman/shift-charge.md) promotes the exclusion for one vector to the whole spectrum, losing a factor of two. The trace test supplies a finite sharp edge. Conversely, if $D_n=0$ at any finite separation then all later readings vanish by monotonicity. Every rate would pass, contradicting finiteness of the sharp edge. This proves `stress_pos`.

## What the vacuum must predict

The following is a paper consequence. It connects the test to [prediction loss](wightman/shift-resolvent.md) without a uniform bound on the variance of a bare stress insertion.

On the ordinary periodic lattice pin just the spatial links at times zero and half-period. Call this pair of slices $Y$. Put the microscopic spatial difference $A_n$ from [the quartet formula](../../ym/lean/wightman/shift_read.lean#L75) in the positive half at height tending to $1+n/2$. Let $F_n=\mathbb E[A_n\mid Y]$ in the actual periodic law. For any fixed finite list of $n$ the stencils eventually fit strictly inside that half. Conditional on $Y$, the open halves are independent reflected copies. Indeed each temporal plaquette lies in one closed half and the two boundary spatial actions depend only on $Y$. Thus, with the complex inner product,

$$
\langle F_n,F_m\rangle=\mathbb E[\overline{A_n\circ\theta}\,A_m],
\qquad \|F_n\|^2=B_n.
$$

For $m=n+2$, the crossed pair has the same limiting separation $n+3$ as the diagonal at $n+1$. The unequal heights differ from the symmetric placement by a common half-unit time translation. Separated point convergence and common translation in each phase give the same unselected limit. This identification is in the limit only. Consequently, taking mesh then period limits, the relative squared change of the optimal prediction when the source moves one physical unit has limit

$$
J_n=\lim_{(j,N)\to\mathcal F}\frac{\|F_{n+2}-F_n\|^2}{\|F_n\|^2}
=1-2\frac{D_{n+1}}{D_n}+\frac{D_{n+2}}{D_n}.
$$

Here $\mathcal F$ is the iterated filter in [Formula.limit](../../ym/lean/wightman/shift_hierarchy.lean). With $r_n=D_{n+1}/D_n$, log-convexity and monotonicity give

$$
(1-r_n)^2\le J_n\le 1-r_n.
$$

The [scalar limit in Lean](../../ym/lean/wightman/shift_gtg.lean) sharpens these bounds. Since $r_n=e^{-c_n}$, both $r_n$ and $r_{n+1}$ converge to $e^{-c_*}$. Therefore

$$
\lim_{n\to\infty}(1-2r_n+r_n r_{n+1})=(1-e^{-c_*})^2.
$$

This computes the limiting second difference directly from the stress sequence. Its identification with the prediction error uses the pin calculation above. In particular any recurring lower bound $J_n\ge\epsilon$ with $0<\epsilon<1$ implies $c_*\ge-\log(1-\sqrt\epsilon)$, which improves the rate obtained by using the upper bound alone.

Thus a gapless selected phase forces these two predictions to coincide in relative norm at late separations. Conversely, [stress_change_edge](../../ym/lean/wightman/shift_gtg.lean) gives $m\ge\gamma/2$ if the normalized second difference reaches $(1-e^{-\gamma})^2$ at arbitrarily late separations. Equivalently a recurring threshold $0<\epsilon<1$ gives $m\ge-\log(1-\sqrt\epsilon)/2$. For example, a threshold of 0.01 gives about 0.05268 in these units. This example specifies a hypothetical input. The prediction itself is finite in squared norm in the continuum limit at each fixed separation, even if the original insertion variance diverges. No bounded replacements or convergence of conditional probability kernels are needed for these identities. The open question is why the normalized change cannot go to zero. A lower bound on $\mathbb E|A_n- F_n|^2$ would measure a different error.

### A local trial for the prediction

The [Wilson patch calculation](wightman/stress-packing.md) reduces a sufficient bound to the sum of squared mixed responses of one patch over all spatial translates, divided by its divergence variance and the reflected stress norm. Disjoint patches give exactly orthogonal divergences. The [time-odd argument](wightman/stress-innovation.md) turns the captured fraction into a stress drop. These are paper calculations. [Dynamical GTG](../quantum/gtg.md) gives a conditional [Lean implication for the actual stress pair](../../ym/lean/wightman/shift_gtg.lean). Assume the finite slab witnesses and recurring packed scores at fraction $0<\epsilon<1$. Then every continuum ratio is at most $\sqrt{1-\epsilon}$. For each fixed separation, every strictly smaller decay rate than $-\log(1-\epsilon)/2$ eventually passes on the same ordered refinement. The cutoff threshold may depend on the separation. The selected edge bound is $-\log(1-\epsilon)/4$. The packing predicate alone allows abstract vectors. An application must still prove the score estimate for the actual slabs. Run `CHECK_SHIFT=gtg sh checks/openai_continuum.sh` for the integrated check.

The [alternative transverse test](wightman/stress-block.md) has a conditional Lean check. A uniform positive fraction on the physical refinement remains open.

### Which angular modes carry the response?

The [weighted angular estimate](wightman/stress-angular.md) bounds the error in the actual reflected stress norm and the optimal time-odd response by any prescribed inverse power of $D_N$ using square root of Casimir $O(\log^2 D_N)$ per observed link at fixed period. It uses the native insertion bound and the Wilson weight. All spatial supports and joint coefficients remain allowed. This is a paper estimate.

The [physical score estimate](wightman/stress-physical-score.md) isolates information lost from the first to the second spatial gauge orbit. For fundamental $SU(2)$, transported noncommuting loop frames detect every horizontal change almost surely. The [stress-dependent bound](wightman/stress-angular.md#5-a-lower-bound-in-the-direction-of-the-stress-prediction) has an exponentially small factor in the bare coupling. [Stronger local estimates](wightman/stress-score-loss.md) leave collective directions open. The Fisher loss concerns sensitivity to the input pin. The required drop compares the predicted stress norms after a full physical shift.

### Where the physical estimate is missing

The [capped Wilson calculation](wightman/stress-capped.md#7-a-quantitative-alternative-for-the-actual-stress-prediction) gives a polynomial estimate outside a subspace of exponentially small expected dimension fraction for fundamental $SU(2)$. The [Lean check](../../ym/lean/ym_mass_gap/quantum_rigidity/stress_capped.lean) covers scalar extraction and finite averaging given the analytic bounds. Small dimension does not bound how much of the stress gradient lies there. Even with that issue settled, the [filtered response](wightman/stress-filtered-odd.md#2-sum-local-responses-without-a-distant-boundary-hypothesis) needs a lower bound relative to the original reflected norm over a whole physical unit. This is the long-distance dynamical estimate. The direct target remains a fixed positive fractional decrease of $D_n$ at arbitrarily late separations.

## Where the other routes stop

| Result | What it supplies | What still requires dynamics |
|---|---|---|
| [Wilson seam and pressure](../../ym/lean/wightman/shift_edge.lean) | All orders of gluing are proved. Either test gives a gap directly. | The shifted ratio must approach one exponentially, or the pressure must be small on auxiliary boxes of bounded physical size at the running coupling. |
| [Thermal amplification](../../ym/lean/ym_mass_gap/quantum_rigidity/weak_coupling_scaling.lean#L331) | A bound on a power of one contraction factor. | `hres` assumes $1-\lambda\ge\delta a$. A bound on one eigenvalue also leaves multiplicities in a thermal trace uncontrolled. |
| [Three-regime GTG theorem](../../ym/lean/wightman/openai_continuum_adapter.lean#L567) | Strong-coupling, compactness, small-field and spectral conclusions in one conjunction. | The final proof calls `openai_wightman_gap_of_calibration` with `hexp` and `htail`. The latter already bounds every word's positive-energy Laplace tail at one common exponential rate. The first three conclusions do not feed that call. |
| [Vacuum balance](vacuum.md) and [rotation and shear](../../ym/lean/ym_mass_gap/rotation_shear/noncircular_bridge.lean#L97) | The signed cancellation and sufficient estimates for a residual cost. | `GaussVacuumControl` bounds the negative vacuum response. The positive bending term alone cannot supply this inequality. |
| [Running response](wightman/shift-running.md) and [blocking](wightman/shift-block-energy.md) | The notes track ultraviolet running and a lower bound for blocked action relative to identity. | Controlling the action on the small-field region does not bound the normalized stress pair after integrating the remaining coarse field. |
| [Master assembly](../../ym/lean/ym_mass_gap/master_assembly/slab_to_final.lean) | Combines alternative sufficient conditions for the local reference tables. | `master_clay_problem_of_three_routes` takes an inhabited contract for every group. The [comparison of local and pinned theories](wightman.md#what-this-checks-for-clay) has its own matching assumptions. |

One tempting upstream result is [Silk.silence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RGComparison/Core16/Silk/Wages.lean). Its bound concerns coefficients through each fixed order $r$ with an $r$-dependent constant. [The series](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RGComparison/Core16/Silk/Roll.lean) describes a conditional integration step. Even perfect conditional decorrelation leaves the covariance of the conditional means. Neither summation at the physical coupling nor control of this coarse covariance follows from that coefficient estimate alone.

## A free-field check on the proposed cost

At separated points in four Euclidean dimensions, take a free Gaussian potential with covariance proportional to $\delta_{ab}/|x|^2$. Antisymmetrizing its mixed second derivatives gives the six field-strength covariances, up to a common normalization,

$$
K_{ab,cd}(x)=|x|^{-4}(R_{ac}R_{bd}-R_{ad}R_{bc}),\qquad
R=I-2xx^T/|x|^2.
$$

For $a<b$ put $s_{ab}=1$ for temporal pairs and $-1$ otherwise. Wick contraction of $\tfrac12\sum s_{ab}F_{ab}^2$ gives $\tfrac12\sum s_{ab}s_{cd}K_{ab,cd}^2$. With $x=(t,s,0,0)$ this is

$$
C(t,s)=\frac{3(t^2+s^2)^2-16t^2s^2}{(t^2+s^2)^6}.
$$

Consequently $D_n=56t^{-10}+O(t^{-12})$ and $c_n=10/t+O(t^{-2})$ for $t=n+2$. The [exact component check](../../ym/experiments/stress_pair.py) gives a [ratio](../../ym/data/stress-pair.txt) of 0.02735 at $n=0$, 0.45119 at $n=10$ and 0.99990 at $n=100000$. Even this free massless field passes a halving test at early times. It tests the diagnostic only. It lacks non-Abelian Wilson dynamics and the required nontrivial trace.

## Reproduce

From the repository root, run

```sh
CHECK_SHIFT=closure sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
CHECK_SHIFT=stress sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
uv run python -B ym/experiments/stress_pair.py
uv run python -B ym/experiments/stress_invariant.py
uv run python -B ym/experiments/stress_physical_score.py
uv run python -B ym/experiments/stress_angular.py
```

The closure mode audits four end-to-end roots. The stress mode audits seven roots against the [pinned interfaces](wightman.md#replay). The proof of existence of a realizing run is outside this check. The free-field calculation is separate from Lean.
