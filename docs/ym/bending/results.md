# From a bend to a spectral gap

**Research map · 16 December 2026**
[Original question](../bending.md) · [Ward estimate](orderings.md) · [Spectral tests](returns.md) · [Exact counterexample](blind.md) · [Three colors](three.md) · [Lean audit](three.md)

We can explain how to use a bend to ask a question about a quantum field. We have also proved estimates for a nonlinear equation governing a lattice vacuum. **We do not yet know how to keep a positive excitation energy as the lattice spacing goes to zero in four-dimensional Yang–Mills.** The two lines of work meet only if we can control the same physical observable across scales.

## The journey

| Stage | What we learned | What survives into the next stage |
|---|---|---|
| Projected gravity | Bending an embedding can be invisible to an observer measuring intrinsic distances. | Ask what a local measurement can miss. The eleven-dimensional hypothesis remains speculative. |
| [Gromov and De Leo](../../../results/gromov-77-multiplicity/README.md) | The differential of the metric map can have a local inverse on some sources and a large kernel on others. Our results have precise regularity and dimension ranges. | Exhibit a direction we can actually prescribe. Test for invisible directions separately. |
| [Nonlinear PDEs and constraints](../../../constraints/README.md) | Remove obstructions, build a local inverse and control the remaining nonlinear error. | Keep quantitative bounds on corrective terms. An inverse whose norm diverges with refinement may give no physical estimate. |
| [Stress and locality](orderings.md) | A single prescribed metric variation probes one stress component. Under explicit hypotheses its threshold locates the lightest excitation within a factor of two. | A practicable sufficient target is a **relative** loss of stress correlation over one fixed physical distance at arbitrarily late times. |
| [Hamiltonian lattice theory](three.md) | Write the equation for the logarithm of the vacuum as a quadratic fixed point. Bound its remainder and the excitation operator in different norms. | We have a concrete estimate at fixed spacing. Its hypotheses and units matter. |
| [Continuum Yang–Mills](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) | The target includes a nontrivial quantum field theory in four dimensions for every compact simple gauge group with a positive mass gap. | Existence, identification of observables, a uniform physical estimate and the continuum interpretation all remain open here. |

The arrow from one row to the next records how the idea developed. It is not a chain of logical implications. The helix and the constraint calculation [use the geometry library directly](../../../ym/lean/ym_mass_gap/bending/helix.lean). The lattice argument borrows the method of quantitative correction. It does not use a theorem asserting a relation between gravity and the gauge group.

## The shortest way to see the issue

Suppose a centered observable has a positive spectral measure,

$$
D(t)=\int e^{-tE}\,d\mu(E), \qquad \Gamma=\inf\operatorname{supp}\mu .
$$

At late times the lightest states visible to it dominate. For a fixed physical time $L>0$,

$$
\lim_{t\to\infty}\frac{D(t+L)}{D(t)}=e^{-L\Gamma}.
$$

The lightest state in the **whole** excited space could be lighter. Call its energy infimum $m$. Under the [Probe hypotheses](../../../ym/lean/ym_mass_gap/bending/bridge.lean), translation charge and locality prevent the stress signal from missing too much,

$$
\boxed{\Gamma/2\le m\le\Gamma.}
$$

If the ratio is at most $q<1$ along any unbounded sequence, these two facts give $m\ge-\log(q)/(2L)$. For instance a halving over one fixed physical time would give $\log 2/(2L)$. We have no such halving law for continuum Yang–Mills. Even exact data at finitely many times can be misleading. A [positive gapless spectrum](blind.md) reproduces the gapped example $e^{-gt}/t$ to any finite order at every queried time.

## Why a lattice gap can mislead

Imagine measuring the same physical time $L$ on grids with time step $a$. A one-step eigenvalue $\lambda_a$ corresponds to physical energy $-\log(\lambda_a)/a$ once the time normalization is fixed. Both $\lambda_a=e^{-a}$ and $\lambda_a=e^{-a^2}$ are strictly below one at every cutoff. The first gives physical energy one. The second gives energy $a$, tending to zero. At $L/a$ steps the distinction is immediate. The two signals retain $e^{-L}$ and $e^{-aL}$ respectively. A third possibility, keeping $\lambda_a$ fixed below one, can kill all nontrivial signal in the limit. This is why both **persistence** of a physical observable and **decay** at a physical scale matter.

## Two ways of making the missing estimate precise

**From the vacuum equation.** At fixed spacing write $z=v+B(z,z)$ for a transformed log vacuum. If a candidate $w$ leaves residual at most $r$ and the derivative of the iteration has norm at most $e$, solve $r+eh+ch^2\le h$ with $e+2ch<1$. This gives an exact nearby solution. A compatible estimate on the transformed excitations then retains a fraction of their free energy. In our [three-color calculation](three.md), using charges attached to representations gives a better fraction. The [Lean result](../../../ym/lean/joint/orders3.lean) assumes the stated bounds on the operators, graded coefficients and sector equation. The actual compact-group construction is given on paper.

**From correlations in boxes.** We need far less than control of every matrix element. A [single averaged current](returns.md#one-averaged-current) suffices if its cost stays bounded and its pairing stays large. Only two finite-cutoff correlations need converge for that test at each chosen $t,L$. The alternative [time-block argument](../../../ym/lean/joint/time_blocks.lean) uses one far end of each growing box, with a subexponential allowance for volume factors. Neither test supplies its own witnesses.

## What to try next

1. **Check the observable before estimating its decay.** The bare late-time shear law from the parallel lattice work fails a [five-separation test](returns.md#five-points-can-reject-a-bad-detector) for a continuum radial stress component. Identify the allowed conserved improvement, measure its independent scalar overlap and test the improved operator against the time direction. A fitted Gaussian alone is insufficient.
2. **Construct a restricted current.** Use a fixed-width physical slab, a gauge-invariant local basis, and the Gram problem in [Returns](returns.md#one-averaged-current). Compute the best pairing in that subspace at changing cutoffs. The quantity to control is a normalized projection, with a lower bound independent of cutoff, volume and late time. An arbitrary nonlocal inverse would put the difficult estimate back into the hypothesis.
3. **Prove transfer through refinement.** A sufficient intermediate result would bound deterioration by $q_{j+1}\le q_j+\epsilon_j$ at fixed physical block length with $\sum_j\epsilon_j<1-q_0$. An estimate for one unrenormalized action at a fixed bare coupling gives no such sequence. The first serious test is a single blocking step on the specified measure, including generated interactions and operator mixing.
4. **Construct and identify the limit.** Even success on one signal still requires a genuine nontrivial continuum theory with the relevant axioms and a derivation of the [charge and spectral inputs](orderings.md). Extending a particular $SU(3)$ bound to the required groups is a further problem.

An operational way to track progress is to record, for every estimate, the measure, the detector, the order of limits and the units of the decay rate. If any one changes without a comparison theorem, a positive number can lose its physical meaning.

## Tests that separate a visible gap from a transient

[Summary](../bending.md) · [Radius theorem](radius.md) · [Program output](../../../ym/data/bending/results.txt)

All numerical examples here are free-field quadratures or finite algebra. The last section gives a separate paper argument for a regime of the interacting Wilson law. It depends on the earlier comparison proof.

### 1. Independent stress calculations

For a free real scalar in four dimensions use the canonical stress of [the earlier example](../recovery/free.md) at separated points. Write $G(r)$ for the scalar Euclidean covariance, $a=G'/r$, $d=G''-a$ and $w=2x_1^2/r^2-1$. Wick contraction gives
$$
K(x)=\langle T_{11}(0)T_{11}(x)\rangle_c
=\tfrac12\left[4a^2+2ad+d^2w^2-2m^2G'^2w+m^4G^2\right].
$$
Indeed the gradient part of the tensor has signs $(-1,1,-1,-1)$, the Hessian is $aI+d\,xx^\top/r^2$, and the scalar term has coefficient $-m^2/2$. Apply $-\partial_1^2$ and set $x_1=0$. With $K_0(r)=K|_{w=-1}$,
$$
D(r)=-K_0'(r)/r+4(d^2+m^2G'^2)/r^2.
$$
For $m>0$ use $G=m K_1(mr)/(4\pi^2 r)$ with the modified Bessel function. This solves the radial massive Green equation with unit flux. For $m=0$, $G=1/(4\pi^2r^2)$ and $D(r)=28/(\pi^4 r^{10})$. In the massive case $D(r)$ is proportional asymptotically to $r^{-4}e^{-2mr}$.

[experiment.py](../../../ym/experiments/bending/experiment.py) separately computes the two-particle integral using the momentum tensor of [the explicit trial](trial.md). It checks the position formula for masses zero, 0.1 and one at three times. Scaling out the common exponential allows measurements at times where a direct floating-point correlation would underflow. The script also checks the helix, the four projected obstruction ranks, the constraint and the weight cancellation using exact symbolic arithmetic.

In the table $b=1$. The last column uses a positive mixture of the unit-mass and zero-mass correlations, normalized separately to one at time two and given relative weights $1$ and $10^{-30}$. The edge of the mixture is zero.

| Time | $A_1$ for mass zero | $A_1$ for mass one | $A_1$ for mixture |
|---:|---:|---:|---:|
| 8 | 1.21903 | 2.60140 | 2.60140 |
| 32 | 0.31039 | 2.13136 | 2.13136 |
| 64 | 0.15572 | 2.06408 | 0.15572 |
| 2048 | 0.00488 | 2.00195 | 0.00488 |

For the massless power law [the compact bracket](ball.md) gives $10/\sqrt{t^2+t}\le A_1(t)\le10/t$. The estimates at early times would be misleading in isolation.

### 2. Projection, tails and radius

[projection.py](../../../ym/experiments/bending/projection.py) computes the limiting affine residual in two independent ways. In position space use $1-\langle(1+5\xi\cdot\eta)e^{-\tau|z-z'|^2/2}\rangle$ for independent uniform points in the ball, with $z,z'$ their transverse components. The longitudinal product averages to zero. The squared transverse radius has density $\tfrac32\sqrt{1-u}$ on $[0,1]$. The relative angle integrates using the modified Bessel functions of orders zero and one. In momentum space integrate $K_1$ from [the polynomial projection](radius.md) against the radial Gaussian. The results agree, including $F_1(2)\simeq0.154336233$ and the half-height calibration $a_{1/2,1}\simeq7.08791482$.

The code checks polynomial projections of degrees $0,1,2,3,6$ by direct weighted QR, checks that their individual plane waves have negative slopes somewhere, and compares integrated derivatives against the strictly positive expression in (4) of [Radius](radius.md). These are numerical tests of the analytic identities, not an enclosure proof of the decimal values.

For the transverse band the independent disk transform is $1-p_t(c/\sqrt t)=c\int_0^\infty J_1(cu)D(\sqrt{t^2+tu^2})/D(t)\,du$. In the massless example we compare it with the positive spectral tail (1) of [Trial](trial.md) using the gamma distribution of $tE$ with shape ten. There is also a third expression. Expand $(1+u^2/t)^{-5}$ as a Gaussian mixture with gamma parameter of shape five. The resulting tail is $2(c\sqrt t/2)^5 K_5(c\sqrt t)/24$. This form avoids the cancellation in subtracting a disk probability close to one. At $t=2048$ and $c=1$ the massless tail is about $2.68\times10^{-15}$. Direct subtraction in the oscillatory integral lost its sign at this scale. The script tests that method in absolute error and reports the positive formula.

For an unsmeared massless field the exact normalized profile in scaled coordinates is $(1+(R/t)^2|z-z'|^2)^{-5}$. Hence the ratio $R_{1/2,1}/t$ is constant, numerically $0.89100109$. For mass one the threshold is two, predicting $R_{1/2,1}^2/t\to 3.54395741$. At $t=2048$ the integral yields $3.5409966$. A general gapless field need only have $R_{1/2,1}^2/t\to\infty$.

### 3. The actual four-dimensional bare Wilson observable

Take the $SU(2)$ law, centered difference and clover stress $S$ of [Clover](../recovery/clover.md), in the thermodynamic limit of periodic even tori at each fixed $\beta$. Use $B_\beta=\delta_1 S_{11}$ and put the displacement perpendicular to axis 1. Write $r^2=t^2+|x_\perp|^2$. The earlier gauge comparison and covariance remainder bounds give
$$
C_\beta^B(t,x_\perp)=\frac{168}{\pi^4 r^{10}}
 +O(r^{-12})+O(\epsilon_\beta),\qquad
\epsilon_\beta=\beta^{-1/12}(\log\beta)^{1/3}. \tag{1}
$$
In detail, select only the $11,11$ entry of the traceless symmetric covariance of [Clover, section 4](../recovery/clover.md#4-wick-contraction) before differencing. Its leading term at displacement $(t,x_1,x_\perp)$ is
$$
\frac{12}{\pi^4(r^2+x_1^2)^4}
\left[\left(1-\frac{2x_1^2}{r^2+x_1^2}\right)^2-\frac14\right].
$$
Applying $-\partial_1^2$ at zero gives the stated coefficient. The centered lattice difference at the two ends gives the same order-twelve error by the derivative bounds on the covariance. The fixed local four-factor comparison costs $O(\epsilon_\beta)$ uniformly. This argument uses no dynamical mass assumption.

**Consequence for the radius.** Take even $t\to\infty$ with $t^{10}\epsilon_\beta\to0$. Use the actual reflected state on the lattice at separation $t$ and translate it by componentwise nearest sites to $Rz$ for each point of the auxiliary ball. The overlap of two such vectors is the kernel at the difference of the rounded coordinates. By (1), uniformly for $R/t$ in compact sets and for all ball points,
$$
\frac{C_\beta^B(t,\operatorname{round}(Rz)-\operatorname{round}(Rz'))}
{C_\beta^B(t,0)}
=\left(1+(R/t)^2 |z-z'|^2\right)^{-5}
 +O(1/t+t^{10}\epsilon_\beta).
$$
Rounding changes each scaled displacement by $O(1/t)$ and the limiting profile is Lipschitz. Integrating the bounded affine projection kernel $1+5\xi\cdot\eta$ gives uniform convergence of the projected fractions on each compact interval of $R/t$. Define the lattice half radius as the infimum of radii whose fraction is at least one half. Strict increase of the **limiting** curve brackets the first crossing on both sides, even if the finite lattice curve has oscillations. Thus
$$
R_{1/2,1}^{\rm bare}/t\longrightarrow c_*,\qquad c_*\simeq0.89100109.
$$
The constant is defined by the preceding massless integral. At a fixed lattice displacement scale parameter $b$, the fraction at $R=\sqrt{bt}$ tends to zero. This last result is independent of the numerical value of $c_*$.

The check script also computes the Gaussian lattice covariance by a heat-kernel integral with two quadrature orders. At $t=144$ the measured axial correlation divided by $168/(\pi^4t^{10})$ is 1.00012. Its compact reading uses rounded radial detector positions along a transverse lattice axis and enforces the constant cancellation in the numerator. The Gaussian numerics check the reference field only.

**Limit of this result.** The range in (1) can shrink to zero in physical units. A renormalized label can mix local operators and have a divergent cutoff normalization. The proof takes the infinite-volume limit first. This excludes a shortcut from bare microscopic estimates to the required physical radius bound. It makes no prediction of zero physical Yang–Mills mass.
