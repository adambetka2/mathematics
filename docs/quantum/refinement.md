# Local quantum corrections under refinement

[Framework](../../quantum/readme.md) · [Lean imports](../../quantum/lean/gromov/quantum/refinement.lean) · [Statements](../../quantum/lean/gromov/quantum/refinement/statement_audit.lean) · [Proof roots](../../quantum/lean/gromov/quantum/refinement/audit.lean)

**Result so far.** We can correct spatial differences of surviving states, and a restricted family of local Wilson sources. We can also certify a gap from time-odd measurements of states that survive refinement. We have not proved the needed estimate on those states. This leaves the [four-dimensional Yang–Mills problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) open. The local estimates focus on $SU(2)$. The two-mirror calculation also works for normalized real traces of compact matrix groups. The full problem includes every compact simple gauge group and the construction of the interacting continuum theory.

The [two-slice bridge](gaussian-bridge.md) now controls the full gradient of a representative with the exact transferred conditional mean. The [local update criterion](local-sweep.md) asks for one fractional change under resampling on the diffusive time scale. It allows restricting the updates to a fixed physical region. The [periodic version](gaussian-bridge.md#6-direct-decay-on-a-periodic-time-circle) gives a separate static criterion on the same tori used for separated moments.

## What survives normalization?

[The lattice cone estimate](cone.md) gives an explicit correction of $(I-S)z$ by the sum of its first $N$ time translates. Here $S$ is a spatial translation by the same number of lattice steps as one time block. The correction costs at most $36\pi\|z\|$ with error at most $36\pi\|z\|/(N+1)$ even if $z$ is normalized after propagation. It uses a selected infinite-volume state with one additional diagonal reflection. The estimate can become weak relative to the source if $Sz$ is already very close to $z$.

## The same deformation can move and constrain

Pick a local change of spatial links on one slice. Its weighted divergence $Z$ is invisible to every experiment strictly to the future. A time-odd component $W$ of the same variation can still see the physical excitation created by a future word. Its price puts a lower bound on how much the excitation changes in time. Altering the hidden interior of the probe by conditional integration can lower that price while preserving **every** physical reading.

The cleanest estimate does not even require a derivative. For a time-odd local observable $W$ supported on $[-r,r]$ and a centered future state $f=[F]$, we obtain
$$
 \frac{2|\mathbb E[W_{-r}F]|^2}{\mathbb E W^2}
 \ \le\ \|f\|^2-\|T^r f\|^2.
$$
The expectation on the left is in ordinary path space. The norms on the right are physical reflection norms. This distinction prevents ordinary large fluctuations from being mistaken for physical excitations.

**Target.** Take $2ar\to\tau>0$ with lattice spacing $a$. Prove a lower bound $\kappa\|f\|^2$ on the left, with the same $0<\kappa<1$ for every member of a dense space of surviving centered sources. The trial observable can depend on the source. When the norms and correlations at separation $2r$ converge to the supplied continuum system, the rate is at least $-\log(1-\kappa)/\tau$. [Odd observables](odd.md) proves the estimate, gives a finite matrix test and identifies the case where the test merely repeats the original gap question.

There is also a **microscopic** formulation. Match a source to relative error $\varepsilon<1$ by a one-step current of squared price at most $C\|f\|^2/(2a)$. Under the stated comparisons the limiting rate is at least $(1-\varepsilon)^2/C$. [Three local readings](currents.md) suffice to compute the cost and residual. For a given physical response $h$ the optimal abstract squared price is its sum of even autocorrelations by [EvenSum](../../quantum/lean/gromov/quantum/even_sum.lean). A useful proof must actually construct or bound a local trial.

## Where the Wilson estimates reach

| Setting | What is controlled | Limitation |
| --- | --- | --- |
| [Strong coupling](../../quantum/lean/gromov/quantum/wilson_local.lean), $0<\beta<1/72$ | For every positive-time local gauge-invariant source the polynomial $\sum_{j<N}T^{bj}f$ preserves spatial support, costs at most $4\|f\|/3$ and leaves error at most $4^{-bN}\|f\|$. | Even a bound at one **positive** time forces every later correlation to vanish as $a\to0$. Allowing unbounded equal-time normalization does not rescue this branch. |
| [Isotropic weak coupling](plaquettes.md), paper proof | For $s$ spatial plaquettes, the local gradient deformation removes at least a fraction $c/s$ of squared error for every $\beta\ge2$. At selected couplings in each $[B,(1+\delta)B]$, the gain is uniform in $s$ and all spatial sums obey a common integrated bound $K/\delta$. | The pressure selection does not fix a renormalized trajectory. The estimate uses the equal-time norm. It loses control after propagation and normalization. |
| [Long anisotropic slabs](wilson-slabs.md), paper proof | A volume-independent bound for large temporal coupling and sufficiently small spatial coupling. | A worst-case comparison of individual temporal strands fails at large isotropic coupling for every thickness. |
| [Thermal test](thermal.md) | Two log partition values at a fixed shape would control the entire excited spectrum on larger spatial cubes. | The needed small difference at bounded physical time has not been proved. A thermal trace includes multiplicity and uses a different order of limits from a ground-state calculation. |

### Further Wilson estimates

[Boundary transport](transport.md) and [two-link conditionals](heat-bath.md) give independent paper estimates on the cost of local deformations at weak coupling. A gain on local fields need not repeat after conditioning. [Opposite slabs](wrapping.md) bounds the thermal defect by a signed covariance between spatial actions of two separated slabs. The starting angle can be made small with the full temporal coupling. The integral as the spatial couplings return to the isotropic value remains open.

### Why a successful microscopic correction can miss the gap

Consider a unit centered state with moment
$$
 c(n)=(1-a^2)2^{-n}+a^2(1-a^2)^n .
$$
It is realized on two orthogonal transfer eigenvectors, with a separate fixed vacuum. The integrated correlation is $3-2a^2$. Nevertheless the second physical energy is $-\log(1-a^2)/a\to0$. For $b=1/a$ integral, $c(b)\to0$ but $c(3b)/c(2b)\to1$. The last ratio is the physical correlation of the state propagated by $b$ steps **and then normalized**. The optimal rescaled current price of this state grows like $1/a$.

| $1/a$ | Original correlation at one physical unit | After propagation and normalization | Rescaled current price after propagation |
| ---: | ---: | ---: | ---: |
| 8 | 0.017621 | 0.880542 | 8.053 |
| 32 | 0.000947 | 0.969218 | 32.016 |
| 128 | 0.000061 | 0.992218 | 128.004 |
| 256 | 0.000015 | 0.996101 | 256.002 |

This is a control model, independent of Wilson theory. The observable that matters in a cutoff test is the actual representative of the continuum state.

## Verification boundary

Run from `math/`.

```sh
./verify.sh refinement
sh checks/integration.sh
uv run python -B quantum/experiments/currents.py
uv run python -B quantum/experiments/wilson_slabs.py
```



The new proofs check the Hilbert-space implications, the explicit strong-coupling Wilson corrections, the comparison from six copying inequalities, and the thermal implications from positive trace expansions. The [tilted reflection argument](polarization.md), passage from pressure to covariance, Wilson integration by parts, bridge estimates and identification of path observables with the abstract inputs remain paper arguments. The programs test finite geometry, constants and solvable models. They do not sample a continuum Yang–Mills field.
