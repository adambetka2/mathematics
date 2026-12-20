# GTG for fields with infinitely many modes and non-Abelian color

[Lean entry point](../../quantum/lean/gromov/quantum/gtg/fields.lean) · [Theorem audit](../../quantum/lean/gromov/quantum/gtg/fields/audit.lean) · [Earlier evolution results](gtg-evolution.md) · [Numerical checks](../../quantum/experiments/gtg_fields.py) · [Output](../../quantum/data/gtg-fields.txt)

These modules extend the energy balance of [dynamical GTG](gtg-evolution.md) to infinite-dimensional weak evolution, to Yang–Mills fields in any dimension, to a running coupling and to an exact planar gauge theory. **The four-dimensional continuum mass gap remains open.** The last section says which step is missing.

## Infinite-dimensional nonlinear evolution

[Mild solutions](../../quantum/lean/gromov/quantum/gtg/fields/mild.lean) · [Existence](../../quantum/lean/gromov/quantum/gtg/fields/existence.lean) · [Spectral form](../../quantum/lean/gromov/quantum/gtg/fields/spectral.lean) · [Torus](../../quantum/lean/gromov/quantum/gtg/fields/torus.lean)

Let $S_t$ be a strongly continuous linear evolution on a Banach space with $\|S_t\|\le e^{-\omega t}$, and let $N$ have Lipschitz constant $K$. A mild solution satisfies

$$
u(t)=S_t a+\int_0^t S_{t-s}N(u(s))\,ds .
$$

Every initial value has exactly one such solution for all $t\ge0$. Two of them satisfy

$$
\|u(t)-v(t)\|\le e^{(K-\omega)t}\|a-b\| .
$$

Damping competes with nonlinear gain. The dimension and the size of the generator do not enter. `Torus.evolve` applies this to $u_t=\Delta u-m^2u+f(u)$ on the flat unit torus of any finite dimension. The data are arbitrary $L^2$ functions and $f$ is globally Lipschitz with $f(0)=0$. Each Fourier coefficient satisfies the equation, which is the weak form. If $K<m^2$ every solution decays exponentially. Cubic and quartic forces are not globally Lipschitz, so $\phi^4$ is outside this theorem.

## Yang–Mills energy in any dimension

[Integration over a cell](../../quantum/lean/gromov/quantum/gtg/fields/box.lean) · [Curvature and energy](../../quantum/lean/gromov/quantum/gtg/fields/gauge.lean) · [SU(2) solution](../../quantum/lean/gromov/quantum/gtg/fields/witness.lean)

The potentials $A_\mu$ take values in a metric Lie algebra. The Bianchi identity is derived from the Jacobi identity and symmetry of second derivatives. With $D_0F_{0i}=\sum_jD_jF_{ji}$ we get

$$
\partial_t\Bigl(\tfrac12\sum_i|F_{0i}|^2+\tfrac14\sum_{ij}|F_{ij}|^2\Bigr)
=\sum_j\partial_j\sum_i\langle F_{0i},F_{ji}\rangle .
$$

For smooth spatially periodic solutions the total energy is constant. Existence is an assumption in this theorem, so we also construct a solution. For $A_0=0$, $A_i=a(t)e_i$ in SU(2) the equations, including the Gauss constraint, reduce to $a''=-2a^3$. `Gauge.witness` proves that a global smooth solution exists in 3+1 dimensions with non-commuting components and energy $3/2$.

If $a$ solves the equation, so does $\lambda a(\lambda t)$. Small oscillations are arbitrarily slow, so these classical equations supply no lowest frequency. A gap has to come from quantization.

## Running coupling

[Lean](../../quantum/lean/gromov/quantum/gtg/fields/running.lean)

Let $u_k=g_k^2$ grow toward the infrared and let $r_k$ bound the irrelevant remainder. Assume

$$
\Bigl|\tfrac1{u_{k+1}}-\tfrac1{u_k}+b\Bigr|\le C\Bigl(u_k+\tfrac{r_k}{u_k}\Bigr),\qquad
r_{k+1}\le\theta r_k+Cu_k^2,\qquad \theta<1 .
$$

As long as $u_k$ stays in a stated small domain, $r_k\le Mu_k^2$ at every scale and

$$
\Bigl|\tfrac1{u_0}-\tfrac1{u_n}-bn\Bigr|\le\frac{2C(1+M)}b\log\frac{u_n}{u_0}.
$$

The number of scales enters only through one logarithm. A marginal error with gain $1+\gamma u_k$ per step grows by at most $(u_n/u_0)^{2\gamma/b}$. These are consequences of the recursion. We have not derived the recursion from the four-dimensional Wilson measure.

## Why a global bound cannot be uniform in volume

[Lean](../../quantum/lean/gromov/quantum/gtg/fields/volume.lean)

The [quartic lattice estimate](gtg-evolution.md#euclidean-fields-in-three-space-dimensions-and-one-time-dimension) measures the oscillation of arbitrary observables of a slice. Take $V$ sites that do not interact at all, with one-site transition rows $p\ne q$. Any constant $c$ that bounds the difference of one-step expectations for all observables with values in $[0,1]$ satisfies

$$
c\ge1-\Bigl(\sum_s\sqrt{p_sq_s}\Bigr)^V .
$$

It tends to one, although a reading at a single site forgets its boundary value at the same rate in every volume. The [SU(2) Wilson slice](../../quantum/lean/gromov/quantum/gtg/wilson.lean) has a proved factor $1-e^{-6\beta(L+1)^3}$ per layer in this norm, which shows the same loss. The loss comes from the choice of norm. A volume-uniform theorem must track local influence, as the existing [strong-coupling result](../ym/overview.md) does.

## An exact planar gauge theory

[Surface laws](../../quantum/lean/gromov/quantum/gtg/fields/surface.lean) · [Example](../../quantum/lean/gromov/quantum/gtg/fields/jump.lean)

Give a disc of area $t$ a conjugation-invariant law $\mu_t$ for its parallel transport on a compact group, with $\mu_{s+t}=\mu_s*\mu_t$. Any subdivision into smaller areas gives exactly the same expectations. If at one area $a$ we have $\mu_a\ge c\,\mathrm{Haar}$, then for a continuous $f$ with $|f-\int f|\le B$

$$
\Bigl|\int f(gh)\,d\mu_t(h)-\int f\Bigr|\le(1-c)^{\lfloor t/a\rfloor}B .
$$

The rate is independent of the cutoff. The example $\mu_t=e^{-\kappa t}\delta_1+(1-e^{-\kappa t})\mathrm{Haar}$ works on every compact group and has decay rate exactly $\kappa$. It is a jump process. It is not the Gaussian Yang–Mills law, where transport is a Brownian motion. The repository treats the SU(2) heat-kernel case separately through [characters](../../ym/lean/ym_mass_gap/quantum/ym2_d.lean). Planar gauge theory has no propagating local degrees of freedom, so it does not test the four-dimensional dynamics.

## What is still missing

| Goal | Proved here | Open |
|---|---|---|
| Infinite-dimensional evolution | Global weak solutions for Lipschitz forces | Cubic forces, rough noise, singular solutions |
| Gauge-covariant equations | Energy law in every dimension and one global SU(2) solution | Existence for general data |
| Renormalization | Error control along a given recursion | Deriving that recursion in four dimensions |
| Continuum interacting field | Exact planar gauge law | Any interacting four-dimensional example |
| Uniform vacuum rigidity | Obstruction in the global norm | A rate uniform in both volume and cutoff at weak coupling |

The last entry contains the mass gap. Perturbative control stops when the coupling leaves the small domain. The available strong-coupling estimate starts at a much larger coupling. Nothing here connects the two regimes.

[Gauge symmetry and chaotic flows](gtg-covariant.md) covers orbit averages, compact-group transfer and gradient flow.

## Reproduction

    ./verify.sh gtg-fields
    uv run python quantum/experiments/gtg_fields.py

The audit lists every theorem in the thirteen modules. The numerical checks are independent of Lean. The Yang–Mills energy identity is tested at random potentials without imposing the equations, which checks its signs.
