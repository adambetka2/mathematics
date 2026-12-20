# Dynamical GTG for nonlinear evolution

[Lean entry point](../../quantum/lean/gromov/quantum/gtg/evolution.lean) · [Theorem audit](../../quantum/lean/gromov/quantum/gtg/evolution/audit.lean) · [Original GTG](gtg.md) · [Numerical checks](../../quantum/experiments/gtg_evolution.py) · [Output](../../quantum/data/gtg-evolution.txt)

The same observation can mean different things in different dynamics. A decrease of squared separation may come from dissipation, a fold of a chaotic map, or relaxation of a Euclidean observable. To use detectors we first need an identity specifying which quantity they measure.

## Common estimates

The [balance module](../../quantum/lean/gromov/quantum/gtg/evolution/balance.lean) uses two forms of an energy balance

$$
E_{n+1}+D_n=G_n E_n,\qquad E'(t)=g E(t)-D(t).
$$

Loss is signed until an application proves its sign. Two successive windows with gains $G,H$ and losses $D,F$ have gain $HG$ and loss $HD+F$. On a continuous window $[a,b]$, a bound $D(t)\ge k E(t)$ gives $E(b)\le e^{(g-k)(b-a)} E(a)$ by an integrating factor. The rate changes sign when the detected dissipation overtakes growth.

[Detector coverage](../../quantum/lean/gromov/quantum/gtg/evolution/detectors.lean) makes this estimate usable with partial observations. Let $j_i$ annihilate a repair space $U$ and satisfy $\|\sum c_i j_i\|^2\le L\sum c_i^2$ with $L>0$. If $u\in U$ and $\|x-u\|^2\le D$, the [collective residual theorem](../../quantum/lean/gromov/quantum/gtg/collective.lean) gives

$$
L k E \le \sum_i\langle j_i,x\rangle^2 \le L D .
$$

The first inequality is the coverage input. The second follows from the geometry. The probes and repair space may vary in time. Without orthogonality to the repairs, a large signal can be removable.

## Classical nonlinear PDEs

[Integration](../../quantum/lean/gromov/quantum/gtg/evolution/continuum.lean) · [PDEs](../../quantum/lean/gromov/quantum/gtg/evolution/pde.lean) · [Coercivity](../../quantum/lean/gromov/quantum/gtg/evolution/coercivity.lean) · [Spatial probes](../../quantum/lean/gromov/quantum/gtg/evolution/sensors.lean)

On the unit interval, the integration theorem differentiates a spatial integral using a joint continuity bound on a compact rectangle. It integrates the spatial derivative using the fundamental theorem of calculus. Equal endpoint fluxes cancel. The model statements use globally defined classical fields with the listed derivatives and periodic endpoint data. Their PDE equations are needed only on the indicated time window. Existence, weak solutions, shocks and higher spatial dimensions remain separate questions.

### Transport, reaction and diffusion

For $u_t=\nu u_{xx}-\beta u u_x+\rho u-\kappa u^3$, set $E=\int_0^1 u^2$. The flux is $2\nu u u_x-2\beta u^3/3$. Lean proves

$$
E'=2\rho E-2\nu\int_0^1 u_x^2-2\kappa\int_0^1 u^4.
$$

Viscous Burgers corresponds to $\rho=\kappa=0$, $\beta=1$. Allen–Cahn corresponds to $\beta=0$, $\rho=\kappa=1$. For $\nu,\kappa\ge0$, two sufficient conditions give a rate $2\rho-2\nu k$.

* If $u(t,0)=0$ throughout the window, integration of a completed square gives $\int u_x^2\ge E$, so $k=1$ works. Periodicity alone would allow nonzero constants.
* For continuous probes $\phi_i$, let $r_i=\int\phi_i u_x$. If their synthesis has squared norm bound $L$ and $\sum r_i^2\ge L k E$, then the same conclusion follows. The proof tests against $P=\sum r_i\phi_i$ and integrates $(P-Lu_x)^2\ge0$. This route permits moving zeros and requires actual coverage.

The experiment evaluates the instantaneous derivative at one trigonometric profile. Changing $\beta$ from 0 to 30 leaves $E'=-5.47464595$. One probe gives the weaker upper bound $-3.73534176$. A single time sample supplies no coverage guarantee on a longer interval.

### Damped nonlinear Klein–Gordon

For $u_{tt}=c^2u_{xx}-m^2u-\kappa u^3-\delta u_t$, the common mixed derivative and matched boundary flux give

$$
\frac{d}{dt}\int_0^1 (u_t^2+c^2u_x^2+m^2u^2+\kappa u^4/2)
=-2\delta\int_0^1 u_t^2.
$$

Zero damping gives conservation. Kinetic energy can vanish at a turning point. This identity alone supplies no pointwise positive fraction of total energy.

## Chaos and synchronization

[Expanding branches](../../quantum/lean/gromov/quantum/gtg/evolution/chaos.lean) · [Logistic map](../../quantum/lean/gromov/quantum/gtg/evolution/logistic.lean) · [Feedback](../../quantum/lean/gromov/quantum/gtg/evolution/feedback.lean)

A map of $[0,1]$ satisfying the inverse-branch condition can pull back any target near a base orbit with distance at most $q^n$, $0\le q<1$. Every sufficiently late iterate of any relative neighborhood therefore covers the entire interval. For the tent map $F(x)=1-|2x-1|$ we construct the two inverse branches, prove sensitivity at separation $1/2$ and obtain periodic points in every neighborhood.

For the logistic map $Q(x)=4x(1-x)$, Lean proves $h(F(t))=Q(h(t))$ where $h(t)=(1-\cos(\pi t))/2$. Continuity and surjectivity of $h$ transfer exactness and density of periodic points from the tent map. The distance law below depends on coordinates. The logistic map has zero derivative at the fold, so one should not transfer the branchwise expansion factor to Euclidean distances in that coordinate.

For $a=2x-1$, $b=2y-1$ the exact identity is

$$
(F(x)-F(y))^2 + 2(|ab|-ab)=4(x-y)^2.
$$

Same-branch errors expand by two in distance. Opposite branches can merge exactly. For a driven trajectory $x'=F(x)$ and response $y'=(F(y)+3F(x))/4$, the squared error is bounded by $4^{-n}$ times its initial value.

For general nonlinear forecasts the Hilbert-space feedback result uses the GTG response coefficients. Subtract $\alpha \sum_i\langle j_i,d\rangle j_i$ from a predicted error $d$. For $\alpha\ge0$, $\alpha L\le2$, squared forecast growth at most $G$, and squared response at least $a\|d\|^2$, the new squared growth factor is at most $G(1-\alpha(2-\alpha L)a)$, assumed nonnegative. Values below one give synchronization. This only requires coverage on the errors actually reached.

## Euclidean fields in three space dimensions and one time dimension

[Free covariance](../../quantum/lean/gromov/quantum/gtg/evolution/vacuum.lean) · [Field equation](../../quantum/lean/gromov/quantum/gtg/evolution/field.lean) · [Transfer](../../quantum/lean/gromov/quantum/gtg/evolution/transfer.lean) · [Quartic lattice](../../quantum/lean/gromov/quantum/gtg/evolution/lattice.lean)

**Free scalar covariance.** For finitely many real modes with spatial profiles $\cos(\theta+p\cdot x)$, use $\omega=\sqrt{m^2+|p|^2}$ and positive-time Green function $e^{-\omega t}/(2\omega)$ for $\omega>0$. The proofs check coordinate derivatives, the Euclidean Klein–Gordon equation away from contact, the derivative jump normalization and time-reflection positivity of the covariance quadratic form. The reflected kernel factors into a sum of squares. A full Gaussian measure or reconstructed quantum theory is outside these results.

For diagonal readings $C(t)=\sum_i u_i^2 e^{-\omega_i t}/(2\omega_i)$, the loss $-C'$ is the squared norm of the modal amplitude vector in the detector module. Positive mass gives $C(b)\le e^{-m(b-a)}C(a)$. The detector theorem allows a stronger observable-dependent rate given coverage. With $m=0$ the theorem `Vacuum.slow` chooses nonzero momentum $(\gamma/2,0,0)$ and proves failure of any uniform positive rate $\gamma$ over this family, even with a fixed prefactor. The singular zero mode is excluded.

**Interacting cutoff.** A slice is a finite-valued scalar field on the periodic three-torus of side $L+1$. The slice potential sums nearest-neighbor gradient squares, a mass term and a quartic term. Time evolution adds one slice via

$$
K(x,y)=d(x)B(x,y)d(y),\quad d(x)=e^{-V(x)/2},\quad
B(x,y)=e^{-\sum_z (x_z-y_z)^2/2}.
$$

For any positive terminal weight $h$ and $a\le f\le b$, the oscillation across initial slices of $K^n(fh)/K^nh$ is at most $(1-\min B)^n(b-a)$. In each step the common average uses reweighted inputs $dh$. The same contraction holds for every finite on-site mass and quartic coupling. The estimate can degrade exponentially in the number of sites. It establishes finite-cutoff loss of boundary influence. It does not construct an interacting continuum vacuum or establish the Yang–Mills gap.

On the two-valued $2^3$ slice, the eight-layer bound improves from 0.99999956 using the full kernel minimum to 0.86253153 using the temporal minimum. The measured oscillation is 0.00086. The large remaining difference matters for applications to growing volume.

## Reproduction

    ./verify.sh gtg-evolution
    uv run python quantum/experiments/gtg_evolution.py

The Lean target audits all public theorems in the thirteen modules. The NumPy checks illustrate the estimates on finite examples. The tent-map comparison uses exact rational arithmetic.
