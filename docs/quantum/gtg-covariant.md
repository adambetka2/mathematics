# GTG with gauge symmetry and chaotic flows

[Lean entry point](../../quantum/lean/gromov/quantum/gtg/covariant.lean) · [Theorem audit](../../quantum/lean/gromov/quantum/gtg/covariant/audit.lean) · [Evolution layer](gtg-evolution.md) · [Numerical checks](../../quantum/experiments/gtg_covariant.py) · [Output](../../quantum/data/gtg-covariant.txt)

We keep the balance $E'=gE-D$ from the evolution layer and ask what a non-Abelian symmetry changes. The connection drops out of every invariant energy. Any decay must then come from the coverage $D\ge kE$, and a gauge field supplies coverage only through directions that fail to commute.

**The continuum mass gap is not addressed here.** The transfer estimate below holds at a fixed cutoff and its rate degrades with volume and with the temporal coupling.

## Yang–Mills gradient flow for constant potentials

[Lean](../../quantum/lean/gromov/quantum/gtg/covariant/gauge.lean)

Let $A_i\in\mathfrak g$ be constant in space, for any finite-dimensional Lie algebra with an invariant inner product. The repository's curvature reduces to $F_{ij}=[A_i,A_j]$ and the gradient flow to $A_i'=\sum_j[A_j,[A_j,A_i]]$. Set $M=\tfrac12\sum_i|A_i|^2$ and $V=\tfrac14\sum_{ij}|F_{ij}|^2$. Lean proves

$$
M'=-4V,\qquad V'=-\sum_i\Big|\sum_j[A_j,[A_j,A_i]]\Big|^2,\qquad M(t)+4tV(t)\le M(0).
$$

The last bound gives $V(t)\le M(0)/4t$ for every trajectory and every such algebra.

Two results show that this cannot be improved to a uniform exponential rate.

* Commuting potentials are stationary at any size, with $V=0$.
* For $\mathfrak{su}(2)$ the potentials $A_i=(1+4t)^{-1/2}e_i$ solve the flow exactly with $V=\tfrac32(1+4t)^{-2}$. No pair of components commutes, so the slow rate is not caused by a flat direction. For every $C$ and $\gamma>0$ some later time has $V(t)>Ce^{-\gamma t}V(0)$.

Physically this is expected. The classical equations have no scale. A gap would have to come from the quantum theory.

## A nonlinear gauge-covariant PDE

[Lean](../../quantum/lean/gromov/quantum/gtg/covariant/matter.lean)

Let $u(t,x)$ be an adjoint field on a circle and $D_x=\partial_x+[A,\cdot]$, where $A(t,x)$ is a given background. For

$$
\partial_t u+[A_0,u]=\nu D_x^2u+\rho u-\kappa|u|^2u
$$

Lean proves

$$
\frac{d}{dt}\int|u|^2=2\rho\int|u|^2-2\nu\int|D_xu|^2-2\kappa\int|u|^4 .
$$

Neither $A$ nor $A_0$ appears explicitly. The boundary condition only asks that $\langle u,D_xu\rangle$ agree at the endpoints, which admits fields glued by a color rotation. Coverage $k\int|u|^2\le\int(2\nu|D_xu|^2+2\kappa|u|^4)$ gives the rate $2\rho-k$.

Coverage is a real hypothesis. If $u$ is constant and parallel to a constant $A$, then $D_xu=0$ and the energy never changes, however large $A$ is. Three orthogonal directions do cover: $\sum_i|[re_i,c]|^2=2r^2|c|^2$ for every color $c$.

The background is prescribed. We do not solve for $A$ together with $u$, and the theorem assumes a classical solution.

## Transfer on a compact gauge group

[General group](../../quantum/lean/gromov/quantum/gtg/covariant/haar.lean) · [SU(2) Wilson action](../../quantum/lean/gromov/quantum/gtg/wilson.lean) · [SU(2) audit](../../quantum/lean/gromov/quantum/gtg/wilson/audit.lean)

This replaces the finite-valued scalar slices of the evolution layer by group-valued links. Let $G$ be a second countable topological group with a Borel probability $\nu$, and let a slice assign an element of $G$ to each of $N$ links. In temporal gauge one time layer has the kernel

$$
K(U,W)=d(U)\,e^{-\beta\sum_l s(U_lW_l^{-1})}\,d(W),\qquad 0\le s\le S .
$$

The positive weight $d$ carries the spatial action. For a positive bounded terminal weight $h$ and $a\le f\le b$, the readings $K^n(fh)/K^nh$ differ between any two initial slices by at most

$$
\big(1-e^{-\beta SN}\big)^n(b-a).
$$

* The rate does not involve $d$, so it holds at every magnetic coupling.
* If $s$ is a class function, the temporal factor is invariant under gauge transformations of both slices. A measure-preserving symmetry of the kernel and the weight commutes with transfer.
* **The rate tends to one as $N\to\infty$ or $\beta\to\infty$.** The second limit is the one needed for the continuum. This is loss of boundary influence at fixed cutoff and not a mass gap.
* Part of the volume dependence comes from asking for all bounded observables at once. The [no-go theorem](gtg-fields.md#why-a-global-bound-cannot-be-uniform-in-volume) shows that no such global bound survives large volume even for finite-valued sites that never interact. A uniform statement has to follow local influence.
* The argument uses compactness through the bound $S$. It does not use non-commutativity, so it cannot by itself separate $SU(2)$ from $U(1)$.

### The SU(2) Wilson action in four dimensions

The [concrete module](../../quantum/lean/gromov/quantum/gtg/wilson.lean) uses the repository's $SU(2)$ and its Haar measure. A slice assigns an element to each of the $3(L+1)^3$ links of a periodic spatial three-torus. With $c(g)=1-\tfrac12\operatorname{Tr}g$ the spatial weight is $\exp(-\tfrac{\gamma}{2}\sum_P c(U_P))$ over spatial plaquettes $P$, and the temporal factor uses $c(U_lW_l^{-1})$. Lean proves:

* a spatial plaquette transforms by conjugation, so the weight is gauge invariant,
* one time step commutes with every time-independent gauge transformation, hence gauge invariant readings stay gauge invariant,
* for $\beta\ge0$ and every real $\gamma$, the oscillation bound holds with

$$
\big(1-e^{-6\beta(L+1)^3}\big)^n(b-a).
$$

**Identification with the repository's action.** Place slices $V_0,\dots,V_{T-1}$ at successive times, set every temporal link to one and call the result $\hat V$. For every real $\beta$ [Lean proves](../../quantum/lean/gromov/quantum/gtg/wilson/action.lean)

$$
e^{S_W(\beta,\hat V)}=e^{6\beta(L+1)^3T}\prod_{t}K(V_t,V_{t+1}),\qquad\gamma=\beta,
$$

with periodic time and $S_W$ the four-dimensional [Wilson action](../../ym/lean/ym_mass_gap/lattice/wilson4_d.lean). The constant cancels in normalized readings. This compares weights on temporal-gauge configurations. We do not prove here that integrating over the temporal links of the full periodic lattice reduces to this form.

### How sharp is it?

In a test on two $SU(2)$ links with a commutator plaquette at $\beta=0.25$, the six-step bound is $0.127$ and the measured value is between $1.9\cdot10^{-7}$ and $5.7\cdot10^{-6}$ over three magnetic couplings. The test uses 1200 random slices as its measure. The bound is far from sharp.

## Chaotic flows and invariant measures

[Lorenz flow](../../quantum/lean/gromov/quantum/gtg/covariant/lorenz.lean) · [Tent map](../../quantum/lean/gromov/quantum/gtg/covariant/mixing.lean)

**Lorenz.** For $x'=\sigma(y-x)$, $y'=x(\rho-z)-y$, $z'=xy-bz$ the quadratic terms cancel from three energies.

* Two copies of the $(y,z)$ equations driven by one signal $x$ satisfy $E(s)\le e^{-2\min(1,b)(s-r)}E(r)$ for the squared error.
* With $c=\rho+\sigma$ and $0<k\le\min(2\sigma,2,b)$, the squared distance to $(0,0,c)$ is at most $bc^2/k$ plus an exponentially decaying term.
* Orbit averages obey $\int(x^2-bz)=[z-x^2/2\sigma]$ over any window. Also $b(\rho-1)\int(z-(\rho-1))$ is bounded by a number depending only on the starting point. For $\rho>1$ and $b>0$ the long-time mean of $z$ is therefore at most $\rho-1$, its value at the two nonzero equilibria.

We do not claim chaos for the Lorenz flow. The existence of some invariant probability would be trivial, since the origin is an equilibrium. The average laws hold on every orbit.

**Tent map.** Length on $[0,1]$ is invariant. If $f$ is continuous with Lipschitz constant $K$ and $g$ is continuous with $|g|\le M$, then

$$
\Big|\int_0^1 f\,(g\circ F^n)-\int_0^1 f\int_0^1 g\Big|\le KM\,2^{-n}.
$$

Nearby orbits separate at rate two while smooth averages forget at rate one half.

## What remains

| Direction | State after this layer |
|---|---|
| Gauge-covariant PDE | Energy laws proved for a prescribed background and for constant potentials. The coupled spatial flow and existence are open. |
| Chaotic flows | Synchronization, absorption and average laws proved for Lorenz. A nontrivial invariant measure and its mixing are open. |
| Non-Abelian vacuum | Fixed-cutoff loss of boundary influence proved. A rate uniform in volume and cutoff is open. |

## Reproduction

    ./verify.sh gtg-covariant
    ./verify.sh gtg-wilson
    ./verify.sh gtg-wilson-action
    uv run python quantum/experiments/gtg_covariant.py
