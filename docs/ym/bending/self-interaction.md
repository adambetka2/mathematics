# Can a gauge field make its own rigidity?

16 December 2026 · [Adam's hypothesis](../rigidity.md) · [Quantum framework](../../../quantum/readme.md) · [Earlier stress calculation](quantum-rigidity.md)

**What survived the tests?** The gauge field can make a classically free direction costly through quantum fluctuations. In the full spatial lattice model, the vacuum determines how expensive it is to move along a measured direction and how much unobserved motions can reduce that cost. We found an example where these effects have opposite signs. The analysis is on paper. It has not been formally verified or externally reviewed.

## One equation connecting the two geometries

Let $\Psi$ be the true interacting vacuum of the continuous-time lattice Hamiltonian $H=\kappa(-\Delta-bW)$ and $W$ the sum of SU(2) plaquette half-traces, one per face. Here $\kappa$ sets the energy unit. For a normalized excitation $y_t$ obtained by evolving a fixed centered source for Euclidean time $t/2$ and normalizing, set $u_t=y_t/\Psi$. Write $d\rho=\Psi^2dU$, with $dU$ product Haar. Then

$$
\boxed{\displaystyle
\underbrace{-\partial_t\log\langle v,e^{-t(H-E_0)}v\rangle}_{\text{energy from propagation}}
=\underbrace{\kappa\int|\nabla u_t|^2\,d\rho}_{\text{energy from a deformation of the vacuum}} .}
$$

The energy cost in configuration space and the decay rate in Euclidean time are exactly equal. The geometry on the right includes the probability weight created by the field itself. The calculation does not identify this weighted space with a dynamical embedding of spacetime. The spatial lattice is held fixed.

For a measured plaquette angle $\theta$, let $n=\nabla\theta$ of unit length. The change in the conditional mean of a fluctuation is

$$
\frac{d}{d\theta}\mathbb E_\theta u
=\mathbb E_\theta[\partial_n u]
 +2\operatorname{Cov}_\theta(u,\partial_n\log\Psi).
$$

The second term is the response of the degrees of freedom left unspecified by that measurement. It gives a place in the equations for feedback from the rest of the field. [Derivation and estimates](vacuum-geometry.md).

## The unexpected sign

For small $b$, which is strong bare coupling in these conventions, we obtain the following costs in units of $\kappa$. Each result is at fixed spatial spacing.

| Allowed deformation | Cost above the vacuum |
|---|---:|
| Multiply the vacuum by a function of one plaquette alone | $3+7b^2/60+O(\lvert b\rvert^3)$ |
| Include the optimal first correction on neighboring plaquettes for one initial face | $3-11b^2/420+O(\lvert b\rvert^3)$ |
| Allow the collective excitation with lowest energy | $3-71b^2/420+O(\lvert b\rvert^4)$ |

The first response gets stiffer. The lowest collective motion gets softer. Neighboring adjustments release $b^2/7$ and coherence across faces releases another $b^2/7$. The gap is already present at $b=0$ from compact electric dynamics and the Gauss constraint. Interpreting the magnetic correction alone as the origin of the gap here would therefore be wrong.

The [finite calculation](plaquette-motion.md) gives the coefficients, including the match to prior work. The [uniform argument](uniform-band.md) is the main paper result to scrutinize. It controls the number of possible low-energy directions through Gauss law and constructs local corrections whose errors stay bounded for arbitrary normalized superpositions as the volume grows. Its small-$b$ remainder has no explicit numerical radius.

## Three checks at different scales

1. **Allow an exact classical escape route.** For three spatially homogeneous SU(2) matrices, the commutator vanishes on an unbounded family. The field narrows two transverse quantum directions. Completing squares and bounding the first two levels gives $\Delta>0.2535|g|^{2/3}/L$ on the unwrapped constant-mode model of a box of side $L$. The exact model gap scales as $1/L$ at fixed $g$. [Calculation](matrix-valley.md).
2. **Restore spatial fluctuations and increase the volume.** For the continuous-time Hamiltonian on periodic cubic spatial lattices with $N\ge5$, the [curvature proof](hamiltonian.md) gives $\Delta_{\rm phys}>8\kappa/5$ for $|b|\le 3/[16(1+\sqrt{1+\sqrt7/2})^2]\approx0.02943$. The bare plaquette retains a nonzero correlation at every fixed positive time, uniformly in volume. This estimate has an explicit interval independent of the series remainder.
3. **Remove the temporal mesh.** For the parallel [Wilson kernel](../../quantum/wilson-slabs.md) with $\beta_t=1/h$ and $\beta_s=ch$, the continuous-time generator before subtracting the vacuum is $-2\Delta-cW$, up to an additive scalar. First let $h\downarrow0$ at fixed spatial size. The bounds above then allow a gapped subsequential infinite-volume vacuum with a surviving plaquette. [Time limit and order of limits](wilson-time-limit.md).

## What the other quantum criteria say here

The [vacuum rotation test](../../quantum/vacuum-jet.md) measures the angular cost of a fractional change of $q(x)=\langle x,(I-e^{-\tau(H-E_0)})x\rangle$ on the physical unit sphere orthogonal to the vacuum. At fixed finite lattice size the Hamiltonian is unbounded above even on singlets, by arbitrarily high loop characters. Thus the loss operator on this space has upper endpoint one and lower endpoint $d=1-e^{-\tau\Delta_{\rm phys}}$. The least angular cost over all directions with a nonzero derivative is

$$
\inf c(x)=\frac{\sqrt d}{1-d}.
$$

Indeed the variance of a quantity in $[d,1]$ with mean $\mu$ is at most $(\mu-d)(1-\mu)$. Minimize $\mu/[2\sqrt{(\mu-d)(1-\mu)}]$ at $\mu=2d/(1+d)$, approaching the bound by mixing the lowest level with arbitrarily high energies. The gap bound above therefore enforces a positive rotation cost independently of volume at fixed spatial spacing.

The parallel [weak-coupling plaquette result](../../quantum/plaquettes.md) uses a different, isotropic scaling. It explains how small residuals for equal-time inputs can coexist with loss of positive-time signal. The surviving fixed-spacing excitation above does not resolve that problem.

## The next question is about physical directions

On even tori a configuration with all plaquettes equal to $-I$ defeats a pointwise positive vacuum curvature bound once $b>1/2+1/(4N^3)$. Yet every smooth gauge-invariant scalar has zero gradient at that configuration. This suggests keeping the positive Hessian cost of the disturbance together with the vacuum curvature, integrated against its actual state. [Equation (9) in the curvature note](hamiltonian.md) gives the precise expression.

The missing result is a uniform lower estimate in physical units through **spatial** refinement and weak bare coupling, with a nonzero continuum observable and the required relativistic theory. The [total-stress argument](prior-art.md) could turn a bound for one properly identified continuum stress source into a sector gap. It cannot be applied automatically to a bare plaquette. These calculations leave the [four-dimensional Yang–Mills problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) open.

## What happens at weak bare coupling?

[Calculation and checks](weak-box.md) · **Proposed paper results, 16 December 2026.**

The identity at the top of this note measures how much a deformation varies where the vacuum has weight. To see the role of the interaction, compare two ways to move in a periodic SU(2) box.

* **Inside a region of concentrated vacuum weight**, the commutator potential vanishes for aligned constant color fields. Moving farther along that family makes transverse fluctuations more expensive. The zero-point energy of those fluctuations supplies a restoring force. The [full spatial calculation](weak-box.md) derives the nine-coordinate matrix Hamiltonian in the low spectrum, with the other spatial modes retained in the comparison.
* **Between eight such regions**, one can change the relative signs of the wavefunction where the vacuum has exponentially little weight. The ground-state identity then gives an exponentially small energy for changing electric flux around the box. Contractible Wilson loops preserve the vacuum's flux.

In the notation $H/\kappa=-\Delta-bW$, the proposed [growing-box estimate](growing-box.md) is
$$
\frac{N\Delta_{\rm neutral}}{\kappa b^{1/3}}
\longrightarrow \mu_1-\mu_0>0.2535,\qquad
0<\frac{N\Delta_{\rm all}}{\kappa}\le C e^{-c b^{1/4}},
\qquad N^{84}/\sqrt b\to0 .
$$
Here $\mu_1-\mu_0$ is the singlet gap of the [matrix model](matrix-valley.md). This is an extremely weak-coupling regime. The [measurement comparison](local-visibility.md) also distinguishes contractible loops whose support contains winding cycles from measurements confined to graphs without winding. The latter lose their low-energy overlap in this limit.

For larger boxes [the Gauss calculation](gauss-cost.md) isolates a cost that is independent of coupling and volume. The mixed Hessian terms contribute at least $7/18$ times the gradient energy. The interacting vacuum can cancel this contribution through its response between different links. The flux states demonstrate the cancellation. We still need a quantitative bound on the response for surviving neutral excitations under physical refinement.

## Can local excitations use the sign change?

The [local flux argument](local-flux.md) excludes the seven relative signs at every cutoff. Even neutral combinations made solely from the eight orbit distances lose all centered local overlap in a relativistic infinite-volume limit. Two further conditional tests concern the remaining spatially varying states. [Balanced signs](balanced-signs.md) reduces a possible gap proof to bounded deformations with zero translation average in each direction. [Counting momenta](sparse-spectrum.md) asks for a strict energy excess in one nonzero longitudinal momentum sector. The [checks](local-flux.md) distinguish the formal results, paper proofs and remaining assumptions.

## What forces an energy cost for a balanced shape?

The [two-plaquette argument](color-cost.md) controls every fluctuating color direction, including the derivative of a physical singlet. Parallel transport around nearby squares generally rotates about different axes. Concentrating on the exceptional alignments costs electric energy. A positive term survives at all volumes, but the full scalar identity also has a signed magnetic and vacuum contribution.

For [two packets compared along a line](color-bridge.md), the non-Abelian rotations themselves give a lower bound approaching $2\kappa$ per unshared link. This excludes an entire family of normalized balanced deformations under logarithmic tuning. The [small-cube estimate](patch-cost.md) gives a separate bound for bounded disturbances detectable in one controlled region. On a trajectory that [removes the coupling much faster](fast-tuning.md), the very same packet prescription admits bounded balanced states whose energy tends to zero. A proof for the interacting continuum must use the correct physical scale and control how spatially distributed singlets readjust. [Proof status and independent checks](color-cost.md).
