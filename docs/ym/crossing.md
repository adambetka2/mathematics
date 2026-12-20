# Can a vacuum cancellation make mass?

16 December 2026 · [Quantum response](response.md) · [Lean module](../../ym/lean/ym_mass_gap/crossing.lean) · [Verification targets](../../checks/targets.tsv)

Take a smooth, strictly positive, nonconstant vacuum wavefunction $\psi$ on a compact connected configuration manifold without boundary. Assume invariance under a compact group acting by isometries. Write $\ell=\log\psi$ and $T=-2\nabla^2\ell$ with one index raised. Our question concerns the signed contribution of $T$ in the second energy moment. Three meanings of zero matter here.

| Test | Result at a fixed regulator |
| --- | --- |
| Does $T$ annihilate a nonzero vector at a configuration? | Yes for any nonconstant smooth vacuum. A tilted maximum gives a whole interval of eigenvalues. |
| Can a nontrivial, gauge-invariant deformation have exactly zero integrated vacuum contribution? | Yes. These deformations are dense in the centered physical $L^2$ space. They can satisfy any finite set of homogeneous linear tests. |
| Can the same deformation keep returning to zero as high energies are removed? | Only if the bottom of its excited energy spectrum is at least the geometric threshold. On the specified cubic $SU(2)$ lattice the threshold is $8\kappa/9$. |

**A consequence for our original experiment.** Let $Z$ be the set of smooth centered unit states with exact cancellation and $\Delta$ the Hamiltonian gap in this sector. At each fixed $h>0$ the [prediction test restricted to $Z$](crossing/global.md#the-original-quantum-test-on-exact-zeros-alone) gives the full answer,

$$
\inf_{x\in Z}\langle x,\tanh(hH)x\rangle=\tanh(h\Delta).
$$

This equality characterizes the gap even if its value is unknown. A single cancellation still says little about the energy of the state that produced it.

**The physical distinction is persistence.** A tiny amount of high energy can change a second moment decisively. At a single cancellation the filtered mean energy $M(t)$ satisfies

$$
-\frac{dM}{dt}=\operatorname{Var}_t(H)\ \ge\ M(t)\big(8\kappa/9-M(t)\big)
$$

on the cubic lattice. A low-energy cancellation therefore forces spectral spread. The time $t$ is Euclidean filtering time. There is no claim of energy dissipation in real time.

1. [From a point to the whole state space](crossing/global.md) gives the tilted maximum, localized gauge-invariant functions, exact cancellation with finite constraints, and the difference between state norm and energy norm.
2. [The Wilson lattice and the dynamics](crossing/wilson.md) gives the interval independent of box size, the cost of making a cancellation, the recurrence theorem, and the obstruction at continuum refinement.
3. [An explicit interacting counterexample](crossing/rotor.md) gives strictly positive analytic vacua, invariant functions with exact cancellation and arbitrarily small mean energy across the family, and [numerical checks](../../ym/data/crossing/rotor.txt).

**What failed.** A zero of the signed vacuum contribution cannot by itself explain a Yang–Mills gap. These zeros occur abundantly even in an example with no uniform gap. Recurrence constrains a detector edge, but under the [refinement assumptions](response/four-dimensions.md) the bare signed contribution is forced strongly negative at every fixed physical separation with positive mean energy. A physical continuum claim would require a bound on the finite remainder after that cancellation.

[Lean statements](../../ym/lean/ym_mass_gap/crossing/statement_audit.lean) verify specific implications. The geometric realization, smooth localization, application of the spectral theorem, and identification with the lattice Hamiltonian are given as mathematical arguments here. No continuum construction, positive continuum lower bound or priority claim is asserted.
