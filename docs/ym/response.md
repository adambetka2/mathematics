# Quantum flexibility and rigidity

16 December 2026 · [Starting hypothesis](rigidity.md) · [Earlier bridge](feedback.md) · [Continuum vacuum argument](vacuum.md) · [Lean module](../../ym/lean/ym_mass_gap/response.lean) · [Verification targets](../../checks/targets.tsv)

> Perhaps there is no particular moment at which flexibility becomes rigidity. Perhaps they coexist at every infinitesimal deformation of the vacuum.
>
> — Adam

We can give this sentence two separate mathematical tests. The first is a statement about quantum mechanics. The second asks what a particular interacting vacuum does to the energy of its excitations.

**1. [Quantum definition](response/quantum.md).** Take a centered unit vector $x$ and a Hamiltonian $H$ with zero vacuum energy. The best prediction of $x$ from a linear combination of readings at two Euclidean times $\pm h$ leaves a squared error

$$
q_h(x)=\langle x,\tanh(hH)x\rangle .
$$

The rate at which this freedom appears as the two boundaries separate equals half the curvature of energy when the state rotates away from the vacuum. This holds in gapped and gapless systems. It requires no classical random field.

**2. [Vacuum equation](response/vacuum.md).** At finite spatial cutoff, exchange two short group increments in both orders. Their sum and difference measure the bending of the reading and the intrinsic curvature of the link group. Subtracting these terms from the second energy moment isolates the contribution of the vacuum wavefunction. We find that this contribution takes **both signs** for any smooth positive nonconstant invariant vacuum on the compact connected configuration manifold. The total energy form stays nonnegative.

**3. [Trace anomaly and the four-dimensional bridge](response/four-dimensions.md).** For the same total energy-density detector, a weighted difference of three separated correlations converges to $(1-e^{-h\Gamma})^2$, where $\Gamma$ is the detector's lower energy edge. The squared trace anomaly gives a positive contribution, with a second channel for spin two. One sufficiently persistent trace signal would force a positive edge. Its long-time upper limit can never exceed $e^{-2}$ in this normalization. A lighter spin-two sector can make the signal vanish even for a gapped spectrum.

**4. [What survives refinement](response/four-dimensions.md#the-cancellation-required-by-refinement).** Under the stated convergence and Hamiltonian assumptions, the vacuum contribution in the filtered direction must become negative to cancel the growing curvature cost of the $SU(2)$ links. Its sign alone cannot distinguish the two phases. What survives that cancellation is fixed by the separated stress response.

**Status.** The [Lean results](../../ym/lean/ym_mass_gap/response/statement_audit.lean) include the abstract prediction theorem, applications to the exact two-dimensional cylinder and the existing four-dimensional strong-coupling lattice, the sign argument, derivative convergence and conditional stress bounds. Manifold calculus, the compact heat expansion and the identification of the physical stress inputs are derived or specified on paper. [Numerical controls](response/controls.md) check the equations. No continuum construction, positive Yang–Mills lower bound or priority claim is asserted.

The remaining research target is to obtain a lower estimate from the dynamics of the renormalized gauge field that survives arbitrarily late Euclidean time. The [four-dimensional existence and mass gap problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) also requires existence and nontriviality for every compact simple gauge group.
