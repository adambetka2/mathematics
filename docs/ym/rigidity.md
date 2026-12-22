# Mass gap as quantum rigidity threshold

16 December 2026

**[One-scale rotation test](rotation.md)** · The angular Ward identity replaces each marked stress by two shears. Equations (55)–(63) give a sufficient bound at one spacing for two signed arrays on the original Wilson measure. Establishing (63) on the weak-coupling trajectory remains open.

**[Working construction in four dimensions](construction.md)** · Start here for the single argument. It fixes one local momentum response and derives a conditional bound $m\ge s/2$ for the whole local vacuum sector. [Equation (8)](construction.md#7-the-precise-input-to-derive-from-the-yangmills-action) specifies the estimate to derive from the gauge field. The notes below record the motivation and tests.

**[The periodic Wilson test](shear.md)** · Equations (9)–(11) reduce a sufficient estimate to a signed sixteen-point function and two partition functions. The reflection argument covers every state in a chosen vacuum phase. The missing step is the numerical suppression along refinement, where the strong-coupling estimate no longer applies.

**[The single-row refinement](row.md)** · Equations (23)–(38) isolate the competition in one normalized Wilson ensemble. [The wall calculation](walls.md) integrates out a fraction of links tending to one at weak coupling. [Equation (52)](walls.md#7-a-surviving-response-can-be-read-on-every-translated-grid) explains why shifting the walls cannot by itself rule out a surviving shear response. The long-distance bound for this response remains open.

**Hypothesis.** Mass is the energetic cost of losing geometric flexibility through quantum self-interaction.

The field shapes the geometry in which it propagates. That geometry, in turn, restricts which configurations the field can explore at low energy. Every fluctuation participates in shaping the geometry that constrains it.

The central conjecture is that the geometry of propagation and the geometry of possible field configurations are two descriptions of this same feedback. Can we derive both from the Yang–Mills field itself and show that they assign the same energy cost to a physical deformation?

**Why a gap might survive.** A massless excitation can lower its energy toward zero by spreading out. If the field reshapes its own geometry as it spreads, the resulting loss of flexibility may keep part of that energy cost irreducible. The mass gap would be the lowest such cost above the vacuum.

**Decisive test.** Can we find a sequence of normalized, gauge-invariant states orthogonal to the vacuum whose energies approach the vacuum energy? To explain a gap, the feedback must enforce a common positive lower bound on excitation energies in physical units as the volume grows and the lattice spacing goes to zero.

[Infinitesimal bending at the vacuum](../quantum/vacuum_jet.md) derives a test for this hypothesis. Keep the distance from the vacuum fixed and rotate the direction of the disturbance. A positive gap bounds how fast the fractional loss over a fixed Euclidean time can change. Whether Yang–Mills self-interaction enforces this bound in the continuum remains open.

### Can the vacuum itself tell us how much an excitation costs?

Apply a static source $-tV$ with zero vacuum mean. Let $D_V(t)$ be the energy released as the vacuum readjusts. For a family whose vectors $V\Omega$ are dense in the excitation space, the [variational theorem](../../quantum/lean/Gromov/Quantum/Interactions/Static.lean) gives

$$
\frac1\Delta=\sup_{V:\,\langle V^2\rangle>0}
\limsup_{t\downarrow0}\frac{D_V(t)}{t^2\langle V^2\rangle}.
$$

A finite uniform response means a positive gap. An arbitrarily soft direction permits unbounded normalized response. [The derivation](../quantum/interactions.md) also gives the penalty for missing a direction. The [two-loop calculation](../quantum/vacuum_strip.md) detects an interaction after the intervening means are fixed, but detecting one interaction gives no uniform bound on the others. The continuum task is to derive that bound from the dynamics in physical units.

The [thermal refinement argument](../quantum/thermal_response.md) expresses the separated response of the four-dimensional Wilson action in terms of neighboring loop orientations. Its scale comparison gives a conditional bound in physical units. The weak-coupling estimate for the spatially summed correlations remains open.

### Can a disturbance escape by spreading out?

For the cheapest excitation of energy $m(L)$ above the vacuum in a periodic cube, let $\mathcal A(L)$ be its spatially integrated trace of the stress tensor with the vacuum expectation subtracted. The [dilation identity](../quantum/anomaly.md) gives

$$
\frac{dm}{d\log L}=\mathcal A-m .
$$

The trace measures how much of the energy lost to spreading the field recovers. At $\mathcal A=m$ the angular rigidity is stationary under dilation. A lasting gap requires control over the accumulated loss as the box grows. Even $\mathcal A/m\to1$ can coexist with an energy that slowly falls to zero.

The [fixed-spacing calculation](../quantum/anomaly_bound.md) refines the hypothesis. A loop can stiffen in isolation while the field finds a softer collective deformation. On even periodic spatial lattices the interacting $SU(2)$ gap stays uniformly positive over an explicit strong-coupling interval, starting from the electric gap. The open question is whether the growth of the vacuum deformation remains controlled in physical units as the spatial cutoff is removed.

### What could limit the total softening?

An excitation can save energy by choosing a longer wavelength or by rearranging the surrounding field. In the [strong-coupling derivation](../quantum/softening.md), connected interactions too small to sense the periodic box contribute identically as it grows. The center parity rule forces a process spanning the box to cross each cut in that direction at least twice. The sum of further energy drops is finite, including the effect of changes in the cheapest momentum.

The continuum hypothesis now has a quantitative test. At one physical size, bound the excitation cost below by $E_*>0$. Bound the total energy that further rearrangements and changes of wavelength can release by $D$. If $D<E_*$, the accumulated positive trace deficit is at most $\log[E_*/(E_*-D)]$ and at least $E_*-D$ of the excitation cost survives. Deriving that strict margin for the renormalized field remains open.

### Can the same interaction make some changes expensive and others cheap?

The [weak-coupling calculation](bending/weak_box.md) gives a proposed answer for a periodic SU(2) box. As commuting fields grow, the quantum fluctuations transverse to them are squeezed. This generates a positive cost inside the vacuum's electric-flux sector. The very same dynamics concentrate the vacuum in eight regions. Changing relative signs between them can change the flux at exponentially small cost.

The [estimate with all spatial modes](bending/growing_box.md) requires $N^{84}/\sqrt b\to0$ in the normalization $H/\kappa=-\Delta-bW$. It does not cover physical spatial refinement. [Which measurements see these levels](bending/local_visibility.md) depends on the winding paths available in their support. The [Gauss-law calculation](bending/gauss_cost.md) isolates a positive contribution valid at every coupling, together with the signed vacuum response that could cancel it. [Verification scope](bending/weak_box.md).
