# Quantum rigidity in four-dimensional Yang–Mills

[Yang–Mills](../../ym/README.md) · [What GTG detects](rigidity/gtg_scope.md) · [Definitions and constants](rigidity/measurements.md) · [Lean and experiments](rigidity/checks.md)

Can a non-Abelian vacuum cancel **all** the energy cost of a deformation? Along Euclidean cooling the mean energy $M$ decreases. For any excited spectral detector and $u\ge T$ beyond its cutoff, Lean proves

$$
\frac1{M(u)}-\frac1{M(T)}
=\int_T^u \frac{\operatorname{Var}_t(H)}{M(t)^2}\,dt.
$$

A bounded integral is equivalent to a positive lower edge **for that detector**. The open problem is to derive sufficient control from four-dimensional dynamics and construct a continuum theory with the prescribed [fields and normalization](final.md).

## Three ways into the argument

1. **Rigidity and flexibility.** Start with the [reciprocal identity and stress response](rigidity/reciprocal_rigidity.md). [Individual budgets](../../ym/lean/MassGap/QuantumRigidity/IndividualBudgets.lean) let the times and bounds vary by probe when the successful states form a nonmeagre set. For a countable total list, the [halving test](derived.md) uses two weighted sums with the same finite prefix.
2. **Gauge tensor geometry (GTG).** [Two plaquettes](rigidity/su_n_geometry.md) can lower energy by changing their relative orientation. [Closing a surface](rigidity/bianchi_frustration.md) constrains those changes. Follow the [cyclic tensors](rigidity/gauge_tensor_geometry.md) to the [quartic commutator and flow](rigidity/gtg_rigidity_flexibility.md), then the [vacuum convexity estimate](rigidity/gtg_convexity_bridge.md). The missing step is a lower bound on the signed energy left after cancellation.
3. **Crossover.** [Bare Wilson dynamics](rigidity/bare_dynamics.md) gives decay in a strong-coupling interval, upgraded on the literal 4D $SU(2)$ lattice to $0<\beta<1/9$ (TV), $0<\beta<2/(9\sqrt{3})$ (chordal-$W_1$), $0<\beta<\sqrt{3}/9$ (Barta–Darboux), and $0<\beta<\sqrt{3}/(5+\sqrt{10})\approx 0.2122$ with uniform $O(1)$ Polyakov prefactor alongside [concrete weak-coupling coercivity, zero-Bessel Riccati character contraction, Heine–Borel crossover reduction](rigidity/gtg_crossover.md), and [literal 4D block-tree gauge, small-field remainders, Combes–Thomas decay, and 4D O'Neill–GTG curvature](rigidity/hard_estimates.md). The [crossover argument](rigidity/crossover.md) separates finite estimates, scale-by-scale assumptions and continuum transfer. The [abstract crossover equivalence](crossover.md) explains why specifying the actual regulator matters.

## Which estimate would suffice?

| Starting point | Quantity to control |
|---|---|
| [Signed four-slice response](rigidity/signed_response.md) | Match renormalized [ratios](rigidity/minimal_continuum_bridge.md) and bound the accumulated loss. The matching condition alone admits a gapless example. |
| [Paired center flux](rigidity/thermal_flux_unification.md) | Prove a small thermal defect and compare the excited trace with the same continuum detector. [Twists](rigidity/bianchi_twist.md) and [shifted boundaries](rigidity/dobrushin_paramagnetic_shift.md) test related finite-volume quantities. |
| [Coupling flow](rigidity/coupling_flow.md) | Control the difference of two box responses by [real flow](rigidity/unified_flow_rigidity.md) or by [paired complex contours](rigidity/complex_flow.md), then match the calibrated cutoffs to the continuum. |

The [classical GTG labels](../../ym/lean/MassGap/QuantumRigidity/GTGLabels.lean) are defined for every gauge presentation. The [six continuum routes](rigidity/continuum_gtg.md) give the quantifiers for `Final.Problem`. The [Wightman interface](rigidity/stripped_openai_continuum.md) has its own spectral and matching hypotheses. Neither endpoint supplies an unconditional Yang–Mills mass gap.
