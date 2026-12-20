# Continuum GTG labels and six routes to a sharp mass

[Quantum rigidity](../quantum-rigidity.md) · [Classical labels](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_labels.lean) · [Conditional routes](../../../ym/lean/ym_mass_gap/quantum_rigidity/continuum_gtg_master.lean) · [Target](../../../ym/lean/ym_mass_gap/shared/target.lean)

## What is constructed

A [`g.Label`](../../../ym/lean/ym_mass_gap/continuum_target/labels.lean) is a gauge-invariant differential polynomial on curvature jets. For every compact simple presentation `g : Gauge`, `gauge_ad_one`, `gauge_ad_inv` and `gauge_ad_bracket` derive the identity

$$
\operatorname{Ad}_u[v,w]=[\operatorname{Ad}_u v,\operatorname{Ad}_u w]
$$

from the action, conjugation and tangent laws. Invariance of the metric then gives two classical labels in [`gtg_labels.lean`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_labels.lean).

| Label | Value on a smooth connection | Engineering dimension |
|---|---|---|
| `gtgCubicBianchiLabel` | $\langle[F_{ij},F_{kl}],F_{mn}\rangle$ | 6 |
| `gtgCommutatorLabel` | $\|[F_{ij},F_{kl}]\|^2\ge0$ | 8 |

Choose $[v,w]\ne0$ and take $A_0=0$, $A_1=x_0v$, $A_2=x_0[v,w]$, $A_3=x_2w$. At the origin, $F_{01}=v$, $F_{23}=w$ and $F_{02}=[v,w]$. For these components both values are $\|[v,w]\|^2>0$ (`gtg_labels_nontrivial_on_smooth_connection`). For `u1Alg` both polynomials vanish identically.

`gtg_labels_in_canonical_reference` applies `R.span` to express each label on smooth jets as a linear combination of reference outputs through its dimension. A supplied `Theory R` can smear the labels. Nonzero classical values alone give no nonzero centered quantum state, density of its translates, or convergence from a lattice commutator.

## What the faithful $SU(2)$ theorem requires

[`su2Fund_sized`](../../../ym/lean/ym_mass_gap/master_assembly/su2_faithful_calibration.lean) supplies `Torus.Sized` for the fundamental action $1-\operatorname{Tr}(U)/2$. The remaining analytic input uses a **pair** of boxes. Choose $\sigma\le1$, a positive radius factor $r(B)$ and a pressure bound $P_{\max}(B)$. For every $B,k$, every $0\le b\le B$ with $1/2000<P_k(b)\le3/2000$, and every $|z-b|\le r(B)/(k+1)^\sigma$, supply a [`PairedTorusContourShield`](../../../ym/lean/ym_mass_gap/quantum_rigidity/multiscale_complex_riccati_bridge.lean).

The certificate represents both partition functions by tilted integrals with the stated integrability. It requires positive large-box mass $M_{3L}$, shifted second phase moment at most $M_{3L}$ and $M_L^{81}\le e^{P_{\max}(B)}M_{3L}$. These give $Z_{3L}(z)\ne0$ and $\|Z_L(z)\|^{81}\le 2e^{P_{\max}(B)}\|Z_{3L}(z)\|$. The [single-box bound](complex-flow-shield.md) can fail when both amplitudes are small.

Under the paired hypothesis, `su2_faithful_flow_shield_reached` gives a calibration with couplings tending to infinity. `su2_faithful_flow_shield_mass_gap` gives $m\ge\log(125/98)/\tau$ **for each theory and cutoff satisfying `Torus.Match`**. This implication does not provide a matching theory.

## Which hypotheses yield the full target?

For fixed `g` and `R`, [`QuantumRigidityRoute.solves_group`](../../../ym/lean/ym_mass_gap/quantum_rigidity/continuum_gtg_master.lean) takes one of the following six inputs and returns a theory with a unique sharp positive mass. Every row except the OS construction starts with `Q : Theory R`.

| Route | Additional data |
|---|---|
| A. [Reciprocal rigidity](reciprocal-rigidity.md) | A `GeneralFamily` with dense span and **common** $\delta>0$. Each nonzero centered detector may use its own $T,I$ with $T$ above cutoff, $I\ge0$, $\int_T^u\Phi\le I$ for every $u\ge T$, and $\delta\le(1/M(T)+I)^{-1}$. |
| B. [Vacuum balance](gtg-convexity-bridge.md) | A vacuum family, $\delta>0$ and `F.Survives δ`. At positive $\delta$ this is [equivalent to a sector gap](../../../ym/lean/ym_mass_gap/final.lean). A GTG proof would have to derive survival. |
| C. [Complex response](complex-flow-shield.md) | A sized action and the paired disc estimate above, with continuum matching. |
| D. [Real response](unified-flow-rigidity.md) | A sized action and an upper bound $C(B)(k+1)$ on the corridor energy difference between the two boxes, with continuum matching. A common bulk term cancels algebraically. |
| E. [Osterwalder–Schrader input](../../../ym/lean/ym_mass_gap/continuum_bridge/os_input.lean) | An `OSContinuumInput g` whose reference equals `R`, a positive $\Delta$ and `HamiltonianSpecGap Δ`. |
| F. [Polymer completion](../../../ym/lean/ym_mass_gap/multiscale_polymer/clay_blocking_bridge.lean) | A `MultiscalePolymerCompletion Q` through blocked paths, a direct box, a refinement or a Cauchy ladder, including matching. |

In C and D the matching premise quantifies over **every** diverging calibration of the action. It must supply a scale $\ell>0$, sizes $n_k\ge3\,\mathrm{rung}(k)$ and parameters $s,\tau$ with `Torus.Match` on the prescribed tests. The single $SU(2)$ implication above and these constructors have different quantifiers.

For prescribed reference tables, `quantum_rigidity_master_problem` and `quantum_rigidity_master_allGroups` assume a route witness for **each** gauge presentation. The $SU(2)$ example discharges `Nonempty Gauge` only. Constructing those witnesses and establishing the infrared estimates remain open.
