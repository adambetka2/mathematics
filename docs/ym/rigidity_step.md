# Sustained rigidity at equal time steps

[Lean entry point](../../ym/lean/MassGap/RigidityStep.lean) · [Theorem statements](../../ym/lean/MassGap/RigidityStep/StatementAudit.lean) · [Axiom check](../../ym/lean/MassGap/RigidityStep/Audit.lean)

**Proved for the finite Wilson integrals.** Fix the 4D SU(2) slab from [ThermalScale](../quantum/thermal_scale.md), with half-slab kernel $H$, block $K=H^*H$ and length $t=2(r+1)$ links. Write $Kw=Lw$ with $w>0$ and $\int w=1$. For every continuous real boundary amplitude $u$ orthogonal to $w$ in product Haar measure, set $s_j=\|(K/L)^j u\|_2^2$. The inverse squared response is $1/s_j$ when positive. This definition concerns transfer response. It gives no lower bound for the regularized gradient gain.

[sustained.lean](../../ym/lean/MassGap/RigidityStep/Sustained.lean) proves that $Z(2t)/Z(t)^2\ge999/1000$ implies
$$
999^{2k}s_{j+k}\le s_j \qquad(j,k\ge0).
$$
The inequality also covers zero response. On spatial side $3t$, at every resolution there exists one positive coupling with log defect $10^{-3}$, hence this estimate holds simultaneously at every step. The numerical factor depends on calibration. The positive vacuum is [constructed](../../ym/lean/MassGap/RigidityStep/Vacuum.lean) by normalized iteration. The bound comes from [the quadratic form](../../ym/lean/MassGap/RigidityStep/Operator.lean) and [the invariant orthogonal complement](../../ym/lean/MassGap/RigidityStep/Decay.lean).

**Extension at the same coupling.** [WilsonData](../../ym/lean/MassGap/RigidityStep/Wilson.lean) lists the finite identities that are needed, namely reversal and composition of the Haar slabs and rectangular log partition functions with axis symmetry. They are proved, in [su2.lean](../../ym/lean/MassGap/Torus/SU2.lean) as a case of the [theorems for every compact group](boxes.md) and independently in [wilson_data.lean](../../ym/lean/MassGap/RigidityStep/WilsonData.lean).

With those identities, [Excess](../../ym/lean/MassGap/RigidityStep/Excess.lean) proves the normalized excess at twice the time is at most its square. [Boxes](../../ym/lean/MassGap/RigidityStep/Boxes.lean) applies the team's thermal comparison. [Uniform](../../ym/lean/MassGap/RigidityStep/Uniform.lean) descends to the original step by Cauchy–Schwarz. On every even side at least $3t$ the resulting bound is $(125/98)^{2k}s_{j+k}\le s_j$, assuming defect at most $10^{-3}$ in the starting box. No excited eigenbasis is required.

**Physical interpretation.** [Continuum](../../ym/lean/MassGap/RigidityStep/Continuum.lean) derives the team's spectral target with $\Delta=\log(125/98)/\tau$ assuming a supplied continuum theory and a sequence of the indicated cutoffs with $a\to0$, spatial size tending to infinity, $at\to\tau>0$ and matching centered field-word correlations at each fixed $2\tau,4\tau,\ldots$. The estimate uses the first positive separation as its prefactor. The construction of this physical sequence and matching is outstanding. The proof does not identify a general gauge group with SU(2). Group identification belongs to that construction.

For the next proof step, test the single thermal defect along the independently normalized sequence used to construct the field words. Repeated time decay then follows without an additional dynamical assumption.
