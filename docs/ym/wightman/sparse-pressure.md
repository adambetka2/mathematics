# A gap from sparse triples and phase averages

[Lean proof](../../../ym/lean/ym_mass_gap/sparse_pressure.lean) · [Statement checks](../../../ym/lean/ym_mass_gap/sparse_pressure/statement_audit.lean) · [Pressure normalization](thermal-calibration.md) · [Continuum comparison](calibration-to-spectrum.md)

Run `./verify.sh ym-sparse-pressure`. The two transfer theorems are conditional. They separate the Wilson pressure estimate from the matching of field insertions.

## What must be measured

Use the table of log partition functions in two-link units. At mesh denominator $D_k$ and physical period $R_p$ use the same bare coupling on both auxiliary boxes. For a fixed integer $A>0$, set $t=AD_k$, $\tau=2A$ and $q=96/1900$. The hypothesis is

$$
t\ge 2000,\qquad P_t=81\log Z_{2t}-\log Z_{6t}\le 0.00151
$$

for arbitrarily large $p$, with arbitrarily large $k$ at each such $p$. The stronger lower-limit condition in [thermal calibration](thermal-calibration.md) provides slack. A single diagonal sequence does not give these quantifiers.

For each vector in a cyclic generating set, match three consecutive positive-time samples starting at arbitrarily late indices. The start can depend on the vector. The [periodic triple](../../../ym/lean/ym_mass_gap/opposite/periodic.lean) requires common nonnegative excited weights and a common constant within the triple. Its reflected second-moment bound may depend on the vector and the triple. At fixed accuracy and required period length, matching must hold eventually in the period and then eventually in the mesh. The formal hypothesis allows abstract witnesses. An application must derive them for the actual insertions.

Under these assumptions the spectral projection vanishes on $(0,\log(1900/96)/(2A))$. This gives a lower bound. It does not locate a particle pole.

## Why sparse triples suffice

For a finite positive measure on nonnegative energies write $x=e^{-\tau E}$, $C_j=\int x^j\,d\mu$, $D_j=C_j-C_{j+1}$ and $F_j=D_{j+2}-qD_{j+1}$. The vacuum constant disappears. The pressure estimate bounds each excited block ratio by $q$ and suppresses the full excited periodic trace as the period grows. Removing the periodic boundary and passing to the matched triple gives $F_j\le0$ at the tested starts. The key identity is

$$
F_{j+1}-qF_j=\int x^{j+1}(1-x)(x-q)^2\,d\mu\ge0 .
$$

One violation persists forever. Consequently the sparse tests imply every test. Then $D_{j+1}\le q^jD_1$, which excludes any positive weight on a compact band with $q<x<1$.

## Why phase uniqueness can be omitted

The phase version asks for matching to an averaged measure. Its positive-time drops must be the averages of continuous phase drops with full-support phase law $\nu$. Each phase must have a finite positive spectral measure on nonnegative energies. The selected measure must be the actual diagonal measure of the vector.

For any phase $\alpha$ the same identity and $D_j\ge0$ imply

$$
nq^n\max(F_j(\alpha),0)\le qD_{j+n+1}(\alpha).
$$

Integrate and use the averaged decay bound. After cancelling $q^n$, the integral of the positive part is at most $q\int D_{j+1}\,d\nu/n$ for every $n>0$. It vanishes. Continuity and full support imply $F_j(\alpha)\le0$ everywhere, even at a phase of zero individual probability. This proves exclusion without proving uniqueness.

## The next dynamical test

For a sequence of calibrated boxes with $s\ge3t$ and $3\mid s$, [the fixed-coupling reserve](../../../ym/lean/ym_mass_gap/quantum_rigidity/stripped_continuum_core.lean) gives $P_s(b)\le0.00050$. Hence a sufficient step to the next coupling $b'$ is

$$
P_s(b')-P_s(b)\le0.00101 .
$$

In particular, one can try to bound the signed integral of the large-box mean energy minus 81 times the small-box mean energy over just this coupling increment. This induction needs an initial passing box and control along the actual trajectories. It is stronger than the recurrent endpoint test. An unsuccessful step does not disprove the gap.

The newer [eigenvalue comparison](../../../ym/lean/ym_mass_gap/quantum_rigidity/nonabelian_bianchi_twist_rg.lean) provides another diagnostic. Its step enlarges $t$ by nine and allows energies to fall by at most a factor of three on the comparison box. In a toy mode with $E'=E/9$ and $E>0$, physical $tE$ is preserved but $e^{-3E'}>e^{-E}$ violates the step hypothesis. This tests the strength of the proposed sufficient condition. It makes no claim that the Wilson spectrum follows that toy law.
