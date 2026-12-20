# What a local four-dimensional Yang–Mills theory must supply

[`Theory` and `AllGroups`](../../ym/lean/ym_mass_gap/continuum_target/target.lean) · [Sharp mass](final.md) · [Real-time reduction](derived.md) · [Pinned Wightman run](wightman.md)

The local formulation uses [Jaffe and Witten, §§3–5](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=5) as a guide. **Existence is open.** Fix the physical reference tables before choosing the fields. For each $g$, `YangMills4D (tables g)` asks for a `Theory (tables g)` and a positive finite mass threshold in that theory. `AllGroups tables` additionally requires a nonempty class of gauge presentations and quantifies over all of them.

## The theory before the gap

| Object | Mathematical content |
|---|---|
| [`Gauge` and `Gauge.Label`](../../ym/lean/ym_mass_gap/continuum_target/labels.lean) | A compact connected Hausdorff Lie group with nonabelian simple metric Lie algebra. The exponential has invertible derivative at zero and conjugation differentiates to the supplied bracket. Finite central quotients are allowed. Labels are real adjoint-invariant polynomials in $D_{i_1}\cdots D_{i_n} F_{jk}$ of bounded engineering dimension. |
| [`Sector`](../../ym/lean/ym_mass_gap/continuum_target/sector.lean) | A complete complex Hilbert space, a unit vacuum, strongly continuous unitary translations, finite forward joint laws and a strongly continuous symmetric Euclidean semigroup with the same energy laws. The zero-energy projection has range $\mathbb C\Omega$. |
| [`Fields`](../../ym/lean/ym_mass_gap/continuum_target/fields.lean#L52) | Separability, Poincaré covariance, a common dense invariant complex domain, adjoints, spacelike commutation, tempered products on all of product spacetime and a cyclic vacuum. A smeared curvature-pair field creates a nonzero centered vector. |
| [`Stress`](../../ym/lean/ym_mass_gap/continuum_target/fields.lean#L98) | A symmetric local tensor in the dimension-four filtration with distributional conservation and a smeared commutator Ward identity fixing the translation charges. |
| [`TraceLaw`](../../ym/lean/ym_mass_gap/continuum_target/trace_result.lean), [`UVMatch` and `OPE`](../../ym/lean/ym_mass_gap/continuum_target/short_distance.lean) | A numerical trace asymptotic, short-distance expansions for every field word and an operator product expansion valid between arbitrary domain states. |

[`nonempty_gauge` and `nonempty_cutoff`](../../ym/lean/ym_mass_gap/continuum_target/foundations.lean#L613) supply an $SU(2)$ presentation and admissible Ward cutoffs. [Finite spanning lists](../../ym/lean/ym_mass_gap/continuum_target/assembly/labels_and_stress.lean#L220) exist for every $g$. Identifying the presentations with all intended groups, handling operator mixing and null relations, and justifying the numerical series remain separate tasks. `Fields.linear` preserves classical linear identities tested on smooth connections. Products of classical labels impose no coincident operator product.

The [real-time reconstruction](derived.md#what-the-spectral-construction-derives) derives the spectral and Euclidean parts of `Sector` from additive unitary translations, continuous Lorentz covariance, semibounded energy in one frame and a unique invariant vacuum line. [`OSContinuumInput.toTheory`](../../ym/lean/ym_mass_gap/continuum_bridge/os_input.lean#L340) provides another route when one already has the required quantum fields and short-distance laws. The [finite-level examples](../../ym/lean/ym_mass_gap/continuum_bridge/nonvacuity.lean#L299) instantiate `OSEuclideanData` only. Their bounded energies cannot realize [the unbounded detector edges required by `Fields`](../../ym/lean/ym_mass_gap/continuum_target/assembly/unbounded_edge.lean#L484).

## Spectral tests once the theory exists

Use coordinates $(t,\mathbf x)$, signature $(+---)$ and the Hilbert product linear in its second slot. For $t\ge0$,

$$
\langle x,U(a)x\rangle=\int e^{ip\cdot a}\,d\mu_x(p),
\qquad C_x(t)=\operatorname{Re}\langle x,T(t)x\rangle
=\int e^{-p^0t}\,d\mu_x(p).
$$

[Fourier uniqueness and vacuum splitting](../../ym/lean/ym_mass_gap/continuum_target/spectrum.lean) give $\mu_x=\mu_{x^\circ}+|\langle\Omega,x\rangle|^2\,\delta_0$ for $x^\circ=x-\langle\Omega,x\rangle\Omega$. For each $\Delta>0$ the following are equivalent.

1. $\mu_x\{0<p^0<\Delta\}=0$ for every vector $x$, equivalently the [energy projection](../../ym/lean/ym_mass_gap/continuum_bridge/energy_projection.lean#L250) vanishes there.
2. $p^0\ge\Delta$ almost surely for every $x\perp\Omega$.
3. $C_x(t)\le e^{-\Delta t}\|x\|^2$ for all such $x$ and all $t\ge0$.
4. For each $x$ in a fixed family with dense complex span, $C_{x^\circ}(t)\le C(x)e^{-\Delta t}$ along arbitrarily late times. Both the times and $C(x)$ may depend on $x$.

Indeed $t\int(\Delta-p^0)_+\,d\mu_{x^\circ}(p)\le e^{\Delta t}C_{x^\circ}(t)$. A bounded right side along an unbounded sequence forces the integral to vanish. [`Fields.gap_iff_words`](../../ym/lean/ym_mass_gap/continuum_target/fields.lean) applies this to individual words. The nonzero excitation bounds the possible thresholds from above.

[`Sector.gap_iff_nonmeagre`](../../ym/lean/ym_mass_gap/continuum_target/category.lean) permits a rate depending on the probe. For a continuous map from a nonempty Baire space whose image of every nonempty open patch spans densely, a gap exists exactly when successful probes form a nonmeagre set. Success at each fixed rate $1/(n+1)$ is closed. One of these closed sets must then contain an open patch. [Density alone fails](../../ym/lean/ym_mass_gap/self_rotor/assembly/equivalences_and_controls.lean#L896). On $\ell^2$ with energies $1/n$ for $n\ge1$, all finite sequences decay individually and span densely, yet the gap is zero.

## Short-distance obligations

Fix one renormalization scheme, put $f_{y,r}(z)=r^{-4}f((z-y)/r)$, and use

$$
u(r)=\frac{1}{2b_0\log(1/r)},\qquad b_0=\frac{11 C_A}{48\pi^2}.
$$

For total input dimension $D$, `UVMatch` compares $r^D W(f_{1;0,r},\ldots,f_{n;0,r})$ to an independently prescribed expansion in powers of $u$ and polynomials in $\log u$. The powers are real and strictly increase to infinity. The error at truncation power $a$ is $o(u^a)$. No convergence of the series is imposed.

For `OPE` shrink a word of length at least two around $y$ and smear $y$ against a compactly supported test. The same coefficients $C_{dj}(r)$ work for all domain matrix elements, center smearings and truncations. After keeping every output through dimension $N$, the weak remainder is $o(r^{N-D-\varepsilon})$ for each $\varepsilon>0$. Each $r^{D-d} C_{dj}(r)$ must match its prescribed series. [Even the empty word](../../ym/lean/ym_mass_gap/continuum_target/reference_check.lean) constrains the prescription.

For $\Theta=T^\mu{}_\mu$ on spacelike separated compact tests, the additional trace normalization is

$$
\lim_{r\downarrow0}r^8\log^2(1/r)
\langle \Theta(f_{0,r})\Theta(h_{0,r})\rangle_c
=\frac{3\dim\mathfrak g}{\pi^4}
\int\!\!\int \frac{f(x)h(y)}{((x-y)^2)^4}\,d^4x\,d^4y.
$$

The [normalization convention](https://mgubi.org/yang-mills-informalization/outline/notes/VII-2.html) combines the leading free contraction coefficient $48\dim\mathfrak g/\pi^4$ with the trace factor $-1/(4\log(1/r))$ twice. Lean [constructs a pair of tests with nonzero right side](../../ym/lean/ym_mass_gap/continuum_target/foundations.lean#L771) and derives nonvanishing of the connected trace correlator **assuming this asymptotic**. Proving the limit for the intended fields and deriving the physical coefficient tables remain open.

The [pinned hierarchy](wightman.md#what-this-checks-for-clay) has its own fields, reference data and trace test. An agreement of spectral thresholds alone cannot establish the above identification.

## Verification

Run `./verify.sh continuum-target` for the [local statements](../../ym/lean/ym_mass_gap/continuum_target/statement_audit.lean), `./verify.sh assembly` for the label and detector results, and `./verify.sh ym-derived` for reconstruction. The [pinned checks](wightman.md#replay) run separately.
