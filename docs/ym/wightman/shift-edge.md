# One shifted Wilson seam implies a sharp mass gap

[Lean theorem](../../../ym/lean/wightman/shift_edge.lean) · [Finite transfer bound](shift.md) · [Positive-time proof](shift-mean.md) · [Spectrum](shift-wave.md)

**What is proved.** Use the [published continuum input](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean) `run.Realizes B`. Put $D=D_N$, $R=R_p$, $L=RD$. Let $Z$ be the Wilson partition function on the periodic $L^4$ box at $\beta_{Np}$ and $Z_s$ the same integral with the last slice glued back after a translation by $D$ spatial links. Use the same Haar probability on the same links. The [only estimate needed](../../../ym/lean/wightman/shift_wilson.lean) is

$$
\exists\gamma>0,\ A<\infty,\quad
\exists^\infty p\ \exists^\infty N,\qquad
e^{\gamma R}\,2\left(1-\frac{Z_s}{Z}\right)\le A.
\tag{1}
$$

The quantifiers are nested. Each successful period must admit arbitrarily fine cutoffs. The increasing sequence of successful periods can be selected before the construction chooses its subrefinement. On that refinement `seam_edge` gives the Wightman axioms, zero spectral projection for $0<E<\gamma$, and a unique finite sharp lower edge $m\ge\gamma$ with zero projection for $0<E<m$. The assertion permits continuous spectrum at the edge.

**Open.** Neither `Realizes` nor the finite gluing proof supplies (1). The theorem uses the continuum construction as input. The [pressure version](../../../ym/lean/wightman/shift_edge.lean) and [complex version](shift-complex.md) now require no separate gluing or matching premise either.

The [single energy-density argument](shift-charge.md) uses the local charge identity of the reconstructed theory. A spectral exclusion up to $M$ for one fixed smearing of $T_{00}$ excludes all energies in $(0,M/2)$.

The [thermal calculation](shift-thermal.md) evaluates the actual shifted integral on growing boxes with $L^4=o(\beta)$, including its nonzero modes and flat directions. The [signed action difference](shift-heat.md) gives a strict decrease relative to the free shape in the same range for every fixed nonzero limiting shift fraction. The [iterated calculation](shift-exponential.md) extends the partition comparison to a family with $\log L\le c\beta$ for small $c>0$. The [running coefficient](shift-block-flux.md) and [low transfer levels](shift-block-spectrum.md) give the leading divergence of both pressure tests there, including on unaligned spatial sizes. Those boxes shrink in physical units.

The later [physical pressure calculation](shift-calendar-pressure.md) uses [the actual schedule and an additional history reading](shift-calendar.md). It gives a paper argument for a uniform bound on the pressure at each fixed physical length and for divergence on all shrinking boxes. The [separate fixed-step calculation](shift-scale.md) describes the corresponding scale at arbitrary bare coupling. The weak steps and the terminal integrations still need scrutiny. The [long-cylinder argument](shift-cylinder.md) then aims at a positive physical transfer gap for each fixed spatial torus for simply connected groups. The [conditional probability and spectral steps](../../../ym/lean/ym_mass_gap/shift/cylinder.lean) are checked in Lean. The [cost of opening a complete spatial section](shift-cylinder.md#5-what-lean-checks-and-where-the-rate-can-vanish) still depends on spatial size. The small numerical threshold remains open.

The [running calculation](shift-running.md) recovers the inverse coupling from a noncommuting response of the actual blocked law with additive error tending to zero. It gives the one-loop slope between fine levels. The published trajectory ends at a weak reference coupling.

The [field-strength volume bound](shift-volume.md) controls the Jacobian of the actual change of variables to plaquette matrices. The induced constrained measure still needs a decay estimate. The [local reconstruction](shift-reconstruction.md) recovers adjoint links almost surely. The [spatial calculation](shift-slice.md) proves that a single additional scalar from the preceding time resolves the remaining branches of a spatial measurement.

The [representation bound](shift-band.md) gives a volume-independent lower bound on the signed Wilson form for gradients with bounded representation degree per link. A sufficiently low eigenfunction must have higher representations on every sparse family of squares. This does not yet exclude that tail.

The [one-slice estimate](shift-opposed.md) bounds the full squared electric gradient after propagation by the prediction loss times a square root of the number of spatial links, with coupling-dependent factors. This volume cost remains too large for (1). The [single-link propagation theorem](shift-link-groups.md) proves a lower bound for the full signed Witten form on fields vanishing on a sparse grid of components, with no restriction on what links they use. For [time cuts](shift-propagation.md) there is a stronger bound. The [conditional-variance identity](shift-signed.md#4-what-is-lost-in-the-physical-transfer) details the subtraction in projecting a signed estimate onto physical states. Neither restricts a general soft physical excitation to have the vanishing components.

The [two-plaquette estimate](shift-bracket.md) gives an explicit positive contribution to the signed Wilson Hessian on gradients at all couplings. The [adaptive bound](shift-adaptive.md) treats the positive part of the Hessian on gauge-invariant gradients depending on the whole configuration. The [one-form estimate](shift-hodge.md) proves almost sure injectivity of the covariant curl and exponential propagation bounds for its Hodge Laplacian. The [color estimate](shift-color.md#7-the-actual-published-blocking-kernels) gives exponential decay over the full physical period for the adjoint covariant scalar inverse and its determinant response, summed over all published blocking levels. The [growing-box calculation](shift-walls.md) gives a decrease of $11 C_A\log 2/(24\pi^2)+o(1)$ in the Wilson stiffness per doubling on fluctuating walls with a constant applied flux when the side grows as $o(\beta^{1/4})$. The [signed response calculation](shift-information-groups.md) treats all couplings and compact simple groups for local twists. The [isotropic SU(2) calculation](shift-curvature.md) proves a volume-uniform transfer bound through coupling $1/2$. The [anisotropic calculation](shift-anisotropic.md) proves a seam estimate for all temporal couplings with a restricted spatial coupling. The [finite group calculation](shift-finite-group.md) treats a different action where the unshifted pressure criterion fails. None establishes (1) at the physical couplings.

## How the finite equality is proved

1. A tape contains a spatial field and the outgoing time links at each index in $\mathbb Z/L$. At a cut only the spatial field is pinned. [Resampling](../../../ym/lean/ym_mass_gap/shift/patch.lean) and [splitting](../../../ym/lean/ym_mass_gap/shift/cut.lean) give exact composition of kernels with continuous markings, including a full circle with the same spatial endpoint at both ends.
2. Reflection about $m/2$ sends the field at $j$ to that at $m-j$ and the time link at $j$ to the inverse link at $m-j-1$. [Relabeling](../../../ym/lean/wightman/shift_decode.lean) proves equality to `timeMirrorLinks`. It also checks the spatial shift sign, product Haar measure, Wilson weight and exact normalization. The [endpoint](../../../ym/lean/ym_mass_gap/shift/measurements.lean) and interior integrals are ordinary full-period expectations.
3. [Integer lifts](../../../ym/lean/wightman/shift_track.lean) of each positive-time point are chosen independently of volume. For every sufficiently large period the mesh limit lies strictly inside the centered fundamental region. The [finite stencil](../../../ym/lean/wightman/shift_frame.lean) for each token lies inside its slab eventually, including time links.
4. Real and imaginary parts are finite combinations of the insertion and its conjugate. Products concatenate the underlying words. [Time reflection](../../../ym/lean/wightman/shift_signal.lean) uses the microscopic star token. Each [repeated copy](../../../ym/lean/wightman/shift_copies.lean) and its reverse occupy adjacent open intervals in the limit. Every fixed number of copies gives a fixed finite sum of separated ordinary correlations, hence bounded endpoints from the supplied ordered limits. No common bound over the number of copies is used.
5. For separation $n$ place the word after $\lceil nD/2\rceil+1$ links. The [interior reading](../../../ym/lean/wightman/shift_read.lean) is the sum of the real and imaginary reflected squares of a spatial difference. Its four terms use the shifts $(1,1),(0,0),(1,0),(0,1)$ with signs $+,+,-,-$. For the pair $(a,b)$ the common shifts disappear by phase covariance and the remaining separation is $n$ in time and $a-b$ in space. [Lifting labels](../../../ym/lean/wightman/shift_glue.lean) uses the two published surjections and the adjoint law. Integration over phases identifies precisely the unselected reading.
6. The transfer inequality with $k$ doublings yields the rate $\gamma k/(k+1)$ for these diagonals. [Reflection positivity and full support](shift-mean.md) give the phase estimate, and [analytic continuation and boosts](shift-wave.md) exclude the corresponding energy interval. Taking all fixed $k$ recovers $\gamma$.

## Reproduction

```sh
./verify.sh ym-shift
CHECK_SHIFT=edge sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
```

Omit the path to retrieve the pinned source interfaces. The script verifies their hashes, makes the [five explicit scalar arguments](shift.md#verification) in temporary copies, checks the axiom lists and verifies that the export actually contains the requested theorem roots before independent replay. The existence proof itself is outside this check.
