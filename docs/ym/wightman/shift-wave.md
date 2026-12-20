# From a Euclidean second difference to the whole energy spectrum

[Wave](../../../ym/lean/wightman/shift_wave.lean) · [Boundary](../../../ym/lean/wightman/shift_surface.lean) · [Wightman words](../../../ym/lean/wightman/shift_tensor.lean) · [Shifted Wilson test](shift.md)

Fix any increasing period sequence. Take the construction's own refinement, its hierarchy $T$ and its selected character $\chi$. Assume `run.Realizes B` as in the [pinned specification](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean). This note uses neither point vectors nor an assumed energy-measure identification.

## The remaining input for this theorem

For a tagged word $v$, let $C$ be its **selected Euclidean** correlation. Let $e$ be the indicator of a suffix, $a$ the unit time vector and $s$ the first unit space vector. Write $e u$ for moving all sites in the suffix by $u$. For every fixed configuration $x$ with strictly increasing times require
$$
\boxed{\
  \sup_{t\ge t_0} e^{\gamma t}
  \left|2C(x+e ta)-C(x+e(ta+s))-C(x+e(ta-s))\right|<\infty .
\ } \tag{1}
$$
Only $\gamma>0$ is shared across these tests. The onset and bound may depend on the entire tagged configuration and the split.

`TubeWave.realized_edge` gives $E_H((0,\gamma))=0$ and a unique sharp finite lower spectral edge $m\ge\gamma$. Conversely, if the projection is nonzero, `witness` gives a **single** tagged configuration and split where every bound fails at arbitrarily late separations. The [unselected diagonal theorem](shift-mean.md) derives this test for every phase from a sparse bound on the unselected reflected words.

## Transporting the rate to real times

Use the [phase source](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Phases.lean). For heights $h_j=j$, real times $q_j$, fixed spatial points, $\Re w>0$ and $\Re z\ge0$, let $F(w,z,q)$ be the same second difference of the wave at times
$$
q_j+i(wh_j+ze_j).
$$
The minimum imaginary spacing is at least $\Re w$. The published `sliceGrowth` bounds the norm by $K\min(1,\Re w)^{-m}$ independently of $z,q$ and the spatial points. Here and below $m$ in the growth estimates is an integer unrelated to the spectral edge.

Call a bounded holomorphic function $f$ on the right half-plane, continuous through its boundary, fast if $e^{\gamma\Re z}|f(z)|$ is bounded. [Phragmén–Lindelöf](../../../ym/lean/ym_mass_gap/shift/halfplane.lean) in the two quadrants has two consequences.

1. An eventual estimate on the positive ray suffices to be fast.
2. Once fast, the bound can be taken to be $\sup_t|f(it)|$. Thus fast functions form a closed linear subspace for uniform convergence on the half-plane.

For real $w=r>0$, replace $q$ by $u q$, with $u$ in a thin horizontal strip about the real line. Take the strip thin enough to retain half the spacing. On the imaginary $u$ axis, (1) gives fast functions of $z$. The [interpolation argument](../../../ym/lean/ym_mass_gap/shift/newton.lean) propagates this along the strip to $u=1$. In a small disk, interpolate in $u$ using distinct nearby points with the property. Iterated divided differences bound the remainder uniformly in $z$ by a geometric sequence. Closedness then gives the property throughout a smaller disk. Connectedness finishes the [ordered-time argument](../../../ym/lean/ym_mass_gap/shift/ordered.lean). In particular all these functions now have the same decay bound supplied by `sliceGrowth` at the fixed height. No interchange of a point-dependent onset with a spacetime integral is required.

## Lowering the heights

Integrate the wave with a joint Schwartz test $f$, writing $F_0(r,z)$ for the resulting scalar. Use the same integral with $(-i\partial_h)^k f$ to define $F_k$. Translation in the imaginary direction of $w$ is real translation by $-th$ at $w=r+it$. Changing variables and using holomorphy gives $\partial_r F_k=F_{k+1}$. See [smearing](../../../ym/lean/ym_mass_gap/shift/smear.lean), [integration](../../../ym/lean/ym_mass_gap/shift/analytic_integral.lean) and [slices](../../../ym/lean/ym_mass_gap/shift/slices.lean).

Every $F_k$ is fast for fixed $r$. Its ordinary bound $C_k r^{-m}$ for $0<r\le1$ uses the same $m$. The [finite Taylor correction](../../../ym/lean/ym_mass_gap/shift/jet.lean)
$$
B_r(z)=\sum_{k=0}^m\frac{(-r)^k}{k!}F_k(r,z),\qquad
\partial_r B_r(z)=\frac{(-r)^m}{m!}F_{m+1}(r,z)
$$
has derivative uniformly bounded in $r,z$. On the imaginary edge $z=it$, the published distributional boundary law gives pointwise convergence of each $F_k$ to a finite reading. Therefore the corrections vanish there. The derivative estimate upgrades convergence of $B_r(it)$ to **uniform** error $O(r)$ for all real $t$.

## Identifying the boundary

Take the reversed adjoint of a Wightman word $W$ followed by $W$ itself, with the corresponding joint tensor test. Move only the second word. The boundary at $z=it$ is the characteristic function
$$
\left\langle \psi,U(-ta)\psi\right\rangle,\qquad
\psi=(U(s)-1)W\Omega .
$$
The sign follows from $i z=-t$. Covariance and unitarity give the two cross terms with shifts $s$ and $-s$. W0 and W1 identify this with $\Phi(it)$ for the bounded analytic Laplace transform $\Phi(z)=\int e^{-zE}\,d\rho_\psi(E)$ of the actual nonnegative energy law. The maximum principle extends the boundary error to the half-plane. Closedness gives fast decay for $\Phi$. Positivity removes all mass below $\gamma$.

The cyclic domain, followed by the [two-boost proof](../../../ym/lean/wightman/shift_boost.lean), removes the spatial difference on the whole open low-energy strip. The [trace test](../../../ym/lean/wightman/shift_hierarchy.lean) and faithfulness supply a nonzero excitation. This proves the claimed lower edge without asserting an isolated mass shell.

## Replay

Run `CHECK_SHIFT=wave sh checks/openai_continuum.sh`. It checks the imported source hashes, makes the [same temporary Mathlib adjustments](shift.md) as the full interface check, and replays the conditional theorems. It does not construct an instance of the external continuum.
