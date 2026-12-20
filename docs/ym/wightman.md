# The pinned Wightman run and the local target

**The run is an input.** The [pinned interface](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean) defines `Construction.Realizes`. Given `r : run.Realizes B` and strictly increasing period indices $p$, the run supplies its own further refinement and continuum hierarchy $T$. The theorems below concern that hierarchy. These checks do not import or replay a proof that such a run exists.

The [local problem](final.md) separately asks for a `Theory (tables g)` for each gauge presentation and a gap in that theory. The two formulations can be compared [at the level of spectra](#what-this-checks-for-clay). None of the direct tests on the run needs a local `Theory`.

## An exact test on any one refinement

Write $P_T(0,d)$ for the joint spectral projection of the strip $0<p^0<d$. For $d>0$, [`Edge T d`](../../ym/lean/wightman/shift_realizes.lean#L22) means $P_T(0,d)=0$ and there is a unique finite $m\ge d$ with

$$
m=\sup\{b>0:P_T(0,b)=0\},\qquad P_T(0,m)=0 .
$$

The supremum is a least upper bound in $\mathbb R$. The [trace test and faithfulness](../../ym/lean/wightman/shift_hierarchy.lean#L40) give positive-energy weight, so the sharp edge is finite whenever a positive interval is excluded. It need not be an eigenvalue.

Fix a **common real step** $a>0$. For each smeared field word $w$, let $\mu_w$ be the time marginal of the spectral measure of $w\Omega$, and put

$$
L_w(j)=\int e^{-ajE}(1-e^{-aE})\,d\mu_w(E).
$$

[`edge_iff_word_halving`](../../ym/lean/wightman/realized_drops.lean#L12) proves

$$
\mathrm{Edge}(T,\log(2)/a)
\quad\Longleftrightarrow\quad
\forall w\ \forall N\ \exists n\ge N,\qquad
L_w(n+2)\le\tfrac12L_w(n+1).
$$

This uses three successive Laplace values. Subtraction kills all stationary weight. The successful indices may depend on the word. [W0 and W1 alone](../../ym/lean/wightman/word_drops.lean#L34) suffice for the projection equivalence. The additional trace argument supplies sharpness. Compare the [fixed-time test on superpositions](final/three-times.md) and the [local growing sums](derived.md).

## From Euclidean words to the spectrum

For a [positive-time block](../../ym/lean/wightman/shift_padded.lean#L58) $U$, pair its reflected adjoint with a copy delayed by $n$ and shifted by $s$ spatial units along the first axis. Call the **unselected** correlation $C_U(n,s)$. Define

$$
D_U(n)=\operatorname{Re}\big(2C_U(n,0)-C_U(n,1)-C_U(n,-1)\big).
$$

[`Diagonals`](../../ym/lean/wightman/shift_mixture.lean#L118) asks for one $\gamma>0$ such that each $U$ admits a finite $M_U$ with $e^{\gamma n}D_U(n)\le M_U$ at arbitrarily large integers. The [mean argument](wightman/shift-mean.md) gives three [Lean conclusions](../../ym/lean/wightman/shift_mean.lean).

- `every_phase` excludes $(0,\gamma)$ in every reconstructed phase. Continuity, full support and reflection inequalities turn a bound on the mean into bounds for each phase.
- `realized_average` gives `Edge T γ` on the chosen refinement. [Cutting an ordered word](../../ym/lean/wightman/shift_cut.lean#L143) gives the mixed estimate used by the [analytic continuation argument](wightman/shift-wave.md). [Boosts](../../ym/lean/wightman/shift_boost.lean) remove the spatial difference on the low-energy subspace.
- `mean_witness` gives a failure test. If the selected projection is nonzero, a single block has $e^{\gamma n}D_U(n)\to+\infty$.

The implication uses neither phase uniqueness nor an independently supplied identification of Hilbert-space vectors. The bound on the mean is still open.

## What the Wilson integral must supply

On the run's ordinary torus of physical period $R_p$ and mesh denominator $D_N$, shift just the closing time boundary by $D_N$ links. Write $Z$ and $Z_{D_N}$ for the ordinary and shifted partition functions at the same coupling. For a fixed $\gamma>0$, [`Test`](../../ym/lean/wightman/shift_wilson.lean#L201) requires a finite $A$ with

$$
e^{\gamma R_p}\,2\left(1-\frac{Z_{D_N}}{Z}\right)\le A
$$

for arbitrarily large $p$ and, at each such $p$, arbitrarily large $N$. A single diagonal sequence would lose the inner quantifier. [Auxiliary pressure](../../ym/lean/ym_mass_gap/shift/calibration.lean), [opposite slices](../../ym/lean/wightman/opposite_realizes.lean#L38) and [complex coupling](../../ym/lean/wightman/shift_complex.lean#L48) give sufficient tests with rates $\log(1900/96)/(2L)$, $\log(5)/(2L)$ and $4\delta-\eta$ respectively, subject to their own bounds.

[Gluing](../../ym/lean/wightman/shift_glue.lean) is proved at every fixed order. The [seam theorem](wightman/shift-edge.md) selects the sequence first and uses the rates $k\gamma/(k+1)$ on the same refinement to recover `Edge T γ`. Only the shifted partition estimate remains on this route once the run is given.

## One stress pair on ordinary Wilson boxes

[The single-pair proof](status.md) uses the same finite insertion identities for a single energy density at height one. Let $D_n$ be its unselected reflected spatial difference at separation $n+2$. [Lean proves](../../ym/lean/wightman/shift_stress.lean) $0<D_{n+1}\le D_n$. If one $\gamma>0$ gives $e^\gamma D_{n+1}\le D_n$ at arbitrarily late integers, the selected phase has `Edge T (γ/2)`. The finite version uses the actual microscopic insertion on the run's ordinary tori. This test needs no shifted partition estimate. A positive uniform fractional loss remains open.

## What this checks for Clay

[`atMass_iff_projection`](../../ym/lean/wightman/wightman_gap.lean#L139) compares an existing local theory $Q$ and a W0 theory $T$. Assume two indexed families $x_i,y_i$ with dense spans in their respective Hilbert spaces and

$$
\langle x_i,U(t,0,0,0)x_i\rangle =
\langle y_i,U'(0,0,0,t)y_i\rangle\qquad\text{for all }i,t.
$$

Uniqueness of characteristic functions identifies the energy marginals. Thus `Final.AtMass Q m` is equivalent to $m>0$ and the same least-upper-bound condition above. This checks the spectral meaning of the [mass gap](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6). It leaves the autocorrelation matches unproved.

Transferring existence requires more. The [local group and polynomial labels](../../ym/lean/ym_mass_gap/continuum_target/labels.lean) must be related to the [matrix presentation](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean) and projected observables. The [local prescription](continuum-target.md) includes smeared ultraviolet and all-spectator operator product tests. Their relation to the pinned short-distance data needs a proof.

## Replay

From the repository root, use `./verify.sh wightman` for the comparison and `./verify.sh ym-shift` for the local Wilson lemmas. The [adapter script](../../checks/openai_continuum.sh) checks a separate set of roots for each mode.

```sh
CHECK_WORD_DROPS=1 CHECK_SHIFT=full sh checks/openai_continuum.sh
CHECK_SHIFT=mean sh checks/openai_continuum.sh
CHECK_SHIFT=wave sh checks/openai_continuum.sh
CHECK_SHIFT=full sh checks/openai_continuum.sh
```

These commands target the exact word test, the unselected mean, the selected Euclidean estimate and the full matching route, respectively. Use `CHECK_SHIFT=stress` for the single stress pair or `CHECK_SHIFT=edge` for the seam. Other modes include `CHECK_SHIFT=simple`, `CHECK_SHIFT=tube` and `CHECK_OPPOSITE=1 CHECK_SHIFT=full`. Each mode exports the named roots of its final module.

Pass a local `OpenAI-YM-20261104/lean` directory as the last argument to work offline. The script checks Git blob hashes at `c1bb5a5566b2bad9d593980d470439f815895317`. The [additional hierarchy files](../../checks/shift-hierarchy.tsv) use five explicit identity homomorphisms in temporary copies for the local Mathlib. The original source tree stays untouched.
