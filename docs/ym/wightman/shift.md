# One shifted boundary on the physical Wilson torus

[Kernel proof](../../../ym/lean/ym_mass_gap/shift/reflection.lean) · [Lattice limit](../../../ym/lean/ym_mass_gap/shift/run.lean) · [Pinned interface](../../../ym/lean/wightman/openai_shift.lean) · [Finite-group comparison](shift-finite-group.md) · [Cancellation and continuation](shift-complex.md) · [Euclidean proof](shift-wave.md) · [Unselected diagonals](shift-mean.md)

**[Complete implication from the seam estimate](shift-edge.md).** Test the cost of shifting the closing time boundary by one physical unit along one spatial axis. Exponential smallness in the physical period gives a lower bound on the gap in the selected Wightman phase on a refinement. This criterion ignores arbitrary stationary sectors. It makes no assertion about the number of phases. The decay estimate at the running Wilson coupling is open. The [unselected diagonal proof](shift-mean.md) derives reflection positivity and passes through the phase mixture without assuming positive-time vectors or spectral matching. The [finite gluing proof](../../../ym/lean/wightman/shift_glue.lean) leaves only the shifted-boundary estimate given `Realizes`.

For a positive gap, the [shorter continuum argument](shift-simple.md) gives $m\ge\gamma/2$ using two- and four-copy endpoint moments, scalar reflection inequalities, and a one-sided spectral comparison in the selected phase. The argument below retains the full rate.

## The test

Write $D_N$ for the denominator, $R_p$ for the physical period, $L=R_pD_N=2t$ for the total side in links, and $\beta=C.\mathrm{beta}\ N\ p$. All links are integrated with probability Haar measure. Use the same faithful normalized real trace as in the [pinned Wilson law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonLattice.lean). Write $Z$ for its ordinary normalizer and $Z_h$ for the same integral with the last time slice glued to the first after a displacement of $h$ links in direction 0. Shifted boundary conditions for thermal momentum distributions were developed by [Giusti and Meyer](https://arxiv.org/abs/1011.2727). Here the shift stays fixed in physical units as the box expands.

$$
\mathcal D_{pN}=2\left(1-\frac{Z_{D_N}}{Z}\right),\qquad
\boxed{\quad\exists\gamma>0,\ A<\infty\quad
 \forall p_0\ \exists p\ge p_0\ \forall N_0\ \exists N\ge N_0:
 \quad e^{\gamma R_p}\mathcal D_{pN}\le A.\quad} \tag{1}
$$

The theorem uses only the main box at the actual coupling. The good periods can be chosen **before** the construction refines the sequence. A single diagonal through the two indices generally cannot replace (1).

For the half-period kernel $P_t$ and spatial translation $S$, the exact identity is

$$
\mathcal D=\frac{\int |P_t(Sx,y)-P_t(x,y)|^2\,d\mu(x)d\mu(y)}
                 {\int |P_t(x,y)|^2\,d\mu(x)d\mu(y)}\in[0,2].
$$

This is twice the squared Hellinger distance (in the $1-$affinity convention) between the opposite-slice law and the law with **one** end moved. Moving both ends would give zero identically. The two orientations of the shift give identical costs. [Relabeling](../../../ym/lean/wightman/shift_wilson.lean) proves the equality with the actual ordinary normalizer, including orientation multiplicities, compactness of the gauge image, Haar inversion and the conversion from periodic sites to paired-link lengths.

The ordinary excited trace $\epsilon=Z/\lambda_0^{2t}-1$, where $\lambda_0$ is the largest one-link transfer eigenvalue, gives $\mathcal D\le 4\epsilon/(1+\epsilon)$. Apply Schwarz to the sum of a slab row and its translate, tested against the positive invariant Perron eigenfunction. Thus the [earlier pressure bound](thermal-calibration.md) on two smaller auxiliary tori implies (1) with $A=1/24$ and $\gamma=\log(1900/96)/(2a)$ for auxiliary side $2aD_N$. The [comparison](../../../ym/lean/ym_mass_gap/shift/calibration.lean) includes the slack $0.00151$. The reverse implication fails for general gauge systems, as the [four-dimensional finite-group example](shift-finite-group.md) demonstrates.

## Why this controls a local word

Here is the calculation formalized in Lean. Integrate the spatial links on each internal slice, assigning half the spatial action to each boundary. Products below are kernel compositions. Let $B$ be the real part or the imaginary part of a word in a positively padded slab of width $w$. Put $P_j$ for the empty $j$-link slab and $\Delta$ for the difference between moving the row and leaving it fixed. Put $Z=\|P_t\|_{\rm HS}^2$. No normalization by a vacuum eigenvalue is needed.

For $i+j+w+2=t$ use
$$
F_{ij}=P_{i+1} B P_{j+1},\qquad
G_{ij}=\|\Delta F_{ij}\|_{\rm HS}^2.
$$

The mandatory extra link on each side avoids using a delta kernel. The two reflected copies have $2(i+1)$ and $2(j+1)$ empty links between them. Translation commutes with the empty transfer steps. Applying the triangle inequality to the change of both arguments gives
$$
\|F_{ij}(S\,\cdot,S\,\cdot)-F_{ij}\|_{\rm HS}^2
 \le 2\big(G_{ij}(B)+G_{ji}(B^*)\big).
$$
A real and an imaginary square give the complex norm. The reflected conjugate in the path integral is essential.

**Interior.** Moving one symmetric one-link kernel in each direction across the inner product gives
$$
G_{i+1,j+1}=\langle\Delta F_{i+2,j},\Delta F_{i,j+2}\rangle_{\rm HS}.
$$
Hence on every line of fixed $i+j$ the sequence is log convex. It stays so after multiplication by any geometric progression in $i$. Its maximum is at an endpoint, including when some terms vanish.

**Endpoint.** Absorb one link into $B$ at the short end. For the resulting word $W$ of width $v=w+1$ put
$$
E(W)=\|\Delta(P_{t-v}W)\|_{\rm HS}^2/Z,\qquad
M(W)=\|P_{t-v}W\|_{\rm HS}^2/Z .
$$
For $2v<t$ a second gluing identity gives
$$
\begin{aligned}
Z E(W)&=\langle \Delta P_t,\Delta(P_{t-2v}WW^*)\rangle_{\rm HS},\\
E(W)^2&\le \mathcal D E(WW^*),\qquad E(W)\le4M(W).
\end{aligned} \tag{2}
$$

Assume a bound $C$ on ordinary $M$ for the two orientations and the fixed list of words obtained by $k$ doublings $W\mapsto WW^*$. Put $M_*=\max(0,A,4C)$. Equation (2) gives $E(W)\le M_*e^{-(1-2^{-k})\gamma R_p}$. Lean uses the slightly weaker $d_k=k\gamma/(k+1)$, which has the same limit. The opposite endpoint uses only $4C$. Tilt the row norm by $\exp(d_k\,2i/D_N)$, apply the interior bound and then swap orientations. For $n\le\min(2i,2j)/D_N$ this proves
$$
e^{d_kn}\frac{\|F_{ij}(S\,\cdot,S\,\cdot)-F_{ij}\|_{\rm HS}^2}{Z}\le4M_* .
$$
The two real kernels together cost $8M_*$. Constants may depend on the word and on $k$. They are independent of $n$. With just the reflected two- and four-copy bounds one already gets $\gamma/2$. Every fixed order recovers $\gamma$.

## What must be matched

The three-file input `Matching` specifies a total set of continuum vectors $u$. For each vector there must be finite measures $\rho_\alpha$ on nonnegative energies with continuous, integrable Laplace values at integer times. In the chosen phase $\rho_\alpha$ must be the actual time marginal of $(U(e_1)-1)u$. The phase-average Laplace values must be approximated by the actual slab readings above, with the indicated ordinary moment bounds. These inputs are independent of $\gamma$. They contain no gap condition on the measures. In particular no restriction of the Laplace support to an already gapped set is used.

To apply this to the [external construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean), take the separated positive-time words and their microscopic lifts in [the point-vector argument](positive-time.md). For each fixed $n$, take $j=\lceil nD_N/2\rceil$ and use the remaining links for the other gap. The added two links disappear in physical time. The same translation moves every point of the word. Reversing its sign does not change the norm because the spatial and temporal translations commute. At fixed $k$ the repeated words remain separated by positive physical padding. Products of real and imaginary parts are finite linear combinations of words and their conjugates. For each fixed period take the fine-mesh limit first, then the selected refinement of the good periods. Only finitely many local correlators are required at each fixed $n,k$. The endpoint words contain no $n$ and their limiting values give a common $C$. The finite correlation identifications, analytic continuation and totality for the published tokens have not been formalized in this interface check.

The [full interface theorem](../../../ym/lean/wightman/shift_realizes.lean) assumes `run.Realizes B`. It chooses the successful periods, uses the construction’s own refinement, and takes its Wightman axioms, faithfulness, full support and mixture from the published reconstruction. The [trace argument](../../../ym/lean/wightman/shift_hierarchy.lean) derives a nonzero centered field from the published trace test. For a finite linear combination of separated microscopic moments, `Formula.limit` proves the ordered two-stage limit from `FixedPointReturns.fixedPeriod` and `ContinuumLimit.pointwise`.

This version replaces `Matching` with [`Identified`](../../../ym/lean/wightman/shift_local.lean). Give the total vectors and phase laws, and express the finite translated reading and the ordinary endpoint moments by the corresponding separated microscopic formulas. Identify their phase Laplace values, including the actual time law in the selected phase. Lean then derives the required limits and ordinary moment bounds. The choice of such vectors and the gluing and spectral identities for them are still obligations. The theorem `selected` needs them only along the chosen refinement. The theorem `escape` shows that if all refinements are gapless and have those identifications, then for every positive rate the scaled cost eventually exceeds every constant in the ordered limits.

For each phase the tilted Laplace values $\int e^{n(d_k-E)}\,d\rho_\alpha$ are nonnegative and convex in $n$. A bounded average forces each phase sequence to be nonincreasing. A positive consecutive slope in one phase would be uniformly positive on an open set by continuity. Full support gives this set positive measure, and convexity would make the average diverge. Thus $\rho_\alpha((-\infty,d_k))=0$, even for a selected phase of zero individual weight.

## Why a single spatial step suffices

Let $P$ project onto the energy interval $(0,d_k)$. Vanishing of $P(U(e_1)-1)$ on a total set implies that every $v$ in its range is fixed by $U(e_1)$. Now translate by $me_1$. Two boosts with parameters $b=\pm s/(2m)$ have identical spatial components $m\sqrt{1+b^2}$ and times $\pm s/2$. Their difference is the exact time translation by $s$. Both boosts tend to the identity. Covariance and strong continuity therefore make $v$ fixed by every time translation. The characteristic function of its time law is constant, so the law is supported at zero. This forces $P=0$. The [boost proof](../../../ym/lean/wightman/shift_boost.lean) works in the external coordinates with time last.

Taking all fixed $k$ excludes $(0,\gamma)$. The adapter uses faithfulness and a nonzero centered field label to exclude a vacuum-only theory. The result is a unique sharp finite lower spectral edge $m\ge\gamma$. No isolated particle or uniqueness of the phase mixture follows.

## Verification

Run the following from the repository root.

```sh
./verify.sh ym-shift
CHECK_SHIFT=1 sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
CHECK_SHIFT=full sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
CHECK_SHIFT=tube sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
CHECK_SHIFT=wave sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
CHECK_SHIFT=edge sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
CHECK_SHIFT=mean sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
uv run python -B ym/experiments/shifted_tubes.py
uv run python -B ym/experiments/shifted_wilson.py
```

Omitting the path fetches the pinned sources. Mode `1` uses the three untouched interfaces. Modes `edge`, `full`, `mean`, `wave` and `tube` add [fifteen files](../../../checks/shift-hierarchy.tsv) for `Realizes`. The script verifies their Git blob hashes and makes five identity scalar homomorphisms explicit in temporary copies for the local Mathlib. Mode `tube` also connects the complex criterion to the prescribed Wilson action. The check exports the conditional theorems for independent kernel replay. It does not rebuild the upstream existence proof. A separate [finite spectral calculation](../../../ym/lean/ym_mass_gap/shift/transfer.lean) proves a related estimate for finite sections. The direct continuous-kernel proof above avoids a simultaneous spectral basis.
