# Block spin transformation for SU(2) lattice gauge fields

In Balaban's renormalization group for lattice gauge theory the fine field in each $2^4$ block is transported along a maximal tree, averaged over the links that cross to the next block, and resampled around the average. Here the exact algebraic and Haar-measure facts of one such SU(2) blocking are checked, together with gauge decoupling of polymers. Nothing here proves a mass gap; the renormalization group flow is only measured numerically.

Configurations are maps from the links of a periodic $4$-dimensional lattice to SU(2), viewed as unit quaternions, with product Haar measure. A gauge transformation $g$ acts by $U_e\mapsto g_{s(e)}U_eg_{t(e)}^{-1}$. Write $\langle V,W\rangle=\tfrac12\operatorname{tr}(VW^{-1})$.

**Theorem 1 (forest decoupling).** Let $\Phi_1,\Phi_2$ be continuous gauge-invariant functions on configurations of a finite graph, depending only on link sets $S_1$ and $S_2$. If every assignment of group elements to $S_1\cap S_2$ can be gauged to the identity (for example if $S_1\cap S_2$ is empty, a single non-loop link, or a forest), then
$$
\int\Phi_1\Phi_2\,dU=\int\Phi_1\,dU\int\Phi_2\,dU .
$$
The conditional integral of a gauge-invariant function over the other links does not depend on the values on a gauge-fixable set. On the periodic lattice with $L,T\ge2$ this applies to any two polymers sharing exactly one link.

**Theorem 2 (blocking).**

1. In a $2^4$ block the $64$ links split into $15$ tree links, $17$ internal non-tree links and $32$ bridge links, $8$ in each direction, and no tree link is a bridge link. The $96$ plaquettes split into $24$ with no bridge link, $48$ with one and $24$ with two.
2. Let $T_y(r)$ be the transport from the root of block $y$ to the point $r$ of the block along the tree, and for a bridge link at $r$ in direction $\mu$ let $T_y(r)\,U\,T_{y+\mu}(r')^{-1}$ be the bridged link. The sum $S_{y,\mu}$ of the eight bridged links transforms as $S\mapsto g_{\mathrm{root}(y)}\,S\,g_{\mathrm{root}(y+\mu)}^{-1}$, its norm is gauge invariant, and where $S\ne0$ the block link $W_{y,\mu}=S_{y,\mu}/\|S_{y,\mu}\|\in\mathrm{SU}(2)$ is gauge covariant.
3. The kernel $k_\lambda(W,V)=e^{\lambda\langle V,W\rangle}/Z_0(\lambda)$ with $Z_0(\lambda)=\int e^{\lambda\cdot\frac12\operatorname{tr}g}\,dg$ is a positive probability density in $V$ for every $W$; its normalization does not depend on $W$, and $k_\lambda(aWb^{-1},aVb^{-1})=k_\lambda(W,V)$.

**Theorem 3 (arithmetic facts).** Lean also checks the following finite statements.

* For the $18$ edges of $K_{1,2,2,2}$ and $u=121/500$, every nonempty set $m$ of an even number of vertices satisfies $\sum_{F:\,\partial F=m}u^{|F|}\le1$, where $F$ runs over edge sets whose odd-degree vertices are $m$; the inequality is strict for $m=\{0,1\}$. This is an exact computation over the $2^7$ vertex subsets.
* If $T>0$ and $1+3u^4T^5\le T$, then $u^4\le256/9375$, so $u<0.4066$.
* If a covariance splits as a conditional part plus a coarse part, with bounds $C_fe^{-m_fD}$ and $C_ce^{-m_cD/2}$, it is at most $(C_f+C_c)e^{-\min(m_f,m_c/2)D}$.
* Given a finite chain of renormalization group scales with a positive gap, as in the imported `transfer_gap_of_finite_k_rg`, the transfer matrix has a spectral gap; and if such chains have uniform bounds for all volumes $L$, there is no constant $C$ with observables of Dirichlet form at most $C/L^2$ times their variance for all $L$.

The last two items take their hypotheses as inputs; this folder does not establish them for SU(2).

## Proof

**Step 1. Gauge fixing a forest.** If the values on $F=S_1\cap S_2$ can be gauged to the identity by some $g$, the substitution $U\mapsto gUg^{-1}$ on the remaining links preserves product Haar measure. So the conditional integral of a gauge-invariant function over the complement of $F$ equals its value with identity on $F$. (`single_link_isGaugeFixable`, `universal_forest_conditional_const`)

**Step 2. Factorization.** Split the integral into the links of $F$ and the rest. For fixed values on $F$ the two functions depend on disjoint sets of the remaining links, so their product integrates to the product of integrals. By Step 1 each factor does not depend on the values on $F$. (`integral_mul_of_disjoint_support`, `universal_forest_polymer_factorization`, `config4_single_link_factorization`)

**Step 3. Block combinatorics.** The partitions of links and plaquettes of a $2^4$ block are checked by enumeration. (`block24_link_partition`, `block24_plaquette_partition`)

**Step 4. Covariance.** Each tree transport is a product of links along a path from the root, so it transforms by the gauge at its two ends. A bridged link then transforms by the gauge at the two roots. Quaternion multiplication is linear and $\|aSb\|=\|S\|$ for unit $a,b$, which gives the covariance of the sum, the invariance of its norm, and the covariance of the projection to SU(2). (`balaban_tree_transport_gauge_covariant`, `balaban_bridge_link_gauge_covariant`, `balaban_8bridge_sum_gauge_covariant`, `balaban_8bridge_norm_gauge_invariant`, `projectSU2_qmul_su2`, `balaban_unit_link_gauge_covariant`)

**Step 5. The kernel.** The integrand is at least $e^{-|\lambda|}$, so $Z_0(\lambda)>0$. Right invariance of Haar measure gives $\int e^{\lambda\langle V,W\rangle}dV=Z_0(\lambda)$ for every $W$. Invariance follows from $\langle aVb^{-1},aWb^{-1}\rangle=\langle V,W\rangle$. (`kunitZ0_pos`, `kunit_normalizer_independent_of_center`, `kunit_is_probability_density`, `kunit_density_gauge_invariant`)

**Step 6. Arithmetic.** The $K_{1,2,2,2}$ table is built by adding the edges one at a time to the generating function over $(\mathbb Z/2)^7$ and checked by kernel evaluation. The bound on $u$ follows from $256T^5-3125(T-1)=(4T-5)^2(16T^3+40T^2+75T+125)\ge0$. The other items are direct. $\qquad\blacksquare$ (`k1222_peeling_bound_242`, `k1222_all_63_even_masks_le_one`, `k1222_b2_orth_strict_margin`, `tree_of_cubes_u4_upper_bound`, `tree_of_cubes_u_lt_04066`, `two_scale_exp_decay_of_cond_and_coarse`, `kunit_rg_transfer_gap_handoff`, `u1_kunit_coulomb_non_entry`)

## Numerical measurements

The script [unit_kernel.py](unit_kernel.py) applies two blocking steps with this kernel at $\lambda=16$, $16^4\to8^4\to4^4$, to Monte Carlo SU(2) and U(1) configurations, and fits effective couplings by Schwinger–Dyson equations. Results are in [kunit_rg_and_cond_audit.json](kunit_rg_and_cond_audit.json).

| $\beta$ | 1.30 | 1.50 | 1.80 | 2.00 | 2.25 | 2.50 | 3.00 | 3.50 | 4.00 |
|---|---|---|---|---|---|---|---|---|---|
| SU(2) $\beta_{11}$ after one step | 0.117 | 0.175 | 0.303 | 0.501 | 0.887 | 1.106 | 1.226 | 1.297 | 1.314 |
| SU(2) $\beta_{11}$ after two steps | 0.023 | $-0.012$ | 0.001 | 0.002 | 0.176 | 0.477 | 0.831 | 0.865 | 0.948 |
| U(1) $\beta_{\mathrm{eff}}$ after one step | 1.083 | 1.173 | 1.238 | 1.305 | 1.386 | 1.417 | 1.513 | 1.587 | 1.654 |

The SU(2) couplings fall below $1$ after one step for $\beta\le2.25$ and after two steps for $\beta\le4.00$, while the U(1) couplings stay above $1.011$. The same file records conditional susceptibilities of the resampled fine field between $0.73$ and $2.04$ for cold, hot and $\pi$-flux block fields at $\beta\le2.25$. These are estimates from finite samples, not bounds, and no Lean statement depends on them.

## Lean

| File | Content |
|---|---|
| [BalabanBlocking.lean](lean/BalabanBlocking.lean) | The library root |
| [ForestDecoupling.lean](lean/BalabanBlocking/ForestDecoupling.lean) | Gauge fixing on forests, polymer factorization, the $K_{1,2,2,2}$ table, the tree recursion bound |
| [UnitKernel.lean](lean/BalabanBlocking/UnitKernel.lean) | Block combinatorics, covariance of the block link, the kernel, two-scale composition |
