# Gauge frames and holonomy on graphs, with lemmas for the dual Thomson bound

This folder transfers the spanning-tree gauge frames used for [DP colouring](../kaul-mudrock-dp-coloring/) to lattice gauge fields, and proves algebraic lemmas for the dual Thomson variational bound of the four-dimensional SU(2) Yang–Mills programme in [ym](../../ym/).

**Result.** Let $\Gamma$ be a directed graph with vertex set $V$ and edge set $E$, $G$ a group, $U\colon E\to G$ a connection and $g\colon V\to G$ a gauge transformation acting by $U_e\mapsto g(\mathrm{src}\,e)\,U_e\,g(\mathrm{dst}\,e)^{-1}$ (`gaugeAct`).

1. Gauge transformations form a group action, and the holonomy along a walk from $u$ to $v$ transforms as $\mathrm{hol}\mapsto g(u)\,\mathrm{hol}\,g(v)^{-1}$. (`gaugeAct_group_law`, `pathHol_gaugeAct`)
2. Fix a root and a walk from the root to every vertex (`TreeFrame`), and let $h(v)$ be the holonomy along the walk to $v$. The reduced connection $h\cdot U$ is invariant under every gauge transformation with $g(\mathrm{root})=1$, and equals $1$ on every edge that extends the walk to its source into the walk to its target. (`treeHol_gaugeAct`, `treeReduce_gauge_invariant`, `treeReduce_eq_one_on_tree_edge`)
3. The quaternion group $Q_8$ embeds in $SU(2)$; the commutator $[i,j]$ maps to $-1$, a nontrivial central element; and every homomorphism from $Q_8$ to an abelian group, such as $U(1)$, kills $[i,j]$. (`q8HomSU2_injective`, `q8_center_vortex_commutator`, `abelian_kills_q8_commutator`)
4. The adjoint action of $SU(2)$ on $\mathfrak{su}(2)\cong\mathbb R^3$ is a representation by isometries preserving inner products, and $\sum_a\langle e_a,-2\,e_a\times v\rangle=0$. (`su2Ad_one`, `su2Ad_mul`, `su2Ad_isometry`, `su2Ad_inner_invariant`, `su2Ad_deriv_trace_zero`) Hence the field obtained by transporting a fixed field $W_*$ along the tree frame has the same energy as $W_*$, and its pairing with any gauge-covariant gradient is invariant under root-fixing gauge transformations. (`treeFlux`, `treeFlux_energy_eq`, `treeFlux_pairing_gauge_invariant`)
5. Lemmas for the dual Thomson bound, each with the key estimates as hypotheses:
   - if $u$ is the orthogonal projection of $W$ onto a subspace orthogonal to the range of $G$, then the dual Thomson bound holds with $W$ replaced by $W-u$, and $\|W-u\|^2=\|W\|^2-\|u\|^2$ (`dgtg_silent_removal_improves_dual_thomson`);
   - for every symmetric $H$ with right inverse $H^{-1}$ and every $Q_2$, the vector $w_1=\tfrac12H^{-1}Q_2u$ satisfies $\tfrac12\beta\langle u,Q_2u\rangle-\beta\langle Hu,w_1\rangle=0$ (`sylvester_quadratic_commutator_cancellation`);
   - if $H^{-1}$ is diagonal in the colour index and $Q_2$ vanishes on equal colours, then $\operatorname{tr}(\tfrac12H^{-1}Q_2)=0$ (`color_antisymmetric_trace_zero`);
   - for $\theta_0(\beta)=\big(2+\sqrt{C_0/(\beta\lambda)}\big)^2$ and $\theta_1(\beta)=\big(\sqrt{4+C_W/\beta}+\sqrt{C_r/(\beta^2\lambda)}\big)^2$ with positive constants, $\theta_0\ge4+4\sqrt{C_0/(\beta\lambda)}$, $\theta_1\le4+K/\beta$ for $\beta\ge1$ with an explicit $K$, and $\theta_1<\theta_0$ for all large $\beta$ (`dual_thomson_sqrt_to_inv_beta`);
   - given a scaling sequence of lattice systems with transfer gaps and a multiscale dual Thomson recursion along an asymptotically free coupling trajectory, the continuum system has a spectral gap (`dual_thomson_af_continuum_gap`).

The lemmas in item 5 do not prove the estimates they assume. In particular the constants $C_W$, $C_r$ are not derived for the Wilson action, the identity for $w_1$ holds for any symmetric invertible $H$ and is not tied to a specific Hessian, and the divergence of the transported field on $(S^3)^E$ is not formalized beyond the pointwise trace identity of item 4.

## Proof

**Step 1. Holonomy.** The action law is a direct computation. For a walk, induct on its length: each edge contributes $g(\text{start})\,U\,g(\text{end})^{-1}$ and the inner factors cancel. (`edgeHol_gaugeAct`, `pathHol_gaugeAct`)

**Step 2. Tree reduction.** With $g(\mathrm{root})=1$, item 1 gives $h_{g\cdot U}(v)=h_U(v)\,g(v)^{-1}$, so the factors of $g$ cancel in $h\cdot(g\cdot U)$. On an edge $e$ whose target walk is the source walk followed by $e$, $h(\mathrm{dst}\,e)=h(\mathrm{src}\,e)\,U_e$ and the reduced value is $1$. (`treeHol_root`, `treeHol_gaugeAct`, `pathHol_append`)

**Step 3. Quaternions.** $Q_8$ is listed with its multiplication table and sent to unit quaternions; injectivity and the commutator are checked by cases. In an abelian group the image of $iji^{-1}j^{-1}$ is $1$. (`q8HomSU2`)

**Step 4. Adjoint transport.** The adjoint action is $v\mapsto qvq^{-1}$ on pure imaginary quaternions; it is multiplicative and preserves the norm. The trace identity is the vanishing of the diagonal of a cross product. Transport by an isometry preserves each edge's energy, and under a root-fixing gauge transformation both the gradient and the transported field are rotated by the same $g(\mathrm{dst}\,e)$. (`su2Ad_expand`, `treeFlux_pairing_gauge_invariant`)

**Step 5. The bound lemmas.** The projection lemma uses $\langle W-u,u\rangle=0$, the silent condition $\langle Gf,u\rangle=0$, and the dual Thomson bound from the Yang–Mills library (`dual_thomson_greenkubo_bound`). The identity for $w_1$ is $\langle Hu,H^{-1}Q_2u\rangle=\langle u,H^{\mathsf T}H^{-1}Q_2u\rangle=\langle u,Q_2u\rangle$. The trace lemma sums only products with one factor zero. The comparison of $\theta_0,\theta_1$ expands the squares and takes $\beta_*=\max\big(1,(K/\alpha+1)^2\big)$ with $\alpha=4\sqrt{C_0/\lambda}$. The continuum statement combines the assumed step and asymptotic freedom bounds and applies the existing continuum gap theorem (`quantum_greenkubo_subexp_continuum_gap`). $\qquad\blacksquare$

## Numerical observations

The C programs [tree_one_loop.c](c/tree_one_loop.c), [divergence_w1.c](c/divergence_w1.c), [one_loop.c](c/one_loop.c), [langevin_w2.c](c/langevin_w2.c) and [u1_control.c](c/u1_control.c) run conditional Langevin samples of four-dimensional SU(2) on small periodic lattices with a spanning-tree frame in each $2^4$ block, and measure the residual energy $E_r$ of the transported field $W_{\mathrm{tree}}$ and of the corrected field $W_{\mathrm{tree}}+W_1$. They include the shared code `ym/experiments/dual_thomson.c`. These are observations, not proofs.

| Lattice | $\beta$ | $E_r(W_{\mathrm{tree}})$ | $E_r(W_{\mathrm{tree}}+W_1)$ | $\beta\,E_r$ |
| --- | ---: | ---: | ---: | ---: |
| $L=4$ | 50 | 33.51 | 10.92 | 546 |
| $L=4$ | 500 | 32.62 | 1.062 | 531 |
| $L=4$ | 5000 | 36.18 | 0.0968 | 484 |
| $L=6$ | 500 | 32.40 | 0.881 | 441 |
| $L=2$, divergence of $W_1$ included | 5000 | 29.63 | 0.0750 | 375 |

The tree-frame residual stays of order one while the corrected residual behaves like $C/\beta$ with $C$ between about $375$ and $550$ on these lattices; nothing is shown about larger volumes. For the U(1) control the quadratic term $Q_2$ vanishes and all residuals are zero to rounding.

## Lean

| File | Content |
|---|---|
| [DPHolonomy.lean](lean/DPHolonomy.lean) | Holonomy on graphs, tree frames, $Q_8\subset SU(2)$, adjoint transport and the dual Thomson lemmas |
| [Audit.lean](lean/DPHolonomy/Audit.lean) | Axiom reports for the main statements |
