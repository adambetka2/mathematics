# Frequency selection and null dust limits beyond symmetry

[Huneau and Luk](https://arxiv.org/abs/2506.21779) approximate small localized $U(1)$-symmetric solutions with null dust by vacuum solutions, and the question is to remove the symmetry. Their frequency selection is in [§§4.6–5](https://arxiv.org/pdf/2506.21779#page=17): Definitions 4.12–4.13 require simultaneous separation of spatial and null interactions, and Lemma 4.16 selects frequencies by successive domination.

This folder proves the algebraic and linear ingredients without symmetry. The nonlinear vacuum construction beyond $U(1)$ symmetry is not proved.

**Result 1 (finite selection).** Let $I$ and $J$ be finite, $\delta>0$, $d\ge1$ and $d\delta>4$. For each $j\in J$ let $F_j$ be a function of weights $x\in\mathbb R^I$ of one of two kinds: $F_j=L(Ax)$ with $A$ linear, $L$ a linear form and $|L(Ae_i)|\ge\delta$ for some $i$; or $F_j=B(Ax,Ax)$ with $B$ bilinear, $B(Ae_i,Ae_i)=0$ and $|B(Ae_i,Ae_j)+B(Ae_j,Ae_i)|\ge\delta$ for some $i,j$. Then there are weights $`x_i\in[d,\,d(2|J|+1)]`$ with $|F_j(x)|>1$ for all $j$. The threshold $1$ can be replaced by any $\mu>0$ with $4\mu<d\delta$.

**Result 2 (continuum of points).** If such families depend on a point $x$ of a compact set $S$, separation at the points of a finite $\varepsilon$-net together with an oscillation bound gives one choice of weights that separates at every point of $S$; on a ball a Lipschitz bound suffices, with the weight box still of size linear in $|J|$.

**Result 3 (lacunary weights).** Let $w$ be positive with $w_{k+1}\ge Rw_k$. If the coefficients satisfy $|c_a|\le C$, $|c_m|\ge1$ at the top index $m$, and the entries are bounded by $M$, then
```math
\Big|\sum_ac_aw_av_a\Big|\ge\tfrac\delta2\,w_m\quad\text{if }2CM\le(R-1)\delta,\ |v_m|\ge\delta,
```
and the analogous null quadratic bound $`\tfrac\delta2\,w_mw_p`$ holds if $R\ge2$ and $8C^2M\le(R-1)\delta$. The ratio condition involves $C$, $M$, $\delta$ only, not the number of beams. For continuous nondegenerate families on a compact space, one geometric sequence $w_a=w_0R^a$ separates all such combinations at every point.

**Result 4 (null geometry).** For future null covectors $\xi,\zeta$ in $\mathbb R^{1+n}$ with spatial parts $|\vec\xi|,|\vec\zeta|$ and unit directions $\hat\xi,\hat\zeta$,
```math
\eta(\xi,\zeta)=-\tfrac12\,|\vec\xi|\,|\vec\zeta|\,\|\hat\xi-\hat\zeta\|^2 ,
```
which is negative when the directions differ. Hence finitely many continuous families of future null covectors with pairwise distinct directions satisfy the hypotheses of Results 1 and 3.

**Result 5 (polarizations and weak limit).** Every future null covector $\xi\in\mathbb R^{1+3}$ has an orthonormal pair $E_+(\xi),E_\times(\xi)$ of transverse traceless polarizations. Let $\xi_a$ be finitely many pairwise distinct future null covectors, $f_a\ge0$ and $\varphi_a$ angles, and put
```math
h_\lambda(x)=\lambda\sum_a\sqrt{8f_a}\,e(\xi_a,\varphi_a)\cos(\xi_a\cdot x/\lambda),\qquad e=\cos\varphi\,E_++\sin\varphi\,E_\times .
```
The flat-space quadratic stress $`\tfrac14\,\partial_\mu h^{\alpha\beta}\,\partial_\nu h_{\alpha\beta}`$ equals $`\sum_af_a\,\xi_{a\mu}\xi_{a\nu}`$ plus oscillating cosines with frequencies $2\xi_a$ and $\xi_a\pm\xi_b$, and against every compactly supported $C^1$ test function it converges to the null dust $`\sum_af_a\,\xi_a\otimes\xi_a`$ with error $O(\lambda)$.

## Proof

**Step 1. Pivots.** A linear test changes along the coordinate $i$ at a constant rate $L(Ae_i)$. A null quadratic test changes along $i$ at a rate that is itself linear, with constant rate along $j$ given by the mixed coefficient. (`Interaction.sep`)

**Step 2. Counting on a grid.** Use the grid of $2|J|+1$ values $d,2d,\dots$ in each coordinate. A failed test is covered by at most two sets, each meeting every grid line in the pivot direction at most once; for a quadratic test the second set accounts for a small first rate. (`thin`, `cover`) Injecting each such set times the coordinate grid into the full grid and counting leaves a good point. This proves Result 1. (`escape`, `selection`, `finite_interactions`, `selection_margin`, `finite_interactions_margin`)

**Step 3. Nets and balls.** Apply Step 2 to the tests at all points of the net at once, and move from a net point to nearby points with the oscillation bound. This proves Result 2. (`exists_eps_net`, `compact_net_selection`, `local_ball_continuum_selection`)

**Step 4. Successive domination.** In a lacunary sequence the sum of all earlier terms is at most $w_m/(R-1)$, so the top term dominates. In the quadratic case the top pair $(m,p)$ dominates because $B_{mm}=0$. Compactness gives uniform $\delta$ and $M$. This proves Result 3. (`lacunary_sum_lt_le`, `lacunary_linear_lower`, `lacunary_null_quadratic_lower`, `compact_continuum_lacunary_selection`)

**Step 5. Null covectors.** For future null covectors the time component equals the spatial length, which gives the chordal formula and a lower bound from an angle separation. (`minkInner_futureNull_eq_chordal`, `minkInner_futureNull_neg_of_ne_dir`, `minkInner_futureNull_sep_bound`) This yields Result 4. (`non_u1_null_beam_separation`, `non_u1_interaction_square`)

**Step 6. Polarizations.** An orthonormal screen frame orthogonal to $\vec\xi$ gives $E_\pm$ by the usual plus and cross combinations; both are symmetric, purely spatial, traceless and transverse. (`screenFrame_orthonormal`, `polPlus_isTT`, `polCross_isTT`, `polBasis_orthonormal`, `polAngle_isTT_and_unit`, `polBasis_linearIndependent`)

**Step 7. Weak limit.** Differentiating $h_\lambda$ and using product-to-sum formulas and orthonormality of the polarizations gives the decomposition. (`pd4_gwAnsatz`, `burnett_stress_energy_decomp`) Integrating by parts once, a cosine with nonzero frequency $v$ against a $C^1$ test function is bounded by $\lambda/|v_j|$ times the $L^1$ norm of a derivative. Distinct future null covectors make $2\xi_a$ and $\xi_a\pm\xi_b$ nonzero. This proves Result 5. $\qquad\blacksquare$ (`oscillatory_integral_bound`, `burnett_weak_limit`)

## What remains

The selection results fix a finite set of directions; passing to an uncountable continuum of null directions is not done. Result 5 is the linearized flat-space computation; constructing nonlinear vacuum solutions of the Einstein equations without $U(1)$ symmetry whose weak limit is the null dust remains open.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/ReverseBurnett/Statement.lean) | Pivots, separation and the selection statement |
| [Proof.lean](lean/ReverseBurnett/Proof.lean) | Grid counting |
| [Interactions.lean](lean/ReverseBurnett/Interactions.lean) | Linear and null quadratic tests |
| [Continuum.lean](lean/ReverseBurnett/Continuum.lean) | Margins, nets, balls and lacunary selection |
| [LorentzTt.lean](lean/ReverseBurnett/LorentzTt.lean) | Null geometry, polarizations and the weak limit |
| [Audit.lean](lean/ReverseBurnett/Audit.lean) | Result 1 in full, with axiom reports |
