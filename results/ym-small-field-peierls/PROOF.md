# Small-field and large-field split for 4D SU(2) Wilson measures

This folder belongs to the project's approach to the mass gap of four-dimensional SU(2) Yang–Mills theory. It combines block gauge fixing ([WeakRGBlock4D.lean](../../ym/lean/MassGap/QuantumRigidity/WeakRGBlock4D.lean)), the Weitzenböck constant ([S3Weitzenbock.lean](../../ym/lean/MassGap/ScaleAnomaly/S3Weitzenbock.lean)) and a scale recursion ([QuantumGreenKuboUV.lean](../../ym/lean/MassGap/ScaleAnomaly/QuantumGreenKuboUV.lean)) with a two-region variance decomposition. The mass gap is not proved here: the analytic inputs listed under **Open** enter as hypotheses.

**Setting.** On the 4D lattice torus with sides $2L,2T$ let $\mathrm{SF}_\eta$ be the set of SU(2) configurations in which every plaquette satisfies $1-\tfrac12\operatorname{tr}U_p\le\eta$. Put $C_W=6(1+\sqrt2)$ and let $b_0$ be the one-loop coefficient used by the scale recursion, so that $1/(4b_0)=6\pi^2/11$ for SU(2).

**Proved.**

1. *Small fields.* Let $0\le\eta\le c_0^2/1800$, $c_0>0$ and $\beta>0$. For $U\in\mathrm{SF}_\eta$, every plaquette satisfies $1-\tfrac12\operatorname{tr}U_p\le\eta\le(c_0/2C_W)^2/2$. The configuration $U'$ obtained by gauge fixing along a spanning tree in each $2^4$ block is again in $\mathrm{SF}_\eta$, equals $1$ on tree links, and satisfies $|\operatorname{Im}U'_e|^2\le18\eta\le c_0^2/100$ on intra-block links. The numbers $2+(c_0-C_W\sqrt{2\eta})\beta$ are at least $2+(c_0/2)\beta>2$. (`smallField_weitzenbock_floor_4d`, `smallField_inverse_gap_bound_4d`)
2. *Large fields.* $\int_{\mathrm{SF}_\eta^c}e^{-\beta D(U)}\,dU\le e^{-\beta\eta}$ for the Wilson defect $D=\sum_p(1-\tfrac12\operatorname{tr}U_p)$ and the product Haar measure. (`su2_smallfield_peierls_4d`)
3. *Two regions.* For a probability measure, a measurable set $G$ with $p=\mu(G^c)$, and a square-integrable $f$,
$$
\operatorname{Var}f=(1-p)v_G+pv_B+p(1-p)(\mu_G-\mu_B)^2 .
$$
If $v_G\le E_G/\gamma_G$, $v_B\le E_B/\gamma_B$ and $(\mu_G-\mu_B)^2\le C_{br}E_{tot}$ with $E_{tot}=(1-p)E_G+pE_B$, then
$$
\operatorname{Var}f\le\big(\max(1/\gamma_G,1/\gamma_B)+p(1-p)C_{br}\big)E_{tot},
$$
and if moreover $E_B\le\kappa E_{tot}$ then $\operatorname{Var}f\le\big(1/\gamma_G+p\kappa/\gamma_B+p(1-p)C_{br}\big)E_{tot}$. The factor $\kappa$ cannot be dropped: if $E_G=0$ then $\kappa\ge1/p$. (`two_region_law_of_total_variance`, `two_region_poincare_worst_case`, `two_region_poincare_peierls_tilted`, `two_region_conditional_poincare_mixture`, `two_region_poincare_localization_sharpness`, `smallField_variance_decomposition_4d`)
4. *Scale recursion.* Suppose $\beta_j,C_j,\gamma_j$ satisfy $C_j\le1/\gamma_j+4(\beta_{j+1}/\beta_j)C_{j+1}$, the trajectory bounds of the one-loop flow, $C_K\le C_{UV}$, and
$$
\frac1{\gamma_j}\le\frac1{2+c_1\beta_j}+A_Pe^{-c_P\beta_j}A_Be^{\alpha_B\beta_j}.
$$
If $\alpha_B<c_P+1/(\kappa b_0)$ then $\beta_0C_0\le4^K(\beta_{UV}C_{UV}+M)$ with an explicit $M$ independent of $K$. For SU(2) the condition reads $\alpha_B<c_P+6\pi^2/11$. (`peierls_tilted_subexp_barrier_recursion`, `su2_peierls_tilted_ceiling_gt`, `peierls_tilted_superexp_beats_ceiling_lift`)
5. *Conditional continuum gap.* If a continuum Osterwalder–Schrader system is the scaling limit of discrete systems whose transfer gaps satisfy $m_k\ge(\beta_0C_0)^{-1/2}$, and the hypotheses of item 4 hold along the tuned lattice spacings, then the continuum semigroup has a positive gap. (`peierls_tilted_subexp_continuum_gap`, `su2_peierls_tilted_continuum_gap`, `su2_smallfield_peierls_4d`)
6. *Curvature reserve.* $\lambda+2/\beta>0$ exactly when $\lambda>-2/\beta$, while for U(1) the condition is $\lambda>0$. Exponentially small large-field terms $A_Pe^{-c_P\beta}A_Be^{\alpha_B\beta}$ with $\alpha_B<c_P$ fall below any $\varepsilon$ once $\beta\ge\log(1+A_PA_B/\varepsilon)/(c_P-\alpha_B)$. (`ricci_boosted_be_threshold_su2_vs_u1`, `peierls_beats_subpeierls_exp_island_beta_uv`)

**Open.** These enter the main theorems as hypotheses.

1. Conditional Poincaré inequalities for the blocked 4D Gibbs measure: $v_G\le E_G/\gamma_G$ with $\gamma_G\ge2+(c_0/2)\beta$ on the small-field set, the large-field bound $1/\gamma_B\le A_Be^{\alpha_B\beta}$ and the bridge bound $C_{br}\le A_{br}e^{\alpha_B\beta}$ with $\alpha_B<c_P+6\pi^2/11$. The lower bound in item 1 is an inequality between numbers; it is not shown to bound a Hessian of the action.
2. Non-concentration of the lowest mode, $E_B\le\kappa E_{tot}$.
3. The two-scale step inequality, the trajectory bounds and the anchor at the ultraviolet end for the 4D SU(2) Wilson action.
4. Construction of the continuum limit along the tuned spacings and the mass comparison $m_k\ge(\beta_0C_0)^{-1/2}$.

## Proof

**Step 1. Small fields.** The bound $\eta\le c_0^2/1800$ gives $\eta\le(c_0/2C_W)^2/2$ because $2C_W<30$, and then $C_W\sqrt{2\eta}\le c_0/2$. Gauge transformations conjugate plaquette holonomies and preserve their traces, so $U'\in\mathrm{SF}_\eta$. The link bound $|\operatorname{Im}U'_e|^2\le18\eta$ after tree fixing comes from the block gauge-fixing module. (`su2_4d_weitzenbock_explicit_aperture`, `blockTreeGauge4D_smallField_link_bounds`, `smallField_weitzenbock_floor_4d`)

**Step 2. Large fields.** Off $\mathrm{SF}_\eta$ some plaquette has $1-\tfrac12\operatorname{tr}U_p>\eta$, so $D(U)>\eta$ and the integrand is at most $e^{-\beta\eta}$. The Haar measure has mass one. (`su2_smallfield_peierls_4d`)

**Step 3. Two regions.** Condition on $G$ and $G^c$ and expand the square around the overall mean. Insert the three hypotheses term by term. (`two_region_law_of_total_variance`, `two_region_poincare_peierls_tilted`)

**Step 4. Recursion.** Multiply the step inequality by $\beta_j$ and unroll it. Each step contributes $\beta_j/\gamma_j$, which the hypothesis bounds by $1/c_1$ plus an exponential term with rate $\max(0,\alpha_B-c_P)$. Along the one-loop trajectory $\beta_j$ grows at most linearly in $K-j$ with slope $2\kappa b_0\log2$, and the factor $4^{-(K-j)}$ makes the series converge when $r=e^{\max(0,\alpha_B-c_P)\cdot2\kappa b_0\log2}/4<1$, which is the condition on $\alpha_B$. (`peierls_tilted_subexp_barrier_recursion`)

**Step 5. Continuum gap.** The bound on $K$ gives $4^K\le4e^{(\beta_0-\beta_{UV})/(\kappa b_0)}$, so Step 4 yields $\beta_0C_0\le4M'e^{(\beta_0-\beta_{UV})/(\kappa b_0)}$ with $M'=\beta_{UV}C_{UV}+M$. With the tuning $a_k\le a_0e^{-(\beta_0-\beta_{UV})/(2\kappa b_0)}$ and $m_k\ge(\beta_0C_0)^{-1/2}$ this gives $m_k\ge\Delta a_k$ with $\Delta=(4M')^{-1/2}/a_0$. The scaling hypothesis transfers this bound to the continuum semigroup. $\qquad\blacksquare$ (`peierls_tilted_subexp_continuum_gap`)

## Lean

| File | Content |
|---|---|
| [SmallFieldPeierls.lean](lean/SmallFieldPeierls.lean) | All statements and proofs of this folder |
