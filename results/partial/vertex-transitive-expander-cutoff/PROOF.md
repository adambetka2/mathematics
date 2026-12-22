# Varentropy of heat kernels on vertex-transitive expanders

Peres's conjecture (2004) states that the continuous-time simple random walk on a sequence of finite, connected, vertex-transitive graphs with bounded degree and spectral gap bounded below has total-variation cutoff. [Salez](https://arxiv.org/abs/2307.10066) showed that on expanders cutoff is governed by the varentropy $V(p_t)=\mathrm{Var}_{p_t}(-\log p_t)$ of the heat kernel at the mixing time, which is of order $\log N$: cutoff holds when $V(p_t)=o((\log N)^2)$. This folder proves varentropy and entropy inequalities for reversible chains, vertex-transitive chains and Cayley walks, and three obstructions. The conjecture remains open.

Notation: $K$ is a symmetric stochastic matrix on a finite set, $L=K-I$, $p_t=e^{tL}\delta_o$, $\ell_t=-\log p_t$, $H(t)$ the entropy of $p_t$, $\mathcal E_\mu(f)=\frac12\sum_{x,y}\mu(x)K(x,y)(f(y)-f(x))^2$, and $\alpha$ the smallest nonzero entry of $K$. For a Cayley walk, $P^R_s$ and $P^L_s$ are the right and left heat semigroups.

**Proved.**

1. Martingale formula and window. $V(p_t)=\int_0^t2\,\mathcal E_{p_{t-s}}(e^{sL}\ell_t)\,ds$. For a probability $\mu>0$ with $D=\mathrm{KL}(\mu\,\|\,\mathrm{unif})$ and $W=\sqrt{V(\mu)/\varepsilon}$: if $D\ge W+\log(1/\varepsilon)$ then $\mathrm{TV}(\mu,\mathrm{unif})\ge1-2\varepsilon$, and $\mathrm{TV}(e^{sL}\mu,\mathrm{unif})\le\varepsilon+\frac12e^{-\gamma s}e^{(D+W)/2}$ when $\gamma$ is the spectral gap.
2. Fisher bounds. $2\,\mathcal E_{p_t}(\ell_t)\le4\log^2(1/\alpha)+4(t+1)/t^2$, and $\sum_x(Lp_t)(x)^2/p_t(x)\le1/t$ for every reversible chain.
3. Weakly symmetric graphs. If for every $g$ some automorphism fixes $o$ and sends $g\cdot o$ to $g^{-1}\cdot o$, then $V(p_t)\le\big(4\log^2(1/\alpha)+4(t+1)/t^2\big)\,t$.
4. Cayley walks. The twisted Bakry–Émery inequality $\Gamma_L(P^R_sf)\le P^R_s\Gamma_L(f)$ holds with curvature $0$, and $V(p_t)\le\frac{10}3t\,\mathcal E_{p_t}(\ell_t)+\frac{64}3\mathcal D_t$, where $\mathcal D_t$ measures the odd part $\tilde\delta_s=\frac12(P^R_s\ell_t-P^L_s\ell_t)$. The surface $F(a,b)=\mathrm{Var}_{p_{t-a-b}}(P^R_aP^L_b\ell_t)$ is supermodular; $\mathbb E|\tilde\delta_s|\le H_1(p_t)-H_2(p_t)$, the gap between Shannon and Rényi-2 entropy.
5. Vertex-transitive entropy. $H(s+t)\le H(s)+H(t)$, the increments $H(u+h)-H(u)$ decrease in $u$, $H'$ is nonincreasing and $H''\le0$.
6. Local KL production. $V'(u)=2\mathcal E_{p_u}(\ell_u)-4H'(u)+2\,\mathrm{Cov}_{p_u}(\ell_u,R_u)$ with $R_u\ge0$; the first part is $\le0$ when neighbouring values of $p_u$ differ by a factor at most $e^3$; and a Bihari bound for $\sqrt V$ follows.
7. Surprisal concentration. $\mathbb E_\mu|-\log\mu-H(\mu)|\le2(H_1-H_2)(\mu)+2/e$; on vertex-transitive chains $\mathbb E|I(ku)-H(ku)|\le\sqrt{kV(u)}+2(kH(u)-H(ku))$; and item 1 holds with $W=\mathbb E_\mu|-\log\mu-H(\mu)|/\varepsilon$.
8. Products. Entropy and varentropy add under weighted Cartesian products.
9. Obstructions. (a) A local Poincaré constant at $\mu$ is at most $1/(2\,\mathrm{Var}_\mu r)$ for every $1$-Lipschitz $r$. (b) On $\{0,1\}^{2M}$, $M\ge16$, there is a function invariant under reversal, $1$-Lipschitz under shifts, with variance at least $M^2/304$. (c) Adding teleportation, $(1-p)K+p\cdot\mathrm{unif}$, keeps vertex-transitivity and enlarges the spectral gap, but the ratio of the times at which the distance is $1-\varepsilon$ and $\varepsilon$ stays at least $\log\frac{1-\delta}\varepsilon\big/\log\frac1{1-\varepsilon}>1$ while the original chain is still $(1-\delta)$-far.

**Open.** Peres's conjecture. Lean does not assemble a cutoff theorem for a sequence of graphs. With Salez's criterion and $t_{\mathrm{mix}}\asymp\log N$, item 3 gives $V=O(\log N)$ at the mixing time and hence cutoff for weakly symmetric bounded-degree expanders; that deduction is not formalized. For general vertex-transitive expanders it would suffice to show $\mathcal D_t=o(t\log N)$, or $\frac1t\int_1^t\sqrt{\mathrm{Var}_{p_u}(R_u)}\,du\to0$.

## Proof

**Step 1. Semigroup.** The heat kernel is the Poisson series $\sum_ke^{-t}\frac{t^k}{k!}K^k$; it is nonnegative, stochastic, differentiable, and positive on reachable pairs (`heatKernel_poisson_hasSum`, `heatKernel_nonneg`, `heatKernel_row_sum`, `heatKernel_hasDerivAt`). Differentiating $s\mapsto\sum_xp_{t-s}(x)(e^{sL}\ell_t)(x)^2$ gives the martingale formula (`martingale_second_moment_hasDerivAt`, `varentropy_eq_integral_dirichlet`). Chebyshev on $-\log\mu$ gives the lower bound of item 1, and $L^2$ contraction by the gap gives the upper bound (`spectral_gap_l2_contraction`, `varentropy_to_tv_window`).

**Step 2. Fisher bounds.** With $f_-(u)=(\max(0,-\log u))^2$ and its supporting tangent, a Poisson shift bound $\sum_zp_t(y,z)^2/p_t(x,z)\le K(x,y)^{-1}(1+1/t)$ controls the negative part of $\log(p_t(y)/p_t(x))$ (`fMinus_tangent`, `poisson_shift_chi2_bound`, `universal_fisher_bound`). For the time-Fisher bound, $(Lp_t)/p_t$ is the conditional expectation of $K_t/t-1$ for the Poisson number of steps $K_t$, whose variance is $1/t$; Cauchy–Schwarz gives the bound (`universal_time_fisher_bound`).

**Step 3. Weakly symmetric graphs.** The symmetry makes $e^{sL}\ell_t$ invariant under $g\mapsto g^{-1}$ on the group, so the odd part vanishes and each integrand of Step 1 is at most $2\mathcal E_{p_t}(\ell_t)$; Step 2 finishes. (`weakly_symmetric_varentropy_bound`)

**Step 4. Left and right.** On a group, right multiplication by the step law commutes with left translations, which gives the twisted Bakry–Émery inequality (`twisted_bakry_emery_pointwise`, `twisted_bakry_emery_dirichlet`). Splitting $P^R_s\ell_t$ into its parts even and odd under inversion gives an exact identity and the bound of item 4 (`exact_lr_varentropy_identity`, `inversion_defect_varentropy_bound`, `zero_defect_sharp_varentropy`). Applying the inequality in both directions gives supermodularity, and with $F(0,0)=V(p_t)$ the bound $F(a,0)+F(t-a,0)\le V(p_t)$ (`right_twisted_bakry_emery_pointwise`, `lr_surface_supermodular`, `martingale_first_half_dominance`). A Duhamel formula bounds $\tilde\delta_s$ by $(s/2)^2\,\mathbb E_{p_t}[((L_R-L_L)\ell_t)^2]$ (`inversion_defect_duhamel`, `inversion_defect_l2_le_odd_entropy_prod`, `middle_insertion_chi2_bound`). The Jensen gaps $J^R_s=P^R_s\ell_t-\ell_{t+s}\ge0$ and $J^L_s$ satisfy $2\tilde\delta_s=J^R_s-J^L_s$, have equal means, and the mean is at most $H(p_t)+\log p_{2t}(o,o)=H_1-H_2$ (`jensenGapR_nonneg`, `inversion_defect_eq_jensen_gap_diff`, `jensen_gap_mean_le_renyi_gap`).

**Step 5. Entropy.** By transitivity, $H(u+h)-H(u)$ is the mutual information of $X_h$ and $X_{u+h}$, which decreases in $u$ by data processing for relative entropy. This gives subadditivity, monotone $H'$ and $H''\le0$, with the explicit formula for $H''$. (`kl_data_processing`, `vt_entropy_diminishing_increments`, `vt_entropy_subadditive_real`, `vt_entropy_deriv_antitone`, `ent_second_hasDerivAt`, `vt_entropy_second_deriv_nonpos`)

**Step 6. Local KL.** With $R_u(x)=\sum_yK(x,y)\Psi\big(p_u(y)/p_u(x)\big)$, $\Psi(r)=r-1-\log r\ge0$, eliminating $(Lp_u)/p_u$ by $\mathrm{Cov}(\ell_u,(Lp_u)/p_u)=H'(u)$ gives the ODE of item 6 (`localKLProd_nonneg`, `varentropy_hasDerivAt_local_kl`). On each edge $s(e^s+1)\le4(e^s-1)$ for $0\le s\le3$, which gives the sign of the drift (`dirichlet_sub_four_entDeriv_nonpos_of_ratio`). A Bihari inequality for $\sqrt V$ integrates the ODE (`bihari_sqrt_bound`, `varentropy_le_local_kl_bihari`).

**Step 7. Concentration.** Since $-\log\mu-H$ has mean zero, its absolute mean is twice the mean of its negative part, which is bounded through $\log\sum\mu^2\ge\sum\mu\log\mu$ and a convexity estimate (`l1_surprisal_le_renyi2_gap`). On a vertex-transitive chain the path of $k$ steps of length $u$ gives the subadditive concentration, and Markov's inequality replaces Chebyshev in the window lemma (`vt_endpoint_kl_bound`, `vt_entropy_subadditive`, `vt_subadditive_l1_concentration`, `l1_surprisal_to_tv_window`).

**Step 8. Products.** The heat kernel of a weighted product is the product of the rescaled heat kernels. (`prodKernel_heatKernel_eq`, `product_ent_add`, `product_varentropy_add`)

**Step 9. Obstructions.** (a) Test the local Poincaré inequality with $r$, whose Dirichlet energy is at most $\frac12$ (`local_poincare_obstruction`). (b) The run statistic `runDist` is reversal invariant and shift-Lipschitz, and an explicit count bounds its variance below (`runDist_rev`, `runDist_shift_lip`, `shift_lipschitz_barrier`). (c) The teleporting heat kernel is $e^{-pt}$ times the original at time $(1-p)t$ plus a uniform part, which gives the two distances exactly. $\qquad\blacksquare$ (`telRevKernel_transitive`, `telRevKernel_spectral_gap`, `telRevKernel_heatKernel_eq`, `telRevKernel_tv_exact`, `telRevKernel_no_cutoff`)

## Numerical experiments

[verify_cutoff.py](experiments/verify_cutoff.py) checks the inequalities of items 1 to 9 numerically on Cayley and coset graphs of $\mathrm{PSL}_2(p)$, $\mathrm{SL}_2$ and related groups, on weakly symmetric graphs, and on teleporting chains. It also finds that two natural monotonicity statements fail on an unweighted Cayley graph of $\mathrm{PSL}_2(\mathbb F_{11})$: $A_t(s)\le A_t(0)$ for the integrand of Step 1, and $\mathrm{Cov}(\ell_u,L\ell_u)\le0$. On the same graphs the drift in Step 6 vanishes for bounded-degree expanders and stays positive for teleporting chains.

The other scripts explore further mechanisms numerically:

| Script | What it computes |
|---|---|
| [mechanisms.py](experiments/mechanisms.py) | Pathwise Dynkin identities, scaling of the left–right defect, and a shift identity from data processing |
| [counterexamples.py](experiments/counterexamples.py) | Varentropy profiles on asymmetric Cayley and coset graphs of $\mathrm{PSL}_2(p)$, $\mathrm{SL}_3(\mathbb F_3)$, Margulis graphs and symmetric groups; no bimodal profile was found |
| [diagonal.py](experiments/diagonal.py) | The diagonal of the surface $F$, the formula for $H''$, and finite-scale subadditive concentration |
| [track_a.py](experiments/track_a.py) | The same quantities on lamplighter graphs, concavity of the entropy profile, and one-sided against two-sided Poincaré constants |
| [backward_bregman.py](experiments/backward_bregman.py) | A backward-martingale formula for the surprisal and a Bregman form of $H'(u)-H'(s)$ |
| [varentropy.py](experiments/varentropy.py), [varentropy_counterexample.py](experiments/varentropy_counterexample.py) | Exact varentropy on lamplighters, tori and Margulis graphs, and Monte Carlo estimates on wreath products $\mathbb Z_q\wr(\mathbb Z_L\times(\mathbb Z/k)^3)$ |

The wreath products have bounded degree but no uniform spectral gap. The Monte Carlo estimates of a two-event lower bound suggest $V(p_t)$ of order $t^2$ there, so a varentropy bound $o(t^2)$ cannot hold without the spectral gap. These estimates are statistical, not proofs.

## Lean

| File | Content |
|---|---|
| [Basic.lean](lean/ExpanderCutoff/Basic.lean) | Heat kernels, the martingale formula, the gap contraction and the window lemma |
| [FisherHarnack.lean](lean/ExpanderCutoff/FisherHarnack.lean) | Fisher bounds and the local Poincaré obstruction |
| [LeftRight.lean](lean/ExpanderCutoff/LeftRight.lean) | Twisted Bakry–Émery, the inversion-defect bound and weakly symmetric graphs |
| [Subadditive.lean](lean/ExpanderCutoff/Subadditive.lean) | Endpoint bounds, subadditivity and surprisal concentration |
| [Teleportation.lean](lean/ExpanderCutoff/Teleportation.lean) | Teleporting chains without cutoff |
| [Advanced.lean](lean/ExpanderCutoff/Advanced.lean) | Entropy and varentropy derivatives, the Bihari bound, supermodularity, Duhamel bounds, products and the run statistic |
| [Parabolic.lean](lean/ExpanderCutoff/Parabolic.lean) | Time-Fisher bound, entropy concavity, local KL production, Jensen gaps and the Rényi bound |
| [ExpanderCutoff.lean](lean/ExpanderCutoff.lean) | Library root |
| [Audit.lean](lean/Audit.lean) | Axiom reports |

[verify.sh](verify.sh) runs the repository checks and the numerical suite.
