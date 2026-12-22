# Higher order operators: second order isometric maps, differential Waring forms and Monge–Ampère systems

Gromov asks for the dimension at which [second order isometric maps](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) (questions 73–74) and [sums of powers of differentials](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=9) (questions 13–15 and [53](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48)) become flexible. The third operator is the von Kármán system behind the Monge–Ampère flexibility of [Cao, Hirsch and Inauen](https://arxiv.org/abs/2210.04363).

Write $s_{n,p}=\binom{n+p-1}{p}$ for the dimension of symmetric $p$-tensors on $\mathbb R^n$. The three operators, for smooth maps on $\mathbb R^n$, are as follows.

* For $f\colon\mathbb R^n\to\mathbb R^q$ put $g_{ij}=\langle\partial_if,\partial_jf\rangle$, $G_{ijkl}=\langle\partial_{ij}f,\partial_{kl}f\rangle$ and $`K=\mathrm{Sym}\,G`$, that is $K_{ijkl}=\tfrac13(G_{ijkl}+G_{ikjl}+G_{iljk})$. Then $\Psi_2(f)=(g,K)$, with threshold $q_2(n)=s_{n,2}+s_{n,4}$.
* $\Phi_p(f)=\sum_{a=1}^q(df^a)^{\otimes p}$, with threshold $s_{n,p}$.
* For $v\colon\mathbb R^n\to\mathbb R^k$ and $w\colon\mathbb R^n\to\mathbb R^n$ put $\mathrm{VK}(v,w)=\tfrac12(\nabla v)^{\top}\nabla v+\mathop{\mathrm{sym}}\nabla w$ and

  $`\displaystyle \mathrm{DH}(v)_{ijst}=\langle\partial_{is}v,\partial_{jt}v\rangle-\langle\partial_{it}v,\partial_{js}v\rangle,\qquad C_2(A)_{ijst}=\partial_{is}A_{jt}+\partial_{jt}A_{is}-\partial_{it}A_{js}-\partial_{js}A_{it}.`$

  The threshold is $k_0(n)=n(n-1)/2$.

An operator $\Phi$ is open at $X$ for compact sets $K\subset\mathop{\mathrm{int}}L$ if the following holds. For every $m$ and $r>0$ there are $s$ and $\varepsilon>0$ such that, for every smooth $X'$ that is $\varepsilon$-close to $X$ in $C^s$ on $L$, and every smooth admissible $e$ vanishing outside $K$ with $`\|e\|_{C^s}\le\varepsilon`$, there is a smooth $u$ vanishing outside $L$ with $`\|u\|_{C^m}\le r`$ and $\Phi(X'+u)=\Phi(X')+e$. Admissible means symmetric in the appropriate slots. A set of maps is generic if it is open and dense in the strong $C^\infty$ topology.

**Theorem A (second order isometric maps).** Let $n\ge1$.

1. $\Psi_2(f+u)=\Psi_2(f)+D\Psi_2(f)u+\Psi_2(u)$ exactly, and near a point $\Psi_2(f)$ determines the full tensor $G$.
2. If $q\le q_2(n)$, the linearization of $\Psi_2$ at a smooth map has no right inverse given by a linear differential operator with smooth coefficients near any point.
3. If $q>q_2(n)$, there is a generic set of maps $X\colon\mathbb R^n\to\mathbb R^q$ such that $\Psi_2$ is open at each of them for all compact $K\subset\mathop{\mathrm{int}}L$.

4. Let $`\mathrm{II}_{ij}`$ be the component of $`\partial_{ij}f`$ normal to the image of $df$, and let $\Omega_2(f)=(g,H)$ with $`H=\mathrm{Sym}\,\langle\mathrm{II}_{ij},\mathrm{II}_{kl}\rangle`$. If $q>q_2(n)$, there is a generic set of immersions $X\colon\mathbb R^n\to\mathbb R^q$ such that $\Omega_2$ is open at each of them for all compact $K\subset\mathop{\mathrm{int}}L$.

Part 4 is the operator in Gromov's question. Its second component does not depend on coordinates in the target of second derivatives, and $\langle\mathrm{II}(\tau,\tau),\mathrm{II}(\tau,\tau)\rangle$ is the least value of $|\partial_\tau^2f+df(w)|^2$ over $w$. (`push_forward`)

**Theorem B (differential Waring forms).** Let $n\ge1$ and $p\ge2$.

1. If $q\le s_{n,p}$, the linearization of $\Phi_p$ has no differential right inverse near any point.
2. If $q>s_{n,p}$ and $x_0\in\mathbb R^n$, there is a generic set of maps $X$ such that each has a compact neighborhood $L$ of $x_0$, and $\Phi_p$ is open at $X$ for every compact $K\subset\mathop{\mathrm{int}}L$.
3. Suppose $p\ge3$ and $q\le n$, or $n\ge2$ and $2q\le p+1$. For each $x_0$ there is a generic set of maps $X$ that are rigid at $x_0$. If $Y$ is smooth on a neighborhood of $x_0$ and $\Phi_p(Y)=\Phi_p(X)$ there, then near $x_0$, $Y^a=\varepsilon_aX^{\sigma(a)}+c_a$ for a permutation $\sigma$, signs with $\varepsilon_a^p=1$ and constants $c_a$. Every $V$ with $D\Phi_p(X)V=0$ near $x_0$ is constant near $x_0$.
4. Let $p\ge3$ be odd and let $m(n,p)$ be the least $q$ for which one smooth $H\colon\mathbb R^n\times\mathrm{Sym}^p\to\mathbb R^q$ satisfies $\Phi_p\big(H(x,c(x))\big)=c(x)$ at every point where a symmetric tensor field $c$ is differentiable. Then

   $`\displaystyle p\,s_{n,p}+n\le m(n,p)\le\min\{p(s_{n,p}+s_{n,p-1}),\,(p+1)(s_{n,p}+1)\},`$

   and for $n\ge2$ and $r=\lfloor\sqrt{n+p-1}\rfloor$ one has $`r\,m(n,p)\le(r+2)\,p\,s_{n,p}`$. For example $64\le m(4,3)\le84$.

**Theorem C (Monge–Ampère and von Kármán).** Let $n\ge1$.

1. $C_2(\mathrm{VK}(v,w))=-\mathrm{DH}(v)$. The tensor $\mathrm{DH}(v)$ has the symmetries of a curvature tensor and satisfies the second Bianchi identity. If $\tilde v$ vanishes outside a closed set $L$, then $\mathrm{DH}(v+\tilde v)-\mathrm{DH}(v)=-C_2(e)$ for a smooth symmetric $e$ vanishing outside $L$.
2. If $k\le k_0(n)$, the linearization of $\mathrm{VK}$ has no differential right inverse near any point.
3. If $k>k_0(n)$, there is a generic set of pairs $(v,w)$ such that for all compact $K\subset\mathop{\mathrm{int}}L$ the following holds. Every smooth symmetric $e$ vanishing outside $K$ and small in $C^s$ is realized by small $(\tilde v,\tilde w)$ vanishing outside $L$ with

   $`\displaystyle \mathrm{VK}(v+\tilde v,w+\tilde w)=\mathrm{VK}(v,w)+e,\qquad \mathrm{DH}(v+\tilde v)=\mathrm{DH}(v)-C_2(e).`$
4. For $n=2$ and $k\ge2$ there is a generic set of pairs $(v,w)$ with the following property. Let $r>0$, let $L$ be compact with the closed $r$-ball in its interior, and let $f$ vanish outside that ball and be small in $C^s$. Then a small $\tilde v$ vanishing outside $L$ with $`\mathrm{DH}(v+\tilde v)_{1212}=\mathrm{DH}(v)_{1212}+f`$ exists if and only if $\int f=\int xf=\int yf=0$.

## Proof

**Step 1. Algebra of $\Psi_2$.** The operator is exactly quadratic. (`psi2_exact_quadratic`) $K$ is the symmetrization of $G$. (`extrinsic4_eq_symTen`) Moreover $`C_2(g)=-2\,\mathrm{DH}(f)`$, and $G$ is recovered from $K$ and second derivatives of $g$:
```math
G_{ijkl}=K_{ijkl}-\tfrac16\big(C_2(g)_{ikjl}+C_2(g)_{iljk}\big).
```
(`c2_metric_eq_neg_two_detHess`, `gram2_reconstruct`, `gram2_determined_by_psi2`) This gives Part 1 of Theorem A.

**Step 2. Lower bounds by counting.** Consider a linear differential system with $T$ equations in $S$ unknowns and no zeroth order terms. If it has a right inverse that is a linear differential operator with smooth coefficients, then $T<S$. The proof compares the dimensions of the jet spaces on both sides. (`chart_spencer_lower_bound`) For $\Psi_2$ there are $s_{n,2}+s_{n,4}$ equations and $q$ unknowns. For $\Phi_p$ there are $s_{n,p}$ equations and $q$ unknowns. For $\mathrm{VK}$ there are $s_{n,2}$ equations and $k+n$ unknowns, and $k+n\le s_{n,2}$ exactly when $k\le k_0(n)$. (`HigherIsometric.no_right_inverse_le_threshold`, `Waring.no_right_inverse_le_threshold`, `MongeAmpere.no_right_inverse_le_threshold`) This gives Part 2 of Theorems A and C and Part 1 of Theorem B.

**Step 3. Multipliers give right inverses.** For each operator, consider the formal adjoint equations of the linearization. Its multiplier ideal consists of the polynomials $b$ in the jet variables such that $b$ times each coordinate row is a combination, with polynomial coefficients, of the formal adjoint rows and their derivatives. (`idealT`) Each $b$ in the ideal gives a linear differential right inverse of the linearization, with smooth coefficients, at every map whose jet avoids the zero set of $b$. (`right_inverseT`, `higher_isometric_machine_of_multiplier`, `waring_machine_of_multiplier`, `vk_machine_of_multiplier`) The algebraic manipulations use symbol and minor identities. (`symb2_power_step`, `gen_minor_power`, `psi2_second_order_symbol_skip`, `psi2_power_skip`, `psi2_minor_power_skip`)

**Step 4. Seeds above the threshold.** Above each threshold the multiplier ideal contains a nonzero element. (`higher_isometric_universal_seed`, `waring_universal_seed`, `waring_p3_universal_seed`, `vk_universal_seed`) For $\Phi_p$ the construction uses that $p$-th powers of linear forms span all symmetric tensors and can be taken in general position. (`veronese_span_top`, `veronese_general_position`) For $\mathrm{VK}$ the seed depends only on the jet of $v$.

**Step 5. Openness near one point.** A compactly supported Nash–Moser iteration shows the following. If the jets of $X$ on $L$ lie in the domain of a right inverse from Step 3, then the operator is open at $X$ for every compact $K\subset\mathop{\mathrm{int}}L$. (`uniformCompactOpen_of_machine`) A generic map has $b\ne0$ at $x_0$, hence on a compact neighborhood. This gives Part 2 of Theorem B, and the same statement at one point for $\Psi_2$ and $\mathrm{VK}$. (`waring_general_openness`, `waring_p3_openness`, `higher_isometric_sharp_openness`, `monge_ampere_sharp_local_openness`) For $\mathrm{VK}$, Step 8 turns the change of $\mathrm{VK}$ by $e$ into the change of $\mathrm{DH}$ by $-C_2(e)$. (`monge_ampere_sufficiency_of_machine`)

**Step 6. Openness at all points.** For $\Psi_2$ and $\mathrm{VK}$ above the threshold, the multiplier ideal contains, for every set of at most $n$ jet coordinates, a nonzero element that does not involve them. (`idealAvoids_above`, `Axis.avoids`, `vk_avoids_small_sets`) The proof argues at a generic point of each component of the zero set of the ideal. If every element there involved some set of at most $n$ coordinates, a frame argument and a descent argument would give a contradiction. (`psi2_exclusion`, `psi2_descent_impossible`, `independent_oneJet_vk`, `rank_alternative_slack`) A polynomial certificate then gives $b$ in the ideal such that the maps whose jets avoid the zero set of $b$ at every point form a generic set. (`hasRegularCover_above`, `vk_regular_cover`, `strongGeneric_of_cover`, `higher_isometric_global_openness_of_cover`) With Step 5 for arbitrary $L$ this proves Part 3 of Theorem A and Part 3 of Theorem C. (`allPointsOpen_above`, `monge_ampere_all_points_openness`) There is a second proof for $\Psi_2$, by reduction to coordinate axes, with the same conclusion. (`Axis.all_points`, `Axis.general`) The cases $n=1,2$ also have separate proofs. (`gromov_73_74_all_points_openness_n1`, `gromov_73_74_all_points_openness_n2`)

**Step 6a. From $\Psi_2$ to $\Omega_2$.** Let $\Gamma_{a,ij}=\tfrac12(\partial_ig_{ja}+\partial_jg_{ia}-\partial_ag_{ij})=\langle\partial_{ij}f,\partial_af\rangle$. For an immersion,
```math
H_{ijkl}=K_{ijkl}-\mathrm{Sym}\sum_{a,b}g^{ab}\Gamma_{a,ij}\Gamma_{b,kl},
```
so $H-K$ is a smooth function of $g$ and its first derivatives. (`secondForm_normal`, `curvature4_eq`) A map in the generic set of Part 3 is an immersion, because the linearization has a right inverse at it. (`immersed_of_machine`) To change $\Omega_2$ by $(h,k)$, change $\Psi_2$ by $h$ and by $k$ plus the change of the correction term caused by $h$. This is supported where $h$ and $k$ are, and it is small in $C^s$ uniformly for maps near $X$, by an estimate for compositions on compact sets. (`control_comp`, `change_smooth`, `control_record`) With Part 3 this gives Part 4 of Theorem A. (`transfer`, `curvature_openness`)

**Step 7. Rigidity below the dimension.** A linear map $B$ with $\sum_a(\sum_rB_{ar}t_r)^p=\sum_rt_r^p$ for all $t$ is a signed permutation when $p\ge3$. (`waring_preserver_is_signed_perm`) If the differentials $dX^a$ are linearly independent near $x_0$, equality $\Phi_p(Y)=\Phi_p(X)$ forces $`dY^a=\varepsilon_a\,dX^{\sigma(a)}`$ at each point, with $(\sigma,\varepsilon)$ depending on the point. (`pointwise_signed_perm_of_phiP_eq`) By continuity $(\sigma,\varepsilon)$ is constant on a ball, so $Y^a-\varepsilon_aX^{\sigma(a)}$ is constant there. The same holds for the linearized equation. (`waring_nonlinear_rigid_of_indep`, `waring_infinitesimal_rigid_of_indep`) Independence is a generic condition when $q\le n$. (`waring_rigid_generic`) For $2q\le p+1$ pairwise non-proportional differentials suffice, which is generic when $n\ge2$. (`waring_nonlinear_rigid_of_pairwiseNonProp`, `waring_infinitesimal_rigid_of_pairwiseNonProp`, `waring_rigid_beyond_generic`) This gives Part 3 of Theorem B.

**Step 8. Identities for $\mathrm{VK}$.** $C_2$ of $\tfrac12(\nabla v)^{\top}\nabla v$ is $-\mathrm{DH}(v)$ and $C_2(\mathop{\mathrm{sym}}\nabla w)=0$. (`c2_metric_eq_neg_two_detHess`, `c2_symGrad_eq_zero`, `c2_VK_eq_neg_detHess`) Every $C_2(A)$ with $A$ symmetric has the symmetries of a curvature tensor and satisfies the second Bianchi identity. (`c2_curvatureCompat`, `detHess_curvatureCompat`) $\mathrm{VK}$ is exactly quadratic. (`vk_exact_quadratic`) Taking $e=\tfrac12\big((\nabla(v+\tilde v))^{\top}\nabla(v+\tilde v)-(\nabla v)^{\top}\nabla v\big)$ gives the last claim of Part 1 of Theorem C. (`detHess_diff_compact_compatible`)

**Step 9. Two dimensions.** For $n=2$ the only component is
```math
-C_2(e)_{1212}=-\partial_{11}e_{22}-\partial_{22}e_{11}+2\partial_{12}e_{12}.
```
(`neg_c2_2d_eq`) If $e$ vanishes outside the $r$-ball, the zeroth and first moments of $`-C_2(e)_{1212}`$ vanish. Hence so do those of $`\mathrm{DH}(v+\tilde v)_{1212}-\mathrm{DH}(v)_{1212}`$. (`c2_moments_zero_of_off`, `detHess_diff_moments_zero`) Conversely, every $`f`$ vanishing outside the $`r`$-ball with these three moments zero equals $`-C_2(e)_{1212}`$ for a smooth symmetric $e$ vanishing outside the ball, with $`\|e\|_{C^s}\le C\|f\|_{C^s}`$. (`strain_potential_2d`) With Part 3 of Theorem C, this gives Part 4. $\qquad\blacksquare$ (`monge_ampere_2d_exact_iff`)

**Step 10. Pointwise formulas for odd $p$.** A formula $H$ as in Part 4 of Theorem B is called a section.

* Lower bound. Differentiating in the data shows that $\sum_i dH_i(v,b)^p$ depends only on $v$. On a patch one can discard cancelling groups of powers, and the remaining differentials have full rank $n+s_{n,p}$. A rank inequality for connected families of products then gives $q\ge(p-1)s_{n,p}+n+s_{n,p}$. (`section_bound`) A separate argument gives $q\ge2(n+s_{n,p})$, for every $p\ge2$. (`section_lower_bound`)
* Affine construction. There is a section of width $p(s_{n,p}+s_{n,p-1})$ that is affine in the data and has a linear readout of the point. (`universal_odd`) For every $p\ge2$ there is a signed version, with signs $\pm1$ in front of the powers, all $+1$ when $p$ is odd. (`universal_signed`) Sections affine in the data need $q\ge2p$, and for $n=1$ the minimum is $2p$. (`affine_lower_bound`, `affine_line_minimum`)
* Nonlinear construction. There is a section of width $(p+1)(s_{n,p}+1)$. It uses one moving ray per term, with $p+1$ Vandermonde weights, and one extra direction to avoid zero coefficients. (`global_odd`) Each realization $x\mapsto H(x,c(x))$ is a topological embedding with injective differential, and the point and the tensor are smooth functions of the image. (`embeddings`) For bounded data the width $s_{n,p}(p+1)+1$ suffices. (`bounded_odd`) For $n=1$ and data in $(-1,1)$ the exact minimum is $p+2$. (`minimum`, `fields_minimum`)
* Bounds on $m(n,p)$. $m(n,p)$ exists and satisfies the stated bounds, including the estimate with $r=\lfloor\sqrt{n+p-1}\rfloor$. (`least_width`, `sqrt_width`, `comparison`)

**Remark (Cartan count).** The symbol count $q+s_{n,p-1}<s_{n,p-1}+s_{n,p}$ holds exactly when $q<s_{n,p}$. (`waring_cartan_symbol_gap`) In an abstract differential field the following holds under freeness and independence hypotheses. Two solutions with the same $\Phi_p$ are related by a matrix, and the derivatives of that matrix vanish. (`waring_cartan_match`, `waring_cartan_constant`)

## What is not proved

* The lower bounds in Step 2 exclude differential right inverses of the linearization. They do not show that the operators fail to be open below the thresholds, and Part 2 of Theorem A is proved for $\Psi_2$, not for $\Omega_2$.
* For $\Phi_p$, openness is proved near one point at a time. Openness at all points simultaneously, as for $\Psi_2$ and $\mathrm{VK}$, is not proved.
* Openness and rigidity are proved for generic maps only.
* The exact value of $m(n,p)$ is open. For $n=1$ the bounds give $p+1\le m(1,p)\le 2p$.

## Lean

| File | Content |
|---|---|
| [HigherOrderPDE.lean](lean/HigherOrderPDE.lean) | Root of the library |
| [Defs.lean](lean/HigherOrderPDE/Defs.lean) | Imports the definitions |
| [Common.lean](lean/HigherOrderPDE/Defs/Common.lean) | Symmetric tensors, derivatives, openness and genericity |
| [HigherIsometric.lean](lean/HigherOrderPDE/Defs/HigherIsometric.lean) | $\Psi_2$, its linearization and threshold |
| [Waring.lean](lean/HigherOrderPDE/Defs/Waring.lean) | $\Phi_p$, its linearization and rigidity notions |
| [MongeAmpere.lean](lean/HigherOrderPDE/Defs/MongeAmpere.lean) | $\mathrm{VK}$, $\mathrm{DH}$, $C_2$ and curvature compatibility |
| [SpencerBound.lean](lean/HigherOrderPDE/Engine/SpencerBound.lean) | Counting bound for differential right inverses |
| [GeneralizedNash.lean](lean/HigherOrderPDE/Engine/GeneralizedNash.lean) | Compactly supported Nash–Moser iteration |
| [PolyPencil.lean](lean/HigherOrderPDE/Engine/PolyPencil.lean) | Seeds from linear pencils and polynomial families |
| [HigherMultiplier.lean](lean/HigherOrderPDE/Engine/HigherMultiplier.lean) | Symbol identities for first and second order multipliers |
| [JetEstimates.lean](lean/HigherOrderPDE/Engine/JetEstimates.lean) | Derivative and product estimates |
| [Composition.lean](lean/HigherOrderPDE/Engine/Composition.lean) | Estimates for compositions on compact sets |
| [Bridge.lean](lean/HigherOrderPDE/Engine/Bridge.lean) | Formal adjoints, multiplier ideals, right inverses, generic sets |
| [Decomposition.lean](lean/HigherOrderPDE/HigherIsometric/Decomposition.lean) | Algebra of $\Psi_2$ |
| [Lower.lean](lean/HigherOrderPDE/HigherIsometric/Lower.lean) | No right inverse for $q\le q_2(n)$ |
| [Seed.lean](lean/HigherOrderPDE/HigherIsometric/Seed.lean) | Nonzero multiplier for $q>q_2(n)$ |
| [Openness.lean](lean/HigherOrderPDE/HigherIsometric/Openness.lean) | Openness of $\Psi_2$ near a point |
| [NormalForm.lean](lean/HigherOrderPDE/HigherIsometric/NormalForm.lean) | The second fundamental form, $\Omega_2$ and its relation to $\Psi_2$ |
| [NormalOpenness.lean](lean/HigherOrderPDE/HigherIsometric/NormalOpenness.lean) | Openness of $\Omega_2$ at all points |
| [SkipResult.lean](lean/HigherOrderPDE/HigherIsometric/SkipResult.lean) | Symbol identities and openness from a certificate |
| [AllDimensions.lean](lean/HigherOrderPDE/HigherIsometric/AllDimensions.lean) and folder | Openness of $\Psi_2$ at all points, frame proof; [Audit.lean](lean/HigherOrderPDE/HigherIsometric/AllDimensions/Audit.lean), [StatementAudit.lean](lean/HigherOrderPDE/HigherIsometric/AllDimensions/StatementAudit.lean) |
| [Axis.lean](lean/HigherOrderPDE/HigherIsometric/Axis.lean) and folder | Openness of $\Psi_2$ at all points, coordinate axis proof; [StatementAudit.lean](lean/HigherOrderPDE/HigherIsometric/Axis/StatementAudit.lean) |
| [AllPoints.lean](lean/HigherOrderPDE/HigherIsometric/AllPoints.lean) and folder | Openness of $\Psi_2$ at all points for $n=1,2$; [Audit.lean](lean/HigherOrderPDE/HigherIsometric/AllPoints/Audit.lean), [StatementAudit.lean](lean/HigherOrderPDE/HigherIsometric/AllPoints/StatementAudit.lean) |
| [Lower.lean](lean/HigherOrderPDE/Waring/Lower.lean) | No right inverse for $q\le s_{n,p}$ |
| [Algebra.lean](lean/HigherOrderPDE/Waring/Algebra.lean) | Powers of linear forms span and lie in general position |
| [Seed.lean](lean/HigherOrderPDE/Waring/Seed.lean) | Nonzero multiplier for $q>s_{n,p}$ |
| [Openness.lean](lean/HigherOrderPDE/Waring/Openness.lean) | Openness of $\Phi_p$ near a point |
| [Rigidity.lean](lean/HigherOrderPDE/Waring/Rigidity.lean) | Rigidity for $p\ge3$, $q\le n$, and the Cartan count |
| [RigidityBeyond.lean](lean/HigherOrderPDE/Waring/RigidityBeyond.lean) | Rigidity for $2q\le p+1$ |
| [Bounds.lean](lean/HigherOrderPDE/Waring/Bounds.lean) and folder | Bounds on $m(n,p)$; [StatementAudit.lean](lean/HigherOrderPDE/Waring/Bounds/StatementAudit.lean) |
| [ExactResult.lean](lean/HigherOrderPDE/Waring/ExactResult.lean) and folder | Affine sections and the lower bound $2(n+s_{n,p})$; [StatementAudit.lean](lean/HigherOrderPDE/Waring/ExactResult/StatementAudit.lean) |
| [Cone.lean](lean/HigherOrderPDE/Waring/Cone.lean) and folder | Nonlinear sections, embeddings and the minimum $p+2$; [StatementAudit.lean](lean/HigherOrderPDE/Waring/Cone/StatementAudit.lean) |
| [Identities.lean](lean/HigherOrderPDE/MongeAmpere/Identities.lean) | Gauss and Bianchi identities for $\mathrm{DH}$ |
| [Lower.lean](lean/HigherOrderPDE/MongeAmpere/Lower.lean) | No right inverse for $k\le k_0(n)$ |
| [Seed.lean](lean/HigherOrderPDE/MongeAmpere/Seed.lean) | Nonzero multiplier for $k>k_0(n)$ |
| [Openness.lean](lean/HigherOrderPDE/MongeAmpere/Openness.lean) | Openness of $\mathrm{VK}$ and $\mathrm{DH}$ near a point |
| [AllPoints.lean](lean/HigherOrderPDE/MongeAmpere/AllPoints.lean) | Openness of $\mathrm{VK}$ and $\mathrm{DH}$ at all points |
| [Potential2d.lean](lean/HigherOrderPDE/MongeAmpere/Potential2d.lean) | Moment conditions in two dimensions |
| [StatementAudit.lean](lean/StatementAudit.lean) | Basic identities stated in full |
