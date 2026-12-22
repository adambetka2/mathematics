# Extremal DP covers: asymptotics, cone joins and chromatic adherence

[Kaul and Mudrock](https://arxiv.org/abs/1904.07697) ask three questions about the DP color function. Question 9 (Question 8 in the first arXiv version) asks whether it is within $O(m^{n-3})$ of the chromatic polynomial. Question 12 (Question 11) asks whether it equals the chromatic polynomial for all large $m$ after joining a complete graph. Question 15 asks whether equality at one $m_0\ge\chi(G)$ persists for all $m\ge m_0$. The first two were answered positively by [Mudrock and Thomason](https://arxiv.org/abs/2005.13426). The third was answered negatively by [Bui, Kaul, Maxfield, Mudrock, Shin and Thomason](https://arxiv.org/abs/2110.04425). This folder gives self-contained Lean proofs, with explicit constants. Question 7 asks whether the DP color function is eventually polynomial; it is answered in [kaul-mudrock-dp-coloring](../../solved/kaul-mudrock-dp-coloring/) and [dong-yang-dp-undecidability](../dong-yang-dp-undecidability/).

Let $G$ be a finite simple graph with $n$ vertices and edge set $E$. A $q$-fold cover $\sigma$ assigns to each oriented edge $uv$ a permutation $\sigma_{uv}$ of $`\{1,\dots,q\}`$ with $\sigma_{vu}=\sigma_{uv}^{-1}$. A coloring $`x\colon V\to\{1,\dots,q\}`$ is proper if $\sigma_{uv}(x_u)\ne x_v$ on every edge. Write $Z(\sigma)$ for the number of proper colorings, $P(G,q)$ for the chromatic polynomial and $P_{\mathrm{DP}}(G,q)=\min_\sigma Z(\sigma)$. Two covers are gauge equivalent if they differ by $\sigma_{uv}\mapsto g_v^{-1}\sigma_{uv}g_u$.

**Theorem.**

1. If $n\ge3$, then $P(G,q)-P_{\mathrm{DP}}(G,q)\le 2^{|E|}q^{n-3}$ for all $q\ge1$.
2. Let $3\le g\le n$ and suppose $G$ has no cycle shorter than $g$. If $g$ is odd, then $P(G,q)-P_{\mathrm{DP}}(G,q)\le 2^{|E|}q^{n-g}$ for $q\ge1$. If $g\ge4$ is even and $G$ has a cycle of length $g$, then

   $`\displaystyle P(G,q)-P_{\mathrm{DP}}(G,q)\ge q^{n-g+1}-2^{|E|}q^{n-g}\qquad(q\ge2),`$

   so $P_{\mathrm{DP}}(G,q)<P(G,q)$ for $q>2^{|E|}$.
3. For every $G$ and every $q\ge 2^{n+|E|}=2^{|E(G\vee K_1)|}$, $P_{\mathrm{DP}}(G\vee K_1,q)=P(G\vee K_1,q)$. Every cover of $G\vee K_1$ that is not gauge equivalent to the trivial cover has strictly more than $P(G\vee K_1,q)$ proper colorings.
4. The generalized theta graph $G_{10}=\Theta(2,3,3,4)$ is connected, has 10 vertices and chromatic number 3, and satisfies $P_{\mathrm{DP}}(G_{10},3)=P(G_{10},3)=414$ but $P_{\mathrm{DP}}(G_{10},q)<P(G_{10},q)$ for every $q\ge4$. The same holds with partial covers. So the answer to Question 15 is no.

In the even case of Part 2, the odd case applied with $g-1$ gives the matching upper bound $2^{|E|}q^{n-g+1}$, so the gap is of exact order $q^{n-g+1}$. This combination of the two statements is not stated separately in Lean.

## Proof

**Step 1. Partial covers and gauges.** Every partial matching on an edge extends to a permutation, so minimizing over partial covers gives the same function. (`dpMinPartial_eq_dpMin`) Gauge equivalent covers have the same number of proper colorings. (`dpCount_gaugeTransform`)

**Step 2. Whitney expansion.** For $A\subseteq E$ let $N(\sigma,A)$ be the number of $x$ with $\sigma_{uv}(x_u)=x_v$ on every edge of $A$, and let $c(A)$ be the number of components of $(V,A)$. Then
```math
Z(\sigma)=\sum_{A\subseteq E}(-1)^{|A|}N(\sigma,A),\qquad P(G,q)=\sum_{A\subseteq E}(-1)^{|A|}q^{c(A)}.
```
(`dpCount_eq_sum_powerset`, `chromCount_eq_sum_powerset`) The count $N$ factors over components and is at most $q^{c(A)}$. (`N_eq_prod_compN`) It equals $q^{c(A)}$ when $A$ is a forest. (`N_forest`) For a triangle it equals $(q-\mathrm{moved}(h))q^{n-3}$, where $h$ is the holonomy of the triangle and $\mathrm{moved}(h)$ is the number of colors it moves. (`N_triangle`) In general
```math
q^{c(A)}-N(\sigma,A)\le q^{c(A)-1}\sum_{e\in A}\mathrm{moved}(\sigma_e).
```
(`pow_comps_sub_N_le_sum_edge_moved`, `pow_comps_sub_N_le_sum_tree_loops`)

**Step 3. Odd girth.** Write $P-Z(\sigma)=\sum_A(-1)^{|A|}\big(q^{c(A)}-N(\sigma,A)\big)$. Forest terms vanish. If $G$ has no cycle shorter than $g$, a non-forest $A$ has rank at least $g-1$, and rank exactly $g-1$ forces $A$ to be a $g$-cycle. For odd $g$ these terms carry the sign $-1$ and are non-positive. The remaining terms have $c(A)\le n-g$, so each is at most $q^{n-g}$, and there are at most $2^{|E|}$ of them. (`odd_girth_asymptotic_bound`) Every graph has no cycle shorter than 3, which gives Part 1. (`kaul_mudrock_q9_asymptotic_bound`)

**Step 4. Even girth.** Twist one edge of a $g$-cycle by a permutation without fixed points and leave all other edges trivial. The cycle then admits no consistent coloring, so its term is $+q^{n-g+1}$. The other $g$-cycle terms are non-negative because $g$ is even. The terms of rank at least $g$ are bounded as in Step 3. (`even_girth_strict_separation`, `even_girth_dpMin_lt_chromCount`)

**Step 5. Cone joins.** Gauge every apex edge of $G\vee K_1$ to the identity. Let $D$ be the sum of $\mathrm{moved}(\sigma_e)$ over the edges $e$ of $G$; then $D=0$ exactly when $\sigma$ is gauge equivalent to the trivial cover. Each edge of $G$ spans a triangle with the apex whose holonomy is $\sigma_e$. By Step 2 these triangles contribute $`D\,q^{n-2}`$ to $Z(\sigma)-P(G\vee K_1,q)$, while each term of rank at least 3 loses at most $`D\,q^{n-3}`$. There are fewer than $2^{|E(G\vee K_1)|}$ such terms, since the empty set has rank 0. For $q\ge 2^{|E(G\vee K_1)|}$ the difference is therefore non-negative, and positive when $D>0$. (`coneJoin_dpCount_rigidity`, `kaul_mudrock_q12_cone_join_exact`, `kaul_mudrock_q12_unique_extremal`, `kaul_mudrock_q12_cone_join_gt_bound`)

**Step 6. Theta graphs.** $\Theta(l_1,l_2,l_3,l_4)$ consists of two vertices joined by four internally disjoint paths of lengths $l_i\ge2$. Every cover is gauge equivalent to one that is trivial except on the first edge of each path, where it carries a permutation $\pi_i$. (`theta4_gauge_normalize`) A path of length $l$ has $D_l$ proper colorings with equal end colors and $O_l$ with given different end colors, where
```math
qD_l=(q-1)^l+(-1)^l(q-1),\qquad qO_l=(q-1)^l-(-1)^l .
```
(`pathDO_closed_int`, `card_pathProper`) With $W_l(y,b)=D_l$ if $y=b$ and $O_l$ otherwise, and $F(y_1,\dots,y_4)=\sum_b\prod_i W_{l_i}(y_i,b)$,
```math
Z(\sigma)=\sum_a F(\pi_1a,\pi_2a,\pi_3a,\pi_4a),\qquad P_{\mathrm{DP}}=q\min_{y_2,y_3,y_4}F(0,y_2,y_3,y_4).
```
(`dpCount_theta4Cover`, `theta4_dpMin_eq`)

**Step 7. The counterexample.** $G_{10}=\Theta(2,3,3,4)$ has 10 vertices, is connected and contains a 5-cycle, and $P(G_{10},2)=0$, so $\chi(G_{10})=3$. (`card_G10V`, `G10_connected`, `G10_has_five_cycle`, `chromCount_G10_two`) At $q=3$, $F(0,0,0,0)=138$, and the kernel checks $F(0,y_2,y_3,y_4)\ge138$ for all 27 triples. Hence $P_{\mathrm{DP}}(G_{10},3)=P(G_{10},3)=414$. (`chromCount_G10_three`, `dpMin_G10_three`) For $q=r+4\ge4$, shifting only the fourth path by one color gives
```math
F(0,0,0,0)-F(0,0,0,1)=(D_2D_3^2-O_2O_3^2)(D_4-O_4)=r^4+8r^3+23r^2+27r+10>0,
```
since $D_4-O_4=1$. (`thetaF_2334_shift_lt`) Therefore $P_{\mathrm{DP}}(G_{10},q)\le qF(0,0,0,1)<qF(0,0,0,0)=P(G_{10},q)$. At $q=4$ the values are $32552<32592$. (`dpMin_G10_lt_chromCount_of_ge_four`, `dpMin_G10_four_le`, `chromCount_G10_four`) With Step 1 this gives Part 4. $\qquad\blacksquare$ (`kaul_mudrock_q15_not_chromatic_adherent`, `kaul_mudrock_q15_disproof`, `kaul_mudrock_q15_disproof_connected`)

## Lean

| File | Content |
|---|---|
| [KmExtremal.lean](lean/KmExtremal.lean) | Covers, Whitney expansion, girth bounds, cone joins, theta graphs and $G_{10}$ |
| [Audit.lean](lean/KmExtremal/Audit.lean) | The main statements in full, with axiom reports |
