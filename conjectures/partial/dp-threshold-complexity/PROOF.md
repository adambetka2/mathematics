# Thresholds of the DP color function

Dong and Yang ask (Problem 2) for which graphs the DP color function eventually equals the chromatic polynomial, is eventually smaller, or is eventually a polynomial; the [presentation graph reduction](../dong-yang-dp-undecidability/) ties these questions to finite quotients of finitely presented groups. Here the thresholds where these behaviours begin are studied.

Definitions. A $q$-fold cover $\sigma$ of a finite simple graph $G$ assigns to every oriented edge $uv$ a permutation $\sigma_{uv}$ of $`\{0,\dots,q-1\}`$ with $\sigma_{vu}=\sigma_{uv}^{-1}$. A coloring $`c\colon V\to\{0,\dots,q-1\}`$ is proper if $\sigma_{uv}(c(u))\ne c(v)$ on every edge. Let $Z(\sigma)$ be the number of proper colorings, $P(G,q)$ the value for the identity cover, and $P_{\mathrm{DP}}(G,q)=\min_\sigma Z(\sigma)$. The thresholds take values in $`\mathbb N\cup\{\infty\}`$:
```math
\begin{aligned}
N(G)&=\min\{Q_0 : P_{\mathrm{DP}}(G,q)=P(G,q)\text{ for all }q\ge Q_0\},
\\ N_{\mathrm{poly}}(G)&=\min\{Q_0 : \text{some }p\in\mathbb R[X]\text{ has }P_{\mathrm{DP}}(G,q)=p(q)\text{ for all }q\ge Q_0\},
\\ N_\lt (G)&=\min\{Q_0 : P_{\mathrm{DP}}(G,q)\lt P(G,q)\text{ for all }q\ge Q_0\},
\\ q_{\mathrm{drop}}(G,Q_0)&=\min\{q\ge Q_0 : P_{\mathrm{DP}}(G,q)\lt P(G,q)\}.
\end{aligned}
```
Write $G\vee K_1$ for the cone over $G$.

**Theorem 1.** Let $G$ be a finite simple graph on $n$ vertices.

1. Partial covers, where each edge carries a partial matching, give the same minimum $P_{\mathrm{DP}}(G,q)$.
2. $P(G,q)=\sum_{F\subseteq E}(-1)^{|F|}q^{c(F)}$, where $c(F)$ is the number of components of $(V,F)$. This is a polynomial of degree at most $n$.
3. Let $E$ be the number of edges of $G\vee K_1$. If $q>2^E n$, every cover $\sigma$ of $G\vee K_1$ has $Z(\sigma)\ge P(G\vee K_1,q)$, with strict inequality unless $\sigma$ is gauge equivalent to the identity cover. Hence $N(G\vee K_1)\le 2^E n+1<\infty$.
4. Let $p$ be a real polynomial of degree at most $n$ and $S$ a set of at least $n+1$ natural numbers with $N(G\vee K_1)\le q+1$ and $`(q+1)\,p(q)=P_{\mathrm{DP}}(G\vee K_1,q+1)`$ for every $q\in S$. Then $p=P(G,\cdot)$, and in particular $p(3)$ is the number of proper $3$-colorings of $G$.
5. For $k\ge2$ let $G_k=K_{k,(k+1)^k}\vee K_1$. Then $\chi(G_k)=3$, $N(G_k)<\infty$ and $N(G_k)\ge k+2$.
6. $N(K_n)=0$.

**Theorem 2.** Let $R$ be a finite group presentation with a marked generator $g$, and let $G=G(R,g)$ be its presentation graph from the [reduction](../dong-yang-dp-undecidability/), with $n$ vertices, $E$ edges and relator lengths $\ell_r$. Say that a finite action sees $g$ if some action of the presented group by permutations of a finite set moves $g$.

1. $N(G)<\infty\iff N_{\mathrm{poly}}(G)<\infty\iff$ no finite action sees $g$, and $N_<(G)<\infty\iff$ some finite action sees $g$.
2. If no finite action sees $g$, then $N(G)\le b(R,g)$ with

   $`\displaystyle b(R,g)=\max\Big(3\cdot2^E,\;2^E\cdot E\cdot(2n+1)\cdot\big(1+\textstyle\sum_r\ell_r\big)\Big)+1 .`$
3. Let $B\colon\mathbb N\to\mathbb N$ be any function with $N_<(G(R,g))\le B(n)$ whenever $N_<(G(R,g))$ is finite. Then, with $`q_*=\max(B(n),b(R,g))`$, some finite action sees $`g`$ if and only if $`P_{\mathrm{DP}}(G,q_*)<P(G,q_*)`$.
4. Let $B$ be any function with $q_{\mathrm{drop}}(G,b(R,g))\le B(n)$ whenever $N_<(G)$ is finite. Then $N(G)<\infty$ if and only if $P_{\mathrm{DP}}(G,q)=P(G,q)$ for all $b(R,g)\le q\le B(n)$.

Parts 3 and 4 are proved for every function $B$. The next theorem is their algorithmic form. Presentations are coded as finite lists of words in letters $(i,\pm)$ with $i\in\mathbb N$, and every pair $(R,g)$ has a code. Computable means computable by a partial recursive function on codes.

**Theorem 3.** If one of the following holds, there is an algorithm that decides whether a finitely presented group has a proper normal subgroup of finite index.

1. Some computable $B\colon\mathbb N\to\mathbb N$ satisfies $N_<(G(R,g))\le B(n)$ whenever $N_<(G(R,g))$ is finite.
2. Some computable $B\colon\mathbb N\to\mathbb N$ satisfies $q_{\mathrm{drop}}(G(R,g),b(R,g))\le B(n)$ whenever $N_<(G(R,g))$ is finite.
3. The set of $(R,g)$ with $N(G(R,g))<\infty$ is decidable.

The set of $(R,g)$ for which some finite action sees $g$ is recursively enumerable.

Bridson and Wilton proved that no such algorithm exists, so none of the three holds. Their theorem is not formalized, and Lean proves the implication only. No complexity-theoretic hardness is proved: part 4 of Theorem 1 recovers the number of proper $3$-colorings from $n+1$ values of $P_{\mathrm{DP}}$, but the class $`\#\mathrm P`$ and the hardness of counting $3$-colorings are not formalized.

## Proof of Theorem 1

**Step 1. Partial covers.** A full cover is a partial cover with the same proper colorings. Conversely, every partial matching extends to a permutation, and extending only adds constraints, so it does not increase the number of proper colorings. (`dpMinPartial_eq_dpMin`)

**Step 2. Gauge invariance.** Replacing $\sigma_{uv}$ by $g_v\sigma_{uv}g_u^{-1}$ for permutations $g_v$ does not change $Z(\sigma)$. (`dpCount_gaugeTransform`)

**Step 3. Inclusion–exclusion.** Call $c$ flat on an edge set $F$ if $\sigma_{uv}(c(u))=c(v)$ on $F$. Then
```math
Z(\sigma)=\sum_{F\subseteq E}(-1)^{|F|}\,\#\{c\text{ flat on }F\}.
```
The flat count is at most $q^{c(F)}$. It equals $q^{c(F)}$ for the identity cover and for every forest $F$. If a set $S$ of colors is fixed by every permutation, it is at least $|S|^{c(F)}$. For the identity cover this gives Whitney's formula. (`dpCount_eq_sum_powerset`, `flatCount_le_pow_comps`, `flatCount_canonical`, `flatCount_of_isAcyclic`, `pow_globalFix_le_flatCount`, `chromCount_eq_chromPoly`, `chromPoly_natDegree_le`)

**Step 4. The cone.** Coloring the apex first gives $`P(G\vee K_1,q)=q\,P(G,q-1)`$. (`chromCount_coneJoin`) Given a cover of $G\vee K_1$, gauge it so that every apex edge carries the identity. Let $M$ be the total number of colors moved on the edges of $G$. If $M=0$ the cover is the identity cover. If $M>0$, compare the expansions of Step 3 for the cover and for the identity cover. Forests give equal terms, and flat counts of $\sigma$ never exceed those of the identity cover, so sets with an odd number of edges only increase $Z(\sigma)$. The triangle through the apex and an edge $uv$ of $G$ has exactly $`(q-m_{uv})\,q^{n-2}`$ flat colorings, where $m_{uv}$ is the number of colors moved on $uv$, so these triangles add $M q^{n-2}$ in total. A cyclic edge set that is not a triangle has $c\le n-2$ components, and since at least $q-M$ colors are fixed by every permutation, its two flat counts differ by at most $`q^c-(q-M)^c\le c\,M\,q^{c-1}`$. For $q>2^E n$ the triangle terms dominate, so $Z(\sigma)>P(G\vee K_1,q)$. (`apexTriangle_flatCount`, `nonAcyclic_comp_bound`, `pow_sub_pow_le`, `coneJoin_dpCount_rigidity`, `coneJoin_dpMin_eq_chromCount`, `coneJoin_eqThreshold_le`, `coneJoin_eqThreshold_lt_top`)

**Step 5. Interpolation.** For $q\in S$, $q+1\ge N(G\vee K_1)$ gives $P_{\mathrm{DP}}(G\vee K_1,q+1)=(q+1)P(G,q)$, so $p-P(G,\cdot)$ has at least $n+1$ roots and degree at most $n$. (`coneJoin_reconstructs_chromPoly`, `coneJoin_reconstructs_chrom_at_three`)

**Step 6. The family $G_k$.** The left part of $K_{k,(k+1)^k}$ is $`\{0,\dots,k-1\}`$ and the right part is the set of maps $`b\colon\{0,\dots,k-1\}\to\{0,\dots,k\}`$. Put the cyclic shift by $b(i)$ on the edge from $i$ to $b$, and the identity on apex edges. Let $c$ be a proper coloring with $k+1$ colors and apex color $c_0$. Define $`b^*(i)=c_0+i+1-c(i)\bmod k+1`$ and $`y=c(b^*)\ne c_0`$. Then $d=y-c_0\bmod k+1$ lies in $`\{1,\dots,k\}`$, and the edge from $i=d-1$ to $b^*$ sends $c(i)$ to $c_0+d=y$, so $c$ is not proper. Hence $P_{\mathrm{DP}}(G_k,k+1)=0$. The graph has a triangle and a proper $3$-coloring, so $\chi(G_k)=3$ and $P(G_k,k+1)>0$. So $N(G_k)\ge k+2$, and it is finite by Step 4. (`dpMin_unboundedCone_eq_zero`, `chromCount_unboundedCone_two_eq_zero`, `chromCount_unboundedCone_pos`, `unbounded_finite_eqThreshold_chi3`, `unbounded_finite_eqThreshold_chi3_exact`)

**Step 7. Complete graphs.** Coloring the vertices of $K_n$ one at a time, every cover has at least $q(q-1)\cdots(q-n+1)=P(K_n,q)$ proper colorings. $\qquad\blacksquare$ (`dpCount_complete_ge_desc`, `dpMin_complete_eq_chromCount`, `eqThreshold_complete_eq_zero`)

## Proof of Theorem 2

**Step 1. Finiteness.** The [reduction](../dong-yang-dp-undecidability/) proves that a finite action sees $g$ if and only if $P_{\mathrm{DP}}(G,q)<P(G,q)$ eventually, if and only if $P_{\mathrm{DP}}(G,\cdot)$ is not eventually a polynomial, if and only if $P_{\mathrm{DP}}(G,q)=P(G,q)$ fails infinitely often. (`dong_yang_problem2_reduction`, `eqThreshold_lt_top_iff_not_seeing_gen`, `polyThreshold_lt_top_iff_not_seeing_gen`, `ltThreshold_lt_top_iff_seeing_gen`)

**Step 2. The explicit bound.** Take $q\ge b(R,g)$ and a minimizing cover $\sigma$. If $\sigma$ is not flat, the uniform nonflat exclusion of the reduction applies, since $G$ is $K_4$-free with at most one chordless $4$-cycle, and gives $Z(\sigma)>P(G,q)$ for $q>3\cdot2^E$. If $\sigma$ is flat, it is gauge equivalent to the cover of a permutation action $\rho$ of the extended presentation. The marked generator acts trivially, since no finite action sees $g$. If all generators act trivially, $\sigma$ is the identity cover. Otherwise the branch-2 estimate gives $Z(\sigma)>P(G,q)$ for $q>2^E E(2n+1)(1+\sum_r\ell_r)$. (`dpMin_eq_chrom_of_branch2Bound`, `eqThreshold_branch2_le`)

**Step 3. Deciding by one comparison.** If a finite action sees $g$, then $`N_<(G)\le B(n)\le q_*`$, so $`P_{\mathrm{DP}}(G,q_*)<P(G,q_*)`$. If none does, Step 2 gives equality at $`q_*\ge b(R,g)`$. Part 4 is the same argument with the first drop after $b(R,g)$. Both are instances of a general principle: if a family of graphs splits into graphs with eventual strict separation and graphs with equality beyond an explicit bound, any bound on the separation threshold decides the split by one evaluation. $\qquad\blacksquare$ (`ltThreshold_bound_decides_finAction`, `firstDrop_bound_decides_finAction`, `ltThreshold_bound_decides_of_dichotomy`, `firstDrop_bound_decides_of_dichotomy`)

## Proof of Theorem 3

**Step 1. Bounded search.** Write a table of $2(k+1)$ maps of $`\{0,\dots,q-1\}`$ to itself as the base $q$ digits of a number below $q^{2(k+1)q}$. That the maps are permutations and inverse in pairs, that they satisfy the relators, and that the marked one is not the identity are bounded conditions on digits. So the existence of an action on $q$ points that sees $g$ is a primitive recursive relation of the code and $q$. (`table_exists`, `found_iff`, `found_primrec`) Searching over all $q$ gives recursive enumerability. (`visible_re`)

**Step 2. Drops give actions of the same size.** If $q\ge b(R,g)$ and $P_{\mathrm{DP}}(G,q)<P(G,q)$, a minimizing cover is flat by Step 2 of Theorem 2, and its action on $q$ points sees $g$. (`drop_action`)

**Step 3. Computable size bounds.** Reduction of words does not increase length and a letter contributes at most $7$ steps to a walk. This gives primitive recursive upper bounds $\hat n\ge n$ and $\hat b\ge b(R,g)$. (`walks_le`, `vertices_le`, `bound_le`, `size_primrec`, `cap_primrec`) Replace $B$ by the monotone $\hat B(m)=\sum_{i\le m}B(i)$. If some finite action sees $g$, then one exists on at most $\hat B(\hat n)+\hat b$ points, and Step 1 decides this. (`search_decides`, `threshold_bound_decides`, `drop_bound_decides`) The third case follows from part 1 of Theorem 2. (`finiteness_decides`)

**Step 4. Finite quotients.** A presented group has a proper normal subgroup of finite index if and only if some finite action sees one of its generators, and there are finitely many generators. $\qquad\blacksquare$ (`quotient_iff`, `quotient_decides`, `threshold_bound_decides_quotients`, `drop_bound_decides_quotients`, `finiteness_decides_quotients`)

## Lean

| File | Content |
|---|---|
| [DPThreshold.lean](lean/DPThreshold.lean) | Covers, thresholds, partial covers, Whitney's formula, cones, interpolation, the family $G_k$, complete graphs |
| [DPThresholdBridge.lean](lean/DPThresholdBridge.lean) | Thresholds of presentation graphs, the explicit bound, decision by one comparison |
| [DPThresholdBridge/Search.lean](lean/DPThresholdBridge/Search.lean) | Codes of presentations and the primitive recursive search for finite actions |
| [DPThresholdBridge/Decision.lean](lean/DPThresholdBridge/Decision.lean) | Size bounds, finite quotients and Theorem 3 |
| [DPThresholdBridge/Audit.lean](lean/DPThresholdBridge/Audit.lean) | Theorem 3 (1) in full, with axiom reports for Theorems 2 and 3 |
