# Multifold DP color functions

[Kaul and Mudrock](https://arxiv.org/abs/1904.07697) asked whether the DP color function is eventually polynomial, whether it differs from the chromatic polynomial by $O(m^{n-3})$, and whether joining a vertex makes the two equal for large $m$. Here the same questions are answered for $k$-fold DP colorings, for every $k\ge1$.

Let $G$ be a finite simple graph on $n$ vertices. A full $m$-fold cover $\sigma$ assigns to each oriented edge $uv$ a permutation $\sigma_{uv}$ of $\{1,\dots,m\}$ with $\sigma_{vu}=\sigma_{uv}^{-1}$. A $k$-fold coloring $c$ assigns to each vertex a $k$-element set $c(v)\subseteq\{1,\dots,m\}$. It is proper for $\sigma$ if $\sigma_{uv}(c(u))\cap c(v)=\emptyset$ on every edge. Write $Z_k(G,\sigma)$ for the number of proper $k$-fold colorings, $P_k(G,m)=Z_k(G,\mathrm{id})$ for the $k$-fold chromatic polynomial, and
$$
P_{\mathrm{DP},k}(G,m)=\min_\sigma Z_k(G,\sigma).
$$

**Theorem.** Let $k\ge1$.

1. For every graph $G$ on $n$ vertices there is $C>0$ with
$$
P_k(G,m)-P_{\mathrm{DP},k}(G,m)\le C\,m^{kn-3}\qquad (m\ge k).
$$
2. For every graph $G$ there is $N$ such that $P_{\mathrm{DP},k}(G\vee K_1,m)=P_k(G\vee K_1,m)$ for all $m\ge N$.
3. There is an explicit graph $G_{20}$ on 20 vertices such that $m\mapsto P_{\mathrm{DP},k}(G_{20},m)$ agrees with no polynomial for all large $m$.

Along the way: for every forest $T$, $P_{\mathrm{DP},k}(T,m)=P_k(T,m)$, and for a tree on $N$ vertices both equal $\binom mk\binom{m-k}{k}^{N-1}$. For the 4-cycle, $Z_k(C_4,\sigma)\le P_k(C_4,m)$ for every cover and $P_{\mathrm{DP},k}(C_4,m)<P_k(C_4,m)$ whenever $m\ge 2k$.

## Proof

**Step 1. Basic facts.** Minimizing over partial covers (matchings instead of permutations on each edge) gives the same value $P_{\mathrm{DP},k}$. Every full cover is a partial cover, and every partial matching extends to a permutation, which can only remove colorings. (`dpKMinPartial_eq_dpKMin`) A gauge change $\sigma_{uv}\mapsto g_v^{-1}\sigma_{uv}g_u$ by permutations $g_v$ does not change $Z_k$. (`dpKCount_gaugeTransform`) For $k=1$ the definitions reduce to ordinary DP colorings. (`dpKCount_one_eq_dpCount`, `dpKMin_one_eq_dpMin`)

**Step 2. Forests.** By peeling leaves, every cover of a forest is gauge equivalent to the identity cover. (`acyclic_cover_gauge_canonical`) Hence $P_{\mathrm{DP},k}=P_k$ on forests. (`dpKMin_acyclic_eq_chromKCount`, `dpKMin_tree_eq_chromKCount`) On a tree the root has $\binom mk$ choices and every other vertex has $\binom{m-k}{k}$ choices given its parent. (`chromKCount_tree_formula`, `dpKMin_tree_formula`)

**Step 3. The 4-cycle.** After a gauge change only one edge of $C_4$ carries a permutation $\pi$. Summing over the sets $S_0,S_2$ at two opposite vertices,
$$
Z_k(C_4,\sigma)=\sum_{S_0,S_2}\binom{m-|S_0\cup S_2|}{k}\binom{m-|\pi(S_0)\cup S_2|}{k}.
$$
(`dpKCount_C4_eq`) The Cauchy–Schwarz inequality gives $Z_k(C_4,\sigma)\le P_k(C_4,m)$. (`dpKCount_C4_le_chromKCount`) For $m\ge 2k$ a suitable $\pi$ makes the inequality strict. (`dpKMin_C4_lt_chromKCount`)

**Step 4. Inclusion and exclusion over cover subgraphs.** A bad event is a pair (edge, color) at which a coloring conflicts. For a set $M$ of bad events let $\Phi(M)$ be the number of colorings satisfying all of them; it is a product over vertices of binomial coefficients. Then
$$
Z_k(G,\sigma)=\sum_{M}(-1)^{|M|}\Phi(M).
$$
(`dpKCount_eq_inclusion_exclusion`) Let a set $D$ of colors be invariant under all $\sigma_{uv}$. The total weight of the sets $M$ of rank at least $R$ that touch $D$ is at most $C_{G,k}\,|D|\binom mk^n m^{-R-1}$. (`dirty_tail_bound`) The terms of rank at most 2 differ between two covers only through the triangle defect $D(\sigma)$, the number of pairs (triangle, color) on which the three permutations of the triangle do not close up. The difference is $(D(\sigma_1)-D(\sigma_2))\binom{m-1}{k-1}^3\binom mk^{n-3}$. (`rank_le_two_diff_eq_defect`) Combining the two: if $\sigma_1,\sigma_2$ agree outside an invariant set $D$, then
$$
\Big|Z_k(\sigma_1)-Z_k(\sigma_2)-\big(D(\sigma_1)-D(\sigma_2)\big)\big(\tfrac km\big)^3\tbinom mk^n\Big|\le 2C_{G,k}|D|\tbinom mk^n m^{-4}.
$$
(`clean_dirty_diff_bound`)

**Step 5. Part 1.** Compare a minimizing cover with the identity cover, taking $D$ to be all $m$ colors. The defect term has the favorable sign, so $P_k-P_{\mathrm{DP},k}\le 2C_{G,k}\,m\binom mk^n m^{-4}\le C m^{kn-3}$. Graphs with fewer than three vertices are forests and Step 2 applies. (`kfold_asymptotic_bound`)

**Step 6. Part 2.** In $G\vee K_1$ gauge every apex edge to the identity. Let $D$ be the colors moved by some edge permutation. Every edge of $G$ lies in a triangle with the apex, so every moved color contributes to the triangle defect, and $D(\sigma)\ge |D|$. For large $m$ the defect term in Step 4 beats the error, and $Z_k(\sigma)\ge P_k$. (`kfold_cone_join_exact`)

**Step 7. Flat covers.** Fix a symmetric labeling of the edges as twisted or untwisted. For $2P+F=m$ let $\tau_P$ swap the colors in $P$ disjoint pairs and fix the other $F$. The flat cover uses $\tau_P$ on twisted edges and the identity elsewhere. There is a polynomial $Q_k(F,x)$ with $Z_k$ of the flat cover equal to $Q_k(F,2P+F)$. (`dpKCount_flatCoverAt_eq_eval`) Suppose every triangle has an even number of twisted edges. Turning two fixed colors into one swapped pair lowers $Z_k$ by
$$
2\,|E_4|\binom{m-1}{k-1}^4\binom mk^{n-4}+O\Big(\binom mk^n m^{-5}\Big),
$$
where $E_4$ is the set of chordless 4-cycles with an odd number of twisted edges. (`flat_step2_diff`) If $n\ge5$ and $E_4$ is nonempty, then $Q_k(1,\cdot)\ne Q_k(0,\cdot)$. (`flatPoly_at_one_ne_zero`)

**Step 8. A criterion for non-polynomiality.** Assume in addition a rigidity property with constant $C_D$. Every cover is gauge equivalent to one that, outside an invariant set of at most $C_D$ times its triangle defect many colors, acts by a fixed involution on twisted edges and trivially on untwisted ones. For large $m$, Step 4 shows that replacing the cover on that set by the involution does not increase $Z_k$. Step 7 then shows that the count is smallest with as many swapped pairs as possible. Hence $P_{\mathrm{DP},k}(G,m)=Q_k(m\bmod 2,m)$ for large $m$. Even and odd $m$ follow different polynomials, so the function is not eventually polynomial. (`kfold_not_eventually_polynomial_of_Z2_complex`)

**Step 9. The graph $G_{20}$.** $G_{20}$ is $K_{4,4}$ together with twelve further vertices, each joined to two vertices on each side of $K_{4,4}$: 20 vertices and 64 edges, with an explicit twist labeling. Lean checks by evaluation that all triangles are untwisted and that the 4-cycle $0,1,3,4$ is chordless and twisted. Rigidity with $C_D=2$ follows from a gauge along a spanning tree and a certificate of 89 steps that transport the involution around triangles. Lean replays it as a Boolean computation in the kernel. (`g20_triangle_rigidity`) Step 8 gives Part 3. $\qquad\blacksquare$ (`kfold_not_eventually_polynomial`)

## Lean

| File | Content |
|---|---|
| [DPKfold.lean](lean/DPKfold.lean) | Definitions, all proofs and the graph $G_{20}$ with its certificate |
| [Audit.lean](lean/DPKfold/Audit.lean) | Axiom reports for the main theorems |
