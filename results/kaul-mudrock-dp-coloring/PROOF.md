# A DP color function that is not eventually polynomial

[Kaul and Mudrock, Question 7](https://arxiv.org/abs/1904.07697) asks whether the DP color function of every finite graph agrees with a polynomial for all large $m$; [Kaul, Mudrock, Sharma and Ullyot](https://arxiv.org/abs/2608.02335) prove this for bipartite graphs, and the graph below, which has triangles, answers the question negatively.

Take the four-dimensional cube $\{0,1\}^4$ with its $32$ edges. Add a centre to each of its $24$ square faces and join it to the four corners of that face. Identify antipodal points, including opposite face centres. The quotient $G$ has $8$ corner classes and $12$ face centres, so $20$ vertices, and $16+48=64$ edges (`edges`). It has $48$ triangles, $192$ four-cycles and no $K_4$.

For $q\ge1$, a $q$-fold cover of $G$ assigns to each edge $uv$ a permutation $\pi_{uv}$ of $\{1,\dots,q\}$. A colouring $x\colon V\to\{1,\dots,q\}$ is proper if $\pi_{uv}(x_u)\ne x_v$ for every edge (`Raw`, `legal`, `rawCount`). The DP color function $P_{\mathrm{DP}}(G,q)$ is the least number of proper colourings over all covers. Covers by partial matchings give the same minimum (`RawPartial`).

**Theorem.** There is no real polynomial $P$ and no $N$ with $P_{\mathrm{DP}}(G,q)=P(q)$ for all $q\ge N$. The same holds when the minimum is taken over covers by partial matchings. (`raw_not_eventually_polynomial_unconditional`, `raw_partial_not_eventually_polynomial_unconditional`)

More precisely, there is a polynomial $B$ such that for all large $q$ the minimum equals $B(q)$ when $q$ is even and exceeds $B(q)$ when $q$ is odd.

## Proof

**Step 1. Gauge normalization.** Relabel the colours at each vertex by transport along a fixed spanning tree of $19$ edges. This does not change the number of proper colourings and makes every tree permutation the identity. Every such normalized cover comes from some cover, so the minimum may be taken over normalized covers. (`frame`, `normalize`, `gauge_count`, `full_range`)

**Step 2. Whitney expansion.** By inclusion and exclusion,
$$
Z(\pi)=\sum_{S\subseteq E}(-1)^{|S|}\,\#\{x:\ \pi_{uv}(x_u)=x_v\ \text{for all } uv\in S\}.
$$
(`cancellation`, `whitney`) For a set $S$ of edges, a colour at a root determines its whole component, and it must be fixed by every loop of the component read as a word in the permutations. So each term is a product over components of the number of colours fixed by all loop words. (`forest_count`)

**Step 3. Low rank terms.** Let the rank of $S$ be $20$ minus the number of components, isolated vertices included. The terms of rank at least four are kept as symbolic products on both sides of the identity, so no enumeration of $2^{64}$ subsets is needed. (`ranked_count`, `divide`) The $46{,}961$ subsets of rank at most three fall into the following families, where $w$ is the joint fixed-point count of the loops of the cyclic component.

| Rank | Selected edges | Number | Contribution per subset |
|---:|---|---:|---|
| 0 | Empty | 1 | $q^{20}$ |
| 1 | One edge | 64 | $-q^{19}$ |
| 2 | Two edges | 2,016 | $q^{18}$ |
| 2 | Triangle | 48 | $-w\,q^{17}$ |
| 3 | Three-edge forest | 41,616 | $-q^{17}$ |
| 3 | Triangle and one more edge | 2,928 | $+w\,q^{16}$ |
| 3 | Four-cycle | 192 | $+w\,q^{16}$ |
| 3 | Two triangles sharing an edge | 96 | $-w\,q^{16}$ |

Rank at most three allows at most four vertices in a connected component, and there is no $K_4$, so a cyclic component is a triangle, a triangle with a pendant edge, a four-cycle or a diamond. A diamond needs both of its loops based at one vertex. A four-cycle counts even when its vertices span a chord that was not selected. The triangles give $-48q^{18}+D\,q^{17}$, where $D$ counts pairs of a triangle and a colour at which the triangle's word moves the colour. Each triangle has $61$ choices of an extra edge, giving $61$ copies of its fixed-point test. The identity is proved in the kernel by a leaf removal lemma for forests and triangles with an extra edge, a classification of all rank-three subsets by component sizes and the absence of $K_4$, and explicit bijections for the $48$ triangles, $192$ four-cycles and $96$ diamonds. (`lowTable`, `counted`)

**Step 4. Triangles force an involution.** After normalization each triangle tests one permutation identity. At most $2D$ colours fail the test at themselves or at their image under the permutation of edge $3$. (`dirty_bound`) At a colour where all tests pass, every remaining edge permutation either fixes or exchanges the pair, according to a twist bit on that edge; with $D=0$ all transports are one common involution on the $16$ twisted edges and the identity elsewhere. (`transport`, `clean_involution`) If moreover the permutation of edge $3$ has no fixed points, this involution pairs all $q$ colours, so $q$ is even. (`parity`) For every even $q$, reversing the colour order on the twisted edges gives a cover with no defect and no fixed points. (`model_defect`, `model_fixed`)

**Step 5. Loops and products.** For a connected edge set whose loop words all have even twist, the number of colours fixed by all loops differs from $q$ by at most $2D$; otherwise it differs from the number $F$ of fixed points of edge $3$ by at most $2D$. This handles inverses and arbitrary products of letters. (`word_action`, `even_error`, `odd_error`) The same control extends to products over several components. (`product_error`, `term_bound`)

**Step 6. Separation.** Let $s=84$ be the number of four-cycles with odd twist and $t$ the number of remaining signed terms. There is a polynomial $B$ such that for $q\ge1+2s+34t$ every normalized cover satisfies
$$
Z(\pi)\ \ge\ B(q)+D\,q^{16}+F\,q^{15},
$$
with equality when $D=F=0$. (`separation`, `exact_even`) For odd $q$, Step 4 gives $D>0$ or $F>0$, so $Z(\pi)>B(q)$. (`strict_odd`) Hence the minimum equals $B(q)$ for all large even $q$ and exceeds $B(q)$ for all large odd $q$. A polynomial equal to $B$ at infinitely many integers is $B$, so no polynomial agrees with the minimum for all large $q$. (`not_eventually_polynomial`, `cube_not_eventually_polynomial`)

**Step 7. Conclusion.** Steps 1 and 3 identify the minimum over all covers with the minimum of the expansion, which gives the theorem for full covers. A partial cover can be completed to full permutations, and completion can only lower the count, so the least values over partial and full covers coincide. $\qquad\blacksquare$ (`raw_not_eventually_polynomial`, `rawPartial_isLeast_iff`)

## Scope

The flat part of the argument uses a gauge group of order two, so it does not show that noncommuting transports are ever needed. A graph whose eventual optimizers need noncommuting transports, built from the quaternion group, is treated in [DP undecidability](../dong-yang-dp-undecidability/). The $r$-uniform hypergraph analogue is in [hypergraph DP color functions](../dp-hypergraph-color-functions/).

[compile_cube.py](compile_cube.py) regenerates the edge and word lists of `Expansion.lean` and independently enumerates all subsets of rank at most three. It is a cross-check and is not used by the Lean proof.

## Lean

| File | Content |
|---|---|
| [DPColoring.lean](lean/DPColoring.lean) | Library root |
| [Parity.lean](lean/DPColoring/Parity.lean) | Covers, the $48$ triangle tests, transport at clean colours |
| [Sheets.lean](lean/DPColoring/Sheets.lean) | Defect $D$, fixed points $F$, the parity lemma and the model cover |
| [Loops.lean](lean/DPColoring/Loops.lean) | Loop words and their fixed colours |
| [Products.lean](lean/DPColoring/Products.lean) | Error bounds for products over components |
| [Forest.lean](lean/DPColoring/Forest.lean) | Matched colourings counted through a spanning forest |
| [Count.lean](lean/DPColoring/Count.lean) | Whitney expansion and the split by rank |
| [Minimum.lean](lean/DPColoring/Minimum.lean) | Separation and non-polynomiality for an expansion |
| [Cube.lean](lean/DPColoring/Cube.lean) | Words, components and assembly of the expansion |
| [Expansion.lean](lean/DPColoring/Expansion.lean) | The $64$ edges and the term lists of $G$ |
| [Frames.lean](lean/DPColoring/Frames.lean) | Arbitrary covers and gauge normalization |
| [Correspondence.lean](lean/DPColoring/Correspondence.lean) | From the low rank identity to the statement for arbitrary covers |
| [LowTableData.lean](lean/DPColoring/LowTableData.lean) | Edge indexing and decidable data for the low rank identity |
| [LowTable.lean](lean/DPColoring/LowTable.lean) | The low rank identity, the final theorem and partial covers |
| [Decision.lean](lean/DPColoring/Decision.lean) | Auxiliary lemmas: commutators of involution extensions, fixed points of involutions on odd sets, a parity criterion for non-polynomiality |
| [Audit.lean](lean/DPColoring/Audit.lean) | Axiom reports for the main theorems |
| [Decision/Audit.lean](lean/DPColoring/Decision/Audit.lean) | Axiom reports for the auxiliary lemmas |
