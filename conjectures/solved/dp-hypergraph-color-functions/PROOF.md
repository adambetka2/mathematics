# DP color functions of uniform hypergraphs

[Kaul and Mudrock](https://arxiv.org/abs/1904.07697) defined the DP color function of a graph and asked in Question 7 whether it is always eventually a polynomial; here the same function is set up for $r$-uniform hypergraphs, computed for hypertrees and loose cycles, and the analogue of Question 7 is answered negatively for every $r\ge3$.

Let $H$ be an $r$-uniform hypergraph on a finite set $V$ (`UniformHypergraph`). An $m$-fold cover $\sigma$ assigns a permutation $\sigma_{e,v}$ of $`\{1,\dots,m\}`$ to every hyperedge $e$ and vertex $v$ (`HCover`). A colouring $`c\colon V\to\{1,\dots,m\}`$ is forbidden on $e$ if there is a colour $a$ with $\sigma_{e,v}(c(v))=a$ for all $v\in e$, and proper if it is forbidden on no hyperedge (`HForbidden`, `HProper`). Let $Z(H,\sigma)$ be the number of proper colourings, $P(H,m)$ its value for the identity cover (the weak chromatic polynomial), and
```math
P_{\mathrm{DP}}(H,m)=\min_\sigma Z(H,\sigma).
```
(`hDpCount`, `hChromCount`, `hDpMin`) A partial cover forbids, on each hyperedge, a set of $r$-tuples any two of which differ at every vertex (`HPartialCover`).

**Theorem.** Let $r\ge2$ and $m\ge0$.

1. Partial covers give the same minimum as full covers. (`hDpMinPartial_eq_hDpMin`)
2. $Z(H,\sigma)$ does not change under $`\sigma_{e,v}\mapsto\sigma_{e,v}\,g_v^{-1}`$ or $`\sigma_{e,v}\mapsto\tau_e\,\sigma_{e,v}`$. (`hDpCount_gaugeTransform`, `hDpCount_edgeRelabel`)
3. For $r=2$ these are the usual DP colour counts of graphs, and $P_{\mathrm{DP}}$ is the graph DP color function. (`hDpCount_graphToHypergraph_eq`, `hDpMin_graphToHypergraph_eq`)
4. If $T$ is a linear hypertree with $e$ hyperedges, built by attaching one new hyperedge at a single old vertex at a time, then every cover of $T$ is gauge equivalent to the identity cover and

   $`\displaystyle P_{\mathrm{DP}}(T,m)=P(T,m)=m\,(m^{r-1}-1)^e .`$

   (`hypertree_gauge_equivalent_canonical`, `hDpMin_hypertree_eq_hChromCount`)
5. Let $C_L$ be the loose cycle with $L\ge3$ hyperedges, consecutive ones sharing one vertex. For every cover,

   $`\displaystyle Z(C_L,\sigma)=(m^{r-1}-1)^L+(-1)^L\big(\mathop{\mathrm{fix}}(h_\sigma)-1\big),`$

   where $h_\sigma$ is the holonomy of $\sigma$ around the cycle and $\mathop{\mathrm{fix}}$ counts fixed points. Hence $P_{\mathrm{DP}}(C_L,m)=P(C_L,m)$ for odd $L$, and $P_{\mathrm{DP}}(C_L,m)=P(C_L,m)-m$ for even $L\ge4$ and $m\ge2$. (`hDpCount_looseCycle_exact`, `hDpMin_looseCycle_odd`, `hDpMin_looseCycle_even`, `hDpMin_looseCycle_even_lt`)
6. Let $G^{(r)}$ be the $r$-uniform hypergraph obtained from a finite simple graph $G$ by adding $r-2$ new vertices to each edge. Every cover $\sigma$ of $G^{(r)}$ induces a graph cover $\tilde\sigma$ of $G$ with

   $`\displaystyle Z(G^{(r)},\sigma)=\sum_{A\subseteq E(G)}(-1)^{|A|}\,m^{(r-2)(|E|-|A|)}\,N_G(\tilde\sigma,A),`$

   where $N_G(\tilde\sigma,A)$ counts colourings that match along every edge of $A$; every graph cover arises this way, so $P_{\mathrm{DP}}(G^{(r)},m)$ is the minimum of the right side over graph covers of $G$. (`edgeExpansion_exact_identity`, `edgeExpansion_lift_eq`, `hDpMin_edgeExpansion_eq`)
7. For every $r\ge3$, the function $m\mapsto P_{\mathrm{DP}}(G_{20}^{(r)},m)$ is not eventually a polynomial, where $G_{20}$ is the $20$-vertex, $64$-edge graph of the [graph counterexample](../kaul-mudrock-dp-coloring/). (`hypergraph_not_eventually_polynomial`)
8. If $H$ is linear (two hyperedges share at most one vertex) and has $n$ vertices, then

   $`\displaystyle P(H,m)-P_{\mathrm{DP}}(H,m)\le 2^{|E(H)|}\,m^{\,n-3(r-1)},`$

   with the exponent read as $0$ when $n<3(r-1)$. (`hypergraph_asymptotic_bound`)

## Proof

**Step 1. Partial covers.** A partial cover can be completed to a full cover by extending each family of forbidden tuples to $m$ tuples that differ at every vertex, and completion can only remove proper colourings. Every full cover is a partial cover. (`exists_fullCover_le_partial`, `hDpMinPartial_eq_hDpMin`)

**Step 2. Gauge and Whitney.** Relabelling colours at a vertex or the forbidden colour on a hyperedge is a bijection on proper colourings. (`hDpCount_gaugeTransform`, `hDpCount_edgeRelabel`) Inclusion and exclusion over the set $A$ of hyperedges on which a colouring is forbidden gives
```math
Z(H,\sigma)=\sum_{A\subseteq E(H)}(-1)^{|A|}\,N(H,\sigma,A).
```
(`hDpCount_eq_sum_powerset`) For $r=2$, a hyperedge $`\{u,v\}`$ with permutations $\sigma_{e,u},\sigma_{e,v}$ is the graph edge with matching $\sigma_{e,v}^{-1}\sigma_{e,u}$, and every graph cover lifts. (`inducedGraphCover`, `liftGraphCover`, `hDpMin_graphToHypergraph_eq`)

**Step 3. Hypertrees.** By induction on the attachment order, a gauge at the new vertices and a relabelling of the new hyperedge make the new permutations the identity without touching the old ones. So every cover is equivalent to the identity cover. Attaching a hyperedge at one vertex multiplies the count by $m^{r-1}-1$. (`hypertree_gauge_equivalent_canonical`, `hChromCount_hypertree`)

**Step 4. Loose cycles.** The loose cycle has $n=L(r-1)$ vertices. In the expansion of Step 2, a proper subset $A$ of the hyperedges is a linear hyperforest, and a colouring forbidden on all of $A$ is fixed on each hyperedge of $A$ by one of its colours, so $`N(C_L,\sigma,A)=m^{\,n-|A|(r-1)}`$. For $A$ the whole cycle, a forbidden colouring is fixed by the colour at one junction vertex, which must return to itself around the cycle, so $N=\mathop{\mathrm{fix}}(h_\sigma)$. Summing,
```math
Z=\sum_{k\lt L}\binom Lk(-1)^k m^{(L-k)(r-1)}+(-1)^L\mathop{\mathrm{fix}}(h_\sigma)=(m^{r-1}-1)^L+(-1)^L\big(\mathop{\mathrm{fix}}(h_\sigma)-1\big).
```
(`cycleHolonomy`, `hDpCount_looseCycle_exact`) The identity cover has holonomy with $m$ fixed points. For odd $L$ the sign makes the identity cover minimal; for even $L$ a cyclic shift of colours on one hyperedge gives a holonomy without fixed points. (`cyclicShift`, `hDpMin_looseCycle_odd`, `hDpMin_looseCycle_even`)

**Step 5. Edge expansion.** Each private vertex is free unless its hyperedge is forbidden, which contributes a factor $m^{r-2}$ for every edge outside $A$; on an edge in $A$, the colours of all vertices are fixed by the colour at one end. The induced graph cover is $\tilde\sigma_{uv}=\sigma_{e,v}^{-1}\sigma_{e,u}$, and a graph cover lifts by putting the identity at private vertices. (`inducedExpansionCover`, `liftExpansionCover`, `edgeExpansion_exact_identity`, `hDpMin_edgeExpansion_eq`)

**Step 6. Non-polynomiality for $r\ge3$.** Apply Step 5 to $G_{20}$. A subset $A$ contributes $m^{(r-2)(64-|A|)+c(A)}$ at most, where $c(A)$ is the number of components. Put
```math
E_3=64(r-2)+20-3(r-1),\qquad E_4=64(r-2)+20-4(r-1),
```
the exponents of a triangle and of a four-cycle. For $r\ge3$, $E_3\ge E_4+2$. If a graph cover is not flat on some triangle, its count exceeds that of the identity cover by a term of order $m^{E_3}$, which beats all other differences for $m\ge2^{64}+1$; so a minimizer is flat. (`G20_E4_add_two_le_E3`, `G20_nonflat_gt_canon`) A flat cover of $G_{20}$ normalizes along a spanning tree and the $48$ triangles to a cover that is one involution $\tau$ on the twisted edges and the identity elsewhere. (`G20_flat_normalize_involution`) For such covers, $N_G$ is a power of $m$ times a power of $\mathop{\mathrm{fix}}(\tau)$. (`N_graph_involution`) Diamonds, with $|A|=5$ and rank $3$, contribute exactly as for the identity cover. (`N_graph_diamond_flat`) Every other subset with $|A|\ge5$ has exponent at most $E_4-1$. The four-edge subsets of rank three with one unbalanced component (`G20_oddFour`) form a nonempty set. (`G20_oddFour_pos`) This gives a polynomial $B$ with
```math
\Big|Z-B(m)-|\mathcal C_{\mathrm{odd}}|\mathop{\mathrm{fix}}(\tau)\,m^{E_4}\Big|\le 2^{64}\,m^{E_4-1}.
```
(`G20_flat_asymptotic`) For even $m$, reversing colours on the twisted edges gives $\mathop{\mathrm{fix}}(\tau)=0$; for odd $m$, every involution has a fixed point. So the minimum is within $O(m^{E_4-1})$ of $B$ for even $m$ and at least $B+|\mathcal C_{\mathrm{odd}}|m^{E_4}-O(m^{E_4-1})$ for odd $m$, which no polynomial can follow. $\qquad\blacksquare$ (`hypergraph_not_eventually_polynomial`) The finite low-rank identity used for the graph case is not needed here.

**Step 7. Linear hypergraphs.** In the expansion of $P-Z$, subsets with $|A|\le2$ are acyclic and contribute equally to both counts, and subsets with $|A|=3$ contribute non-positively to $P-Z$, since the identity cover maximizes each $N(H,\sigma,A)$. For $|A|\ge4$ the number of components is at most $n-3(r-1)$, except when $r=3$ and $A$ is a Pasch configuration $`\{abx,bcy,caz,xyz\}`$. (`linear_four_compCount_or_pasch`) Distinct Pasch configurations share no three hyperedges (`pasch_unique_completion`), and the error of each Pasch configuration is cancelled by its four three-edge subsets (`pasch_cancel_bound`). Bounding each remaining term by $m^{n-3(r-1)}$ and counting subsets gives item 8. (`hypergraph_asymptotic_bound`)

## Lean

| File | Content |
|---|---|
| [DPHypergraph.lean](lean/DPHypergraph.lean) | Definitions and all results above |
