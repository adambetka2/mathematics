# Reed's bound on the chromatic number

[Reed's conjecture](https://www.proofatlas.ai/open-problems/#problem-reed-conjecture-on-chromatic-number) asks whether every finite simple graph satisfies
$$
\chi(G)\le\Big\lceil\frac{\Delta(G)+1+\omega(G)}2\Big\rceil ,
$$
where $\Delta$ is the maximum degree and $\omega$ the clique number.

**Proved.**

1. $\chi(G)\le\Delta(G)+1$, and the bound holds when $\omega(G)\ge\Delta(G)$.
2. Brooks' theorem: if $\Delta(G)\ge3$ and $G$ contains no clique on $\Delta(G)+1$ vertices, then $\chi(G)\le\Delta(G)$.
3. The bound holds when $\omega(G)\ge\Delta(G)-1$; when $\Delta(G)\ge3$ and $\omega(G)\ge\Delta(G)-2$; for every graph with $\Delta(G)\le4$; and for every graph with $\Delta(G)=5$ that contains a triangle.

**Open.** The conjecture in general. The draft file [AlphaTwoClasses.lean](lean/ReedBound/AlphaTwoClasses.lean) contains statements and proof attempts for Tutte's theorem, the Tutte–Berge formula, the bound for $\alpha(G)\le2$, Vizing's theorem, line graphs, chordal, split, co-bipartite and $P_4$-free graphs; it is excluded from the build and does not compile, so none of these is proved here.

## Proof

**Step 1. Greedy colouring.** Colouring the vertices in any order, each vertex sees at most $\Delta$ coloured neighbours. (`chi_le_maxDeg_add_one`) If $\omega\ge\Delta$, then $\omega=\Delta$ or $\Delta+1$ and the Reed bound equals $\Delta+1$. (`cliqueNum_le_maxDeg_add_one`, `reedBound_of_clique_ge_maxDeg`)

**Step 2. Degenerate orders.** In a connected graph with a vertex of degree less than $k$ and all degrees at most $k$, colour along a reverse breadth-first order ending at that vertex; every other vertex has a later neighbour, so $k$ colours suffice. (`exists_reverse_bfs_order`, `colorable_of_connected_exists_deg_lt`)

**Step 3. Lovász cherries.** A $2$-connected $d$-regular graph with $d\ge3$ that is not complete has a vertex $x$ with two non-adjacent neighbours $y,z$ such that removing $y$ and $z$ leaves a connected graph. Colouring $y$ and $z$ alike and then the rest in reverse breadth-first order towards $x$ uses $d$ colours. (`exists_lovasz_cherry`, `colorable_of_cherry`)

**Step 4. Brooks.** For a connected graph with $\Delta\ge3$ that is not complete: if it is not regular use Step 2; if it is regular and $2$-connected use Step 3; otherwise pick a cut vertex $x$, colour each component of $G-x$ together with $x$ by Step 2 (there $x$ has degree less than $\Delta$) with $x$ receiving the same colour, and combine. Apply this to each component. This proves part 2. (`brooks_theorem`, `brooks_theorem_general`)

**Step 5. Reed's bound.** If $\Delta\ge3$ and $\Delta-2\le\omega<\Delta$, Brooks gives $\chi\le\Delta\le\lceil(2\Delta-1)/2\rceil$, which is at most the Reed bound. If $1\le\Delta\le2$, an edge gives $\omega\ge2\ge\Delta$ and Step 1 applies; if $\Delta=0$ one colour suffices. For $3\le\Delta\le4$ an edge gives $\omega\ge2\ge\Delta-2$, and for $\Delta=5$ a triangle gives $\omega\ge3$. $\qquad\blacksquare$ (`reed_of_clique_ge_maxDeg_sub_two`, `reed_of_clique_ge_maxDeg_sub_one`, `reed_of_maxDegree_le_four`, `reed_of_maxDegree_five_and_triangle`)

## Computations

[circulants.sh](experiments/circulants.sh) samples $K_4$-free circulant graphs $H$ on $n\in\{13,16,\dots,37\}$ vertices and computes their independence numbers exactly. The complement $G=\overline H$ has $\omega(G)=\alpha(H)$ and $\alpha(G)\le3$, hence $\chi(G)\ge\lceil n/3\rceil$; in all samples this lower bound stays at or below the Reed bound $\lceil(n-d+\alpha(H))/2\rceil$ of $G$, where $d$ is the degree of $H$. This finds no counterexample.

## Lean

| File | Content |
|---|---|
| [ReedBound.lean](lean/ReedBound.lean) | Library root |
| [Statement.lean](lean/ReedBound/Statement.lean) | Graphs, colourings, $\chi$, $\Delta$, $\omega$, $\alpha$, the conjecture and greedy colouring |
| [BrooksSmallDegree.lean](lean/ReedBound/BrooksSmallDegree.lean) | Brooks' theorem and the cases of part 3 |
| [AlphaTwoClasses.lean](lean/ReedBound/AlphaTwoClasses.lean) | Draft for $\alpha\le2$ and special classes, not built |
