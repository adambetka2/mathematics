# Rank-3 candidates for the Conforti–Cornuéjols conjecture

The [Conforti–Cornuéjols conjecture](https://www.proofatlas.ai/open-problems/#problem-conforti-cornuejols-conjecture) states that every clutter with the packing property has the max-flow min-cut property. This folder proves a size bound for one family of rank-3 candidate counterexamples and records computer searches in that family. There is no Lean formalization.

**Proved.** Let $H$ be a 3-uniform hypergraph that is linear (two edges share at most one vertex), has no loose triangle (three edges meeting pairwise in three distinct vertices), and has all degrees even, with some vertex of degree at least $4$. Then $H$ has at least $15$ vertices.

**Open.** The conjecture. The searches below found no counterexample; they test idealness on random weights only, and the packing property exactly only on small clutters.

## Proof

**Step 1. The star of a vertex.** Let $v_0$ have degree at least $4$ and take four of its edges $`\{v_0,a_i,b_i\}`$. By linearity they meet only in $v_0$, so the eight vertices $`N=\{a_i,b_i\}`$ are distinct.

**Step 2. A second edge at each neighbour.** Each $u\in N$ has even positive degree, so it lies in an edge $`\{u,x,y\}`$ not containing $v_0$. If $x$ lay in the same star edge as $u$, two edges would share two vertices. If $x$ lay in another star edge, that edge, the star edge of $u$ and $`\{u,x,y\}`$ would form a loose triangle through $v_0$, $x$ and $u$. Hence $`x,y\in M=V\setminus(\{v_0\}\cup N)`$.

**Step 3. A triangle-free graph on $M$.** The eight pairs $`\{x,y\}`$ are distinct, since two edges $`\{u,x,y\}`$, $`\{u',x,y\}`$ would share two vertices. They form a graph on $M$ with $8$ edges. A triangle $`\{x,y\},\{y,z\},\{x,z\}`$ in it would give three edges of $H$ meeting pairwise in $y$, $z$, $x$, a loose triangle. So the graph is triangle-free.

**Step 4. Mantel.** A triangle-free graph on $m$ vertices has at most $\lfloor m^2/4\rfloor$ edges, and $\lfloor25/4\rfloor=6<8$. So $|M|\ge6$ and $|V|\ge1+8+6=15$. $\qquad\blacksquare$

For $|M|=8$ the graph can be two disjoint $4$-cycles or an $8$-cycle; the candidates on $16$ and $17$ vertices in the scripts are built this way.

## Searches

For a clutter $C$ on $V$ and weights $w\ge0$, $\tau_w$ is the minimum weight of a cover, $`\tau^*_w`$ its linear relaxation and $`\nu_w`$ the maximum $`w`$-packing of edges. $`C`$ is ideal if $`\tau^*_w=\tau_w`$ for all $w$, has the packing property if $\nu=\tau$ for every minor, and has the max-flow min-cut property if $\nu_w=\tau_w$ for all $w$. A counterexample is a clutter with the packing property and a weight with $\tau_w>\nu_w$.

| Script | What it computes |
|---|---|
| [verify.py](experiments/verify.py) | Covers and packings by linear and integer programming; idealness on random weights; the packing property by recursion over minors. Controls: $Q_6$ is ideal without the packing property, $C_5$ is not ideal, $K_{3,3}$ is ideal with the packing property |
| [dual_enumeration.py](experiments/dual_enumeration.py) | Six-edge clutters on $8$ to $12$ vertices built from a graph on six vertices with no independent set of type $2+1$, with $w=(2,1,\dots,1)$ |
| [rank3_search.py](experiments/rank3_search.py) | Linear even-degree 3-uniform hypergraphs on $9$ to $13$ vertices found with Z3, tested for $\tau_w>\nu_w$ and idealness |
| [rank3_large.py](experiments/rank3_large.py) | Triangle-free candidates on $15$ to $19$ vertices built as in Step 3, with $w$ equal to half the degree |
| [ideal_hypergraphs.py](experiments/ideal_hypergraphs.py) | Idealness of three candidates on $16$ and $17$ vertices and a search for a minimal minor without the packing property |
| [rank3_small.py](experiments/rank3_small.py), [odd_hole_blocking.py](experiments/odd_hole_blocking.py), [counterexample_synthesis.py](experiments/counterexample_synthesis.py) | Start from a candidate with $\tau^*_w=\tau_w>\nu_w$, repeatedly find a minimally non-ideal minor by random search and add an edge that removes it, keeping $\tau_w>\nu_w$ and $\nu=\tau$ at $w=1$ |

A run of dual_enumeration.py gives $3990$ clutters, $87$ after merging equal size and degree signatures. All $87$ have $\tau_w=3>\nu_w=2$, $22$ pass the random idealness test, and none of these $22$ has the packing property. In the recorded runs the edge-adding searches stopped, after at most $21$ steps, at a minimally non-ideal minor that could not be removed without destroying $\tau_w>\nu_w$ or the packing property at $w=1$.
