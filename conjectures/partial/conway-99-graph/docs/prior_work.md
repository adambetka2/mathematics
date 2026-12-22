# Conway's 99-graph: statement, status and prior work

Checked on 22 December 2026. Only sources fetched that day are cited; results known to me only through another paper's citation are marked as such.

## Statement and source

Problem 2 of Conway's [Five \$1,000 Problems (Update 2017)](https://oeis.org/A248380/a248380.pdf): is there a graph on 99 vertices in which every edge lies in a unique triangle and every non-edge in a unique quadrilateral? Equivalently, does a strongly regular graph with parameters $(99,14,1,2)$ exist. The Lean statement is `Conway99Problem` in [Statement.lean](../lean/Conway99/Statement.lean).

## Why it is still open

- [Epoch FrontierMath: Open Problems](https://epoch.ai/frontiermath/open-problems/conway-99-graph) lists it as unsolved (page fetched today; data file dated 18 December 2026).
- [ProofAtlas, famous problems](https://www.proofatlas.ai/open-problems/famous/) lists it among open problems.
- [Thakkar and Severini, arXiv:2608.11211v3](https://arxiv.org/abs/2608.11211) (9 November 2026) state that the problem remains open.

The parameters pass the eigenvalue, Krein and absolute-bound tests, so no standard feasibility condition applies. Low-order counting does not help either: all counts of induced subgraphs on at most five vertices are forced, and the six-vertex counts leave one free parameter (see [PROOF.md](../PROOF.md)).

## What a solution would change

A construction would give the third member of the family $\mathrm{srg}(v,k,1,2)$ after the $3\times3$ rook graph and the Berlekamp–van Lint–Seidel graph on 243 vertices, and the first one that is not a Cayley graph. A proof of non-existence would need a new necessary condition for strongly regular graphs, since every known one is satisfied.

## Prior work

**Automorphisms.** Let $G$ be the automorphism group of a putative graph.

- [Cesarz and Woldar, arXiv:2308.02978](https://arxiv.org/abs/2308.02978) (Algebraic Combinatorics 8 (2025), per the citation in arXiv:2608.11211). Its abstract recalls that Makhnev and Minakova (Discrete Math. Appl. 14 (2004)) proved $|G|$ divides $2\cdot3^3\cdot7\cdot11$ and that $2\mid|G|$ implies $|G|\mid42$. The paper proves: if $7\mid|G|$ then $G\cong\mathbb Z_7$; if $2\mid|G|$ then $|G|\mid6$.
- [Thakkar and Severini, arXiv:2608.11211v3](https://arxiv.org/abs/2608.11211), Section 2.4, report that Behbahani and Lam (Discrete Math. 2011) showed by an orbit-matrix computation that every automorphism of prime order has order 2 or 3, and that Crnković and Maksimović (Contrib. Discrete Math. 2020) excluded groups of order 6 and 9, and conclude $|G|\in\{1,2,3\}$. I have not read the two cited papers themselves.
- [Ishida, arXiv:2606.29183v2](https://arxiv.org/abs/2606.29183), Proposition 8.7: an automorphism $x$ of order 3 has either no fixed vertex and $a_1(x)=18$, or fixes exactly a triangle and $a_1(x)=6$, where $a_1(x)$ is the number of vertices adjacent to their image. The same section records $a_1=14$ for an involution.

So the symmetric cases that remain are a group of order 2 and a group of order 3, the latter in the two forms of Ishida's proposition.

**Computer search.**

- [Thakkar and Severini, arXiv:2608.11211v3](https://arxiv.org/abs/2608.11211): fixing a vertex reduces the problem to a 12-regular graph on 84 vertices; a general CP-SAT model of this reduction does not terminate. An orbit model for a prescribed automorphism was run on the single-fixed-point $\mathbb Z_7$ case, known to be infeasible, and returned no answer after 48 hours on 14 cores; the fixed-point-free $\mathbb Z_3$ model returned no answer in 1800 seconds. No circulant graph on $\mathbb Z/99$ satisfies more than 68.0% of the 4950 constraints; the best 14-regular graph found satisfies 76.67%.
- [Natal and Al-saadi, arXiv:2610.16266v2](https://arxiv.org/abs/2610.16266): a spanning subgraph with 189 edges is forced, and the remaining edges form a graph with spectrum $12^1,(-4)^{30},3^{40},(-2)^6,0^7$. This is the second-subconstituent structure also recorded in [PROOF.md](../PROOF.md).

**Other.** [Zehavi and de Olivera, arXiv:1707.08047](https://arxiv.org/abs/1707.08047) and [Reimbayev, arXiv:2409.10620](https://arxiv.org/abs/2409.10620) were located by the arXiv search but not read beyond their titles.

**Formalizations.** `FormalConjectures/Wikipedia/Conway99Graph.lean` in google-deepmind/formal-conjectures (clone of 22 December 2026) states the problem as open. No formal proof of existence or non-existence was found there.

Not yet searched: Semantic Scholar and OpenAlex citation graphs, Brouwer's table of strongly regular graphs, Zenodo, and the other registries listed in the working rules. Their hosts are not reachable from this environment.

## Approach taken here

Assume an automorphism $g$ of order 3 and use the forced structure around it to make the search exact.

1. Every orbit of size 3 is a triangle or an independent set. A vertex outside an independent orbit is adjacent to at most two of its points, and exactly two orbits (or one orbit and one fixed vertex) are adjacent to two points of it; such a pair of orbits spans a hexagon.
2. Counting $g$-invariant triangles modulo 3, together with the trace of the orbit quotient matrix modulo 7, gives the number $t$ of triangle orbits: $t=2$ when $g$ fixes a triangle, and $t\in\{6,27\}$ when $g$ has no fixed vertex. Ishida's proposition gives $t=6$ in the second case.
3. When $g$ fixes a triangle $\{u,v,w\}$, labelling the 60 vertices far from it by pairs of neighbours of $u$ fixes all adjacencies at $u$ and its neighbours. The remaining unknown is a $g$-invariant graph on 84 vertices in 28 orbits, which is encoded as a SAT instance in [orbit_model.py](../experiments/orbit_model.py).

A satisfying assignment is an edge list that Lean can check directly. An unsatisfiable answer is computational evidence only, until the case analysis is formalized.
