# Small screens of three conjectures

Three conjectures were tested by small solver searches: the total colouring conjecture, the Bollobás–Eldridge–Catlin packing conjecture, and the Buchsbaum–Eisenbud–Horrocks bound for Gorenstein ideals of codimension five.

**Proved.** Nothing. The searches found no counterexample.

**Open.** All three conjectures.

## Total colouring

The conjecture says that every graph has a total colouring, of vertices and edges together, with at most $\Delta+2$ colours. [total_coloring.sh](experiments/total_coloring.sh) encodes such a colouring as a Z3 integer problem with a 5 second limit per graph. Symmetry is broken by fixing the colours of one vertex and its edges.

The graphs are the complements of three 3-regular graphs on 10 vertices (Petersen graph, pentagonal prism, circulant $`C_{10}(1,5)`$) and ten random regular graphs for each $`(n,d)\in\{(9,6),(11,6),(13,6),(10,7),(12,7),(14,7),(11,8),(13,8)\}`$, 83 graphs in all. 82 have a total colouring with $\Delta+2$ colours. One random 8-regular graph on 13 vertices hit the time limit and is undecided.

## Graph packing

The conjecture says that two graphs on $n$ vertices with maximum degrees $\Delta_1,\Delta_2$ pack, that is, have edge-disjoint copies on the same vertex set, when $(\Delta_1+1)(\Delta_2+1)\le n+1$. The same script encodes a packing as a permutation matrix of Boolean variables. For $n=16$ and $\Delta_1=\Delta_2=3$ the condition holds. Nine graphs were used: $4K_4$, the Möbius–Kantor graph, Petersen plus $K_{3,3}$, $2K_4$ plus the cube, $K_4$ plus $2K_{3,3}$, the circulants $C_{16}(1,8)$ and $C_{16}(3,8)$, and two random cubic graphs. All 45 pairs, each graph with itself included, pack.

## Gorenstein Betti numbers

The Buchsbaum–Eisenbud–Horrocks conjecture says that the $i$-th Betti number of a module of codimension $c$ is at least $\binom ci$. A Gorenstein ideal of codimension 5 has a self-dual resolution with Betti numbers $(1,b_1,b_2,b_2,b_1,1)$, so the question is whether $b_2<\binom52=10$ can occur.

[gorenstein_betti.sh](experiments/gorenstein_betti.sh) asks Z3, for $`b_1\in\{6,7\}`$, $`b_2\in\{8,9\}`$ and socle degree $s$ from 4 to 14, for degree shifts of the generators and second syzygies that satisfy three necessary conditions: the shifts lie in the admissible range, the Herzog–Kühl equations of odd order 1 and 3 hold for the self-dual resolution (the even ones hold by symmetry), and the Hilbert function of the Artinian reduction is positive in degrees $2,\dots,s-1$. The first feasible socle degrees are

| Betti numbers | socle degree |
|---|---|
| $(1,6,8,8,6,1)$ | 7 |
| $(1,6,9,9,6,1)$ | 5 |
| $(1,7,8,8,7,1)$ | 5 |
| $(1,7,9,9,7,1)$ | 5 |

So these numerical conditions alone do not exclude $b_2<10$. No ring with such a resolution was constructed, and a feasible solution is not a counterexample.
