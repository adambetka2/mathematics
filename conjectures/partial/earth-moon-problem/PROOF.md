# Earth–Moon problem: search for biplanar graphs with chromatic number 10

Ringel's Earth–Moon problem asks for the largest chromatic number $\chi_2$ of a graph of thickness two, that is, the union of two planar graphs on the same vertices. It is known that $9\le\chi_2\le12$: Sulanke's graph $K_6\vee C_5$ on 11 vertices has chromatic number 9, and a biplanar graph has at most $6n-12$ edges, so it has a vertex of degree at most 11.

**Proved.** No new theorem. The searches below found no biplanar graph with chromatic number 10.

**Open.** Whether $\chi_2$ is 9, 10, 11 or 12.

## Searches

The main search works with pairs $(T_1,T_2)$ of maximal planar triangulations on $n$ vertices, whose union is biplanar by construction. It changes them by diagonal flips, swaps of vertex labels and relabelings of 3-cycles, and minimizes the number $I_3$ of independent triples of the union. If $I_3=0$ then the independence number is at most 2, so $\chi\ge\lceil n/2\rceil$. On 19 vertices this would give $\chi\ge10$.

| $n$ | Smallest $I_3$ found | Largest exact $\chi$ found |
|---|---:|---:|
| 13 | 0 | 9 |
| 14–16 | 0 | 8 |
| 17 | 1 | 8 |
| 18 | 2 | 8 |
| 19 | 5 | 8 |

At $n=13$ the search reproduces a biplanar graph with $\chi=9$. At $n=19$ the best union found uses $102$ edges and still has five independent triples.

These are heuristic searches. They give no bound on $\chi_2$.

## Programs

| File | Content |
|---|---|
| [biplanar_search.c](experiments/biplanar_search.c) | Flip and relabeling search over pairs of triangulations, with exact chromatic number |
| [biplanar_table.c](experiments/biplanar_table.c) | The same search over $n=13,\dots,20$, printing the best pairs |
| [biplanar_19.c](experiments/biplanar_19.c) | Multi-restart search at $n=19$ for $I_3=0$ |
| [chi_10.sh](experiments/chi_10.sh) | Thickness-two tests of candidate graphs with independence number 2, with $K_6\vee C_5$ as a control |
| [random_biplanar.sh](experiments/random_biplanar.sh) | Exact chromatic numbers of random unions of two planar graphs |
