# Stanley's tree question for chromatic symmetric functions: search on 30 vertices

[Stanley's question](https://www.proofatlas.ai/open-problems/#problem-stanley-s-chromatic-symmetric-function-tree-conjecture) (1995) asks whether non-isomorphic trees always have different chromatic symmetric functions. Heil and Ji checked all trees with at most 29 vertices.

**Proved.** No new theorem. Within the classes of 30-vertex trees scanned below, no two non-isomorphic trees have the same chromatic symmetric function, provided the programs are correct.

**Open.** The question for all trees.

## Searches

A tree is cut at its centroid edge or centroid vertex into rooted branches. For each rooted tree the programs precompute data from which the chromatic symmetric function of the whole tree, evaluated at a random point modulo the primes $2^{31}-1$ and $2147483629$, follows by a short merge formula with 16 multiplications. Equal functions give equal fingerprints, so distinct fingerprints prove distinct functions. Trees are first bucketed by the number of leaves and by the numbers of vertices of degree 2, 3 and 4, which the chromatic symmetric function determines, and fingerprints are compared within buckets.

* **Controls.** The 719 rooted trees on 10 vertices are generated. The merge formula agrees with the full computation in 100 random cases. All bicentroidal trees on 20 vertices have distinct fingerprints.
* **Bicentroidal trees.** All $3{,}855{,}429{,}766$ trees on 30 vertices made of two rooted trees with 15 vertices joined at their roots by an edge. No collision.
* **Unicentroidal trees with three branches.** All $2{,}207{,}677{,}916$ balanced trees on 30 vertices with three branches at the centroid. No collision.
* **Further trees.** About $2.3$ million non-caterpillar trees and lobsters with $27$ to $64$ vertices. No collision.

## Programs

| File | Content |
|---|---|
| [bicentroidal.c](experiments/bicentroidal.c) | Rooted tree generation, the merge formula, controls, the scan of bicentroidal trees on 30 vertices |
| [search.c](experiments/search.c) | Fingerprints by dynamic programming over rooted trees, checked against brute force for all rooted trees with at most 10 vertices and against the known pair of 5-vertex graphs with equal functions; scans of structured tree families |
| [aliste_prieto.c](experiments/aliste_prieto.c) | Scans of non-caterpillar trees and lobsters with 27 to 64 vertices, and of three-branch unicentroidal trees |
