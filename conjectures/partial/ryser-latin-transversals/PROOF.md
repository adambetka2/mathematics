# Few transversals in Latin squares

[Ryser's conjecture](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares) states that every Latin square of odd order has a transversal, and the [Ryser–Brualdi–Stein conjecture](https://www.proofatlas.ai/open-problems/#problem-ryser-brualdi-stein-partial-transversal-conjecture) that every Latin square of order $n$ has a partial transversal of length $n-1$; this folder searches for Latin squares with as few transversals, or partial transversals of length $n-1$, as possible.

There is no Lean proof in this folder. All results are computations. Counting is exact; the searches are heuristic, so the numbers found are upper bounds for the minimum over all squares, not the minimum itself.

**Proved (by computer).**

1. The exact counters agree with the known numbers of transversals of the cyclic squares $\mathbb Z_n$ for $3\le n\le13$ (OEIS A006717):

   $`\displaystyle 3,\ 0,\ 15,\ 0,\ 133,\ 0,\ 2025,\ 0,\ 37851,\ 0,\ 1030367,`$

   and with brute force for full and partial transversals for $n\le8$.
2. There are Latin squares of order $11$ with $1{,}737$ transversals and of order $13$ with $51{,}939$ transversals, far fewer than the cyclic squares.

**Open.** Both conjectures. For order $9$ the known minimum number of transversals is $68$; it was not reached here.

## Method

**Step 1. Exact counting.** Transversals and partial transversals of length $n-1$ are counted exactly by a meet-in-the-middle enumeration over bitmasks of used columns and symbols. ([validate.c](experiments/validate.c))

**Step 2. Searches.** Parallel local search moves through Latin squares by row, column and symbol cycle switches and Jacobson–Matthews steps, polishes with Kempe-type moves, and keeps the square with the fewest transversals. Variants start from squares close to $\mathbb Z_{n+1}$, from semisymmetric block constructions of order $4k+1$, and from squares rich in intercalates. For $n=5$ and $n=7$ the search finds squares with $3$ transversals, the known minima. ([search.c](experiments/search.c), [local_search.c](experiments/local_search.c), [semisymmetric.c](experiments/semisymmetric.c), [semisymmetric_search.c](experiments/semisymmetric_search.c), [intercalate_search.c](experiments/intercalate_search.c))

**Step 3. Structured families.** For order $9$, squares are assembled from a $5\times5$ block derived from the cyclic group of order $5$ or from a non-group square of order $5$, two border blocks of size $5\times4$ and a cyclic $4\times4$ corner block. Random sampling of $2000$ squares for each choice of the three blocks gives at least $83$ transversals, so this family did not reach the minimum $68$; the sampling is not exhaustive. ([order_9.c](experiments/order_9.c)) For order $11$ a similar family with a $5\times5$ subsquare was sampled. ([subsquare_11.c](experiments/subsquare_11.c))

**Step 4. Partial transversals.** For even orders, the fewest partial transversals of length $n-1$ found were $216$ for the Cayley table of $S_3$ ($n=6$), $3{,}072$ for $\mathbb Z_2^3$ ($n=8$), $82{,}000$ for the dihedral group of order $10$ and $2{,}377{,}728$ for $\mathbb Z_2\times\mathbb Z_6$ ($n=12$). All are positive, as the Ryser–Brualdi–Stein conjecture predicts. ([partial_search.c](experiments/partial_search.c), [local_search.c](experiments/local_search.c))

## Files

| File | Content |
|---|---|
| [validate.c](experiments/validate.c) | Exact counters and their checks on cyclic squares |
| [search.c](experiments/search.c), [partial_search.c](experiments/partial_search.c) | Searches for few transversals and few partial transversals |
| [local_search.c](experiments/local_search.c) | Iterated local search with Kempe and Jacobson–Matthews moves |
| [semisymmetric.c](experiments/semisymmetric.c), [semisymmetric_search.c](experiments/semisymmetric_search.c) | Semisymmetric block constructions and searches |
| [intercalate_search.c](experiments/intercalate_search.c) | Search through squares with many intercalates |
| [order_9.c](experiments/order_9.c) | The block family of order $9$ |
| [subsquare_11.c](experiments/subsquare_11.c) | Squares of order $11$ with a $5\times5$ subsquare |
