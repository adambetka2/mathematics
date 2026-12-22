# Oda's question for smooth lattice polytopes: computer search

Oda asked whether every smooth lattice polytope $P\subset\mathbb R^d$ has the integer decomposition property: every lattice point of $kP$ is a sum of $k$ lattice points of $P$.

**Proved.** No new theorem. The searches below found no smooth polytope with a lattice point of $2P$ outside $P+P$.

**Open.** The question in every dimension $d\ge3$.

## Searches

The programs build smooth complete fans, choose ample right-hand sides $b$ with linear programming, enumerate the lattice points of $`P=\{x:\langle u_i,x\rangle\le b_i\}`$ and of $2P$, and test $2P\cap\mathbb Z^d=(P\cap\mathbb Z^d)+(P\cap\mathbb Z^d)$. Some runs also test $3P$.

* **Control.** For the non-smooth Reeve simplex with $r=2$ the test finds the missing point $(1,1,1)\in2P\setminus(P+P)$.
* **Minimal ample polytopes under flips.** 176 polytopes in $d=3$ (735 flips), 154 in $d=4$ (417 flips) and 104 in $d=5$ (158 flips). All passed.
* **Further families.** Smooth resolutions of Reeve simplices with $r=2,\dots,5$; Cayley pairs $(P_0,P_1)$ of ample polytopes with the same smooth normal fan, 89 pairs over 150 fans with base dimension 3 and 30 pairs over 100 fans with base dimension 4; Bott towers with small twists, blowups and flips, 36 pairs and one triple over 2752 flips. All passed.

These are finite searches. Only the case $k=2$, and $k=3$ for some polytopes, is tested.

## Programs

| File | Content |
|---|---|
| [search.py](experiments/search.py) | Smooth fans, lattice point enumeration, the $k=2$ test, the Reeve control, flips in $d=3,4,5$ |
| [cayley_pairs.py](experiments/cayley_pairs.py) | Cayley pairs of ample polytopes with a common smooth normal fan |
| [dimensions_456.py](experiments/dimensions_456.py) | Bott towers with blowups and flips, Cayley pairs and triples, the $k=3$ test |
| [slice_45.py](experiments/slice_45.py) | Faster enumeration through a unimodular cone for $d=4,5$ |
| [bott_flip.sh](experiments/bott_flip.sh) | Bott towers with small twists followed by flips in $d=4,5$ |
