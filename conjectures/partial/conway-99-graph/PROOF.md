# Conway's 99-graph

Problem 2 of Conway's [Five \$1,000 Problems (Update 2017)](https://oeis.org/A248380/a248380.pdf) asks whether there is a strongly regular graph with parameters $\mathrm{srg}(99,14,1,2)$: a $14$-regular graph on $99$ vertices in which every edge lies in exactly one triangle and every two non-adjacent vertices have exactly two common neighbours.

**Proved.** Let $G$ be an $\mathrm{srg}(99,14,1,2)$.

1. The adjacency matrix has spectrum $14^1,3^{54},(-4)^{44}$; these numbers satisfy the Krein conditions and the absolute bounds. $G$ has $693$ edges and $231$ triangles, the neighbourhood of every vertex is a perfect matching $7K_2$, and each of the $84$ non-neighbours of a vertex $u$ is adjacent to exactly two neighbours of $u$, which are not adjacent to each other.
2. $G$ is not a Cayley graph of any group of order $99$.
3. If $p$ is a prime dividing $|\mathrm{Aut}(G)|$, then $p\in\{2,3,5,7,11\}$. An automorphism of odd prime order $p$ fixes $0$, $1$, $3$ or $9$ vertices, and $p$ divides $99$ minus that number. For $p=11,7,5$ the number of fixed vertices is $0,1,9$ respectively, and for $p=3$ it is $0$ or $3$; in the second case the three fixed vertices are pairwise adjacent.
4. A graph on at most $99$ vertices in which adjacent vertices have one common neighbour and non-adjacent distinct vertices have two has $0$, $1$, $3$, $9$ or $99$ vertices; the case $9$ is realized by $K_3\square K_3$.

**Open.** Whether an $\mathrm{srg}(99,14,1,2)$ exists.

## Proof

**Step 1. Strongly regular graphs.** Counting paths of length two gives $k(k-\lambda-1)=\mu(v-k-1)$ and
$$
A^2+(\mu-\lambda)A+(\mu-k)I=\mu J .
$$
(`srg_param_eq`, `srg_adj_sq`) On vectors orthogonal to $\mathbf 1$ every eigenvalue solves $x^2+(\mu-\lambda)x+(\mu-k)=0$, and $k$ does not, so $k$ is simple and the other eigenvalues are the two roots $r>s$. (`srg_adj_quadratic_on_orth`, `srg_spectral_decomp`) From $\operatorname{tr}A=0$, if the multiplicities differ then $\Delta=(\lambda-\mu)^2+4(k-\mu)$ is a perfect square and $r,s$ are integers. (`srg_multiplicity_integrality`, `srg_impossible_of_spectral_obstruction`)

**Step 2. The 99-graph.** Here $\Delta=49$, so $r=3$, $s=-4$, and the trace conditions give multiplicities $54$ and $44$. (`conway99_minpoly_on_orth`, `conway99_spectrum`, `conway99_krein_and_absolute_bounds`) Edge and triangle counts and the local structure follow from $\lambda=1$, $\mu=2$ by double counting. This proves part 1. (`sum_degree_eq_two_mul_card_edgeFinset`, `three_mul_card_triangleFinset_eq_card_edgeFinset`, `conway99_local_structure`)

**Step 3. Groups of order 99.** By Sylow's theorems the Sylow $3$- and $11$-subgroups are normal, so a group of order $99$ is $P_9\times P_{11}$ and abelian. (`order_99_sylow_prod_equiv`, `order_99_is_abelian`)

**Step 4. No Cayley graph.** Let $S$ be a symmetric connection set and $\pi\colon G\to Q$ a homomorphism to a finite abelian group. The fibre counts $f(r)=|S\cap\pi^{-1}(r)|$ are symmetric, sum to $14$, and satisfy convolution identities coming from $\lambda=1$, $\mu=2$. For a quotient $\mathbb Z/3$ they force $f(0)=2$ and $f(\pm1)=6$. If $P_9\cong(\mathbb Z/3)^2$, four index-three kernels cover $G$ and give $14\le2+2+2+2$, a contradiction. If $P_9\cong\mathbb Z/9$, the convolution equations for the quotient $\mathbb Z/9$ have no solution in natural numbers. This proves part 2. (`no_cayley_conway99`)

**Step 5. Regularity is automatic.** In a finite graph with constant $\lambda$ and constant $\mu\ge2$, counting walks of length three gives $(\mu-a_{uv})(d_u-d_v)=0$, so the graph is regular. (`regular_of_commonNeighbors_const_ge_two`, `isStronglyRegular_of_commonNeighbors_const_ge_two`)

**Step 6. Small $(1,2)$-graphs.** With $\lambda=1$ the degree is even. The parameter equation leaves $v\in\{1,3,9,19,33,51,73,99\}$ below $100$, and $19$, $33$, $51$, $73$ fail Step 1. The rook graph $K_3\square K_3$ is an $\mathrm{srg}(9,4,1,2)$. This proves part 4. (`no_srg_19_6_1_2`, `no_srg_33_8_1_2`, `no_srg_51_10_1_2`, `no_srg_73_12_1_2`, `card_of_lam1_mu2_le_99`, `rookGraph3_isSRG`, `exists_srg_9_4_1_2`)

**Step 7. Automorphisms.** An automorphism $\sigma$ of odd prime order fixes both common neighbours of two fixed non-adjacent vertices, so the fixed subgraph is again a $(1,2)$-graph on fewer than $99$ vertices, and by Step 6 it has $0$, $1$, $3$ or $9$ vertices. Non-fixed vertices form orbits of size $p$. This gives the restrictions of part 3 for $p\ge5$, and Cauchy's theorem excludes primes $p\ge13$. (`fixed_subgraph_conway99`, `fixed_card_of_odd_prime_aut`, `prime_order_aut_mem`, `fixed_card_exact_of_prime_order`, `no_prime_dvd_aut_card_ge_13`)

**Step 8. Order three.** Let $\sigma$ have order $3$ and fix a vertex $v$. The neighbours of $v$ that $\sigma$ moves are permuted in cycles of length $3$, so their number is divisible by $3$. If $\sigma$ fixed $9$ vertices, the fixed subgraph would be an $\mathrm{srg}(9,k,1,2)$ by Steps 5 and 7, and $k(k-2)=2(8-k)$ gives $k=4$; then $v$ would have $10$ moved neighbours. If $\sigma$ fixes $3$ vertices and two of them were non-adjacent, their two common neighbours would be fixed as well, giving a fourth fixed vertex. $\qquad\blacksquare$ (`three_dvd_card_movedNeighborFinset`, `fixed_card_of_order_three`, `fixed_adj_of_order_three`)

## Computations

The scripts in [experiments](experiments/) use floating point linear algebra and linear programming, outside Lean. They report the following; none of it is formalized.

- For a vertex $u$, the $84\times84$ adjacency matrix $A_M$ of the second subconstituent satisfies $A_M^2+A_M=12I+2J-B^TB$ and $BA_M=CB$, with $B$ the $14\times84$ incidence matrix; this forces its spectrum to be $12^1,0^7,(-2)^6$ on the row space of $B$ and $3^{40},(-4)^{30}$ on its kernel. ([local_spectrum.sh](experiments/local_spectrum.sh), [association_scheme.sh](experiments/association_scheme.sh))
- All eleven counts of four-vertex induced subgraphs are determined by the parameters. The five-vertex counts are determined by a linear system of full rank, and the six-vertex system leaves one free parameter, the number of induced prisms, in $[0,1386]$; the moment matrices tested stay positive semidefinite on that interval. The same code reproduces the counts of $K_3\square K_3$ as a control. ([triple_counts.sh](experiments/triple_counts.sh), [vertex_counts.sh](experiments/vertex_counts.sh), [five_vertex_lp.sh](experiments/five_vertex_lp.sh), [six_vertex_lp.sh](experiments/six_vertex_lp.sh), [moments_8x8.sh](experiments/moments_8x8.sh), [moments_16x16.sh](experiments/moments_16x16.sh), [moments_20x20.sh](experiments/moments_20x20.sh), [psd_39.sh](experiments/psd_39.sh), [positive_control.sh](experiments/positive_control.sh))
- A local search for the second subconstituent did not find a valid graph. ([search.c](experiments/search.c))

## Lean

| File | Content |
|---|---|
| [Conway99.lean](lean/Conway99.lean) | Library root |
| [Statement.lean](lean/Conway99/Statement.lean) | Graphs, strong regularity and the problem |
| [SrgSpectral.lean](lean/Conway99/SrgSpectral.lean) | Spectral theory of strongly regular graphs and the 99-graph |
| [NoCayley.lean](lean/Conway99/NoCayley.lean) | Groups of order 99 and the Cayley case |
| [Automorphisms.lean](lean/Conway99/Automorphisms.lean) | Automatic regularity, small $(1,2)$-graphs and automorphisms |
| [OrderThree.lean](lean/Conway99/OrderThree.lean) | Fixed vertices of automorphisms of order three |
| [Audit.lean](lean/Conway99/Audit.lean) | The statements in full, with axiom reports |
