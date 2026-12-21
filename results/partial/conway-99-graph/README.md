# Conway's 99-Graph Problem (ProofAtlas Famous Open Problem #63)

**Target Problem (`problem.conway-99-graph`, J. H. Conway 1970s — OPEN):**
Does there exist an undirected simple graph on $99$ vertices that is strongly regular with parameters $\operatorname{srg}(99, 14, 1, 2)$ — i.e., $14$-regular, every pair of adjacent vertices has exactly $\lambda = 1$ common neighbor (every edge lies in a unique triangle), and every pair of distinct non-adjacent vertices has exactly $\mu = 2$ common neighbors?

**Status:** The general existence of Conway's 99-graph remains **open**. This package provides a self-contained, 100% formally verified Lean 4 formalization of:
1. The complete **algebraic and spectral theory of strongly regular graphs** $\operatorname{srg}(v, k, \lambda, \mu)$ (quadratic adjacency identity, exact real spectral decomposition, eigenvalue integrality criterion) specialized to Conway's 99-graph (exact spectrum $\{14^1, 3^{54}, (-4)^{44}\}$, Krein conditions, absolute bounds, local $7 \cdot K_2$ matching structure, $693$ edges, and $231$ triangles),
2. The unconditional **non-existence of any Cayley graph realization on any group of order $99$** (via Sylow classification showing every group of order $99$ is abelian of the form $P_9 \times P_{11}$, followed by exact elementary fiber-convolution arguments ruling out both $\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/11\mathbb{Z}$ and $(\mathbb{Z}/3\mathbb{Z})^2 \times \mathbb{Z}/11\mathbb{Z}$),
3. Unconditional **prime-order automorphism obstructions** (automatic regularity of $(\lambda, \mu)$-graphs with $\mu \ge 2$, spectral elimination of $m \in \{19, 33, 51, 73\}$, forced fixed-point counts $|\operatorname{Fix}(\sigma)| \in \{0, 1, 3, 9\}$ for odd prime automorphisms, proof that no prime $p \ge 13$ divides $|\operatorname{Aut}(G)|$, and exact fixed-point counts for $p \in \{3, 5, 7, 11\}$), and
4. An explicit verified construction of the unique non-trivial smaller $(\lambda = 1, \mu = 2)$ strongly regular graph $\operatorname{srg}(9, 4, 1, 2)$ via the rook's graph $K_3 \mathbin{\square} K_3 \cong \operatorname{Paley}(9)$.

---

## Formally Verified Theorems (Lean 4)

All results are proved unconditionally under `-DwarningAsError=true` with zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Module | Main Exported Theorems | Mathematical Statement |
| --- | --- | --- |
| `statement.lean` | `SimpleGraph`, `IsStronglyRegular`, `IsConway99`, `Conway99Problem`, `IsStronglyRegular.iso_congr`, `IsConway99.iso_congr`, `conway99Problem_of_isConway99` | Self-contained simple graph infrastructure (adjacency matrix, neighborhoods, edges, triangles, induced subgraphs, automorphism group `Aut G`), explicit `srg(v, k, λ, μ)` and `IsConway99` predicates, isomorphism invariance, and `Fin 99` transport. |
| `srg_spectral.lean` | `sum_degree_eq_two_mul_card_edgeFinset`, `three_mul_card_triangleFinset_eq_card_edgeFinset`, `srg_param_eq`, `srg_adj_sq`, `srg_adj_mulVec_ones`, `srg_adj_quadratic_on_orth`, `srg_spectral_decomp`, `srg_multiplicity_integrality`, `srg_impossible_of_spectral_obstruction`, `conway99_minpoly_on_orth`, `conway99_spectrum`, `conway99_krein_and_absolute_bounds`, `conway99_local_structure` | Parameter identity $k(k - \lambda - 1) = \mu(v - k - 1)$, adjacency quadratic $A^2 + (\mu - \lambda)A + (\mu - k)I = \mu J$, general SRG spectral decomposition and integrality theorem, exact Conway-99 spectrum $\{14^1, 3^{54}, (-4)^{44}\}$, Krein & absolute bounds, local $7 \cdot K_2$ matching, $|M(u)| = 84$ with $(2, 12)$-splits, $|E| = 693$, and $231$ triangles. |
| `no_cayley.lean` | `order_99_sylow_prod_equiv`, `order_99_is_abelian`, `cayleyGraph`, **`no_cayley_conway99`** | Sylow proof that every group of order $99$ is abelian and isomorphic to $P_9 \times P_{11}$; **unconditional non-existence of any Conway 99-graph realized as a Cayley graph on any group of order $99$**. |
| `automorphisms.lean` | `regular_of_commonNeighbors_const_ge_two`, `isStronglyRegular_of_commonNeighbors_const_ge_two`, `no_srg_19_6_1_2`, `no_srg_33_8_1_2`, `no_srg_51_10_1_2`, `no_srg_73_12_1_2`, `card_of_lam1_mu2_le_99`, `fixed_subgraph_conway99`, `fixed_card_of_odd_prime_aut`, `prime_order_aut_mem`, `fixed_card_exact_of_prime_order`, **`no_prime_dvd_aut_card_ge_13`**, `rookGraph3_isSRG`, `exists_srg_9_4_1_2` | Automatic regularity of $(\lambda, \mu)$-graphs ($\mu \ge 2$), classification of feasible $(\lambda=1, \mu=2)$ sizes $m \in \{0, 1, 3, 9, 99\}$ via spectral elimination of $m \in \{19, 33, 51, 73\}$, prime-order automorphism restrictions ($p \mid |\operatorname{Aut}(G)| \implies p \in \{2, 3, 5, 7, 11\}$, exact fixed-point counts for odd primes), and explicit $K_3 \mathbin{\square} K_3$ realization of $\operatorname{srg}(9, 4, 1, 2)$. |
| `audit.lean` | Public signature assertions & `#print axioms` audit | Verifies clean public types and standard-only axiom dependencies (`propext`, `Classical.choice`, `Quot.sound`) across all exported theorems. |

---

## Proof Architecture Highlights

### 1. General SRG Spectral Theory & Integrality (`srg_spectral.lean`)
- From $A^2 + (\mu - \lambda)A + (\mu - k)I = \mu J$, every eigenvector of the Hermitian adjacency matrix $A = G.\mathrm{adjMatrix}\,\mathbb{R}$ orthogonal to $\mathbf{1}$ has eigenvalue solving $x^2 + (\mu - \lambda)x + (\mu - k) = 0$.
- Because $k^2 + (\mu - \lambda)k + (\mu - k) = \mu v > 0$ (using $k(k - \lambda - 1) = \mu(v - k - 1)$), $k$ cannot satisfy the orthogonal quadratic, yielding a clean two-line proof that $k$ has exact multiplicity $1$ and the remaining $v - 1$ eigenvalues lie in $\{r, s\}$ with $\operatorname{tr}(A) = k + fr + gs = 0$.
- Whenever $f \ne g$, clearing denominators gives $(f - g)\sqrt{\Delta} \in \mathbb{Z}$, forcing $\Delta = (\lambda - \mu)^2 + 4(k - \mu)$ to be a perfect square in $\mathbb{N}$ and both $r, s \in \mathbb{Z}$.
- Specializing to $(99, 14, 1, 2)$ yields $\Delta = 49 = 7^2$, eigenvalues $14, 3, -4$ with multiplicities $1, 54, 44$, and verifies that Conway's 99-graph satisfies both classical Krein inequalities and both absolute bounds.

### 2. Unconditional Non-Existence of Cayley Conway-99 Graphs (`no_cayley.lean`)
- **Group classification:** Sylow's theorems give $n_{11} \mid 9, n_{11} \equiv 1 \pmod{11} \implies n_{11} = 1$ and $n_3 \mid 11, n_3 \equiv 1 \pmod 3 \implies n_3 = 1$, so both Sylow subgroups $P_9$ and $P_{11}$ are normal with trivial intersection, giving $G \cong P_9 \times P_{11}$ abelian.
- **Universal fiber-convolution identity:** For any symmetric identity-free connection set $S$ with $\operatorname{Cay}(G, S)$ a Conway 99-graph and any difference-preserving map $\pi : G \to Q$ into a finite abelian group $Q$, the fiber counts $f(r) = |\{s \in S \mid \pi(s) = r\}|$ satisfy $f(-r) = f(r)$, $\sum_r f(r) = 14$, and exact convolution identities at $k = 0$ and $k \ne 0$.
- **Index-3 kernel constraint:** For any quotient $G \to \mathbb{Z}/3\mathbb{Z}$ with kernel of size $33$, $f(0) + 2d = 14$ and $f(0)^2 + 2d^2 = 78 - f(0)$ uniquely force $d = 6$ and $f(0) = 2$.
- **Elementary abelian case ($P_9 \cong (\mathbb{Z}/3\mathbb{Z})^2$):** Four index-3 kernels cover $G$, forcing $14 = |S| \le 2 + 2 + 2 + 2 = 8$, contradiction.
- **Cyclic case ($P_9 \cong \mathbb{Z}/9\mathbb{Z}$):** The 9-coset counts satisfy $f(0) + 2f(3) = 2$, $f(1) + f(2) + f(4) = 6$, and the $k = 0$ and $k = 1$ convolution equations have zero natural-number solutions.

### 3. Prime-Order Automorphism Obstructions (`automorphisms.lean`)
- **Automatic regularity:** Double-counting 3-walks in any finite $(\lambda, \mu)$-graph yields $(\mu - a_{uv})(d_u - d_v) = 0$; for $\mu \ge 2$, $\mu - a_{uv} \ge 1$, so $d_u = d_v$ for all $u, v$.
- **Feasible sizes:** Combining automatic regularity, even degrees ($\lambda = 1$), the SRG parameter equation, and spectral elimination of $(19, 6, 1, 2)$, $(33, 8, 1, 2)$, $(51, 10, 1, 2)$, and $(73, 12, 1, 2)$ proves every $(\lambda = 1, \mu = 2)$ graph on $m \le 99$ vertices has $m \in \{0, 1, 3, 9, 99\}$.
- **Odd prime automorphisms:** Any odd prime-order automorphism $\sigma$ fixes both common neighbors of every non-adjacent fixed pair, so $G[\operatorname{Fix}(\sigma)]$ is a $(\lambda = 1, \mu = 2)$ graph on $m < 99$ vertices. Hence $|\operatorname{Fix}(\sigma)| \in \{0, 1, 3, 9\}$ and $p \mid (99 - |\operatorname{Fix}(\sigma)|)$, restricting prime divisors of $|\operatorname{Aut}(G)|$ to $\{2, 3, 5, 7, 11\}$ and determining $|\operatorname{Fix}(\sigma)|$ for $p \in \{3, 5, 7, 11\}$.

---

## Literature References

- **J. H. Conway (1970s / 2014):** *Five \$1,000 Problems (Update 2017)*, OEIS A248380 — Problem #2 (Conway's 99-graph problem; ProofAtlas Famous Open Problem #63).
- **A. E. Brouwer and W. H. Haemers (2012):** *Spectra of Graphs*, Springer Universitext (Ch. 9: Strongly Regular Graphs).
- **A. A. Makhnev and I. M. Minakova (2004):** *On automorphisms of strongly regular graphs with parameters $\lambda = 1$, $\mu = 2$*, Discrete Mathematics and Applications 14(2), 201–210.
- **M. Behbahani, C. Lam, and P. R. J. Östergård (2018):** *On strongly regular graphs with parameters $(99, 14, 1, 2)$*, arXiv:1807.01850 / J. Combin. Des.
