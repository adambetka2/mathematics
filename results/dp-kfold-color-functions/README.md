# $k$-Fold DP Color Functions: Extremal Covers, Holonomy Defect, and Non-Polynomiality

This directory contains a completely self-contained, unconditional, kernel-verified Lean 4.32 `module` library extending extremal-cover, gauge-frame, and holonomy-defect theory to **$k$-fold (multiple) DP color functions** $P_{\mathrm{DP}, k}(G, m)$ (`(m:k)`-DP colorings) for **all multiplicities $k \ge 1$**.

## Files

- [dp_kfold.lean](lean/dp_kfold.lean) — self-contained Lean 4.32 `module` file (7,898 lines, namespace `DPKFold`, zero legacy non-`module` imports, zero `sorry` / `admit` / `native_decide` / custom `axiom`).

## Mathematical Definitions

Given a finite simple graph $G = (V, E)$ (`FinGraph V`), palette size $m \in \mathbb{N}$, and multiplicity $k \ge 1$:
- A **$k$-fold assignment** (`KAssign V m k`, [L123](lean/dp_kfold.lean#L120-L123)) maps each vertex $v \in V$ to a $k$-element subset $c(v) \in \binom{\mathrm{Fin}\, m}{k}$.
- A **full $m$-fold cover** (`Cover G m`, [L96](lean/dp_kfold.lean#L96-L99)) assigns edge permutations $\sigma_{uv} \in \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, m)$ satisfying $\sigma_{vu} = \sigma_{uv}^{-1}$ on every edge $uv \in E(G)$.
- $c$ is **proper** for $\sigma$ (`ProperK G σ c`, [L126](lean/dp_kfold.lean#L126-L128)) iff $\mathrm{Disjoint}(c(u).\mathrm{image}\,(\sigma_{uv}), c(v))$ for every edge $uv \in E(G)$.
- `dpKCount G σ k` ([L141](lean/dp_kfold.lean#L141-L143)) counts proper $k$-fold $\sigma$-colorings $Z_k(G, \sigma)$; `chromKCount G m k` ([L146](lean/dp_kfold.lean#L146-L147)) is the $k$-fold chromatic polynomial $P_k(G, m) = Z_k(G, \mathrm{id})$; and `dpKMin G m k` ([L150](lean/dp_kfold.lean#L150-L152)) is the $k$-fold DP color function $P_{\mathrm{DP}, k}(G, m) = \min_\sigma Z_k(G, \sigma)$.

## Main Unconditional Theorems (Namespace `DPKFold`)

| Section | Theorem | Exact Result | Location |
|---|---|---|---|
| **1. Core Theory** | `dpKMinPartial_eq_dpKMin` | Partial $m$-fold covers minimize to the exact same value $P_{\mathrm{DP}, k}(G, m)$ | [L238](lean/dp_kfold.lean#L238) |
| | `dpKCount_gaugeTransform` | Exact invariance $Z_k(G, \sigma^g) = Z_k(G, \sigma)$ under vertex gauge transformations $g : V \to S_m$ | [L320](lean/dp_kfold.lean#L320) |
| | `dpKCount_one_eq_dpCount` / `dpKMin_one_eq_dpMin` | Exact equality with classical $1$-fold DP coloring when $k = 1$ | [L427](lean/dp_kfold.lean#L427), [L457](lean/dp_kfold.lean#L457) |
| **2. Acyclic Graphs & Trees** | `acyclic_cover_gauge_canonical` | Every cover of an acyclic graph is gauge-equivalent to the canonical cover (via leaf-peeling induction) | [L588](lean/dp_kfold.lean#L588) |
| | `dpKMin_acyclic_eq_chromKCount` / `dpKMin_tree_eq_chromKCount` | $P_{\mathrm{DP}, k}(T, m) = P_k(T, m)$ for all acyclic graphs / trees $T$ and all $m, k$ | [L670](lean/dp_kfold.lean#L670), [L677](lean/dp_kfold.lean#L677) |
| | `chromKCount_tree_formula` / `dpKMin_tree_formula` | Explicit closed formula $P_{\mathrm{DP}, k}(T, m) = P_k(T, m) = \binom{m}{k}\binom{m-k}{k}^{|V|-1}$ on any nonempty tree $T$ | [L897](lean/dp_kfold.lean#L897), [L1034](lean/dp_kfold.lean#L1034) |
| **3. Exact $C_4$ Separation** | `dpKCount_C4_eq` | Exact bilinear holonomy formula $Z_k(C_4, \sigma) = \sum_{S_0, S_2} \binom{m - |S_0 \cup S_2|}{k}\binom{m - |\pi(S_0) \cup S_2|}{k}$ | [L1126](lean/dp_kfold.lean#L1126) |
| | `dpKCount_C4_le_chromKCount` | Discrete Cauchy-Schwarz bound $Z_k(C_4, \sigma) \le P_k(C_4, m)$ for all covers $\sigma$ and all $m, k$ | [L1166](lean/dp_kfold.lean#L1166) |
| | `dpKMin_C4_lt_chromKCount` | Strict separation $P_{\mathrm{DP}, k}(C_4, m) < P_k(C_4, m)$ for **all** $k \ge 1$ and **all** $m \ge 2k$ | [L1195](lean/dp_kfold.lean#L1195) |
| **4. Cover-Subgraph Rank Engine** | `dpKCount_eq_inclusion_exclusion` | Exact bad-event inclusion-exclusion over cover subgraphs $M \subseteq E(G) \times \mathrm{Fin}\, m$ | [L1544](lean/dp_kfold.lean#L1544) |
| | `dirty_tail_bound` | Unified dirty-root tail bound: total weight of cover subgraphs touching `Dirty` with $\mathrm{rank}(M) \ge R$ is $\le C_{G,k} \cdot |\mathrm{Dirty}| \cdot \binom{m}{k}^n / m^{R+1}$ | [L2886](lean/dp_kfold.lean#L2886) |
| | `rank_le_two_diff_eq_defect` | Exact rank $\le 2$ expansion: difference between covers equals $(D(\sigma_1) - D(\sigma_2)) (k/m)^3 \binom{m}{k}^n$ | [L3708](lean/dp_kfold.lean#L3708) |
| | `clean_dirty_diff_bound` | General comparison of two covers agreeing outside a color-invariant `Dirty` set | [L3869](lean/dp_kfold.lean#L3869) |
| **5. $k$-Fold Q9 Asymptotic Bound** | `kfold_asymptotic_bound` | For every graph $G$ on $n$ vertices and every $k \ge 1$, $\exists C > 0,\ \forall m \ge k,\ P_k(G, m) - P_{\mathrm{DP}, k}(G, m) \le C \cdot m^{kn - 3}$ | [L4104](lean/dp_kfold.lean#L4104) |
| **6. $k$-Fold Q12 Cone-Join Exactness** | `kfold_cone_join_exact` | For every graph $G$ and every $k \ge 1$, $\exists N,\ \forall m \ge N,\ P_{\mathrm{DP}, k}(G \vee K_1, m) = P_k(G \vee K_1, m)$ | [L4298](lean/dp_kfold.lean#L4298) |
| **7. $k$-Fold Q7 Non-Polynomiality** | `dpKCount_flatCoverAt_eq_eval` | Exact bivariate polynomial representation `flatPoly G twist k` evaluating to $Z_k(G, \sigma_{P, F})$ for all flat $\mathbb{Z}_2$-involution covers | [L4629](lean/dp_kfold.lean#L4629) |
| | `flat_step2_diff` | Exact step-2 difference: replacing 2 fixed points by 1 twisted pair reduces $Z_k$ by $2 |E_4^{\mathrm{ess}}| \binom{m-1}{k-1}^4 \binom{m}{k}^{n-4} + O(\binom{m}{k}^n / m^5)$ | [L6149](lean/dp_kfold.lean#L6149) |
| | `flatPoly_at_one_ne_zero` | Distinctness of the even ($F = 0$) and odd ($F = 1$) polynomial constituents for every $k \ge 1$ | [L7035](lean/dp_kfold.lean#L7035) |
| | `kfold_not_eventually_polynomial_of_Z2_complex` | General non-eventual-polynomiality theorem for any $n \ge 5$ untwisted-triangle $\mathbb{Z}_2$-complex with an essential chordless 4-cycle and triangle-transport rigidity | [L7189](lean/dp_kfold.lean#L7189) |
| | `g20_triangle_rigidity` | Explicit spanning-tree gauge + 89-step pure-`Bool` triangle-transport certificate proving rigidity on the 20-vertex, 64-edge projective 4-cube `G20` with $C_D = 2$ | [L7779](lean/dp_kfold.lean#L7779) |
| | **`kfold_not_eventually_polynomial`** | **Unconditional Disproof of $k$-Fold Q7**: $\forall k \ge 1,\ \neg\,\mathrm{EventuallyPolynomial}\,(m \mapsto P_{\mathrm{DP}, k}(G_{20}, m))$ | [L7893](lean/dp_kfold.lean#L7893) |

## Verification & Axiom Audit

- **Strict compiler check**:
  ```bash
  LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true results/dp-kfold-color-functions/lean/dp_kfold.lean
  ```
  Exited with code `0`, **zero errors, zero warnings**.
- **Forbidden-token scan**: `0` code occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`.
- **Kernel axiom audit (`#print axioms`)**: Every major theorem above (all 24 audited theorems, including `dpKMinPartial_eq_dpKMin`, `dpKCount_gaugeTransform`, `dpKCount_one_eq_dpCount`, `dpKMin_tree_formula`, `dpKMin_C4_lt_chromKCount`, `dpKCount_eq_inclusion_exclusion`, `dirty_tail_bound`, `rank_le_two_diff_eq_defect`, `clean_dirty_diff_bound`, `kfold_asymptotic_bound`, `kfold_cone_join_exact`, `dpKCount_flatCoverAt_eq_eval`, `flat_step2_diff`, `flatPoly_at_one_ne_zero`, `kfold_not_eventually_polynomial_of_Z2_complex`, `g20_triangle_rigidity`, and `kfold_not_eventually_polynomial`) depends **exclusively** on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
