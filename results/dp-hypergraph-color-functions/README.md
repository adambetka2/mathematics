# Hypergraph DP Color Functions

Self-contained, unconditional, kernel-verified Lean 4.32 library extending extremal-cover, gauge-frame, and holonomy-defect theory to **$r$-uniform hypergraph DP color functions** $P_{\mathrm{DP}}(H, m)$ for all uniformities $r \ge 2$.

- **Lean module**: [dp_hypergraph.lean](lean/dp_hypergraph.lean) (namespace `DPHypergraph`, 6,433 lines, Lean 4.32 `module`, `set_option autoImplicit false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

---

## Core Definitions

| Concept | Lean declaration | Description |
| --- | --- | --- |
| $r$-uniform hypergraph | [`UniformHypergraph`](lean/dp_hypergraph.lean#L73) | Finite set of hyperedges `edges : Finset (Finset V)` with `e.card = r` for all $e \in \mathrm{edges}$. |
| Full $m$-fold DP-cover | [`HCover`](lean/dp_hypergraph.lean#L79) | Assigns a bijection `trans e v : Equiv.Perm (Fin m)` to each hyperedge $e$ and vertex $v$. |
| Forbidden / proper coloring | [`HForbidden`](lean/dp_hypergraph.lean#L89), [`HProper`](lean/dp_hypergraph.lean#L95) | $c : V \to \mathrm{Fin}\,m$ is forbidden ($\sigma$-monochromatic) on $e$ iff $\exists a,\ \forall v \in e,\ \sigma_{e,v}(c(v)) = a$; proper iff no $e \in H.\mathrm{edges}$ is forbidden. |
| Counting & DP color function | [`hDpCount`](lean/dp_hypergraph.lean#L100), [`hChromCount`](lean/dp_hypergraph.lean#L105), [`hDpMin`](lean/dp_hypergraph.lean#L110) | $Z(H,\sigma) = \texttt{hDpCount}\ H\ \sigma$, weak chromatic polynomial $P(H, m) = Z(H, 1) = \texttt{hChromCount}\ H\ m$, and $P_{\mathrm{DP}}(H, m) = \min_\sigma Z(H, \sigma) = \texttt{hDpMin}\ H\ m$. |
| Partial hypergraph cover | [`HPartialCover`](lean/dp_hypergraph.lean#L157), [`hDpMinPartial`](lean/dp_hypergraph.lean#L174) | At most $m$ pairwise vertex-disjoint forbidden $r$-tuples per hyperedge. |

---

## Main Unconditional Theorems (Namespace `DPHypergraph`)

### 1. Core Hypergraph DP Cover Engine
- **Partial-cover completion invariance** — [`hDpMinPartial_eq_hDpMin`](lean/dp_hypergraph.lean#L289): for every $r \ge 1$ and $m$, completing any partial hypergraph cover to a full cover preserves the minimum: `hDpMinPartial H m = hDpMin H m`.
- **Vertex-gauge and hyperedge-label symmetry** — [`hDpCount_gaugeTransform`](lean/dp_hypergraph.lean#L313) and [`hDpCount_edgeRelabel`](lean/dp_hypergraph.lean#L338): `hDpCount` is strictly invariant under vertex relabelings $\sigma_{e,v} \mapsto \sigma_{e,v} \circ g(v)^{-1}$ and left hyperedge relabelings $\sigma_{e,v} \mapsto \tau_e \circ \sigma_{e,v}$.
- **Hypergraph Whitney inclusion–exclusion** — [`hDpCount_eq_sum_powerset`](lean/dp_hypergraph.lean#L387):
  $$Z(H, \sigma) = \sum_{A \subseteq E(H)} (-1)^{|A|}\, N(H, \sigma, A).$$
- **Exact equivalence with classical graph DP-coloring at $r = 2$** — [`hDpCount_graphToHypergraph_eq`](lean/dp_hypergraph.lean#L508) and [`hDpMin_graphToHypergraph_eq`](lean/dp_hypergraph.lean#L563): `hDpMin (graphToHypergraph G) m = graphDpMin G m`.

### 2. Exact Hypertree Theorem
- **Gauge triviality and closed form on linear $r$-uniform hypertrees** — [`hypertree_gauge_equivalent_canonical`](lean/dp_hypergraph.lean#L657), [`hChromCount_hypertree`](lean/dp_hypergraph.lean#L740), and [`hDpMin_hypertree_eq_hChromCount`](lean/dp_hypergraph.lean#L900):
  for any inductively constructed linear $r$-uniform hypertree $T$ ([`LinearHypertree`](lean/dp_hypergraph.lean#L584)) with $e$ hyperedges ($r \ge 2$), every cover is gauge-equivalent to canonical and
  $$P_{\mathrm{DP}}(T, m) = P(T, m) = m\,(m^{r-1} - 1)^e \quad \forall m \in \mathbb{N}.$$

### 3. Exact Loose-Cycle Theorem
For the $r$-uniform loose cycle $C_L^{(r)}$ ([`looseCycle`](lean/dp_hypergraph.lean#L1035)) on $L(r-1)$ vertices ($r \ge 2$, $L \ge 3$):
- **Exact closed-form identity for every cover** — [`hDpCount_looseCycle_exact`](lean/dp_hypergraph.lean#L1265):
  $$Z(C_L^{(r)}, \sigma) = (m^{r-1} - 1)^L + (-1)^L\,(\mathrm{fixedCount}(\mathrm{cycleHolonomy}(\sigma)) - 1).$$
- **Odd loose cycles** — [`hDpMin_looseCycle_odd`](lean/dp_hypergraph.lean#L1581): for all odd $L \ge 3$, $r \ge 2$, $m \in \mathbb{N}$,
  $$P_{\mathrm{DP}}(C_L^{(r)}, m) = P(C_L^{(r)}, m).$$
- **Even loose cycles** — [`hDpMin_looseCycle_even`](lean/dp_hypergraph.lean#L1595) and [`hDpMin_looseCycle_even_lt`](lean/dp_hypergraph.lean#L1661): for all even $L \ge 4$, $r \ge 2$, $m \ge 2$,
  $$P_{\mathrm{DP}}(C_L^{(r)}, m) + m = P(C_L^{(r)}, m), \qquad P_{\mathrm{DP}}(C_L^{(r)}, m) < P(C_L^{(r)}, m).$$

### 4. Exact Edge-Expansion Lift Theorem
For any finite simple graph $G = (V, E)$ and $r \ge 2$, let [`edgeExpansion`](lean/dp_hypergraph.lean#L1714) $G\ r$ be the $r$-uniform hypergraph obtained by adding $r - 2$ private vertices to each edge of $G$ ($|V| + (r-2)|E|$ vertices):
- **Exact identity** — [`edgeExpansion_exact_identity`](lean/dp_hypergraph.lean#L1798): every hypergraph cover $\sigma$ induces a graph cover $\tilde{\sigma} = \texttt{inducedExpansionCover}\ G\ \sigma$ satisfying
  $$Z(\mathrm{edgeExpansion}(G, r), \sigma) = \sum_{A \subseteq E(G)} (-1)^{|A|}\, m^{(r-2)(|E|-|A|)}\, N_G(\tilde{\sigma}, A).$$
- **Converse lift and exact minimization** — [`edgeExpansion_lift_eq`](lean/dp_hypergraph.lean#L2004) and [`hDpMin_edgeExpansion_eq`](lean/dp_hypergraph.lean#L2023): every graph cover lifts to a hypergraph cover with the exact same count, so $P_{\mathrm{DP}}(\mathrm{edgeExpansion}(G, r), m)$ equals the exact minimum over graph covers of $G$.

### 5. Hypergraph Kaul–Mudrock Q7 Disproof for Every Uniformity $r \ge 3$
- **Non-polynomiality theorem** — [`hypergraph_not_eventually_polynomial`](lean/dp_hypergraph.lean#L4611):
  for **every** uniformity $r \ge 3$, the $r$-uniform edge-expansion hypergraph $H_r = \mathrm{edgeExpansion}(G_{20}, r)$ of the 20-vertex, 64-edge projective 4-cube [`G20`](lean/dp_hypergraph.lean#L3556) has a DP color function $m \mapsto P_{\mathrm{DP}}(H_r, m)$ that is **not eventually polynomial**:
  $$\neg \exists (P \in \mathbb{R}[X])(N \in \mathbb{N}),\ \forall m \ge N,\ P_{\mathrm{DP}}(H_r, m) = P(m).$$
- **Proof mechanism (no `LowTable` required for $r \ge 3$)**:
  - For $r \ge 3$, the triangle exponent $E_3(r) = 64(r-2) + 20 - 3(r-1)$ beats the 4-cycle exponent $E_4(r) = 64(r-2) + 20 - 4(r-1)$ by $r - 1 \ge 2$, so every non-flat cover strictly exceeds the canonical count for all $m \ge 2^{64} + 1$ ([`G20_nonflat_gt_canon`](lean/dp_hypergraph.lean#L4123)).
  - Every flat cover of `G20` normalizes via its spanning-tree gauge frame and 48 triangles to a $C_2$-involution cover ([`G20_flat_normalize_involution`](lean/dp_hypergraph.lean#L3703)).
  - Diamonds ($|A|=5,\ \mathrm{rk}(A)=3$) are flat-trivial ([`N_graph_diamond_flat`](lean/dp_hypergraph.lean#L2847)), all other $|A| \ge 5$ subsets have exponent $\le E_4(r) - 1$, and the nonempty set of essential odd 4-cycles ([`G20_oddFour_pos`](lean/dp_hypergraph.lean#L3994)) forces an $O(m^{E_4(r)-1})$ match to the baseline polynomial on even $m$ and a $+|\mathcal{C}_{\mathrm{odd}}|\, m^{E_4(r)}$ jump on odd $m$ ([`G20_flat_asymptotic`](lean/dp_hypergraph.lean#L4502)), contradicting any eventual polynomial.

### 6. Linear Hypergraph Asymptotic Bound
- **Universal linear hypergraph bound** — [`hypergraph_asymptotic_bound`](lean/dp_hypergraph.lean#L6282):
  for every linear $r$-uniform hypergraph $H$ ([`IsLinear`](lean/dp_hypergraph.lean#L4683), any two distinct hyperedges intersect in at most one vertex) with $r \ge 2$ on $n$ vertices and every $m \in \mathbb{N}$,
  $$P(H, m) - P_{\mathrm{DP}}(H, m) \le 2^{|E(H)|}\, m^{n - 3(r-1)}.$$
- **Pasch-cancellation resolution at $r = 3$**: subsets with $|A| \le 2$ are Berge-acyclic, subsets with $|A| = 3$ contribute non-positively, and [`linear_four_compCount_or_pasch`](lean/dp_hypergraph.lean#L5244) proves that the sole exception to $c(A) \le n - 3(r-1)$ for $|A| \ge 4$ is a 3-uniform Pasch configuration ([`IsPasch`](lean/dp_hypergraph.lean#L5114)); distinct Pasch configurations have pairwise disjoint 3-edge subsets ([`pasch_unique_completion`](lean/dp_hypergraph.lean#L5656)) whose negative contributions cancel each Pasch error by a 3-set union bound ([`pasch_cancel_bound`](lean/dp_hypergraph.lean#L5888)).

---

## Verification & Axiom Audit

Verified with:
```sh
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true results/dp-hypergraph-color-functions/lean/dp_hypergraph.lean
```
- **Exit code**: `0` (zero errors, zero warnings).
- **Hygiene**: `0` occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`; no legacy non-`module` imports.
- **Axioms**: `#print axioms` audited across all 18 main theorems (`hDpMinPartial_eq_hDpMin`, `hDpCount_gaugeTransform`, `hDpCount_edgeRelabel`, `hDpCount_eq_sum_powerset`, `hDpCount_graphToHypergraph_eq`, `hDpMin_graphToHypergraph_eq`, `hypertree_gauge_equivalent_canonical`, `hChromCount_hypertree`, `hDpMin_hypertree_eq_hChromCount`, `hDpCount_looseCycle_exact`, `hDpMin_looseCycle_odd`, `hDpMin_looseCycle_even`, `hDpMin_looseCycle_even_lt`, `edgeExpansion_exact_identity`, `edgeExpansion_lift_eq`, `hDpMin_edgeExpansion_eq`, `hypergraph_not_eventually_polynomial`, `hypergraph_asymptotic_bound`) — every single theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.
