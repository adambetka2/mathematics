# ProofAtlas Top-500 Open Problems Investigation (Dec 2026): Partial Proofs, Exact Obstructions & Computational Certificates

This technical note records the partial theorems, exact algebraic obstructions, and systematic computational disproof/verification probes conducted across ProofAtlas Top-100 / Top-500 open problems as of December 21, 2026.

**Important scope boundary:** None of the results below claim a complete unconditional resolution of a full open ProofAtlas conjecture. Every theorem is stated with its exact scope; every computational result reports exact solver bounds and search domains.

---

## 1. Proved Partial Theorems & Sharp Structural Obstructions

### 1.1 Sample Compression Conjecture (`#212`, Littlestone–Warmuth)
Full paper proofs: [`results/littlestone-warmuth-sample-compression/README.md`](../results/littlestone-warmuth-sample-compression/README.md).

1. **Unordered-Multiset Exponential-Weights (Greedy Hedge) Reconstruction Lemma:**
   Replacing the ordered MWU average $\bar{p}$ in Cai–Cogentic (`arXiv:2611.25011v1`, Nov 18, 2026) with greedy exponential weights $w_U(c) = \beta^{\sum_{x \in U} \mathbf{1}[c(x) \neq c^*(x)]}$ over an **unordered multiset** $U$ yields exact termination in
   $$T \le \frac{\ln |\mathcal{P}|}{-\ln(1 - (1-\beta)\delta)}$$
   steps (e.g., $T \le 5.49 \ln |\mathcal{P}|$ at $\beta=1/3, \delta=1/4$, or $T \le 8.5 \ln |\mathcal{P}|$ at $\beta=1/3, \delta=1/6$), completely eliminating ordering and $\log d$ side-bit overhead whenever $|\mathcal{P}| \le 2^{O(d)}$, and recovering $c^*$ with **zero error** via deterministic order-independent weighted majority whenever $\delta \le 1/2$.
2. **Constant-Slack Termination Net:** Running the termination test at a fixed constant slack $\delta_{\mathrm{term}} = 1/24$ reduces the final $(\delta/2)$-net from $O(d^2 \log^2 d)$ to $O(d)$.
3. **Exact VC-3 Product-Class Obstruction to Constant-Slack Recursion:**
   For $\mathcal{C} = \{\emptyset\} \cup (\mathrm{Fin}\,2)^3$ on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ ($\mathrm{VC}(\mathcal{C}) \le 3$), the measure $\mu_\delta$ with mass $1 - 2\delta$ on $\emptyset$ and $\delta/4$ on each product concept has **exact global error $\delta$ at every point**, yet conditioning on **any** single positive witness $w = (b, j)$ causes the conditional probability of `true` on every point in every other block $b' \neq b$ to jump discontinuously from $\delta$ to **$1/2$** (unbounded amplification factor $1/(2\delta)$). Together with Hanneke–Shaeiri (`arXiv:2612.23478v1`, Dec 15, 2026), which constructs VC-$d$ classes requiring $2^{\Omega(d^2)}$ orderings for preference-based reconstruction, this isolates why `Pool(W)` preference-based schemes cannot cross the $\Omega(d^2)$ barrier.

### 1.2 Borsuk Partition Conjecture in $\mathbb{R}^4$ (`#461`)
Full paper proofs: [`results/borsuk-r4-simplex-shaving/README.md`](../results/borsuk-r4-simplex-shaving/README.md).

Following Xiang (`hexagon:2612.02070v1`, Dec 14, 2026), which settles `r ≤ 0.30922` (via Pullagurla's $\mathrm{SO}(4)$ averaging, 29.9M leaves) and `r ≥ 0.36635` (via polar frame + 149 rational polytopes), only `0.30922 < r < 0.36635` remains open. We establish:
1. **Exact Regular 4-Simplex Voronoi Diameter on $S^3$:** The 10 unit edge midpoints $m_{ab} = -\sqrt{2/3}(v_a + v_b) \in S^3$ satisfy $m_{ab} \in V_i$ for $i \notin \{a, b\}$ and $\|m_{ab} - m_{cd}\|^2 = 10/3$ for disjoint pairs ($r = 3/10 = 0.3000$).
2. **Exact KKT Gradient Identity & Universal First-Order Shaving Obstruction:** At every one of the 15 diametral midpoint pairs across $V_0, \dots, V_4$,
   $$m_{cd} + \frac{2}{3} m_{ab} = \frac{\sqrt{6}}{9}\bigl((v_i - v_c) + (v_i - v_d)\bigr).$$
   Consequently, for **every** 5-tuple of arbitrary boundary perturbation functions $f_0, \dots, f_4 : S^3 \to \mathbb{R}$ (affine, $C_5$-cyclic, or arbitrary nonlinear), the sum of all 15 linearized first-order inner-product shifts vanishes identically ($\sum \Delta \equiv 0$). Therefore **no** infinitesimal perturbation of the regular 4-simplex Voronoi partition on $S^3$ can strictly reduce the worst-case squared diameter below $10/3$.
3. **Exact Orthogonal-Cylinder Obstruction:** The uncoupled orthogonal-cap intersection $K_{\mathrm{cyl}} = B(0, \sqrt{1/3}) \cap \bigcap_{j=0}^2 B(p_j, 1) \cap \{x_2^2 + x_3^2 \le 1/4\}$ contains an explicit witness pair $q_\pm = (\pm\frac{1}{2}\sqrt{1/3}, 0, \pm\frac{1}{2}, 0)$ with $\|q_+ - q_-\|^2 = 4/3 > 1$, explaining why static 5-part affine covers fail on $K_{\mathrm{cyl}}$ (and similarly give `d² ∈ [1.023, 1.211]` on $B(0, \sqrt{r}) \cap [-1/2, 1/2]^4$ for $r \in [0.31, 0.37]$) while succeeding on the genuine constant-width-1 Reuleaux body of revolution ($r = 1/3$, diameter $\approx 0.85 < 1$).

---

## 2. Exact Computational Disproof & Verification Probes

| Problem | Target / Scope Tested | Method | Outcome |
| --- | --- | --- | --- |
| **Additive EFX (`#383`)** | All 17 tightest near-identical `(5, 9)` valuation bases & 8/8 nontrivial `(4, 11)` tight bases | Exact Z3 `QF_LRA` (`smt.arith.solver=2`) König-duality CEGAR | **100% exact `UNSAT`** on all 17 `(5,9)` bases (`0.27s–7.00s`) and all 8 nontrivial `(4,11)` bases (`0.08s–22.64s`; 2 others tie-free) |
| **Additive EFX (`#383`)** | Unrestricted general valuations on `(5, 9)` over all `18,002` unordered partitions | Multi-threaded OpenMP C++ simulated annealing (~60,000 exact evaluations, 6 diverse restarts) | Dropped `18,002 → 1` surviving EFX partition in `3.0s`, could not break `1 → 0` over 42s; strong positive evidence for small `(n,m)` |
| **List Edge-Coloring (`#343`)** | ~814 non-bipartite Class-1 $k$-regular multigraphs ($n \in \{6,8\}$, $k \in \{3,4,5\}$) + 41 tight odd-order ($n \in \{5,7\}$) multigraphs | Signed edge-coloring / Alon–Tarsi sum `S(G) == 0` scan + CaDiCaL SAT-CEGAR | Found **69** non-bipartite multigraphs with `S(G) == 0` (`20` at `(6,4)`, `11` at `(6,5)`, `16` at `(8,3)`, `22` at `(8,4)`); all completed `C = k+1` SAT-CEGAR instances returned **`UNSAT`** (no counterexample) |
| **Plurality Is Stablest (`#396`)** | Balanced $q$-partitions ($q \in \{4, 5, 6, 8, 12\}$) at positive correlation $\rho \in \{0.1, 0.5, 0.85, 0.96\}$ | High-sample Gaussian Monte Carlo benchmark (`3×10⁵–4×10⁵` samples) against regular $(q-1)$-simplex cone | Regular $(q-1)$-simplex strictly dominates all tested balanced families (1D slices, 2D wedges, disk+wedges, quadrants, trigonal bipyramid, 3D octahedron, `3×2` product, 3D octants, 4D cross-polytope, binary trees, nested tetrahedra, icosahedron cones) across every $(q, \rho)$ |
| **Bollobás–Eldridge–Catlin (`#436`)** | 252 tight pairs at `n=15 (3,3)`, `n=19 (3,4)`, `n=24 (4,4)` (cliques, Petersen, circulants, random regular) | Exact SAT graph-packing solver | 0 counterexamples |
| **Reed Conjecture (`#408`)** | 675 circulant graphs on `n = 13..29` | Exact SAT coloring + clique computation | 0 counterexamples |
| **Borsuk in $\mathbb{R}^4$ (`#461`)** | 5-part affine partition of $B(0,\sqrt{r}) \cap [-1/2, 1/2]^4$ (`r = 0.31..0.37`) & $K_{\mathrm{rot}}$ (`r = 1/3`) | Multi-start continuous Voronoi optimization verified on 3,500 boundary points | Cube-ball cut fails (`d² ∈ [1.023, 1.211]`); constant-width-1 Reuleaux body $K_{\mathrm{rot}}$ succeeds (`d ≈ 0.85`) |

---

## 3. December 21, 2026 Open-Problem Status Audit (Excluded Newly-Claimed Targets)

During target selection, literature verification identified several ProofAtlas Top-500 entries newly solved or claimed in late 2026 (excluded from open-problem claims):
- `#419` Charney–Davis & Gal's Conjecture — claimed Dec 12, 2026 (`arXiv:2612.19833v1`).
- `#484` Gilbert–Pollak Steiner Ratio Conjecture — claimed Dec 13, 2026 (`arXiv:2612.20640v1`).
- `#446` Hot Spots Conjecture (planar convex / simply-connected) — claimed Sept–Nov 2026 (`arXiv:2610.12622`, `arXiv:2611.29324`).
- `#441` Eisenbud–Green–Harris (char 0) — claimed Sept 23, 2026.
- `#398` Coven–Meyerowitz Tiling Conjecture — claimed Sept 12, 2026 (`arXiv:2609.22280v1`).
- `#339` Hadwiger Illumination in 3D ($n=3$) — claimed Nov 2026 (higher $n \ge 4$ remains open).
- `#349` Entropy Photon-Number Inequality — active / finite-energy claims posted Oct–Nov 2026.
