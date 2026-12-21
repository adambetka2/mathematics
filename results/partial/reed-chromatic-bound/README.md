# ProofAtlas #408 — Reed's Conjecture on Chromatic Number (Reconstructed Deleted Lean 4 Package)

- **ProofAtlas ID:** `#408` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-reed-conjecture-on-chromatic-number))
- **Conjecture:** For every finite simple graph $G$, $\chi(G) \le \left\lceil \frac{\Delta(G) + 1 + \omega(G)}{2} \right\rceil$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `results/reed-chromatic-bound/` directory (`b73579f6` step 2541, subagent `e7714e15-30a3-47d0-b955-c2fc8d7d353d`) + coordinator $K_4$-free circulant check (step 2349). **Partial** (general conjecture remains open; ~6,428 lines of Lean 4 reconstructed).

## Reconstructed Lean 4 Modules (`lean/reed_bound/`)

1. **`statement.lean`** (1,127 lines — **compiles cleanly with `-DwarningAsError=true`, zero `sorry`/axioms**):
   - Self-contained finite `SimpleGraph`, `Coloring`, `Colorable`, `Walk`, `Connected`, `maxDeg`, `cliqueNum`, `indepNum`, `chi`, `reedBound := (maxDeg + 1 + cliqueNum + 1) / 2`, `ReedConjecture`, greedy coloring (`chi_le_maxDeg_add_one`), and `reedBound_of_clique_ge_maxDeg`.
2. **`brooks_and_small_deg.lean`** (1,828 lines — **compiles cleanly with `-DwarningAsError=true`, zero `sorry`/axioms**):
   - Full **Lovász cherry lemma** (`exists_lovasz_cherry`) and **unconditional Brooks's Theorem** (`brooks_theorem`, `brooks_theorem_general`).
   - Reed's bound for high-clique graphs (`reed_of_clique_ge_maxDeg_sub_two`, `reed_of_clique_ge_maxDeg_sub_one`), **ALL graphs with $\Delta(G) \le 4$** (`reed_of_maxDegree_le_four`), and $\Delta(G) = 5$ with triangles (`reed_of_maxDegree_five_and_triangle`).
3. **`alpha_two_and_classes.lean`** (3,473 lines — **reconstructed in-progress draft aborted mid-compile**):
   - Contains full formal proof architectures for **Tutte's 1-factor theorem** (`tutte_theorem`), **Tutte–Berge formula** (`tutte_berge_formula`), **Reed for $\alpha(G) \le 2$** (`reed_of_indep_le_two`), **Vizing's edge-coloring theorem** (`vizing_theorem`), **Reed for all line graphs** (`reed_line_graph`), **Dirac's chordal simplicial theorem** (`exists_two_nonadj_simplicial_of_chordal`), **chordal/split/co-bipartite Reed**, and **Seinsche's theorem for $P_4$-free cographs**.

## Reconstructed Experiments
- `experiments/circulant_k4free_check.sh` — Tests $K_4$-free circulant graphs ($n = 13..37$) against the Reed threshold $\delta - \alpha > n/3$ (best gap `-1.3333`, zero violations).

## Connection to Internal Machinery
Direct synergy with our repo's **DP-coloring / correspondence coloring** libraries (`results/kaul-mudrock-dp-coloring/`, `results/dong-yang-dp-undecidability/`, `results/kaul-mudrock-extremal-covers/`, `results/dp-kfold-color-functions/`, `results/dp-signed-graphs/`, `results/dp-threshold-complexity/`). Note: Reed's conjecture is **false** for general DP-coloring on $K_4$-free/clique-bounded graphs or requires modified thresholds, while for ordinary coloring the open frontier is $K_4$-free / $\alpha = 3$ and local fractional/probabilistic-method improvements (Bonamy–Perrett–Postle / Hurley–de Joannis de Verclos–Kang).
