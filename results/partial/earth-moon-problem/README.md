# ProofAtlas Famous #81 — The Earth–Moon Problem (Reconstructed Partial Attack)

- **ProofAtlas ID:** Famous `#81` — Determine the maximum chromatic number $\chi_2$ of thickness-2 (biplanar) graphs; known bounds are **$9 \le \chi_2 \le 12$** (Sulanke 1974 gave $K_6 \vee C_5$ on 11 vertices with $\chi = 9$; Ringel's upper bound is 12).
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/earth_moon/` directory in `b73579f6` (steps 2303–2322). **Partial** (counterexample/construction search targeting $\chi \ge 10$ via biplanar triangulation optimization).

## Key Experimental Results
- **Exact Biplanar Triangulation Optimizer (`biplanar_opt.c`, `biplanar_opt2.c`, `biplanar_deep19.c`):** Optimizes pairs of maximal planar triangulations $(T_1, T_2)$ on $n$ vertices (guaranteed thickness-2 by construction!) using diagonal flips in $T_1, T_2$, vertex-label swaps, and 3-cycle relabelings targeting independent-triple count $I_3(T_1 \cup T_2) = 0$ (since $I_3 = 0$ on $n = 19$ forces $\alpha \le 2 \implies \chi \ge \lceil 19/2 \rceil = 10$!).
- Results across $n = 13..20$:
  - $n = 13$: `min I3 = 0`, `max exact chi = 9` (reproduced thickness-2 $\chi = 9$!)
  - $n = 14..16$: `min I3 = 0`, `max exact chi = 8`
  - $n = 17$: `min I3 = 1`, `max exact chi = 8`
  - $n = 18$: `min I3 = 2`, `max exact chi = 8`
  - $n = 19$ (deep multi-restart search, `E = 102/102` edge-disjoint planar triangulations): `global_best_I3 = 5`, `max exact chi = 8`.

## Reconstructed Code (`experiments/`)
- `biplanar_opt.c`, `biplanar_opt2.c`, `biplanar_deep19.c`, plus 2 inline NetworkX/Python thickness-2 testers.
