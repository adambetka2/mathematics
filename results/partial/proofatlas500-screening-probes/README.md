# ProofAtlas #414, #436 & #453 — Reconstructed Screening Probes

Reconstructed verbatim from Neon's coordinator screening runs in `b73579f6` (steps 2467 and 2544).

1. **ProofAtlas #414 — Total Coloring Conjecture (`\chi''(G) \le \Delta(G) + 2`):** Z3 screening across 83 dense regular graphs & complements of 3- and 4-regular graphs (`n = 10..13`): `82/83 SAT` within timeout (`reg(13,8)#0` hit timeout `unknown`).
2. **ProofAtlas #436 — Bollobás–Eldridge–Catlin (BEC) Graph Packing Conjecture:** Z3 screening at $n = 16, \Delta_1 = \Delta_2 = 3$: `45/45` pairs packed cleanly.
3. **ProofAtlas #453 — Buchsbaum–Eisenbud–Horrocks / Codimension-5 Gorenstein Betti Feasibility:** Boij–Söderberg / Hilbert-function feasibility search for codimension-5 Gorenstein Betti tables with $\beta_2 < \binom{5}{2} = 10$ found **4 numerically feasible Hilbert/Betti profiles**:
   - `(1, 6, 8, 8, 6, 1)` (`soc = 7`)
   - `(1, 6, 9, 9, 6, 1)` (`soc = 5`)
   - `(1, 7, 8, 8, 7, 1)` (`soc = 5`)
   - `(1, 7, 9, 9, 7, 1)` (`soc = 5`)

## Reconstructed Code (`experiments/`)
`screen_414_436.sh`, `screen_453_gorenstein_betti.sh`.
