# ProofAtlas #488 — Erdős–Nešetřil Strong Edge-Coloring Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#488` — For every graph with maximum degree $\Delta$, the strong chromatic index satisfies $\chi'_s(G) \le \frac{5}{4}\Delta^2$ (for $\Delta = 4$: $\chi'_s(G) \le 20$; known upper bound is 21).
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/en488/` directory in `b73579f6` (step 2444). **Partial** (C counterexample search at $\Delta = 4$).

## Key Results (`search_en4.c`)
- Positive control: $C_5$ blown up by 2 (`n=10, m=20`, 4-regular) verified $\nu_s = 1$, 19-col=0, 20-col=1 (exact $\chi'_s = 20$).
- 4-regular circulants ($n = 10..31$) and 4-regular simulated annealing ($n = 11..22$): max DSATUR upper bound hit `20` (at $n=16$), **`found_21 = 0`** across all runs.

## Reconstructed Code (`experiments/`)
`search_en4.c`.
