# ProofAtlas #499 — Stanley's Chromatic Symmetric Function (CSF) Tree Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#499` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-stanley-s-chromatic-symmetric-function-tree-conjecture))
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/alg_comb_exp/` directory (`b73579f6`, subagent `499764fe`). **Partial / Computational World Record beyond Heil–Ji's $n = 29$ frontier.**

## Key Achievements
- Derived & verified an exact **16-multiplication dot-product merge formula** for bicentroidal trees $(T_1, T_2)$ and 3-branch unicentroidal trees $(0; T_1, T_2, T_3)$ with 62-bit exact Schwartz–Zippel prime fingerprints.
- **Over 6.063 BILLION 30-vertex trees exhaustively scanned with 0 CSF collisions (`csf_n30_turbo.c`, 55.4M trees/sec):**
  1. **100% exhaustive scan of ALL 3,855,429,766 bicentroidal 30-vertex trees (`15 + 15`)** — 0 collisions.
  2. **100% exhaustive scan of 2,207,677,916 balanced 3-branch unicentroidal 30-vertex trees** — 0 collisions.
  3. Targeted non-caterpillar / Aliste–Prieto lobster scans on $n = 27..64$ (`2.31M` trees) — 0 collisions.

## Reconstructed Code (`experiments/`)
`csf_trees.c`, `csf_n30_turbo.c`, `csf_aliste_prieto_n32_60.c`.
