# ProofAtlas #441 — Eisenbud–Green–Harris (EGH) Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#441` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-eisenbud-green-harris-conjecture))
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/alg_comb_exp/` directory (`b73579f6`, subagent `499764fe`). **Partial** (char-2/3 frontier counterexample campaign & structural analysis).

## Key Experimental Findings (4 Compiled C Engines)
- **Positive controls:** Clements–Lindström LPP shadow table on $\mathbb{F}_2[x_1,x_2,x_3]/(x_1^2,x_2^2,x_3^3)$ + Chen (2012) $n=4, (2,2,2,2)$ over $\mathbb{F}_2$ (68 regular sequences, 618 tight hits, 0 violations).
- **Forward + Colon-Shadow + Subspace SA over $\mathbb{F}_2$ (`egh_search.c`, `egh_phase2.c`):** **2,250 regular sequences** across $n=4,5,6$ (`879,864` tight LPP hits, `0` violations).
- **Characteristic 3 Frobenius cubics (`egh_phase4.c`):** **400 regular sequences** across $n=4,5$ (`10,470` tight hits, `0` violations).
- **Backwards Monomial & Divided-Power Artinian Gorenstein (`egh_char2_gorenstein.c`):** Found **22,351** monomial ideals and **9,922** char-2 Artinian Gorenstein ideals strictly beating LPP; **0** contained a regular sequence of the target degrees.

## Reconstructed Code (`experiments/`)
`egh_search.c`, `egh_phase2.c`, `egh_char2_gorenstein.c`, `egh_phase4.c`.
