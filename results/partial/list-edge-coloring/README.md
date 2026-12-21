# ProofAtlas #343 — List Edge-Coloring Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#343` — For every multigraph $G$, $\chi'_\ell(G) = \chi'(G)$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/lec343/` directory in `b73579f6` (steps 2473–2498). **Partial** (Alon–Tarsi zero-cancellation hunting, Z3 CEGIS, 2-pole/3-pole forcing gadgets, exhaustive $4^{11}$ verification).

## Key Findings
1. **Non-Bipartite, Non-Planar, Class-1 Cubic Graphs with Alon–Tarsi Sign-Sum `AT = 0` (`at_cancel_search.py`, `cegis_lec343.py`):**
   - Found minimal examples where Ellingham–Goddyn / Alon–Tarsi algebraic proof fails: `nb_cub(8)#3` (`n=8, m=12, #3col/6=2, AT=0`), `nb_cub(10)#3` (`AT=0`), `nb_cub(12)#12` (`#3col/6=6, AT=0`).
2. **Exhaustive Verification (`exhaust_nb8.c`):** Exhausted **ALL $4^{11} = 4,194,304$** $C=4$ 3-list assignments on `nb_cub(8)#3`: **`0` failures**, best 2-pole forcing `3/9`, best diagonal forcing `1/3`.
3. **3-Pole & 2-Pole Forcing Gadgets & 4-Regular Multigraphs (`gadget_hunt.py`, `test_2pole_force.py`, `test_6v_multi.py`):**
   - Positive control `Petersen - e` hits `7/9` forcing in 0 iterations; `K_4 - e` proved impossible (`UNSAT` in 27 iters); `nb_cub(8)#3`, `nb_cub(10)#3`, `Wagner V_8`, and 6-vertex 4-regular non-bipartite multigraphs all survived 150–300 Z3 CEGIS rounds with 0 counterexamples.

## Reconstructed Code (`experiments/`)
`at_cancel_search.py`, `cegis_lec343.py`, `gadget_hunt.py`, `test_2pole_force.py`, `exhaust_nb8.c`, `test_6v_multi.py`.
