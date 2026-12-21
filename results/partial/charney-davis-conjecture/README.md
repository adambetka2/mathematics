# ProofAtlas #419 — Charney–Davis Conjecture for Flag 5-Spheres (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#419` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-charney-davis-conjecture))
- **Conjecture (5-sphere case, $d=3$):** For every flag triangulation $L$ of a 5-sphere, $(-1)^3 h_L(-1) = \gamma_3(L) = h_3 - 2h_2 + 2h_1 - 2h_0 \ge 0$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/alg_comb_exp/` directory (`b73579f6`, subagent `499764fe`). **Partial** (exact move/doubling identities + 18k+ flag 5-sphere search + induced 4-cycle barrier discovery).

## Key Proved Identities & Structural Discoveries
1. **Exact Bistellar / Flag Move Identities:**
   - Flag vertex split along flag 3-sphere equator $K$: $\Delta\gamma_3 = +\gamma_2(K) \ge 0$ (Davis–Okun).
   - Flag-preserving edge contraction (valid iff no induced 4-cycle contains $e$): $\Delta\gamma_3 = -\gamma_2(\operatorname{lk}(e)) \le 0$.
   - **Chordless Induced 4-Sphere Doubling Identity:** If $S \subset L$ splits $L = B \cup_S B'$ into two 5-balls, then $D(B), D(B')$ are flag 5-spheres with
     $$\gamma_3(D(B)) + \gamma_3(D(B')) = 2\gamma_3(L).$$
2. **Computational Discoveries (`cd5_search.c`, `cd5_phase2.c`, `cd5_phase3.c`):**
   - 18,000 states ($n \le 32$) + 1,200 deep heat-cool cycles up to $n = 64$: global min $\gamma_3 = 0$.
   - **Induced 4-Cycle Rigidity Barrier:** Across **1,190** distinct $\gamma_3 = 0$ spheres, **988** still possessed edges with $\gamma_2(\operatorname{lk}(e)) > 0$ (up to `+17`!), yet **100% of them were blocked from contraction by induced 4-cycles**.
   - **5,848 chordless 4-sphere splittings** (`1,830` at $\gamma_3=0$, `4,018` at $\gamma_3>0$): `0` violations (100% of $\gamma_3=0$ splittings gave $\gamma_3(D(B))=0$ identically!).

## Reconstructed Code (`experiments/`)
`cd5_search.c`, `cd5_phase2.c`, `cd5_phase3.c`.
