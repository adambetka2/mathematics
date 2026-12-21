# ProofAtlas #264 — Černý Conjecture on Shortest Reset Words (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#264` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-cerny-conjecture))
- **Conjecture:** Every synchronizing $n$-state DFA has a reset word of length $\le (n-1)^2$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/borsuk_cc_exp/` directory (`b73579f6`, subagent `ad1b1dc2`). **Partial** (>3.5M exact 20-bit subset-BFS evaluations across 5 specialized C engines).

## Key Results
- Positive controls: exact $(n-1)^2$ on Černý automata $C_4\dots C_{14}$ in `< 0.05s`.
- Tested permutation+defect-1, $\mathrm{PSL}_2(p)$ + idempotent/defect-1, strictly irreducibly synchronizing ($k=2,3,4$, $n=8..13$), 2-cycle+bridge+merge & $n$-cycle+swap+merge sweeps ($n=13,14$), and **non-Eulerian multi-defect ($\text{defect} \ge 2$)** evolutionary beam search bypassing Kari/Goel bounds: **0 violations** across >3.5M exact BFS checks.

## Reconstructed Code (`experiments/`)
`cerny_search.c`, `cerny_smart.c`, `cerny_irred.c`, `cerny_evo.c`, `cerny_multidefect.c`, `cerny_swarm.sh`.
