# ProofAtlas #403 — Lonely Runner Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#403` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-lonely-runner-conjecture))
- **Late-2026 Frontier:** Proved up to 15 runners ($k \le 14$) by Allikvere (Sept 2026); open frontier $k \ge 15$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/ryser_lr_exp/` directory (`b73579f6`, subagent `86d28ca6`). **Partial** (exact `__int128` rational arithmetic interval-union verifier running 27.5M evaluations on $k = 15..20$).

## Key Findings
- Zero-floating-point-error `__int128` k-way merge verifier (`500k–820k` sweeps/sec on 10 cores), validated on `{1..k}` ($k=1..12$) and sporadic tight sets `{1,3,4,7}`, `{1,2,3,4,5,7}`.
- Divisor-complete evolutionary search on $k = 15..20$ achieved up to **99.64% coverage** of $[0, 1/2]$ (`k=19`: `{1..17, 19, 180}`, uncovered measure `0.00179`), yet every candidate preserved an exact rational lonely time (`t = 21/380`).

## Reconstructed Code (`experiments/`)
`lonely_runner.c`, `lonely_runner_v2.c`.
