# ProofAtlas #327 — F-Conjecture for the Nef Cone of $\overline{M}_{0,n}$ (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#327` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-f-conjecture))
- **Late-2026 Frontier:** Proved for $\overline{M}_{0,8}$ (Fedorchuk–Mellit 2025, who also showed $S_n$-symmetric $\iff$ full) and $S_n$-symmetric $n \le 74$ (Fedorchuk Dec 2026). Open: non-symmetric $\overline{M}_{0,9}$ and $S_n$-symmetric $n \ge 75$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/ryser_lr_exp/` directory (`b73579f6`, subagent `86d28ca6`). **Partial** (analytical codimension-1 & 2 results + exact $\overline{M}_{0,9}$ Berkovich/Keel LP audit).

## Key Proved Identities & Computational Findings
1. **Codimension-1 ($S_n$-Symmetric, ALL $n$):** 3-line telescoping proof via $F(1,j,r-1-j,n-r)$ that $b_k / (k(k-1)) \ge b_r / (r(r-1))$ for all $2 \le k \le r \le n-2$, certifying every codimension-1 restriction $D|_{\Delta_r}$ is effective boundary for ALL $n$.
2. **Codimension-2 ($S_n$-Symmetric):** Derived the unique $S_s$-invariant Keel relation $\sum k(k-1) U_k = \sum k(s-k) W_k$ on $\overline{M}_{0,s+2}^{S_s}$ and extracted short universal Farkas certificates (e.g. $2 F(1,1,a_1,a_2+2) + F(2,2,a_1,a_2)$).
3. **Non-Symmetric $\overline{M}_{0,9}$ (`246` boundary divisors, `7,770` F-curves, `rank = 219`, `27` Keel relations):** Exact $\mathrm{PGL}_2$-invariant Berkovich cross-ratio valuation tree calculator verified 9 multi-collision curve families lie inside $\operatorname{Cone}(F)$, and exact 27-Keel LP proved 25/25 sampled extremal F-nef rays are effective boundary (`margin = 0.0`).

## Reconstructed Code (`experiments/`)
`f_cone.py`, `f_cone_codim2.py`, `m09_check.py`, `m09_curves.py`, `m09_strong_f.py`.
