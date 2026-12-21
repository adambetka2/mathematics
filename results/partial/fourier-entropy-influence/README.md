# ProofAtlas #298 — Fourier Entropy–Influence Conjecture (Reconstructed Partial Attack)

- **ProofAtlas ID:** `#298` ([problem permalink](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture))
- **Conjecture (Friedgut–Kalai):** There exists a universal $C > 0$ such that for every Boolean $f : \{-1,1\}^n \to \{-1,1\}$, $H(\hat f^2) \le C \cdot I(f)$.
- **Origin & Status:** Reconstructed verbatim from Neon's deleted `.scratch/peres_fei_exp/` directory (`b73579f6`, subagent `3dea60be`). **Partial** (exact reductions, identities, no-go theorems, and adversarial SA).

## Key Proved Identities & Obstructions

1. **Exact Balanced Equivalence:**
   $$\sup_{h\text{ Boolean}} \frac{H(\hat h^2)}{I(h)} = \sup_{f\text{ balanced Boolean}} \frac{H(\hat f^2)}{I(f) - 1}.$$
2. **Exact Single-Step Restriction Identity & Local Obstruction:**
   $$H(f) - \frac{H(f_+) + H(f_-)}{2} = \sum_S m_S\big(1 + h_2(q_S/m_S) - h_2(\cos^2\theta_S)\big) \le h_2(\operatorname{Inf}_i(f)) + 4\operatorname{Inf}_i(f),$$
   giving a 5-line proof of $H(f) \le 4 I(f) + \sum_i h_2(\operatorname{Inf}_i(f))$, while `Bent(m) + 1-point flip` achieves single-step ratio $m + O(1) \to \infty$ (`m=10 -> 14.32`), killing naive coordinate-wise induction.
3. **Exact Hypercube Coarea $L^1$-Influence Relaxation:**
   While $L^2$-influence fails for $[-1,1]$-valued functions ($H = \Omega(\log m), I^{(2)} = O(c)$), $I^{(1)}(g) = \frac{1}{2}\int_{-1}^1 I(f_t)\,dt$ snaps continuous projected gradient ascent directly onto Boolean vertices $\{-1,1\}^{2^n}$ (`99.2%–100%`).
4. **Rényi-$\alpha$ ($\alpha < 1$) No-Go:** `AND_n` yields $H_\alpha(\hat f^2) \sim 2^{-(1-\alpha)n} \gg n 2^{-n} = I(\mathrm{AND}_n)$, ruling out all $\ell^p$ ($p < 2$) / Hausdorff–Young envelopes.
5. **Adversarial SA (`n <= 18`):** Automatically rediscovered O'Donnell–Tan's exact record `H/(I-1) = 6.27895` at $n=6$; zero unbounded families found across DNFs, tribes, graph properties, Hod lexicographic functions, and non-monotone masked quadratics.

## Reconstructed Scripts (`experiments/`)
`exp_298_fei.py`, `exp_298_deep.py`, `exp_298_frontier.py`, `exp_298_l1_fei.py`.
