# Reconstructed ProofAtlas500 Full-Resolution Follow-Up — Peres Cutoff (#455)

Reconstructed verbatim from Neon's ProofAtlas500 campaign (`b73579f6` + subagents `eb1b25d2` and `3dea60be`).

## Key New Equations, Falsifications & Obstructions (Beyond Existing `lean/expander_cutoff/`)

1. **Rigorous Falsification of Spectral-Gap-Free Uniform Sub-Quadratic Varentropy:**
   Finite connected bounded-degree ($\Delta \le 10$) metabelian Cayley graphs
   $$G_n = \mathbb{Z}_q \wr \big(\mathbb{Z}_{L_n} \times (\mathbb{Z}/k_n\mathbb{Z})^3\big), \qquad M_n = k_n^3,\; L_n = 20 M_n,\; t_n = c M_n^2$$
   achieve **$V_{G_n}(p_{t_n}) = \Theta(t_n^2)$ AND $H_{G_n}(p_{t_n}) = \Theta(t_n)$ simultaneously** via a rigorous two-event lower bound ($V/t^2 \ge 0.001329$ at $k=5, M=125, t=62500$ for $q=8$), killing ALL spectral-gap-free $o(t^2)$ varentropy routes (strictly stronger than 2D lamplighter $\mathbb{Z}_2 \wr \mathbb{Z}^2$ which only gave $t^2/(\log t)^4$).
2. **Exact Backward-Martingale Surprisal Identity** (every finite reversible chain):
   $$-\log p_t(X_t) - H(t) = \int_0^t (\tilde R_s(X_s) - H'(s))\,ds - M_t^{\mathrm{rev}}, \qquad \mathbb{E}[(M_t^{\mathrm{rev}})^2] = \int_0^t 2\mathcal{E}_{p_s}(\ell_s)\,ds = O(t),$$
   yielding the exact equivalence $V(p_t) = o(t^2) \iff \operatorname{Var}\!\left(\frac{1}{t}\int_0^t \tilde R_s(X_s)\,ds\right) \to 0$.
3. **Exact Non-Negative De Bruijn $-H''(u)$ & Bregman–Pinsker Heat-Kernel Ratio Identity** (verified to $5.55 \times 10^{-17}$):
   $$H'(u) - H'(s) = \mathbb{E}\!\left[\sum_y P(X_s,y)\,D_\Psi\!\left(\frac{p_u(X_{s-u},y)}{p_u(X_{s-u},X_s)} \,\Big\|\, \frac{p_s(o,y)}{p_s(o,X_s)}\right)\right], \quad \Psi(r)=r\log r - r + 1.$$
4. **Universal No-Macroscopic-Bend Cutoff Theorem:**
   $$\frac{1}{t}\mathbb{E}|I(t) - H(t)| \le \frac{C_1(\Delta)}{\sqrt{k}} + 2\left(\frac{H(t/k)}{t/k} - \frac{H(t)}{t}\right),$$
   unconditionally proving cutoff whenever $f(\tau)=\lim H(\tau t_n)/t_n$ is linear on $[0,1]$.
5. **Exact Obstructions Falsified:** Old Local-KL Bihari wall (false on asymmetric $F_2$), diagonal two-sided monotonicity $-\partial_a F(s,s) \le A_t(0)$ (violated: `1.0925` on SkewWt $\mathrm{PSL}_2(7)$ and `1.0255` on unweighted $\mathrm{PSL}_2(11)$), two-sided local Poincaré ($\gamma_{L+R} = O(1/t^2)$ via `runDist/t`), Rényi-2 gap ($H_1 - H_2 = \Omega(\log N)$ on $T_3$), and direct `gtg/orbit.lean` log-convexity.

## Reconstructed Scripts
- `exp1_mechanisms.py`, `exp2_counterexamples.py`, `exp3_deep_track_a.py`, `exp4_diag_check.py` (from `eb1b25d2`)
- `confirm_falsifier_455.py`, `exp_455_backward_bregman.py`, `exp_455_varentropy.py` (from `3dea60be`)
