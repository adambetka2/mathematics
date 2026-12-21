# Reconstructed ProofAtlas500 Full-Resolution Follow-Up — Sharp 3D Lieb–Thirring (#263)

Reconstructed verbatim from Neon's ProofAtlas500 campaign (`b73579f6` + subagent `40b800e9`).

## Key New Equations, Disproofs & Obstructions (Beyond Existing `lean/radial_lt/`)

1. **Exact $\frac{1}{3} - \frac{1}{3} = 0$ Liouville Curvature Shield Budget:**
   Keeping the strictly positive Liouville shield $\widetilde Q_{w_s}(t) = \frac{1 + 6e^{2(t-s)}}{4(1+e^{2(t-s)})^3} > 0$ collapses under $u = 1/(1+y) \in (0,1)$ to
   $$\mathcal{B}_{\mathrm{Liou}}(V) = \frac{4}{15\pi}\int_0^\infty \left[\int_0^1 \left(r^2 V(r) - \frac{u(6-5u)}{4}\right)_+^{5/2} du\right] \frac{dr}{r^3}.$$
   - The average discrete-minus-continuous $\ell$-sum excess is $+\frac{1}{3}a$ ($+\frac{2}{9\pi}\int V^{3/2} dr$).
   - The Liouville shield $\int_0^1 \frac{u(6-5u)}{4}\,du = \frac{1}{3}$ cancels this average excess **identically** ($\frac{1}{3}-\frac{1}{3}=0$).
   - However, worst-case Choquet extreme rays have excess $+\frac{1}{2}a$, and $T_{\mathrm{full}}(V) > \mathcal{B}_{\mathrm{Liou}}(V)$ for Lane–Emden ($1.935\times$) and Gaussians ($1.685\times$); absorbing the remaining $+\frac{1}{9\pi}$ midpoint oscillation requires extracting the strictly positive **1D $\gamma=2$ non-semiclassical deficit** $L_{2,1}^{\mathrm{cl}}\int W^{5/2} - \operatorname{Tr}((-\partial_\xi^2 - W)_-^2)$.
2. **Disproof of 3D Supersymmetric Darboux / Crum Peeling Monotonicity:**
   $\lambda_0 + L_{1,3}^{\mathrm{cl}}\int \widetilde V_+^{5/2} \le L_{1,3}^{\mathrm{cl}}\int V^{5/2}$ fails decisively on Lane–Emden ($1.4566\times$), Gaussian ($1.1154\times$), $\operatorname{sech}^2$ ($1.0041\times$), and Yukawa ($I_{\widetilde V}/I_V = 1.180$).
3. **3D Radial & Non-Radial Counterexample Audit:** 16-Gaussian radial Nelder–Mead peaked at `0.993244 < 1`; exact $32^3$ FFT-spectral audit of ellipsoids inside $\alpha \in (0.149, 0.563)$, dumbbells, tori, and crossed tubes peaked at `0.9699 < 1`.

## Reconstructed Scripts
- `exp3_lt3d.py`, `exp7_verify_squashed_and_3d_nonradial_lt.py`, `exp8_verify_theorems.py`, `exp8b_spectral_3d_lt.py`
