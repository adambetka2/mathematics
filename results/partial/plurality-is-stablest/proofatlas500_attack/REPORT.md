# Reconstructed ProofAtlas500 Full-Resolution Follow-Up — Plurality Is Stablest (#396)

Reconstructed verbatim from Neon's ProofAtlas500 campaign (`b73579f6` + subagent `40b800e9`).

## Key New Equations, Disproofs & Obstructions (Beyond Existing `lean/plurality_stablest/`)

1. **Disproof of Coupled 3-Arc Circular Rearrangement (on $S^1$ AND Globally in $\mathbb{R}^2$):**
   - Pairwise on $S^1$: explicit 2-arc-split counterexamples (`L=[4,24,8]/36, M=[15,1,20]/36`) beat every rotated/reflected 3-arc pair for ALL $z > 0$ (`+1.53e-2` at $z=1$) and step kernels (`+2.39e-2` at $\tau=0.5$).
   - Global 2D Ornstein–Uhlenbeck: 2-arc-split radial partitions beat every per-shell optimally rotated 3-arc partition by `+2.54e-3` ($\rho=0.5$) and `+5.60e-3` ($\rho=0.8$).
   - Combinatorial impossibility of deterministic 2-point polarization on $S^1$/$\mathbb{R}^2$ for $q \ge 3$.
2. **Exact Finite-$\rho$ Nonlocal Milman–Neeman Second-Variation Identity & Volume-Independent No-Go:**
   $$Q(T^{(v(c))} + C) = \left(\frac{1}{\rho}-1\right)\sum_{e=1}^3 \int_{\Sigma_e} \kappa_e(x)\big(\langle v(c),N_e(x)\rangle + c_e\big)^2\,d\gamma_2(x) + R(c),$$
   $$\mathbb{E}_c[R(c)] = \frac{2}{3}\sum_{e=1}^3(K_{e,e}-M_{e,e}) + \frac{1}{3}\sum_{e<f}(K_{e,f}+2M_{e,f}).$$
   - Reproduces Milman–Neeman (*Ann. of Math.* 2022) verbatim as $\rho \to 1^-$.
   - **Rigorous No-Go for ALL $\rho \in (0,1)$:** Because unequal-measure global maximizers $A_m^*$ are genuinely curved (Heilman–Mossel–Neeman 2016) and satisfy $Q_{A_m^*}(f) \le 0$ for all volume-preserving $f$, $R(c)$ MUST be strictly negative definite on $A_m^*$. Thus **no volume-independent second-variation test can close finite $\rho \in (0,1)$**.
3. **Zero-Grid-Bias Continuum MC Hunt for $q = 4, 5, 6$:** 200k–2M antithetic pairs + degree-3 polynomial ascent + squashed simplices found **0 counterexamples** across $\rho \in \{0.30,0.50,0.70,0.85,0.95\}$.

## Reconstructed Scripts
- `exp1_coupled_3arc.py`, `exp2_global_2d_and_frontB.py`, `exp2b_mbo_frontB.py`, `exp2c_check_q4.py`
- `exp5_test_Rc_theorem.py`, `exp5b_break_Rc.py`, `exp5c_test_Qcrit.py`
- `exp6_frontB_continuum_and_unequal.py`, `exp7_verify_squashed_and_3d_nonradial_lt.py`, `exp8_verify_theorems.py`
