# One-loop algebra of the dual Thomson bound

The question comes from the Yang–Mills program of this repository ([ym](../../ym/)): whether one block-spin step at weak coupling contracts the Green–Kubo variance by a factor $\theta(\beta)<4$, as asymptotic freedom requires, and what the sign of the one-loop coefficient in $\theta(\beta)=4+c_1/\beta+\dots$ is.

**Result.** Let $\lambda_1,\dots,\lambda_N>0$, let $Q$ be a symmetric $N\times N$ matrix, $T$ a symmetric 3-tensor and $w_0\in\mathbb R^N$. Write
$$
\mathcal E_1(M)=\sum_{a,b}\frac{M_{ab}^2}{\lambda_b},\qquad
M^{\rm S}_{ab}=\frac{Q_{ab}}{\lambda_a+\lambda_b},\qquad
c_{\rm tot}(T)=\sum_{a,b}\frac{w_{0,a}}{\lambda_a}\,\frac{T_{abb}}{\lambda_b}.
$$

1. If $\lambda_aM_{ab}+\lambda_bM_{ba}=Q_{ab}$ for all $a,b$, then
$$
\mathcal E_1(M)=\mathcal E_1(M^{\rm S})+\sum_{a,b}\frac{(M_{ab}-M^{\rm S}_{ab})^2}{\lambda_b},
$$
so $M^{\rm S}$ is the unique minimizer. For $M^{\rm n}_{ab}=Q_{ab}/(2\lambda_a)$ the excess is $\sum_{a,b}Q_{ab}^2(\lambda_a-\lambda_b)^2/\big(4\lambda_a^2\lambda_b(\lambda_a+\lambda_b)^2\big)$.
2. If $G_{abc}=G_{acb}$ and $\lambda_aG_{abc}+\lambda_bG_{bca}+\lambda_cG_{cab}=T_{abc}$, then the cross term $c_{\rm cross}(G)=\sum_{a,b}w_{0,a}G_{abb}/\lambda_b$ and the divergence term $c_{\rm div}(G)=2\sum_{a,b}(w_{0,a}/\lambda_a)G_{bab}$ satisfy
$$
c_{\rm cross}(G)+c_{\rm div}(G)=c_{\rm tot}(T),
$$
independently of $G$.
3. Let $\theta=\big(\sqrt{E_W}+\sqrt{E_r/\gamma}\big)^2$. If $E_W\le 4-c_{\rm neg}/\beta+C_2/\beta^2$, $E_r\le C_r/\beta^2$ and $\gamma\ge\gamma_0\beta$ with $c_{\rm neg},\gamma_0>0$, then there is an explicit $\beta_*$ such that for $\beta\ge\beta_*$
$$
\theta\le 4-\frac{c_{\rm neg}}{2\beta}<4 .
$$
4. If the hypotheses of item 3 hold at every step of a coupling trajectory, together with the step recursion, anchor, tuning and mass hypotheses of the repository's continuum bridge theorems, then the continuum Osterwalder–Schrader system has a positive spectral gap. These hypotheses are assumed, not proved.
5. For a function $f$ on the coarse momentum grid $(\mathbb Z/L_c)^4$, if the average over the slice $k_0=0$ is at least $s_0$ and every other slice average is at least $c_{\rm bulk}>0$, then the full average is at least $s_0/L_c+(1-1/L_c)\,c_{\rm bulk}$. It is positive for $L_c>1+|s_0|/c_{\rm bulk}$. If moreover $\theta(\beta)\ge 4+c/\beta-C_{\rm rem}\beta^{-3/2}$ with $c>0$, then $\theta(\beta)>4$ for $\beta>(C_{\rm rem}/c)^2$.

Nothing here identifies $\lambda,Q,T,w_0$ with a specific lattice model, and no step proves the one-loop hypothesis of item 3 for SU(2).

## Proof

**Step 1. Quadratic flux.** $M^{\rm S}$ is symmetric and cancels $Q$; so does $M^{\rm n}$. For a cancelling $M$, the difference $D=M-M^{\rm S}$ satisfies $\lambda_aD_{ab}+\lambda_bD_{ba}=0$, and the cross term $2\sum_{a,b}M^{\rm S}_{ab}D_{ab}/\lambda_b$ vanishes after symmetrizing in $a,b$. This gives the Pythagorean identity and the closed form of the excess. If $Q_{aa}=0$, for example when $Q$ vanishes between equal colours, the diagonal of $M^{\rm S}$ vanishes. (`sylvester_symm`, `sylvester_cancels_quadratic`, `naive_cancels_quadratic`, `sylvester_gradient_energy_optimal`, `naive_minus_sylvester_energy_exact`, `sylvester_trace_zero_of_diag_zero`, `sylvester_trace_zero_of_color_offdiag`)

**Step 2. Cubic flux.** The gradient flux $T_{abc}/(\lambda_a+\lambda_b+\lambda_c)$ and the Euler flux $T_{abc}/(3\lambda_a)$ both satisfy the cubic cancellation, and any cancelling $G$ annihilates the cubic potential: $\sum_a\lambda_au_a\,\tfrac12\sum_{b,c}G_{abc}u_bu_c=\tfrac16\sum T_{abc}u_au_bu_c$. Setting $c=b$ in the cancellation and using the symmetry of $G$ gives, term by term, $w_{0,a}G_{abb}/\lambda_b+2(w_{0,a}/\lambda_a)G_{bab}=(w_{0,a}/\lambda_a)(T_{abb}/\lambda_b)$. Summing proves item 2. For the Euler flux the split is $\tfrac13+\tfrac23$; for the gradient flux it is $\lambda_a/(\lambda_a+2\lambda_b)+2\lambda_b/(\lambda_a+2\lambda_b)$. Adding Step 1 shows that the total one-loop shift is minimized exactly at $M^{\rm S}$. (`grad_cubic_annihilation`, `euler_cubic_annihilation`, `cubic_annihilation_poly`, `universal_w2_invariance`, `w2_grad_eq_euler`, `w2_euler_split_ratios`, `w2_grad_split_ratios`, `dual_thomson_1loop_min_energy_shift`)

**Step 3. Order $\beta^{-3/2}$.** Expanding the square and using $\gamma\ge\gamma_0\beta$ gives
$$
\theta\le 4+\frac{c_1}{\beta}+\frac{K}{\beta^{3/2}},\qquad K=C_2+2\sqrt{4+\max(c_1,0)+C_2}\,\sqrt{C_r/\gamma_0}+C_r/\gamma_0 .
$$
Combined with the Hilbert-space dual Thomson bound $\langle u,g\rangle\le\theta\,\|\xi\|^2$ (`dual_thomson_greenkubo_bound`), this bounds the Green–Kubo variance. With $c_1=-c_{\rm neg}$ and $\beta_*=\max\big(1,(2K/c_{\rm neg})^2\big)$, the remainder is at most half the one-loop term, which gives item 3 and also $\theta\le4(\beta-\Delta\beta)/\beta$ whenever $4\Delta\beta\le c_{\rm neg}/2$. (`dual_thomson_order2_asymptotic_bound`, `dual_thomson_order2_hilbert_bound`, `dual_thomson_2loop_strictly_lt_four`)

**Step 4. Conditional bridge.** The bound $\theta\le4(\beta_{j+1}/\beta_j)$ from Step 3 turns the step recursion $C_j\le1/\gamma_j+\theta_jC_{j+1}$ into the hypothesis of the one-loop bridge `quantum_greenkubo_subexp_continuum_gap`, and with a two-loop coupling step into that of `quantum_gk_two_loop_continuum_gap`. Their conclusion is a positive continuum gap. (`dual_thomson_2loop_continuum_gap`, `dual_thomson_2loop_main_continuum_gap`)

**Step 5. Abelian case.** If $Q=0$ and $T=0$, as for U(1), then $M^{\rm S}=0$, $\mathcal E_1(M^{\rm S})=0$ and $c_{\rm cross}+c_{\rm div}=0$, so the one-loop shift vanishes. (`u1_1loop_shift_eq_zero`)

**Step 6. Slices of the momentum grid.** The grid average is the average of the $L_c$ slice averages. One slice is at least $s_0$ and the other $L_c-1$ are at least $c_{\rm bulk}$, which gives the lower bound $c_{\rm bulk}+(s_0-c_{\rm bulk})/L_c$. It equals $s_0$ at $L_c=1$, $(s_0+c_{\rm bulk})/2$ at $L_c=2$, and tends to $c_{\rm bulk}$. A positive coefficient $c$ beats the remainder $C_{\rm rem}\beta^{-3/2}$ once $\sqrt\beta>C_{\rm rem}/c$. Both bounds are uniform in $L_c\ge2+2|s_0|/c_{\rm bulk}$ for $\beta>(2C_{\rm rem}/c_{\rm bulk})^2$. The three cases $c_1<0$, $c_1=0$, $c_1>0$ are collected in one statement. $\qquad\blacksquare$ (`bzAvg_eq_avg_sliceAvg`, `brillouin_slice_sign_flip_obstruction`, `positive_c1loop_no_go_below_four`, `flat_polyakov_p0_thermodynamic_obstruction`, `dual_thomson_1loop_dichotomy`)

## Numerical values of the one-loop coefficient

The C programs compute $c_1$ in floating point on the flat SU(2) background at coarse momentum $p=0$, with a fixed trial flux that is not the optimal one. [one_loop_l6.c](c/one_loop_l6.c) sums over all 81 coarse blocks at $L=6$. [transverse_l4.c](c/transverse_l4.c) compares $p=0$ with the transverse mode $p=(0,\pi,0,0)$ at $L=4$. Both include the shared code [dual_thomson.c](../../ym/experiments/dual_thomson.c). The values reported for the trial flux are:

| $L$ | $L_c$ | $c_1$ for the trial flux |
|---:|---:|---:|
| 2 | 1 | $-47.75$ |
| 4 | 2 | $-0.854$ |
| 6 | 3 | $+1.539$ |

The sign change matches Step 6: the slice $k_0=0$ is negative but has weight $1/L_c$. It is a property of the trial flux. For the optimal flux on the same background the coefficient stays negative: $-4.24$, $-2.32$, $-2.12$ at $L=4,6,8$ and $-2.08$ in large volume, below the value $-1.03$ that asymptotic freedom needs ([data](../../ym/data/hodge-one-loop.txt), [script](../../ym/experiments/hodge_one_loop.py)). These are floating-point computations, not certificates, and say nothing about rough backgrounds or nonzero coarse momenta.

## Lean

| File | Content |
|---|---|
| [DualThomsonOneLoop.lean](lean/DualThomsonOneLoop.lean) | Quadratic and cubic flux identities, the order $\beta^{-3/2}$ bound, the conditional continuum bridges and the slice averaging bounds |
