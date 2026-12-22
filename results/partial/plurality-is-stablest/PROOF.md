# Plurality is stablest for three candidates: radial estimates

The Plurality is Stablest conjecture, in its Gaussian form, says that for $q\ge3$ and $\rho\in(0,1)$ the partition of $(\mathbb R^n,\gamma_n)$ into $q$ sets of measure $1/q$ that maximizes the noise stability
$$
\operatorname{Stab}_\rho(A)=\sum_{i=1}^q\langle\mathbf 1_{A_i},U_\rho\mathbf 1_{A_i}\rangle_{\gamma_n}
$$
is the standard simplex partition into $q$ congruent cones; by the invariance principle of Mossel, O'Donnell and Oleszkiewicz this gives the discrete statement. The case $q=2$ is Borell's theorem. For unequal measures the analogue fails (Heilman, Mossel and Neeman, arXiv:1403.0885), the limit $\rho\to1$ is the theorem of Milman and Neeman, and maximizers for $q=3$ reduce to the plane (Heilman and Tarter, arXiv:2011.05583). Heilman proved the balanced case $q=3$ for small $\rho>0$ (arXiv:2306.03312 and later work).

Notation. On $(0,\infty)$ let $\mu$ be the Rayleigh measure $re^{-r^2/2}dr$, and for $\rho\in(0,1)$ put
$$
W_\rho(r,s)=\frac{e^{-\rho^2(r^2+s^2)/(2(1-\rho^2))}}{1-\rho^2},\qquad z=\frac{\rho rs}{1-\rho^2},
$$
$$
A(z)=I_0(z)+\sum_{n\ge1}a_nI_n(z),\qquad D_3(z)=\sum_{n\ge1}d_nI_n(z),
$$
with Bessel functions $I_n$, $a_n=\big(32[n\text{ odd}]-27[3\nmid n]\big)/(2\pi^2n^2)$ and $d_n=\big(27[3\nmid n]-16[n\text{ odd}]\big)/(4\pi^2n^2)$. Let $K_\rho(r,s)=W_\rho(r,s)A(z)$ and $V_\rho(r)=2\int W_\rho(r,s)D_3(z)\,d\mu(s)$. For $u,v$ in the simplex $\Delta_3$ let $\Phi_z(u,v)=\sum_i\psi_z(u_i,v_i)$ with $\psi_z(a,b)=\int_{-a/2}^{a/2}\int_{-b/2}^{b/2}e^{z\cos2\pi(x-y)}dx\,dy$, and $m_0=(\frac13,\frac13,\frac13)$.

**Proved.**

1. Radial inequality for $0<\rho\le9/20$. For every measurable $g$ on $(0,\infty)$ with $\int g\,d\mu=0$ and $\int V_\rho g^2\,d\mu<\infty$,
$$
\iint K_\rho(r,s)\,g(r)g(s)\,d\mu(r)\,d\mu(s)\le\int V_\rho(r)\,g(r)^2\,d\mu(r),
$$
and hence the same for the sum over three such profiles $g_1,g_2,g_3$.
2. Radial inequality for $-1<\rho<0$. For every measurable $L\colon(0,\infty)\to\Delta_3$, balanced or not,
$$
0\le\iint W_{-\rho}(r,s)\Big(\Phi_z\big(L(r),L(s)\big)-\Phi_z(m_0,m_0)\Big)\,d\mu(r)\,d\mu(s),\qquad z=\frac{\rho rs}{1-\rho^2}.
$$
3. The von Mises majorant on the simplex: for $z\ge0$, $|\varphi|\le1$ and $u,v\in\Delta_3$, $\Phi_z(u,v)-\Phi_z(m_0,m_0)$ is bounded by an explicit quadratic expression in $u-m_0$, $v-m_0$ with coefficients $A(z)-2D_3(z)$, $D_3(z)$ and $\varphi\,\delta(z)$.
4. Ground-state identity. For a symmetric kernel $W\ge0$ with a positive function $h$ and $\kappa h=\int W(\cdot,y)h(y)\,dy$,
$$
\iint W f(x)f(y)-\int\kappa f^2=-\frac12\iint W(x,y)h(x)h(y)\Big(\frac{f(x)}{h(x)}-\frac{f(y)}{h(y)}\Big)^2\le0 .
$$
It gives negativity of all higher modes of the simplex Jacobi operator for every $q\ge3$ and $\rho\in(0,1)$, and of the rotational mode for $q=3$ with $h(r)=r$.
5. Abstract no-go lemmas. A supermartingale majorant of the stability that equals a martingale on a cone and is strictly larger on a set of positive measure cannot be sharp at the center. For the profile used to test circular symmetrization, an explicit excess integral is at most $\pi^2/12<1<\pi^2/9$.

**Open.**

* The conjecture for $q=3$ at any $\rho\in(0,1)$ is not derived in Lean. Items 1–3 are radial statements; turning them into the Gaussian statement needs the reduction to the plane (Heilman–Tarter), a circular rearrangement inequality (Baernstein–Taylor), a lift from radial profiles to partitions, and the passage from the quadratic inequality of item 1 to the stability inequality. These steps are not formalized; the files in [Draft](Draft/) are incomplete attempts at the rearrangement and the planar bridge and do not compile.
* $\rho\in(9/20,1)$ for $q=3$: the quadrature computations below reach $0.738$ but are not proofs.
* $q\ge4$.

## Proof

**Step 1. Bounds for the potential.** $I_{n+1}\le I_n$ on $[0,\infty)$. Expectations of the Rice distribution give a closed form lower bound $V_\rho(r)\ge V_{\mathrm{lo}}\big(\rho r/\sqrt{1-\rho^2}\big)$, and $1/V_{\mathrm{lo}}$ is bounded by a $25$-piece rational and exponential envelope. (`besselI_antitone`, `D3_vm_ge`, `A_vm_taylor_rem_le`, `rice_f2`, `rice_f1_eq`, `rice_f1_ge`, `V0_ge_Vlo`, `inv_Vlo_le_env`)

**Step 2. A Hilbert–Schmidt bound.** Weight $\mu$ by the envelope of Step 1 to get $\bar\mu$. There is $f$ with $\iint\big(K_\rho(r,s)-f(r)-f(s)\big)^2d\bar\mu\,d\bar\mu<1$. For $\rho\le3/20$ this follows from a Bessel tail bound and Gaussian moments. For $3/20\le\rho\le9/20$ the interval is cut into $21$ pieces; on each, the Bessel expansion truncated at mode $20$ is bounded by exact integer interval arithmetic at scale $10^{12}$, checked by `decide`, with a tail bound and a Lipschitz bound in $\rho$. (`analytic_hs_lt_one_continuum`)

**Step 3. Contraction.** If the balanced normalized kernel has Hilbert–Schmidt norm at most $1$, the quadratic form of $K$ is dominated by that of $V$ on mean-zero profiles; the constant and rank-one terms vanish by balance. This proves item 1. (`hilbert_schmidt_contraction`, `schur_hilbert_schmidt_contraction`, `plurality_q3_radial_quadratic_nonpos_continuum`, `plurality_q3_three_part_quadratic_nonpos_continuum`)

**Step 4. The simplex kernel.** The Jacobi–Anger expansion writes $\psi_z$ through Bessel functions, and a mirrored layer-cake formula writes $\Phi_z$ as an integral of step kernels with nonnegative weight. Pointwise inequalities for step kernels on $\Delta_3$ then give the majorant of item 3. (`lemma_A_full`, `lemma_B_mirror_zero_gauge`, `mirror_layer_cake_weight_nonneg`, `mirror_layer_cake_integral_nonneg`, `exp_mul_cos_eq_tsum_besselI`, `mirror_layer_cake_collapse`, `pos_von_mises_simplex_majorant`)

**Step 5. Negative correlation.** For $\rho<0$ the same layer-cake formula with the mirrored kernel and a positive semidefinite power-series minorant gives item 2, without a balance condition. (`neg_lemma_I1`, `neg_lemma_I2`, `neg_von_mises_simplex_minorant`, `plurality_q3_neg_rho_radial_all`)

**Step 6. Transport gauges.** An antisymmetric two-point function $\varphi$ moves weight in the potential without changing its integral, and a symmetric one in $[0,1]$ couples opposite-sign modes; both turn a pointwise majorant into a quadratic form inequality. These identities are the input for the quadrature extension below. (`antisym_kernel_integral_zero`, `antisym_transport_conservation`, `riesz_majorant_to_quadratic_form`, `symmetric_and_skew_gauge_to_quadratic_form`, `ym_nonlocal_strain_rebalancing`)

**Step 7. Identities and no-go lemmas.** The ground-state identity is a symmetrization of the double integral. The no-go lemma compares integrals of the martingale and the majorant. $\qquad\blacksquare$ (`doob_ground_state_dirichlet_eq`, `doob_ground_state_dirichlet_nonpos`, `jacobi_orthogonal_mode_nonpos`, `jacobi_q3_rotational_nonpos`, `bellman_simplex_nogo`, `no_sharp_bellman_supermartingale`, `riesz_relaxation_nogo_perimeter`)

## Experiments

The script [certify_q3.py](experiments/certify_q3.py) evaluates the Hilbert–Schmidt and rank-one Schur bounds of Step 3 by quadrature with transport gauges as in Step 6. With an antisymmetric gauge $\varphi(r,s)=0.98\tanh\big(15(w(r)-w(s))\big)$ the bounds stay below $1$ up to $\rho=0.72$; with a symmetric and antisymmetric gauge up to $\rho=0.738$, converged in the discretization size. As $\rho\to0$ the norm without gauge tends to $\frac5{11}(1-\frac2\pi)\approx0.165$. These are floating-point computations, not proofs.

The other scripts test what fails:

| File | Content |
|---|---|
| [coupled_arcs.py](experiments/coupled_arcs.py) | On the circle, partitions splitting one set into two arcs beat every pair of rotated or reflected three-arc partitions, so a coupled three-arc rearrangement inequality is false |
| [global_2d.py](experiments/global_2d.py) | The same in the plane: two-arc splits on shells beat optimally rotated three-arc partitions at $\rho=0.5$ and $0.8$ |
| [rc_theorem.py](experiments/rc_theorem.py), [rc_stress.py](experiments/rc_stress.py) | A finite-$\rho$ second-variation formula with a remainder $R(c)$ that reduces to Milman–Neeman as $\rho\to1$; searches for cones where the remainder is negative |
| [critical_q.py](experiments/critical_q.py) | The full second-variation form on random cones with volume-preserving variations |
| [mbo_newton.py](experiments/mbo_newton.py), [mbo_q4.py](experiments/mbo_q4.py) | Threshold dynamics with balanced projection for $q=4$ |
| [unequal_weights.py](experiments/unequal_weights.py) | Monte Carlo search over polynomial partitions for $q=4,5,6$ at $\rho\in\{0.3,0.5,0.7,0.85,0.95\}$; no partition beat the simplex |
| [squashed_nonradial.py](experiments/squashed_nonradial.py), [verify_theorems.py](experiments/verify_theorems.py) | High-precision checks of squashed simplices for $q=4,5$, and side checks of radial trace bounds |

Since maximizers for unequal measures are curved (Heilman–Mossel–Neeman), a second-variation test that ignores the measure constraint cannot certify the balanced case for any $\rho\in(0,1)$.

## Lean

| File | Content |
|---|---|
| [PluralityStablest.lean](lean/PluralityStablest.lean) | The library root |
| [SimplexKernel.lean](lean/PluralityStablest/SimplexKernel.lean) | Step kernels on the simplex and the mirrored layer-cake weight |
| [TransportGauge.lean](lean/PluralityStablest/TransportGauge.lean) | Transport gauges and Hilbert–Schmidt contraction |
| [BesselPotential.lean](lean/PluralityStablest/BesselPotential.lean) | Bessel and Rice bounds for the potential |
| [AnalyticHSCert.lean](lean/PluralityStablest/AnalyticHSCert.lean) | The Hilbert–Schmidt bound and the radial inequality for $0<\rho\le9/20$ |
| [BellmanNogo.lean](lean/PluralityStablest/BellmanNogo.lean) | Ground-state identity, Jacobi modes, no-go lemmas |
| [FourierLayerCake.lean](lean/PluralityStablest/FourierLayerCake.lean) | Jacobi–Anger expansion and the von Mises majorant, not imported by the root |
| [NegativeRho.lean](lean/PluralityStablest/NegativeRho.lean) | The radial inequality for $-1<\rho<0$, not imported by the root |
| [Audit.lean](lean/PluralityStablest/Audit.lean) | Axiom reports for the root library |
| [CircularRiesz.lean](Draft/CircularRiesz.lean) | Incomplete draft of the circular rearrangement inequality |
| [Gaussian2DBridge.lean](Draft/Gaussian2DBridge.lean) | Incomplete draft of the planar bridge |
