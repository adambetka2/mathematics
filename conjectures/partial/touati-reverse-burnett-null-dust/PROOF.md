# Oscillatory constraint repair for null dust data

[Touati, The reverse Burnett conjecture for null dusts, v2](https://arxiv.org/abs/2402.17530v2) proves that finitely many null dusts are weak limits of vacuum spacetimes. [Proposition 3.1 and Appendix B](https://arxiv.org/pdf/2402.17530v2#page=55) construct exact vacuum constraint data
```math
R(g)-|k|_g^2+(\mathop{\mathrm{tr}}\nolimits_gk)^2=0,\qquad \mathop{\mathrm{div}}\nolimits_gk-d\mathop{\mathrm{tr}}\nolimits_gk=0
```
with a prescribed oscillatory expansion. After the conformal substitution (B.1) the principal parts are $8\Delta_\gamma\phi$ and $(\Delta_\gamma+\mathrm{Ric}_\gamma)X$.

This folder proves the oscillatory parametrix and a flat model of the repair on the unit ball $B\subset\mathbb R^3$. Proposition 3.1 itself and the spacetime theorem are not proved.

Throughout, $L=\sum A^{ij}\partial_i\partial_j+\sum B^i\partial_i$ has smooth coefficients on $\mathbb R^3$, the phase energy of $v$ is $`E(v)=\sum A^{ij}\partial_iv\,\partial_jv`$, and $0<\lambda\le1$. Constants may depend on phases, amplitudes, polarizations, coefficients and the number of modes, but not on $\lambda$.

**Result 1 (parametrix).** For finitely many forcings $q_j\cos\theta_j$, $\theta_j=v_j/\lambda+\delta_j$, with smooth $v_j$, $q_j$ and $E(v_j)\ne0$ everywhere, there are smooth $a_j,b_j$ and a continuous $C$ with
```math
\Big|L\Big(\sum_j\lambda^2a_j\cos\theta_j+\lambda^3b_j\sin\theta_j\Big)-\sum_jq_j\cos\theta_j\Big|\le\lambda^2C(x).
```

**Result 2 (four channels).** Let $u_a$ be smooth phases such that $u_a$ and $u_a\pm u_b$ ($a\ne b$) have nonzero energy. Result 1 applies to the fundamental sine, the double frequency cosine and the sum and difference cosines of (B.11)–(B.12), in the scalar channel with factor $1/8$ and in the three vector channels with the sign of (B.49) and (B.52). The extra vector source of (B.63) has leading amplitude $PY$ as in (B.64).

**Result 3 (flat repair).** The four residuals define data $d\in L^2(B)\times L^2(B;\mathbb R^3)$ with $`\|d\|\le C\lambda^2`$. The flat linearized solver gives a patch $z\in H^2_0(B)\times H^1_0(B)$ with $`\|z\|\le C\lambda^2`$ that solves the weak flat linearized Hamiltonian and momentum equations with data $d$ almost everywhere on $1/2<|x|<1$, and on all of $\mathbb R^3$ after zero extension if the ten Killing initial data moments of $d$ vanish.

**Result 4 (null dust source).** Let $`h_\lambda=\lambda\sum_a A_a\,e_a\cos(u_a/\lambda)`$ and $`K_\lambda=\sum_a\tfrac12A_a|\nabla u_a|\,e_a\sin(u_a/\lambda)`$ with smooth symmetric traceless transverse unit polarizations $e_a$, $A_a^2=8f_a$, $f_a\ge0$ and $|\nabla u_a|>0$. The flat linearized constraints of $(h_\lambda,K_\lambda)$ have no term of order $\lambda^{-1}$. With the leading quadratic terms, the energy density $2\sum_af_a|\nabla u_a|^2$ and momentum density $2\sum_af_a|\nabla u_a|\partial_iu_a$ cancel exactly, leaving only oscillating terms in the four channels of Result 2. So Results 1 to 3 apply to this source.

**Result 5 (Killing data).** There are ten explicit polynomial perturbations whose flat linearized constraint images are the four affine lapses and six Killing shifts, with a positive diagonal Gram matrix on $B$. Subtracting the matching combination from $d$ kills all ten moments with a bounded change, so the balanced patch solves the weak equation on all of $\mathbb R^3$, and the balanced patch plus the polynomial counter-perturbation solves the flat linearized equations with the original data almost everywhere on $B$, all with bounds $O(\lambda^2)$.

**Result 6 (oscillating metric and a nonlinear step).** The metric $\gamma_\lambda=I+\lambda h_\lambda$ is symmetric, satisfies $\gamma_\lambda\ge\tfrac12I$ on $\bar B$ for small $\lambda$, and $`|(\gamma_\lambda^{-1}-I)_{ij}|\le\lambda M`$. The traceless transverse conditions cancel the order-one Christoffel drift $`\sum_k\partial_k(\lambda h_{ki})-\tfrac12\partial_i\mathop{\mathrm{tr}}(\lambda h)`$, leaving $O(\lambda)$. The resulting perturbation operator $\delta L_\lambda\colon H^2_0\times H^1_0\to L^2$ has norm $O(\lambda)$. For any map $Q\colon H^2_0\times H^1_0\to L^2$ with $Q(0)=0$ and $`\|Q(x)-Q(y)\|\le A(\|x\|+\|y\|)\|x-y\|`$, for small $\lambda$ there is a patch $z$ with $`\|z\|\le C\lambda^2`$ such that $\mathcal L_0z+\delta L_\lambda z+Q(z)$, plus the flat linearized image of a Killing counter-perturbation, equals $d$ almost everywhere on $B$; here $\mathcal L_0$ is the weak flat linearized constraint operator. Separately, the conformal remainder $(1+u)^{-7}-1+7u$ for $|u|\le\tfrac12$ and $(\mathop{\mathrm{tr}}k)^2-|k|^2$ are locally quadratic Lipschitz in the supremum norm, and give a contraction in $C(\bar B)$ for any bounded linear right inverse and data $O(\lambda^2)$.

## Proof

**Step 1. Exact expansion.** For $\theta=v/\lambda+\delta$ and $`T_va=a\,Lv+\sum A^{ij}(\partial_iv\,\partial_ja+\partial_jv\,\partial_ia)`$,
```math
L(\lambda^2a\cos\theta+\lambda^3b\sin\theta)=-E\,a\cos\theta-\lambda(T_va+E\,b)\sin\theta+\lambda^2\big[(La+T_vb)\cos\theta+\lambda\,Lb\sin\theta\big].
```
The derivatives are the coordinate derivatives of the [free tori result](../de-leo-gromov-22-free-tori/lean/FreeTori/Pull.lean). (`expansion`)

**Step 2. Choosing amplitudes.** Take $a=-q/E$ and $b=-T_va/E$. The first two terms then cancel the forcing, and the bracket is bounded by a continuous function. This proves Result 1. (`repair`)

**Step 3. Channels.** The sum and difference phases have nonzero energy by assumption, and $E(2u)=4E(u)$. The scalar and vector channels are normalized and Result 1 is applied to each. (`double_energy`, `finite_beams`, `reactive`) This proves Result 2.

**Step 4. Flat solver.** The residuals are continuous and bounded by $C\lambda^2$ on $B$, hence in $L^2(B)$. (`defect_bound`, `data_bound`) The [flat solver](../../../frameworks/constraints/lean/Gromov/Physics/Einstein/FlatCorrection/Solver.lean) inverts the weak flat linearized constraints up to a projection onto the ten Killing modes, which are supported in the closed half-ball. (`projected_core`, `on_shell`, `balanced`, `patch_beams`) This proves Result 3.

**Step 5. The wave ansatz.** Tracelessness and transversality remove the terms of order $\lambda^{-1}$ in the linearized Hamiltonian and momentum. (`linHam_wave_expansion`, `linMom_wave_expansion`) The quadratic terms average to $-\tfrac18-\tfrac18=-\tfrac14$ of $A_a^2|\nabla u_a|^2$, which cancels the dust densities; the remaining products are cosines and sines in the four channels. (`hamiltonian_null_dust_cancellation`, `momentum_null_dust_cancellation`, `null_dust_parametrix_and_patch`) This proves Result 4.

**Step 6. Killing moments.** A linear correction by ten fields with invertible pairing matrix kills the ten moments. (`eliminate_kid_general`) Explicit dual bumps in $B_{1/2}$ give the identity matrix. (`momentMatrix_dualBumpData`, `eliminate_kid_dualBumps`) Explicit polynomial metric and extrinsic perturbations have flat linearized images equal to the affine lapses and Killing shifts, and their Gram matrix on $B$ is diagonal and positive by odd symmetry of the ball. (`integral_unitBall_odd`, `kidGram_diagonal_pos`, `linHamiltonian_kidMetricH`, `linMomentum_kidExtK`, `geometric_kid_elimination`, `global_patch_beams_no_kid`, `global_null_dust_no_kid`) This proves Result 5.

**Step 7. Nonlinear step.** Positive definiteness and the inverse bound follow from a Frobenius estimate of $\lambda h_\lambda$ and a Neumann series. (`posDef_add_pert`, `inv_pert_frob_le`, `oscMetric_posDef_and_inv_bound`) Differentiating $h_\lambda$ produces a factor $\lambda^{-1}$ only in the direction $\nabla u_a$, which transversality kills. (`oscMetric_tt_drift_bound`) The perturbation operator is bounded entry by entry. (`metricLinPert_opNorm_le`, `driftLinPert_opNorm_le`, `oscMetric_operator_pert_bound`) The map $z\mapsto S_0(d-\delta L_\lambda z-Q(z))$ is a contraction on a ball of radius $C\lambda^2$ by the [half-contraction theorem](../../../frameworks/constraints/lean/Gromov/Physics/Einstein/SharpCost/Nonlinear.lean). (`nonlinear`, `coupled_osc_nonlinear_repair`, `coupled_null_dust_global_repair`) The pointwise nonlinearities are handled by direct estimates. $\qquad\blacksquare$ (`conformalRem_lipschitz`, `extrinsicQuad_lipschitz`, `einsteinNLMap_lipschitz`, `conformal_extrinsic_contraction`)

## What remains

The nonlinear step of Result 6 takes the quadratic Lipschitz bound for $Q$ as a hypothesis; that the actual Einstein constraint nonlinearity satisfies it from $H^2_0\times H^1_0$ to $L^2$ is not proved. The curved-background conformal operators with the weighted Sobolev estimates (B.51), (B.54) and (B.65), Proposition 3.1 in full, and the hyperbolic evolution are also open here.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/NullDust/Statement.lean) | The operator, phase energy, modes and the parametrix statement |
| [Calculus.lean](lean/NullDust/Calculus.lean) | Derivatives of oscillating products |
| [Expansion.lean](lean/NullDust/Expansion.lean) | The exact expansion |
| [Proof.lean](lean/NullDust/Proof.lean) | Result 1 |
| [Beams.lean](lean/NullDust/Beams.lean) | The four channels |
| [Defect.lean](lean/NullDust/Defect.lean) | Residuals in $L^2(B)$ |
| [Flat.lean](lean/NullDust/Flat.lean) | Flat repair and the abstract nonlinear step |
| [NullDustSource.lean](lean/NullDust/NullDustSource.lean) | The wave ansatz and the dust cancellation |
| [KidElimination.lean](lean/NullDust/KidElimination.lean) | Killing initial data moments |
| [CoupledNonlinear.lean](lean/NullDust/CoupledNonlinear.lean) | Oscillating metric, perturbation operator and contractions |
| [Audit.lean](lean/NullDust/Audit.lean) | Checks of the statement, with axiom reports |
