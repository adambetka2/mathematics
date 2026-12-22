# Killing initial data are nongeneric in three dimensions

[Beig, Chruściel and Schoen](https://arxiv.org/abs/gr-qc/0403042) show that vacuum initial data generically admit no Killing initial data (KIDs), reducing the question in [§5](https://arxiv.org/pdf/gr-qc/0403042#page=14) to a finite-order condition at one point; that finite-order step is checked here in dimension three.

Work at one point of a Riemannian $3$-manifold in orthonormal coordinates. A datum is
```math
z=(\mathrm{Ric},\,K,\,\nabla\mathrm{Ric},\,\nabla K,\,\nabla^2K),
```
with derivative indices first. It is a vacuum datum for the cosmological constant $\Lambda$ if it has the symmetries of these tensors, satisfies the contracted Bianchi identity $2\nabla^j\mathrm{Ric}_{ja}=\nabla_a R$, the Ricci identity for the antisymmetric part of $\nabla^2K$, and the vacuum constraints
```math
R+(\mathop{\mathrm{tr}}K)^2-|K|^2=2\Lambda,\qquad \nabla^jK_{ij}-\nabla_i\mathop{\mathrm{tr}}K=0
```
together with their first derivatives (`Vacuum`). A KID state is $w=(N,X_0,X_1,X_2,\partial_0N,\partial_1N,\partial_2N,\omega_{01},\omega_{02},\omega_{12})\in\mathbb R^{10}$, where $\omega$ is the skew part of $\nabla X$. The integrability conditions (5.6) and (5.7) of the paper, with (5.3) and (5.4) substituted, are linear equations $\mathrm{lie}(z,w)=0$ and $\mathrm{curl}(z,w)=0$ (`lie`, `curl`, `Compatible`).

**Theorem.** For every $\Lambda\in\mathbb R$ there is an open set $D$ of data such that

1. for $z\in D$ the only $w$ with $\mathrm{lie}(z,w)=0$ and $\mathrm{curl}(z,w)=0$ is $w=0$;
2. every vacuum datum lies in the closure of the vacuum data in $D$. (`generic`)

For smooth data on an open set $O\ni0\subset\mathbb R^3$ with $g(0)=\delta$ and $\partial g(0)=0$:

3. if the constraints hold at $0$ to first order, the jet of $(g,K)$ at $0$ is a vacuum datum, and every smooth KID $(N,X)$ on $O$ gives a compatible state (`extract_vacuum_jet`, `smooth_kid_implies_jet_kid`);
4. if $O$ is preconnected and the jet lies in $D$, every smooth KID on $O$ vanishes; the same holds, on any preconnected open set containing $0$, for every smooth datum normal at $0$ whose derivatives at $0$ (of $g$ to order three, of $K$ to order two) are close enough to those of $(g,K)$ (`smooth_no_kid_of_score_ne_zero`, `smooth_vacuum_perturbation_no_kid`);
5. for every $\Lambda$ there is a smooth metric on $\mathbb R^3$ and a smooth symmetric $K$, satisfying the constraints at $0$ to first order, with no nonzero KID on any preconnected open neighbourhood of $0$ (`exists_smooth_no_kid_data`);
6. for $\Lambda=0$, the flat metric with an explicit second fundamental form $K_t$, $t\ne0$, is an exact vacuum solution on the half-space $x_0>-1$, and it and all smooth data close to it at $0$ in the above sense have no nonzero KID (`vacK3_no_smooth_kid`).

The density in item 2 is density in the finite-dimensional space of vacuum jets. Density among smooth solutions of the constraints, which needs a perturbation theorem for the constraint equations, is not proved here.

## Proof

**Step 1. A determinant.** Ten of the equations, namely $`\mathrm{lie}_{00},\mathrm{lie}_{11},\mathrm{curl}_{120},\mathrm{curl}_{012},\mathrm{lie}_{01},\mathrm{lie}_{02},\mathrm{lie}_{12},\mathrm{curl}_{011},\mathrm{curl}_{122},\mathrm{curl}_{200}`$, are linear in $w$ and form a $10\times10$ matrix $M(z)$ (`stack`, `action`). Put $\mathrm{score}(z)=\det M(z)$. If $\mathrm{score}(z)\ne0$, every compatible state is zero (`score_iff`, `excludes`). Each entry of $M$ is a polynomial in $z$, so $\mathrm{score}$ is real analytic (`smooth_score`). Take $`D=\{\mathrm{score}\ne0\}`$; it is open.

**Step 2. A seed.** Let $K=0$ and $\mathrm{Ric}=\tfrac{2\Lambda}{3}\delta$. Put $\nabla_1K_{02}=\nabla_1K_{20}=1$, $\nabla_2K_{01}=\nabla_2K_{10}=3$ and all other entries of $\nabla K$ zero; put $\nabla^2_{22}K_{01}=\nabla^2_{22}K_{10}=1$ and all other entries zero; take $\nabla\mathrm{Ric}$ to be three fixed trace-free and divergence-free symmetric matrices (`seedV`). This is a vacuum datum for every $\Lambda$ (`seed_vacuum`). At the seed the ten equations read
```math
(X_0,\;-X_0+X_1,\;-X_2,\;-N,\;-X_1-N-5\partial_2N,\;\partial_1N,\;X_0-X_2+4\partial_0N,\;-4\omega_{12},\;\omega_{02},\;5\omega_{01}),
```
which vanish only for $w=0$ (`seed_test`, `seed_inj`). So $\mathrm{score}(\text{seed})\ne0$ (`seed_score`).

**Step 3. A polynomial path of vacuum data.** For a vacuum datum $z$ and $s\in\mathbb R$ let
```math
\begin{aligned}
\mathrm{path}(s)=\big(&s^2\mathrm{Ric}+(1-s^2)\tfrac{2\Lambda}{3}\delta,\; sK,\; s^2\nabla\mathrm{Ric}+(1-s)V_0+s(1-s)\,W,
\\ &s\nabla K+(1-s)B_0,\; s^3\nabla^2K+(1-s)H_0+s(1-s^2)\tfrac{\Lambda}{3}L\big),
\end{aligned}
```
where $(V_0,B_0,H_0)$ are the seed entries, $W$ is a trace correction that keeps the contracted Bianchi identity and the differentiated scalar constraint, and $L$ is a commutator correction with zero differentiated momentum. Then $\mathrm{path}(0)$ is the seed, $\mathrm{path}(1)=z$, and $\mathrm{path}(s)$ is a vacuum datum for every $s$ (`path_zero`, `path_one`, `vacuum_path`). The path may change the mean curvature.

**Step 4. Density.** Suppose a vacuum datum $z$ is not in the closure of $`D\cap\{\text{vacuum}\}`$. Then $\mathrm{path}(s)\notin D$ for $s$ near $1$, so $\mathrm{score}\circ\mathrm{path}$ vanishes near $s=1$. It is real analytic on $\mathbb R$, so it vanishes everywhere, against Step 2 at $s=0$. $\qquad\blacksquare$ (`generic`)

**Step 5. Smooth jets.** For smooth $(g,K)$ normal at $0$, the second Bianchi identity, the contracted Bianchi identity and the Ricci identity hold at $0$ in the coordinates used here (`second_bianchi_at_zero`, `contracted_bianchi_at_zero`, `ricci_identity_mat_at_zero`). With the constraints at $0$ to first order this makes the extracted jet a vacuum datum (`extract_vacuum_jet`, `extract_vacuum_jet_of_on`). A smooth KID solves
```math
\mathcal L_Xg-2NK=0,\qquad \mathcal L_XK-\nabla^2N+N\big(\mathrm{Ric}-2K^2+\mathop{\mathrm{tr}}K\,K-\Lambda g\big)=0,
```
and differentiating these at $0$ gives a compatible state (`smooth_kid_implies_jet_kid`).

**Step 6. Unique continuation.** The KID equations close into a linear first-order system for $(N,\nabla N,X,\omega)$. Along every segment in $O$ this is a linear ordinary differential equation, so the set where the state vanishes is open; it is also closed, and $O$ is preconnected. A KID with zero state at $0$ therefore vanishes on $O$ (`smooth_kid_zero_of_jet_zero`, `smooth_no_kid_of_score_ne_zero`).

**Step 7. Openness.** The extracted jet is a continuous function of the derivatives of $g$ up to order three and of $K$ up to order two at $0$ (`extractJet_eq_coordJetFormula`, `continuous_coordJetFormula`). So $\mathrm{score}\ne0$ persists under small changes of these derivatives, and Step 6 applies (`smooth_vacuum_perturbation_no_kid`).

**Step 8. Realization.** The metric $`\delta+\phi(x)\,(Q_2(x)+Q_3(x))`$, with $Q_2$ quadratic, $Q_3$ cubic and the damping factor $\phi(x)=(1+(16\Lambda^2+10^6)|x|^4)^{-1}$, is positive definite on all of $\mathbb R^3$ and normal at $0$; with $K$ the linear plus quadratic polynomial from $B_0$ and $H_0$, its jet is the seed and the constraints hold at $0$ to first order (`seedMetric_isMetric`, `extractJet_seedMetric_seedK`, `seedMetric_seedK_vacuum_at_zero`, `exists_smooth_no_kid_data`, `smooth_seed_perturbation_no_kid`). These data satisfy the constraints only at the point $0$, not on a neighbourhood.

**Step 9. An exact vacuum solution.** For $\Lambda=0$ the flat metric with the second fundamental form $K_t$ from the repository's constraint library is a vacuum solution on $x_0>-1$, and its jet has nonzero score for $t\ne0$ (`vacK3_extract_vacuum_jet`, `vacK3_extract_score_ne_zero`, `vacK3_no_smooth_kid`).

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/KillingData/Statement.lean) | Jet data, vacuum conditions, the equations lie and curl, the statement |
| [Seed.lean](lean/KillingData/Seed.lean) | The seed datum and the ten equations evaluated there |
| [Linear.lean](lean/KillingData/Linear.lean) | Linearity in the state and the $10\times10$ matrix |
| [Score.lean](lean/KillingData/Score.lean) | The determinant, its analyticity and nonvanishing at the seed |
| [Path.lean](lean/KillingData/Path.lean) | The polynomial path and its corrections |
| [Vacuum.lean](lean/KillingData/Vacuum.lean) | The path stays in the vacuum data |
| [Proof.lean](lean/KillingData/Proof.lean) | Openness and density |
| [Audit.lean](lean/KillingData/Audit.lean) | The jet statements in full, with axiom reports |
| [SmoothBridge.lean](lean/KillingData/SmoothBridge.lean) | Jet extraction, unique continuation, openness, the smooth seed and the exact $\Lambda=0$ solution |
| [SmoothAudit.lean](lean/KillingData/SmoothAudit.lean) | The smooth statements in full, with axiom reports |
