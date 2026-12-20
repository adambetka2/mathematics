# Diff-Invariant Regular Jet Locus, Open-Manifold h-Principle, and Gromov 78

[Statements](lean/gromov/equal_metrics/statement.lean) · [Statement Audit](lean/statement_audit.lean) · [Root Module](lean/gromov/equal_metrics.lean) · [Axiom Audit](lean/gromov/equal_metrics/audit.lean)

The [regular jet locus](lean/gromov/equal_metrics/statement.lean) connects the open-manifold argument to Gromov’s question about equal induced metrics.

## Checked results

| Result | Lean entry point | Scope |
| --- | --- | --- |
| $\mathrm{Diff}(M)$-invariant open jet locus $\Omega_{\mathrm{inv}}$ | [`diff_invariant_regular_locus`](lean/gromov/equal_metrics/diff_invariant.lean) | Upgrades the chart-dependent regular locus in `Gromov.Lifting` to a $\mathrm{Diff}(M)$-invariant open jet relation $\Omega_{\mathrm{inv}}$ with Whitney-open dense sections and invariant parametric lifting. |
| Holonomic $R$-approximation near cubes $I^k \subset \mathbb{R}^n$ ($k < n$) | [`holonomic_r_approximation`](lean/gromov/equal_metrics/hprinciple.lean) | Inductive fiber-gluing via `liftsInvParam` and vertical shear diffeomorphisms for isotropic and submersion metrics. |
| Open-manifold h-principle for isotropic & submersion metrics | [`open_manifold_submersion_h_principle`](lean/gromov/equal_metrics/hprinciple.lean) | Gromov pp. 52–53: global $\Omega_{\mathrm{inv}}$-regular solutions on open slabs $\mathbb{R}^n$ ($q_+ + q_- > s_n$) from local formal germs via cube squash/unsquash. |
| Sharp infinitesimal obstruction ($q_+ + q_- \le s_n + n$) | [`isotropic_infinitesimal_obstruction`](lean/gromov/equal_metrics/obstruction.lean) | Disproves existence of prolonged differential right inverses for isotropic immersions in the entire band $q_+ + q_- \le s_n + n$ (in particular $s_n < 2q \le s_n + n$). |
| Sharpness witness at $(n, q) = (2, 3)$ | [`isotropic_invertible_witness_23`](lean/gromov/equal_metrics/obstruction.lean) | Explicit smooth isotropic immersion $F = (f_1, f_2) : O \subset \mathbb{R}^2 \to \mathbb{R}^{3, 3}$ ($2q = 6 = s_2 + 2 + 1$) admitting an explicit 1st-order smooth differential right inverse. |
| Disproof of equal-metric immersion $C^0$-density at $q = n$ | [`equal_metric_immersion_obstruction_at_n`](lean/gromov/equal_metrics/obstruction.lean) | For every connected smooth $n$-manifold $M$ (including $(1, 1)$ and $(2, 2)$ where $2q > s_n$), every smooth equal-metric joint immersion $M \to \mathbb{R}^{n, n}$ is globally congruent ($f_2 = O f_1 + c$), refuting $C^0$-density of equal-metric immersions. |
| Non-immersion $C^0$-density at $(n, q) = (1, 1)$ | [`gromov78_dim1_non_immersion`](lean/gromov/equal_metrics/gromov78.lean) | Dropping the immersion requirement restores full $C^0$-density of equal-metric smooth pairs on both open $\mathbb{R}$ and compact $S^1$. |
| Positive Gromov 78 for $q > s_n$ (open $\mathbb{R}^n$ & compact $T^n$) | [`gromov78_above_sn`](lean/gromov/equal_metrics/gromov78.lean) | Full $C^0$-density of equal-metric smooth joint immersions on every compact $K \subset \mathbb{R}^n$ AND globally on the compact $n$-torus $T^n = (\mathbb{R}/\mathbb{Z})^n$, via high-frequency $L_u(v) = 0$ inversion with a smooth $\mathbb{Z}^n$-periodic fitting map. |
| Positive Gromov 78 via microextension ($q > s_{n+1}$) | [`gromov78_via_microextension`](lean/gromov/equal_metrics/gromov78.lean) | $C^0$-density of equal-metric smooth joint immersions on $[0, 1]^n \subset \mathbb{R}^n$ whenever $q > s_{n+1}$. |
| Compact Cartan rigidity test below $s_n$ ($q < s_n$) | [`compact_rigidity_test_below_sn`](lean/gromov/equal_metrics/obstruction.lean) | On any connected smooth $n$-manifold $M$ (compact or open), for $q < s_n$, every generic $f_1$ admits no non-congruent smooth equal-metric partner $f_2$. |

## Verification

Run `./verify.sh metrics` from `math/`.
