# Higher-order PDEs: higher isometric immersions, differential Waring forms, and Monge–Ampère systems

[Definitions](lean/higher_order_pde/defs.lean) · [Statement audit](lean/statement_audit.lean) · [Audited roots](lean/audit.lean) · [Shared engine](lean/higher_order_pde/engine/bridge.lean)

This folder extends the formal-adjoint multiplier, algebraic skip, Kähler-chain rigidity, and compactly supported Nash–Moser machinery from [`77-micro`](../gromov-77-microflexibility/README.md), [`76-rigidity`](../gromov-76-cartan-rigidity/README.md), [`42-curved`](../gromov-42-curved-targets/README.md), [`openness`](../de-leo-smooth-openness/README.md), and [`methods`](../../methods/README.md) to three higher-order / higher-degree nonlinear differential operators on $\mathbb{R}^n$.

Write $s_{n,p} = \binom{n+p-1}{p}$ for the dimension of symmetric $p$-tensors on $\mathbb{R}^n$.

## Scope of the local results

For the second-order metric operator we now prove [simultaneous openness at all points](../../docs/geometry/pde/axis.md). The [moving-frame argument](lean/higher_order_pde/higher_isometric/all_dimensions/theorem_result.lean) and [coordinate-axis argument](lean/higher_order_pde/higher_isometric/axis/conclusion.lean) give the same quantifiers. The original [low-dimensional proof](lean/higher_order_pde/higher_isometric/all_points.lean) supplies ingredients for the latter. The lower bounds concern differential right inverses.

The local Waring openness result below fixes a point first, while the smooth Monge–Ampère / von Kármán openness theorem is also upgraded to simultaneous all-points openness on compact pairs $K \subseteq \operatorname{int} L$ in [`monge_ampere/all_points.lean`](lean/higher_order_pde/monge_ampere/all_points.lean) (audited in [`results/lewicka-von-karman-strain-flexibility/lean/strain_correction/audit.lean`](../lewicka-von-karman-strain-flexibility/lean/strain_correction/audit.lean)). For odd-degree Waring forms we also have two universal constructions, [affine](../../docs/geometry/pde/exact.md) and [nonlinear](../../docs/geometry/pde/cone.md), with [bounds on the number of components](../../docs/geometry/pde/bounds.md).

## Summary of proved results

| System | Threshold | Proved in Lean |
| --- | --- | --- |
| **Gromov 73–74** ($l = 2$) $\Psi_2(f) = (g(f), K^+(f)) \in \mathrm{Sym}^2 \times \mathrm{Sym}^4$ | $q_{\mathrm{thresh}}(n) = s_{n,2} + s_{n,4}$ | Exact quadratic structure & $j^2$-Gram reconstruction ([`decomposition.lean`](lean/higher_order_pde/higher_isometric/decomposition.lean)), no differential right inverse at $q \le q_{\mathrm{thresh}}(n)$ ([`lower.lean`](lean/higher_order_pde/higher_isometric/lower.lean)), universal multiplier seed and generic smooth local compactly supported openness for all $n \ge 1, q > q_{\mathrm{thresh}}(n)$ ([`seed.lean`](lean/higher_order_pde/higher_isometric/seed.lean), [`openness.lean`](lean/higher_order_pde/higher_isometric/openness.lean)), with a [finite regular cover](lean/higher_order_pde/higher_isometric/all_dimensions/theorem_result.lean) for the simultaneous statement. |
| **Differential Waring** $\Phi_p(f) = \sum_{a=1}^q (df^a)^{\otimes p}$ (Gromov 13–15 & 53) | $s_{n,p} = \binom{n+p-1}{p}$ | No differential right inverse at $q \le s_{n,p}$ ([`lower.lean`](lean/higher_order_pde/waring/lower.lean)), generic infinitesimal invertibility and smooth local openness for $p = 3$ and general $p \ge 2$ whenever $q > s_{n,p}$ ([`algebra.lean`](lean/higher_order_pde/waring/algebra.lean), [`seed.lean`](lean/higher_order_pde/waring/seed.lean), [`openness.lean`](lean/higher_order_pde/waring/openness.lean)), generic smooth local nonlinear & infinitesimal rigidity for $p \ge 3, q \le n$ and differential-field matching and constancy under the [independence hypotheses](lean/higher_order_pde/waring/rigidity.lean#L1228) of the [two comparisons](lean/higher_order_pde/waring/rigidity.lean#L1613) ([`rigidity.lean`](lean/higher_order_pde/waring/rigidity.lean)). |
| **Monge–Ampère / Von Kármán** $\mathrm{VK}(v,w) = \frac{1}{2}(\nabla v)^\top\nabla v + \operatorname{sym}(\nabla w)$, $\mathrm{DetHess}(v) = -C_2(\mathrm{VK}(v,w))$ (cf. arXiv:2210.04363) | $k_{\mathrm{thresh}}(n) = \frac{n(n-1)}{2}$ | Exact Gauss/Bianchi compatibility identities & necessity of compactly supported compatibility ([`identities.lean`](lean/higher_order_pde/monge_ampere/identities.lean)), no differential right inverse for the von Kármán system at $k \le k_{\mathrm{thresh}}(n)$ ([`lower.lean`](lean/higher_order_pde/monge_ampere/lower.lean)), divergence-free universal seed ([`seed.lean`](lean/higher_order_pde/monge_ampere/seed.lean)), abstract sufficiency from local right inverses, and generic sharp local openness realizing curvature perturbations $\delta R = -C_2(e)$ given a small compactly supported symmetric potential $e$ for all $n \ge 1, k > k_{\mathrm{thresh}}(n)$ ([`openness.lean`](lean/higher_order_pde/monge_ampere/openness.lean)). |

## Shared engine (`higher_order_pde/engine/`)

* [`spencer_bound.lean`](lean/higher_order_pde/engine/spencer_bound.lean) — arbitrary-order Spencer jet-dimension obstruction for finite-order linear differential right inverses.
* [`generalized_nash.lean`](lean/higher_order_pde/engine/generalized_nash.lean) — compactly supported Nash–Moser engine for smooth nonlinear operators `NonlinearOp n q r₀ W` of order $r_0 \ge 0$ with quadratic Taylor remainder on small increments.
* [`poly_pencil.lean`](lean/higher_order_pde/engine/poly_pencil.lean) — codimension-relaxed linear pencil seed (`seed_of_codim`) and smooth/polynomial family tangent-rank seed (`family_maximal`, `family_tangent`, `family_cramer_identity`).
* [`higher_multiplier.lean`](lean/higher_order_pde/engine/higher_multiplier.lean) — generalized first-order and second-order divergence / Hessian principal-symbol skip (`symb2_power_step`).
* [`jet_estimates.lean`](lean/higher_order_pde/engine/jet_estimates.lean) & [`bridge.lean`](lean/higher_order_pde/engine/bridge.lean) — derivative/product estimates, multi-slot formal adjoints (`RowT`, `equationsT`, `idealT`), smooth right-inverse compilation, and strong Whitney openness.

## Verification

```sh
LEAN_NUM_THREADS=1 lake build HigherOrderPDE
lake env lean --root=results/gromov-higher-order-pde/lean -DwarningAsError=true results/gromov-higher-order-pde/lean/statement_audit.lean
lake env lean --root=results/gromov-higher-order-pde/lean -DwarningAsError=true results/gromov-higher-order-pde/lean/audit.lean
./verify.sh higher-pde
```

All 40 statement audits in [`lean/statement_audit.lean`](lean/statement_audit.lean) and all 49 main theorems in [`lean/audit.lean`](lean/audit.lean) use only `[propext, Classical.choice, Quot.sound]` and pass paranoid kernel replay (`leanchecker-paranoid`, `con-leche`, `con-ron`, and Lean's default kernel).
