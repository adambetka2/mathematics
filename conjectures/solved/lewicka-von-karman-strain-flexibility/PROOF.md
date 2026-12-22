# Smooth correction of von Kármán strains on compact regions

[Lewicka](https://arxiv.org/abs/2210.04363) studies flexibility of weak solutions of the Monge–Ampère and von Kármán systems ([journal version](https://doi.org/10.1137/24M1634126)). Here the question is a smooth version: correct small compatible strains simultaneously on a whole compact region.

**Setting.** For $v\colon\mathbb R^n\to\mathbb R^k$ and $w\colon\mathbb R^n\to\mathbb R^n$ put
```math
\mathrm{VK}(v,w)=\tfrac12(\nabla v)^\top\nabla v+\mathop{\mathrm{sym}}\nabla w,\qquad
\mathrm{DetHess}(v)_{ijst}=\sum_a\big(\partial_{is}v^a\partial_{jt}v^a-\partial_{it}v^a\partial_{js}v^a\big),
```
and let $C_2$ be the linearized curvature operator $`C_2(e)_{ijst}=\partial_{is}e_{jt}+\partial_{jt}e_{is}-\partial_{it}e_{js}-\partial_{js}e_{it}`$.

**Result.** Let $n>0$ and $k>n(n-1)/2$. There is a strong Whitney open dense set $\mathcal U$ of smooth maps $(v,w)\colon\mathbb R^n\to\mathbb R^{k+n}$ with the following property. For every $(v,w)\in\mathcal U$, all compact $K\subset\mathop{\mathrm{int}}L$, every order $m$ and every $r>0$ there are $s$ and $\varepsilon>0$ such that for every smooth symmetric $e$ supported in $K$ with all derivatives through order $s$ below $\varepsilon$ there are smooth $\tilde v,\tilde w$ supported in $L$, with all derivatives through order $m$ below $r$, and
```math
\mathrm{VK}(v+\tilde v,w+\tilde w)=\mathrm{VK}(v,w)+e,\qquad \mathrm{DetHess}(v+\tilde v)=\mathrm{DetHess}(v)-C_2(e).
```
The same $s,\varepsilon$ work for all base maps close to $(v,w)$ on $L$ in the $s$-jet. $\qquad$(`monge_ampere_all_points_openness`)

This theorem is proved in the [higher-order PDE folder](../../partial/gromov-higher-order-pde/). This folder contains only its expanded audit.

## Proof

**Step 1. Compatibility.** $C_2(\mathop{\mathrm{sym}}\nabla w)=0$ and $C_2\big(\tfrac12(\nabla v)^\top\nabla v\big)=-\mathrm{DetHess}(v)$, so $C_2(\mathrm{VK}(v,w))=-\mathrm{DetHess}(v)$. Hence the second equation follows from the first. (`c2_symGrad_eq_zero`, `c2_VK_eq_neg_detHess`)

**Step 2. A regular cover above the threshold.** For $k>n(n-1)/2$ the ideal of multipliers of the linearized von Kármán operator contains a polynomial whose zero locus is avoided by generic maps. (`vk_avoids_small_sets`, `vk_regular_cover`)

**Step 3. A local solver.** Such a multiplier gives a finite-order right inverse of the linearized operator and a solver of the nonlinear equation on compact sets. (`vk_machine_of_multiplier`, `monge_ampere_sufficiency_of_machine`)

**Step 4. Conclusion.** The generic set of Step 2 is strong Whitney open and dense, and the solver of Step 3 corrects every small compactly supported $e$ on every compact pair $K\subset\mathop{\mathrm{int}}L$. $\qquad\blacksquare$ (`monge_ampere_all_points_openness`)

**Remark.** For $k\le n(n-1)/2$ the von Kármán system has no differential right inverse. (`no_right_inverse_le_threshold`)

## Lean

| File | Content |
|---|---|
| [Audit.lean](lean/StrainCorrection/Audit.lean) | The theorem with all quantifiers written out, with axiom reports |

The proof is in [AllPoints.lean](../../partial/gromov-higher-order-pde/lean/HigherOrderPDE/MongeAmpere/AllPoints.lean), with the identities in [Identities.lean](../../partial/gromov-higher-order-pde/lean/HigherOrderPDE/MongeAmpere/Identities.lean) and the local solver in [Openness.lean](../../partial/gromov-higher-order-pde/lean/HigherOrderPDE/MongeAmpere/Openness.lean).
