# 38. Oh–Tataru, Yang–Mills excision and extension

Source — [Oh–Tataru, Yang–Mills excision and extension](https://arxiv.org/pdf/1709.08604)

## Target from the shortlist

**Paper.** Formalize the annular Gauss correction under the paper's smallness and support assumptions. [Our ball calculation](../../constraints/README.md) supplies a model, with the charge obstruction explicit.

## Scope and source validation

**Proved for a four-dimensional annular source and for electric extension with
a collar. Partial for the full paper.** Oh and Tataru already published
[the analytic argument](https://arxiv.org/pdf/1709.08604). This is a Lean
result. Searches for the authors, arXiv identifier, Yang–Mills Gauss law and
annular extension in public Lean repositories and the checked OpenAI catalogue
did not locate a formalization of this specific statement.

Two hypotheses in the shortlist need distinguishing.

* Proposition 4.2 (pp. 36–37) assumes the connection is small in the critical
  homogeneous Sobolev norm. The inverse there gains one derivative, preserves
  vanishing in dilates of a convex body and takes smooth inputs to smooth outputs.
* Theorem 1.14 removes the smallness hypothesis in the critical estimate.
  Theorem 1.16 (p. 12, proof on p. 39) extends data from the region between
  $K$ and $2K$ to the exterior of $K$. Its repair vanishes inside $2K$.
  There is **no requirement that it vanish at infinity outside a larger ball**.
  This distinction allows a nonzero charge flux. The [project ball
  theorem](../../docs/constraints/overview.md) concerns a different boundary
  condition with a genuine charge obstruction.

The [statement](lean/gauss_extension/statement.lean) isolates a four-dimensional exterior source
problem. [Surgery](lean/gauss_extension/surgery.lean) defines the weak Gauss equation in coordinates.
The connection acts by skew operators on a real Hilbert space, as in the
adjoint action of a metric Lie algebra. The field norm uses the maximum over
four coordinate norms, equivalent to the Euclidean product norm.

## Checked results

1. [Weighted correction](lean/gauss_extension/proof.lean) works on any exterior $\Omega$ closed
   under dilations by factors at least one. With $w(x)=\sqrt{R^2+|x|^2}$,
   it produces a correction $d$ whose $i$th component is $x_i u(x)/w(x)$
   on $\Omega$ and zero elsewhere. Its coefficient satisfies
   $\|u\|_2\le\|wh\|_2$. In particular, if the source vanishes for
   $|x|>R$, then $\|u\|_2\le 2R\|h\|_2$. The equation is tested
   against global compactly supported smooth sections. This rules out
   unexplained boundary charges at the inner edge. The sign convention is
   $\int\langle d,D_A\phi\rangle=-\int\langle h,\phi\rangle$.
2. [Annular extension](lean/gauss_extension/annulus.lean) treats any locally square-integrable
   skew connection on $\mathbb R^4$ and any $L^2$ electric field satisfying
   Gauss on $R<|x|<4R$. There is an $L^2$ field satisfying Gauss on $|x|>R$
   which agrees with the input on $R<|x|<2R$. Its norm is at most a
   universal constant times the input shell norm. The cutoff and correction
   occupy the unused collar and exterior. No smallness is needed here.

The [scaling lemma](lean/gauss_extension/scaling.lean) differentiates the integral of a nonnegative
compactly supported function over expanding exterior sets. Applied to
$|\phi|^2/w^2$, it gives the [covariant Hardy estimate](lean/gauss_extension/hardy.lean)
$\|\phi/w\|_2\le\|D_x\phi/w\|_2$ with $D_x$ the covariant
derivative along the position vector. Skewness cancels the connection term.
[Duality](lean/gauss_extension/duality.lean) gives the correction via Hahn–Banach and Riesz.
[Local square integrability](lean/gauss_extension/rough.lean) suffices to define the tested
derivatives. The [error estimate](lean/gauss_extension/estimate.lean) and [extension](lean/gauss_extension/extension.lean)
apply the correction to the derivative of a rescaled cutoff times the input
field.

## Canonical solver, dual-Hardy bound, gauge equivariance & pair extension ([gauge_and_connection.lean](lean/gauss_extension/gauge_and_connection.lean))

Closing the remaining gaps noted above (all 19 exported theorems verified in
[gauge_audit.lean](lean/gauss_extension/gauge_audit.lean) with standard axioms only):
- **Canonical linear minimal-norm operator (`canonical_radial_solver`)**: constructs
  `canonicalRadialOp` canonically (without Hahn–Banach choice) with operator norm $\le 1$, exact
  Pythagorean optimality $\|d\|^2 = \|u\|^2 + \|d - u\|^2$, and strict uniqueness in
  $\overline{\operatorname{range} D_A}$.
- **Negative-Sobolev / dual-Hardy solver (`dual_source_solver`, `weighted_source_dual_bound`)**:
  extends the minimal-norm solver linearly to any dual-Hardy source functional
  $|\Lambda \varphi| \le C \|D_A \varphi\|_2$ and identifies weighted $L^2$ sources via `hardy`.
- **Exact orthogonal gauge equivariance (`gaugeConn_skew`, `gaugeConn_locallySquare`, `covDeriv_gauge_equivariant`, `gaussOn_gauge_iff`, `hardy_gauge_invariant`, `canonical_solver_gauge_equivariant`, `canonical_electric_extension_gauge_equivariant`)**:
  proves strict $L^2$ and a.e. gauge equivariance $E_{A^g}(g U) = g E_A(U)$ of both the canonical
  radial solver and the annular electric extension operator.
- **Simultaneous exterior connection + electric pair extension (`connExt_skew`, `connExt_locallySquareOn`, `connExt_contDiffOn`, `annular_pair_extension`)**:
  extends both the connection $A$ (from `shell R` to `out R`, preserving skewness, local square
  integrability, smoothness on `out R`, agreement on $R < |x| < 2R$, and vanishing for $|x| \ge \frac{7}{2}R$)
  and the electric field $U$ simultaneously with universal bound $\|V\|_2 \le K \|U\|_2$ and
  `GaussOn A_ext V (out R)`.

## Check

```sh
lake build +gauss_extension.annulus +gauss_extension.gauge_and_connection
lake env lean --root=results/oh-tataru-yang-mills-excision/lean -DwarningAsError=true results/oh-tataru-yang-mills-excision/lean/gauss_extension/audit.lean
lake env lean --root=results/oh-tataru-yang-mills-excision/lean -DwarningAsError=true results/oh-tataru-yang-mills-excision/lean/gauss_extension/gauge_audit.lean
```
