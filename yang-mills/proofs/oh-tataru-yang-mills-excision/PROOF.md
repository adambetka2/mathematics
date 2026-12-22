# Gauss-law correction and extension on annuli in four dimensions

[Oh and Tataru](https://arxiv.org/pdf/1709.08604) extend Yang–Mills initial data from the region between a convex body $K$ and $2K$ to the exterior of $K$ (Theorem 1.16), using a solution operator for the Gauss constraint (Proposition 4.2) whose repair vanishes inside $2K$ but not necessarily at infinity. This folder proves an $L^2$ version of the Gauss-law part of that extension on round annuli in $\mathbb R^4$, for a given connection, without smallness.

**Setting.** Let $E$ be a real Hilbert space. A connection is a map $A$ from $\mathbb R^4$ to linear maps $v\mapsto A_x(v)\in\mathcal L(E)$; it is skew if every $A_x(v)$ is skew-adjoint, as for the adjoint action on a Lie algebra with invariant inner product. An electric field is $U\colon\mathbb R^4\to E^4$, normed by the maximum of the four component norms. $U$ satisfies Gauss's law on an open set $\Omega$ if
```math
\int\sum_{i=1}^4\big\langle U_i,\ \partial_i\varphi+A(e_i)\varphi\big\rangle\,dx=0
```
for every smooth compactly supported $\varphi\colon\mathbb R^4\to E$ with support in $\Omega$. Write $w(x)=\sqrt{R^2+|x|^2}$ and $D\varphi=w^{-1}\big(x\cdot\nabla\varphi+A_x(x)\varphi\big)$ for the weighted radial covariant derivative.

**Theorem 1 (weighted correction).** Let $\Omega\subseteq\mathbb R^4$ satisfy $t\Omega\subseteq\Omega$ for $t\ge1$, let $R>0$, let $A$ be skew, and assume $D\varphi\in L^2(\Omega)$ for every test function $\varphi$. For every $h$ with $wh\in L^2(\Omega)$ there is $d\in L^2(\Omega)$ with $`\|d\|_2\le\|wh\|_2`$ and
```math
\int_\Omega\langle d,D\varphi\rangle=-\int_\Omega\langle h,\varphi\rangle\qquad\text{for all test functions }\varphi .
```
If $h=0$ for $|x|>R$, then $`\|d\|_2\le2R\|h\|_2`$. The field $`U_i=x_i\,d/w`$ then has divergence source $h$ in the weak sense above.

**Theorem 2 (annular extension).** There is a universal $K>0$ such that for every $R>0$, every locally square-integrable skew connection $A$ on $\mathbb R^4$ and every $U\in L^2$ on the shell $R<|x|<4R$ satisfying Gauss's law there, there is $V\in L^2(\mathbb R^4)$ with
```math
\|V\|_2\le K\|U\|_{L^2(R\lt |x|\lt 4R)},\qquad V=U\ \text{on}\ R\lt |x|\lt 2R,
```
and $V$ satisfies Gauss's law on $|x|>R$. The same holds when $A$ is given only on the shell: then $A$ also extends to a skew connection on $|x|>R$ that is locally square integrable there, agrees with $A$ on $R<|x|<2R$, vanishes for $|x|\ge\frac72R$, and is smooth on $|x|>R$ if $A$ is smooth on the shell.

The critical Sobolev estimates of the paper, its smallness assumptions in Proposition 4.2 and the full Theorems 1.14 and 1.16 are not formalized.

## Proof

**Step 1. A scaling inequality.** If $F\ge0$ is $C^1$ with compact support and $t\Omega\subseteq\Omega$ for $t\ge1$, then $`t^4\int_\Omega F(tx)\,dx=\int_{t\Omega}F`$ is nonincreasing in $t\ge1$. Differentiating at $t=1$ gives
```math
4\int_\Omega F+\int_\Omega x\cdot\nabla F\le0 .
```
(`scaling`)

**Step 2. A covariant Hardy inequality.** Apply Step 1 to $F=|\varphi|^2/w^2$. Skewness gives $\langle\varphi,A_x(x)\varphi\rangle=0$, and completing a square yields pointwise $|\varphi/w|^2-|D\varphi|^2\le4F+x\cdot\nabla F$. Integrating,
```math
\|\varphi/w\|_{L^2(\Omega)}\le\|D\varphi\|_{L^2(\Omega)} .
```
(`test_bound`, `hardy`)

**Step 3. Duality.** On the range of $D$ the functional $D\varphi\mapsto-\langle wh,\varphi/w\rangle=-\langle h,\varphi\rangle$ is well defined and bounded by $`\|wh\|_2\|D\varphi\|_2`$ by Step 2. Extend it by Hahn–Banach and represent it by Riesz. This gives $d$ in Theorem 1 (`represent`, `weighted`). If $h$ vanishes for $|x|>R$, then $w\le\sqrt2R$ on its support (`annular`). The identity $\sum_i\langle x_id/w,\partial_i\varphi+A(e_i)\varphi\rangle=\langle d,D\varphi\rangle$ turns $d$ into a field (`pairing_lift`).

**Step 4. Rough connections.** If $A$ is locally square integrable then $D\varphi\in L^2$ for every test function, since $\varphi$ is bounded with compact support. (`radial_rough`)

**Step 5. Cutoff and repair.** Take $\chi$ smooth with $\chi=1$ for $|x|\le2R$, $\chi=0$ for $|x|\ge3R$ and $|\nabla\chi|\le C/R$ (`cutoff`). Then $\chi U$ satisfies Gauss's law on $|x|>R$ up to the source $\nabla\chi\cdot U$, which lives in $2R\le|x|\le3R$ and has weighted norm at most $`16C\|U\|_2`$ (`pairing_cut`, `error_estimate`). Apply Theorem 1 on $`\{|x|\ge2R\}`$, which is closed under dilation, and lift $d$ to a field of norm at most $`\|d\|_2`$ that vanishes in $|x|<2R$ (`lift_estimate`). The field $`V=\chi U-x\,d/w`$ satisfies Gauss's law on $|x|>R$ and equals $U$ on $|x|<2R$ (`corrected`, `extension`). Applying this to $U$ restricted to the shell gives Theorem 2 (`annulus`).

**Step 6. The connection.** Multiply $A$ by a cutoff equal to $1$ for $|x|\le3R$ and $0$ for $|x|\ge\frac72R$, and set it to zero off the shell. This keeps skewness and local square integrability, agrees with $A$ on $R<|x|<2R$, and Step 5 applies to the new connection. $\qquad\blacksquare$ (`connExt`, `connExt_skew`, `connExt_locallySquareOn`, `connExt_contDiffOn`, `annular_pair_extension`)

## Further properties

Canonical solver. Restricting the Riesz representative to the closure of the range of $D$ gives a linear operator $T$ of norm at most $1$, without choice. For every other solution $d$, $`\|d\|^2=\|Th\|^2+\|d-Th\|^2`$, so $Th$ is the unique solution of least norm and the unique solution in the closed range. (`canonical_radial_solver`) The same construction solves $\int\langle d,D\varphi\rangle=\Lambda\varphi$ for any linear $\Lambda$ with $`|\Lambda\varphi|\le C\|D\varphi\|_2`$, with $`\|d\|\le C`$; weighted $L^2$ sources are of this type by Step 2. (`dual_source_solver`, `weighted_source_dual_bound`)

Gauge equivariance. For a smooth map $g$ into orthogonal transformations of $E$, put $A^g=gAg^{-1}-(dg)g^{-1}$ and $U^g=gU$. Then $A^g$ is skew and locally square integrable when $A$ is, covariant derivatives transform by $g$, Gauss's law holds for $(A,U)$ if and only if it holds for $(A^g,U^g)$, the Hardy inequality is invariant, and the canonical solver and the canonical extension commute with $g$. (`gaugeConn_skew`, `gaugeConn_locallySquare`, `covDeriv_gauge_equivariant`, `gaussOn_gauge_iff`, `hardy_gauge_invariant`, `canonical_solver_gauge_equivariant`, `canonical_electric_extension_gauge_equivariant`)

Charge. Theorem 2 does not require $V$ to vanish at infinity. This leaves room for a nonzero charge flux; with a vanishing condition at infinity the Gauss constraint on a ball has a genuine charge obstruction.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/GaussExtension/Statement.lean) | Connections, test functions, the weighted derivative and Theorem 1 as a statement |
| [Scaling.lean](lean/GaussExtension/Scaling.lean) | The scaling inequality on dilation-closed sets |
| [Hardy.lean](lean/GaussExtension/Hardy.lean) | The covariant Hardy inequality |
| [Duality.lean](lean/GaussExtension/Duality.lean) | Hahn–Banach and Riesz representation |
| [Proof.lean](lean/GaussExtension/Proof.lean) | Theorem 1 |
| [Surgery.lean](lean/GaussExtension/Surgery.lean) | Gauss's law for fields, lifts and cutoffs |
| [Rough.lean](lean/GaussExtension/Rough.lean) | Locally square-integrable connections |
| [Estimate.lean](lean/GaussExtension/Estimate.lean) | Bounds for the cutoff error and the lift |
| [Extension.lean](lean/GaussExtension/Extension.lean) | Extension of a global field |
| [Annulus.lean](lean/GaussExtension/Annulus.lean) | Theorem 2 for fields on the shell |
| [GaugeConnection.lean](lean/GaussExtension/GaugeConnection.lean) | Canonical solver, dual sources, gauge equivariance and extension of the connection |
| [Audit.lean](lean/GaussExtension/Audit.lean) | Theorems 1 and 2 in full, with axiom reports |
| [GaugeAudit.lean](lean/GaussExtension/GaugeAudit.lean) | The further properties in full, with axiom reports |
