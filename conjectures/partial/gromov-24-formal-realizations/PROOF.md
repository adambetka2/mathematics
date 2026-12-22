# Continuous formal realizations of odd power tensors

[Gromov, question 24](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34) asks when a continuous family of fibrewise linear maps pulls back a prescribed tensor, that is, when the formal problem has a solution. Here the target is the odd diagonal form $\sum_i y_i^p$: a linear map with rows $\ell_1,\dots,\ell_N$ pulls it back to $\sum_i \ell_i^p$, and no injectivity is required.

Let $S_p=\binom{n+p-1}{p}$ be the dimension of the space of $p$-forms on $\mathbb R^n$.

**Theorem.** Let $p$ be odd and let $M$ be a smooth, Hausdorff, second-countable manifold of dimension $n\ge1$ without boundary. There are smooth functions $z_1,\dots,z_{S_p+n}$ on $M$ such that every continuous symmetric $p$-tensor $g$ on $M$ can be written
```math
g=\sum_{i=1}^{S_p+n}\big(c_i\,dz_i\big)^p
```
with continuous functions $c_i$. The functions $z_i$ do not depend on $g$. A continuous $p$-tensor means one that is locally a finite sum $`\sum_j a_j\,db_{j1}\cdots db_{jp}`$ with continuous $a_j$ and smooth $b_{jk}$; every continuous symmetric tensor has this form in a coordinate chart.

**Theorem (fibrewise).** Let $X$ be a topological space, $p$ odd and $\sigma$ a continuous map from $X$ to $p$-forms on $\mathbb R^n$.

1. If $n\ge1$, there are continuous $B_1,\dots,B_{S_p}\colon X\to(\mathbb R^n)^*$ with $\sum_i B_i(x)^p=\sigma(x)$ for all $x$.
2. Let $V_i\colon X\to(\mathbb R^n)^*$, $i\in I$ finite, be continuous with $`\{V_i(x)^p\}`$ spanning all $p$-forms at each $x$. Let a gluing relation consist of triples $(x,y,T)$ with $T$ linear, such that $T(V_i(x))=V_i(y)$ and the coefficient equations $\sum_i u_iV_i(x)^p=\sigma(x)$ and $\sum_i u_iV_i(y)^p=\sigma(y)$ have the same solutions $u$. Then there are continuous $B_i=r_iV_i$ with $\sum_iB_i(x)^p=\sigma(x)$ and $T(B_i(x))=B_i(y)$ for every triple.

No continuous splitting is assumed in part 2, only pointwise spanning.

## Proof

**Step 1. Least-norm coefficients.** Let $A(x)$ be the matrix whose columns are the coefficient vectors of $V_i(x)^p$. Spanning makes $A(x)$ surjective, so $A A^{\mathsf T}$ is invertible and
```math
u(x)=A(x)^{\mathsf T}\big(A(x)A(x)^{\mathsf T}\big)^{-1}\sigma(x)
```
solves $A(x)u(x)=\sigma(x)$. It depends continuously on $x$. (`coeff`, `gram`, `solve`, `contCoeff`)

**Step 2. Independence of the chart.** The vector $u(x)$ is orthogonal to the kernel of $A(x)$, so it is the unique solution of least norm. Two points with the same affine solution set therefore have the same coefficient vector. (`orth`, `invariant`)

**Step 3. Signed odd roots.** The signed root $`\rho(t)=\mathop{\mathrm{sign}}(t)\,|t|^{1/p}`$ is continuous and $\rho(t)^p=t$ for odd $p$. Put $`B_i=\rho(u_i)\,V_i`$. Then $\sum_iB_i^p=\sum_iu_iV_i^p=\sigma$. Linearity of $T$ and Step 2 give $T(B_i(x))=B_i(y)$. This proves part 2. (`root`, `contRoot`, `root_pow`, `gromov24`)

**Step 4. Fixed frame.** There are $S_p$ vectors whose $p$-th powers form a basis of the $p$-forms. Taking them as constant $V_i$ and the empty gluing relation gives part 1. (`frame_exists`, `trivial`)

**Step 5. Spanning potentials on $M$.** By [differential Waring on manifolds](../gromov-13-differential-waring/) there are $S_p+n$ smooth functions $z_i$ such that at every point the forms $(dz_i)^p$ span all $p$-forms on the tangent space. (`Waring.spanning`)

**Step 6. Continuous coefficients.** Near each point write $`g=\sum_j a_j\,db_{j1}\cdots db_{jp}`$. Extend the $b_{jk}$ smoothly from a closed neighbourhood and write each smooth monomial $db_{j1}\cdots db_{jp}$ as $\sum_i c_{ji}(dz_i)^p$ with smooth $c_{ji}$. Then $u_i=\sum_j a_jc_{ji}$ is a continuous local solution of $\sum_iu_i(dz_i)^p=g$. At each point the solutions form an affine, hence convex, set. A continuous partition of unity glues the local solutions into a global continuous $u$. No derivative of the coefficients $a_j$ is used. (`select_coeff`)

**Step 7. Conclusion.** Put $c_i=\rho(u_i)$. Then $`(c_i\,dz_i)^p=u_i(dz_i)^p`$, and the sum is $g$. $\qquad\blacksquare$ (`formal_of_spans`, `manifold`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/FormalRealizations/Statement.lean) | Power matrices, compatibility, the fibrewise statements |
| [Proof.lean](lean/FormalRealizations/Proof.lean) | Least-norm coefficients, signed roots, the fibrewise theorems |
| [Audit.lean](lean/FormalRealizations/Audit.lean) | The fibrewise statements in full, with axiom reports |
| [Manifold.lean](lean/FormalRealizations/Manifold.lean) | Continuous tensors on manifolds and the manifold statement |
| [Selection.lean](lean/FormalRealizations/Selection.lean) | Continuous coefficients by partitions of unity, and roots |
| [Global.lean](lean/FormalRealizations/Global.lean) | The manifold theorem |
| [GlobalAudit.lean](lean/FormalRealizations/GlobalAudit.lean) | The manifold theorem in full, with the axiom report |
