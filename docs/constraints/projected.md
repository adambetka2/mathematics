# Which geometric defects can the source see?

[Lean entry point](../../constraints/lean/gromov/physics/projected.lean) · [Quantifiers](../../constraints/lean/gromov/physics/projected/statement_audit.lean) · [Vacuum calculation](vacuum-modes.md) · [Earlier cost estimate](sharp-cost.md)

Two sources can have the same size and require repairs of very different sizes. We can classify the cost of each fixed source using finitely many linear measurements, even when the allowed repairs form an infinite-dimensional space.

## A test with two unknowns

Take $L(r)(a,b)=(a,ra+r^2 b)$. At zero the vector $(1,0)$ lies in the range. For every $r>0$ the unique repair of that vector is $(1,-1/r)$. Repairing $(0,1)$ costs $r^{-2}$. Only the zero source has bounded cost. [Lean checks the example.](../../constraints/lean/gromov/physics/projected/example_result.lean)

What went wrong with looking at the kernel at zero? The small term $ra$ has to be cancelled by an even smaller coefficient $r^2$. The changing direction of a near symmetry matters.

## Fixed-source theorem

Let $X,Y$ be real Banach spaces. Suppose $L(r):X\to Y$ has bounded linear coefficients $A_0,\dots,A_k$ and, for $0<r\le1$ and $0\le n\le k$,

$$
\left\|L(r)-\sum_{j=0}^n r^j A_j\right\|\le C r^{n+1}.
$$

Assume $\operatorname{ran} A_0$ plus a finite-dimensional space is all of $Y$. Write $J_m y$ for the array with $y$ in slot $m$ and zero elsewhere. Define

$$
(Tu)_i=\sum_{j=0}^i A_{i-j}u_j,\qquad
D_m=J_m^*(\ker T^*),\qquad 0\le m\le k.
$$

Use the **same truncation through $k$** for every $m$. The transpose can be taken algebraically. The functionals in question are automatically continuous.

* Every fixed source has solutions of cost $O(r^{-k})$ for all sufficiently small $r$ if and only if $D_k=0$.
* Under that condition, a fixed $y$ has cost $O(r^{-m})$ if and only if $J_my\in\operatorname{ran}T$, equivalently $\ell(y)=0$ for every $\ell\in D_m$.
* These sources form a closed subspace of codimension $\dim D_m<\infty$. One upper bound $C' r^{-m}\|y\|$ works throughout the subspace for all sufficiently small $r$.
* If the test fails, **every** solution costs at least $c_y r^{-(m+1)}$ for all sufficiently small $r$. This last assertion also holds without $D_k=0$, with no existence conclusion in that case.

Here cost means $\inf_{L(r)x=y}\|x\|$. Solutions can be chosen independently at every radius. A varying source $y(r)$ can cancel some of the measurements. The fixed-source classification alone does not quantify that effect.

## Proof in four steps

1. [Finite codimension](../../constraints/lean/gromov/physics/projected/range.lean). Complete $A_0$ by adding finitely many columns. Forward substitution completes $T$ by adding those columns in each slot. The open mapping theorem applied to this enlarged operator gives closed range for the original one by passage to the finite-dimensional quotient.
2. [Duality](../../constraints/lean/gromov/physics/projected/duality.lean). A prescribed vector is in a linear range exactly when every element of the transpose kernel annihilates it. Restrict those functionals to one slot. Their image gives precisely the independent conditions on that source.
3. [Upper bound](../../constraints/lean/gromov/physics/projected/rates.lean). Choose $Tu=J_m y$ with $\|u\|\le C'\|y\|$ by open mapping. Substitution of $\sum r^i u_i$ gives $r^m y$ up to $O(r^{k+1}\|y\|)$. At $m=k$ division by $r^k$ and geometric iteration give an exact repair. Use that repair on the remainder for any other $m$, then divide by $r^m$.
4. [Lower bound](../../constraints/lean/gromov/physics/projected/necessity.lean). If $L(r)x=y$, feed $(r^k x,r^{k-1}x,\ldots,x)$ into $T$. Its output differs from $\sum_i r^{k-i}J_i y$ by $O(r^{k+1}\|x\|)$. In the quotient by the closed range, the highest nonzero slot $j\ge m$ dominates for small $r$. The quotient norm is at least $c_y r^{k-j}$, hence at least $c_y r^{k-m}$. Compare the two bounds.

[The formal conclusions](../../constraints/lean/gromov/physics/projected/codimension.lean) are `all_orders_iff`, `fixed_source`, `order_iff_jet` and `cost_codimension` in `Gromov.Physics.Projected`. Run `./verify.sh projected` in this checkout to check the expanded statements, theorem axioms and exported proofs. The script does not check the external PDE input or the Python computations.

## Related mathematics

This is closely related to Jordan chains and $k$-surjectivity for parameter-dependent operators. See Stiefenhofer on [diagonalization of analytic families](https://arxiv.org/abs/2305.14228) and [linearization near singularities](https://arxiv.org/abs/2309.15548). The question we use here is how to recover the least exponent for a specified right-hand side under finite Taylor bounds. We make no priority claim.
