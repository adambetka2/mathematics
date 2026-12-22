# Partial immersions composed with free maps

[De Leo, Theorem 2 and the definitions on pp. 2–3](https://arxiv.org/pdf/1010.5362) ([arXiv](https://arxiv.org/abs/1010.5362)) states that a map which is an immersion along a distribution becomes free along that distribution after composing with a free map.

Definitions. Let $E,V,W$ be real normed spaces. For $f\colon E\to V$ and a vector field $X$ on $E$ write $D_Xf(x)=df_x(X(x))$. For a family of vector fields $`(X_i)_{i\in I}`$, the second rows of $`f`$ at $`x`$ are indexed by unordered pairs $`\{i,j\}`$ (repetition allowed) and equal $`D_{X_i}D_{X_j}f(x)+D_{X_j}D_{X_i}f(x)`$. They include the derivatives of the vector fields. The map $f$ is free along $X$ at $x$ if the first rows $D_{X_i}f(x)$ together with the second rows are linearly independent. A map $F\colon V\to W$ is free at $y$ if $dF_y$ is injective and, for every basis $(b_j)$ of $V$, the vectors $d^2F_y(b_i,b_j)+d^2F_y(b_j,b_i)$ over unordered pairs are linearly independent modulo the range of $dF_y$.

**Theorem.** Let $f\colon E\to V$ be $C^2$ near $x$, let $F\colon V\to W$ be $C^2$ near $f(x)$, and let $(X_i)_{i\in I}$ be vector fields on $E$, differentiable at $x$, such that the vectors $df_x(X_i(x))$ are linearly independent. If $F$ is free at $f(x)$, then $F\circ f$ is free along $X$ at $x$. The hypothesis on $F$ holds as soon as $F$ is free along the constant frame of every basis of $V$, in the row sense above.

The statement is pointwise and holds in every dimension. It does not construct a free map in the critical dimension, so the existence corollary of the paper is not covered.

## Proof

**Step 1. First rows.** By the chain rule $D_{X_i}(F\circ f)(x)=dF_{f(x)}(v_i)$ with $v_i=df_x(X_i(x))$. The $v_i$ are independent and $dF_{f(x)}$ is injective, so the first rows of $F\circ f$ are independent. (`deLeo`)

**Step 2. Second rows modulo the tangent space.** Let $q$ be the quotient map of $W$ by the range of $dF_{f(x)}$. Differentiating $D_{X_j}(F\circ f)=dF_{f}(D_{X_j}f)$ along $X_i$ gives
```math
D_{X_i}D_{X_j}(F\circ f)(x)=dF_{f(x)}\big(D_{X_i}D_{X_j}f(x)\big)+d^2F_{f(x)}(v_i,v_j).
```
The first term lies in the range of $dF_{f(x)}$ and is killed by $q$. This removes the whole first-order correction, including the derivatives of the vector fields. So $q$ of the second rows of $F\circ f$ equals $q$ of the symmetrized Hessian of $F$ on the $v_i$. (`kill`, `chain`)

**Step 3. Freeness on an independent family.** Extend the independent family $(v_i)$ to a basis of $V$. Freeness of $F$ for this basis gives independence of the projected Hessian rows over all pairs of basis vectors, hence over pairs of the $v_i$. (`restrict_normal`)

**Step 4. Conclusion.** By Step 3 the projected second rows are independent. Their span meets the range of $dF_{f(x)}$, which contains the first rows, only in zero. Together with Step 1 this gives independence of all rows. (`deLeo`)

**Step 5. Freeness from rows.** If $F$ is free along the constant frame of a basis $(b_j)$, then $dF_y(b_j)$ are independent, the Hessian rows are independent, and the two spans meet only in zero. Applied to one basis this gives injectivity of $dF_y$. Applied to every basis it gives independence modulo the range. $\qquad\blacksquare$ (`free_of_rows`, `composition_rows`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/PartialFreeness/Statement.lean) | Rows along a frame, freeness along a frame, free maps, the composition statement |
| [Proof.lean](lean/PartialFreeness/Proof.lean) | The composition theorem and freeness from rows |
| [Audit.lean](lean/PartialFreeness/Audit.lean) | The statement in full, with the axiom report |
