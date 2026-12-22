# Polynomial immersions into quadrics

[Gromov, question 39](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=39) asks for algebraic targets of isometric immersions other than split vector spaces, for example a unit quadric in a split space.

Let $\mathbb R^{N,N}$ carry the split form $Q\big((a,b),(a',b')\big)=\tfrac12\sum_i(a_ib_i'+a_i'b_i)$, with quadratic form $Q(a,b)=\sum_{i=1}^N a_ib_i$, and let $`\mathcal Q_N=\{Q(a,b)=1\}`$ be its unit quadric. A polynomial form on $\mathbb R^n$ is $g_x(v)=\sum_{i,j}g_{ij}(x)v_iv_j$ with polynomial coefficients $g_{ij}$. They need not be symmetric, definite or nondegenerate.

**Theorem 1.** Let $n\ge1$ and let $g$ be a polynomial form on $\mathbb R^n$. There is a polynomial map $F=(A,B)\colon\mathbb R^n\to\mathcal Q_N$ with $N=1+n+n(n+1)/2$ such that

1. $`\sum_i dA_i(v)\,dB_i(v)=g_x(v)`$ for all $x$ and $v$,
2. $A_i(x)=x_i$ for $i=1,\dots,n$, so $F$ has a polynomial left inverse and $dF_x$ is injective at every point.

The image lies in a horosphere, a flat slice of the quadric.

**Theorem 2.**

1. Curvature. Along every $C^2$ curve $\gamma$ on $\mathcal Q_N$, $Q(\gamma,\gamma')=0$ and $Q(\gamma,\gamma'')=-Q(\gamma',\gamma')$. The Gauss tensor $R(u,v,w,z)=Q(u,z)Q(v,w)-Q(u,w)Q(v,z)$ has the symmetries of a curvature tensor and $R(u,v,v,u)=Q(u,u)Q(v,v)-Q(u,v)^2$, which is sectional curvature $1$. If $N\ge2$, then at every point of $\mathcal Q_N$ there are tangent vectors $u,v$ with $R(u,v,v,u)\neq0$.
2. Definite quadrics. A quadric $\sum_k c_ky_k^2=1$ with all $c_k>0$ contains no affine line. Every polynomial map from $\mathbb R^n$ into it is constant, so for $n\ge1$ none has injective differential.
3. A curved target without lines. The hyperboloid $`H=\{y_0^2-y_1^2-y_2^2-y_3^2=1\}`$ contains no affine line. There is a polynomial map $\mathbb R^2\to H$ of degree four with injective differential whose pullback of $dy_1^2+dy_2^2+dy_3^2-dy_0^2$ is

   $`\displaystyle dx^2+(1+x^2)^2\,dy^2 ,`$

   and $y_0-y_3$ is not constant on its image. This metric has no polynomial isometric map into any Euclidean space $\mathbb R^m$.

The Gauss tensor in Theorem 2 is defined by the Gauss formula. Lean does not derive it from the induced metric.

## Proof

**Step 1. One coefficient.** For polynomials $h$, $x_i$, $x_j$,
```math
\tfrac12\,d(hx_i)\,dx_j+\tfrac12\,d(hx_j)\,dx_i-\tfrac12\,d(x_ix_j)\,dh=h\,dx_i\,dx_j ,
```
by the product rule. (`entry`)

**Step 2. A first immersion.** Take one hyperbolic pair $(1,B_0)$, pairs $(x_i,0)$ for each $i$, and for each $(i,j)$ the three pairs $(g_{ij}x_i,\tfrac12x_j)$, $(g_{ij}x_j,\tfrac12x_i)$, $(x_ix_j,-\tfrac12g_{ij})$. Put $B_0=1-\sum(\text{other products})$, so the point lies on $\mathcal Q$. (`on_quadric`) The first pair has $dA_0=0$, so by Step 1 the pullback is $`\sum_{ij}g_{ij}\,dx_i\,dx_j`$. (`pullback`) All entries are polynomials and $A_i=x_i$, which gives injectivity. This uses $1+n+3n^2$ pairs. (`gromov39_quadric`)

**Step 3. The sharp count.** Replace $g$ by its symmetrization $G$. Use the pairs $(x_i,\sum_jG_{ij}x_j)$ for each $i$, and $(x_ix_j,-G_{ij})$ for $i<j$ and $(\tfrac12x_i^2,-G_{ii})$ for each $i$, plus the pair $(1,B_0)$. The terms $`x_j\,dx_i\,dG_{ij}`$ from the first family cancel against the second family, leaving $`\sum_{ij}G_{ij}\,dx_i\,dx_j=g`$. This uses $1+n+n(n+1)/2$ pairs and proves Theorem 1. (`sharp_pullback`, `sharp_quadric_polynomial_immersion`)

**Step 4. Curvature.** Differentiating $Q(\gamma,\gamma)=1$ once and twice gives the curve identities. (`quadric_curve_first_second_deriv`) The symmetries of $R$ are algebraic. (`quadricR_skew_left`, `quadricR_pair_symm`, `quadricR_bianchi`, `quadricR_sectional_const_one`) At a point $p=(a,b)$ with $Q(a,b)=1$ some product $a_{i_0}b_{i_0}$ is nonzero. Tangent vectors built from the pair $i_0$ and a second pair $i_1$ give $R(u,v,v,u)\neq0$. (`quadric_nonflat_at_every_point`)

**Step 5. Definite quadrics.** If $\sum_kc_k(p_k+tv_k)^2=1$ for all $t$, comparing $t=1,0,-1$ gives $\sum_kc_kv_k^2=0$, so $v=0$. (`definite_quadric_no_affine_line`) A polynomial map restricted to a line is a polynomial in $t$. The identity $\sum_kc_kP_k(t)^2=1$ forces the leading coefficients to vanish, so each $P_k$ is constant. (`no_nonconstant_poly_into_definite_quadric`, `no_poly_immersion_into_definite_quadric`) A similar comparison shows that the hyperboloid contains no line. (`hyperbolic_no_affine_line`)

**Step 6. The hyperboloid example.** Let $b=1+x^2$ and $`a=\tfrac14(1+b\,y^2)`$, and put $y_0=a+b$, $y_1=x$, $y_2=by$, $y_3=a-b$. Then $y_0^2-y_3^2-y_1^2-y_2^2=4ab-x^2-b^2y^2=1$, and a direct computation gives the pullback $dx^2+b^2dy^2$. (`hyperbolic_warped_poly_immersion`)

**Step 7. No Euclidean polynomial immersion.** Suppose $F\colon\mathbb R^2\to\mathbb R^m$ is polynomial with $|dF|^2=dx^2+(1+x^2)^2dy^2$. Then $\partial_xF$ is a polynomial map into the unit sphere, so it is constant by Step 5. Hence $`F(x,y)=x\,c+F(0,y)`$, and $\partial_yF$ does not depend on $x$. But $|\partial_yF|^2=(1+x^2)^2$ does. $\qquad\blacksquare$ (`euclidean_no_poly_warped_immersion`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/Quadrics/Statement.lean) | The split form, the quadric and the statement `AlgebraicImmersions` |
| [Proof.lean](lean/Quadrics/Proof.lean) | The immersion with $1+n+3n^2$ pairs |
| [Extensions.lean](lean/Quadrics/Extensions.lean) | The sharp count, curvature, definite quadrics, the hyperboloid example |
| [Audit.lean](lean/Quadrics/Audit.lean) | The main statement in full, with axiom reports |
