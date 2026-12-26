# Mixed Nash decompositions with weighted and unweighted squares

[Gromov, questions 57 and 58](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) ask how many terms are needed to write a metric as a sum of squares of differentials, some of them with a variable weight; this folder gives a closed-surface counterexample with nonnegative weight and determines the sharp thresholds for jets and differential inverses in every positive dimension.

On an open set $O\subseteq\mathbb R^n$ consider
```math
g=\sum_{i=1}^a w_i\,(dz_i)^2+\sum_{j=1}^b (dz_{a+j})^2 ,
```
with $a$ weighted potentials, each with its own smooth weight $w_i$, and $b$ ordinary potentials (`assign`, `metric`). Let $s=\binom{n+1}{2}$ be the dimension of symmetric $2$-tensors. The first variation of $g$ in $(w,z)$ is the linear operator
```math
\delta g_{ij}=\sum_r\Big(\partial_iz_r\,\partial_jz_r\,\delta w_r+w_r\big(\partial_jz_r\,\partial_i\delta z_r+\partial_iz_r\,\partial_j\delta z_r\big)\Big),
```
with $\delta w_r=0$ and $w_r=1$ for the ordinary terms (`linear`, `first_variation`). Say that $(w,z)$ admits a differential inverse if there is a linear differential operator $R$ of finite order with smooth coefficients such that $\delta g(R(h))=h$ for every smooth symmetric $2$-tensor $h$ on $O$ (`Inverse`).

**Theorem.**

1. If the map from jets of $(w,z)$ to jets of $g$ of high order $k>2(2a+b+1)n$ has image with nonempty interior, for formal jets or for actual smooth maps on an open chart, then $2a+b\ge s$. (`count`, `smooth_count`)
2. If $(w,z)$ admits a differential inverse on an open set, then $2a+b>s$. This also holds when several potentials share one weight. (`gromov58`, `strict_assignment`)
3. In dimension $n=2$, where $s=3$, a pair $(w,z)$ with a differential inverse exists on some open set if and only if $2a+b>3$. (`gromov58_iff_dim2`)
4. For every $n\ge1$ and $a\ge s$, there are fixed smooth potentials such that every smooth $g$ is $\sum w_i(dz_i)^2+\sum(dz_{a+j})^2$ for suitable smooth weights; and some $(w,z)$ with positive weights admits a differential inverse of order zero. (`gromov58_exact_nonlinear_a_ge_s`, `gromov58_zero_order_a_ge_s`)
5. For every $n\ge2$ and $a\ge s-1$, some $(w,z)$ with smooth weights admits a differential inverse on the chart $`\{1+x_0x_1>0\}`$. (`gromov58_inverse_s_minus_one`)
6. At the equality $2a+b=s$ for $n=2$, $a=b=1$, where item 2 excludes a differential inverse, every metric $`u'(x_0)^2dx_0^2+w(x)\,dx_1^2`$ with $u$ depending only on $x_0$ is still of the mixed form. (`gromov58_nonlinear_equality_dim2_warped`)

7. For every $n\ge1$, some smooth data on a nonempty open chart admit a finite-order differential inverse exactly when $2a+b>s$. This equivalence also holds if all weights must be positive everywhere on the chart. (`Wave3.Mixed.Adjoint.differential_threshold`)
8. For $n\ge1$ every formal tensor with positive definite value at the origin has a mixed representation by one set of formal potentials and squared weights precisely when $2a+b\ge s$. Every finite box of any such tensor is attained at a prescribed point by smooth functions on the given chart. The bound in item 1 is sharp for smooth signed, smooth squared and formal signed weights. (`formal_metrics`, `mixed_interior`)

Item 8 is a statement at a single point. The global decomposition problem for general metrics in items 57 and 58 of the source remains open.

## One weight on closed surfaces

Gromov singles out $a=1$, $b=2$ on closed surfaces in [question 58, p. 50](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50). The [earlier decomposition on p. 32](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=32) uses positive coefficients. Question 56 uses squares and footnote 44 discusses strictly positive coefficients. Question 57 writes $w$ without an explicit sign restriction.

**Theorem** (`Wave3.Mixed.Surface.one_weight`). On the closed hyperbolic surface constructed in [Gromov 55](../../solved/gromov-55-elliptic-surfaces-bolza/PROOF.md), there are no smooth real functions $w,h,f,u$ with $w\ge 0$ satisfying
$$g=w\,dh\otimes dh+df\otimes df+du\otimes du.$$
This excludes positive coefficients and smooth squares. Thus $2a+b=4>3$ fails to suffice in this convention even when $a+b=3$. The theorem also forces every signed representation there to use both signs. The existence question with sign-changing weights, the general classification and the asymptotic margin remain open here.

**Proof.** Lift to the Poincaré disk with coordinates $(x,y)$, scale $s=(1-x^2-y^2)/2$ and metric $s^{-2}(dx^2+dy^2)$. For $v\in\{h,f,u\}$ write $X_v=s v_x$, $Y_v=s v_y$. For each $i=x,y$ put
$$T_i=\sum_v w_v s(\partial_iX_v)Y_v,\qquad (w_h,w_f,w_u)=(w,1,1).$$
The three metric equations and $s\partial_yX_v=s\partial_xY_v-yX_v+xY_v$ give
$$T_x=-y+\tfrac12s w_y X_h^2-s w_xX_hY_h,\qquad T_y=x-\tfrac12s w_xY_h^2.$$
At a local maximum of $h$, $X_h=Y_h=0$. Differentiating gives
$$s^2\sum_v w_v\det D(X_v,Y_v)=-1.$$
The ordinary pairs $(X_f,X_u)$ and $(Y_f,Y_u)$ are orthonormal. Their derivatives are respectively perpendicular to them by the metric equations at this point, so all cross products of a derivative of the first pair with a derivative of the second have zero inner product. The ordinary determinant contributions cancel, leaving
$$s^4 w\det D^2h=-1.$$
The Hessian at the maximum is negative semidefinite, so $w<0$. At a maximum of $f$ the determinant equation is $w(X_hY_u-Y_hX_u)^2=1$, forcing $w>0$. Compactness supplies both maxima. The projection of the disk onto the surface is smooth and onto with the stated pullback metric (`sign_constraint`, `opposite_signs`).

## Proof of the jet and inverse statements

**Step 1. Jet counting.** A $k$-jet of $g$ is determined by the $(k+1)$-jets of the $a$ weights and $a+b$ potentials. The counting bound for weighted pullbacks from [weighted pullbacks](../gromov-75-weighted-pullbacks/) compares the dimensions of these jet spaces for large $k$; an image with nonempty interior forces $s\le a+(a+b)=2a+b$. For actual smooth maps the jets are the prolongations of the fields. (`gromov75`, `smooth_bound`, `count`, `smooth_count`)

**Step 2. The Spencer obstruction.** Adding a constant to a potential does not change $g$, so $\delta g$ annihilates the constant variation of one potential: a kernel element of order zero. The operator $\delta g$ and a right inverse $R$ are written as prolonged systems of finite order. (`make_row`) The Spencer bound from [higher order PDE](../gromov-higher-order-pde/) then gives, for each large jet order, an injective linear map between jet spaces that counts one extra copy of the unknowns, and comparing dimensions gives $s<a+(a+b)=2a+b$. $\qquad\blacksquare$ (`extra_copy_order`, `box_gap`, `strict_assignment`, `gromov58`)

**Step 3. Monotonicity.** A differential inverse for $(a,b)$ gives one for $(a+k,b)$ and for $(a,b+k)$: add zero potentials, with weight $1$ where needed, and give them zero variation. (`gromov58_monotone_a`, `gromov58_monotone_b`)

**Step 4. Dimension two.** Every pair with $2a+b\ge4$ dominates $(2,0)$, $(1,2)$ or $(0,4)$. On the chart $`\{1+x_0x_1>0\}`$ these are realized explicitly:

| $(a,b)$ | Weights | Potentials |
|---|---|---|
| $(2,0)$ | $1+x_0x_1,\ 1$ | $x_0,\ x_1$ |
| $(1,2)$ | $1+x_0x_1$ | $x_0,\ x_1,\ \tfrac12x_1^2$ |
| $(0,4)$ | none | $x_0,\ \tfrac12x_0^2+\tfrac16x_0^3x_1,\ x_1,\ \tfrac12x_1^2$ |

In each case the right inverse is an explicit differential operator built from explicit identities such as the one in Step 5. (`gromov58_inverse_dim2_a2_b0`, `gromov58_inverse_dim2_a1_b2`, `gromov58_inverse_dim2_a0_b4`) With Step 2 for $s=3$ this proves item 3. (`gromov58_iff_dim2`)

**Step 5. Many weights.** For $a\ge s$ take the linear potentials $x_i$ and $x_i+x_j$, $i<j$, whose squared differentials form a basis of symmetric $2$-tensors, and zero for the remaining potentials. Then the weights are explicit linear combinations of the entries of $g$, and with all weights equal to $1$ the right inverse changes only the weights and has order zero. (`basisWeight_reconstruct`, `gromov58_exact_nonlinear_a_ge_s`, `gromov58_zero_order_a_ge_s`) For $a\ge s-1$ and $n\ge2$ drop the potential $x_0+x_1$ and give $x_0$ the weight $D=1+x_0x_1$; the missing $`dx_0\,dx_1`$ direction is supplied by the identity $`D\,\partial_1A+\partial_0B=g`$ for $`A=2x_1g+D\,\partial_0g`$ and $B=-x_0Dg-D^2\partial_1g$. (`core_2d_weyl_identity`) (`gromov58_inverse_s_minus_one`)

**Step 6. Warped metrics at equality.** For $a=b=1$ in dimension two, take the weighted potential $x_1$ with weight $w$ and the ordinary potential $u(x_0)$; then $`w\,dx_1^2+u'(x_0)^2dx_0^2`$ is the given metric, and $w$ need not be positive. (`gromov58_nonlinear_equality_dim2_warped`)

### Differential inverses in all dimensions

It suffices to treat $a\le s$ by item 4. Set the first $a$ potentials equal to linear functions with gradients $U_i$. Use the finite-dimensional pencil argument and the adjoint calculus from [the Euclidean metric operator](../gromov-77-microflexibility/). The stress $E$ has one component for each unordered pair of indices. In matrix notation the adjoint outputs, up to fixed scalar factors, are
\[
U_i^T E U_i,\qquad \operatorname{div}(w_i E U_i),\qquad
\operatorname{div}(E\nabla z_{a+j}).
\]
We take all their partial derivatives with each derivative index below $k=(s+1)n+1$. The stress uses the box of size $k+1$. The output dimension $(2a+b)k^n$ exceeds the input dimension $s(k+1)^n$.

**Choice of gradients.** Fix a coordinate $l$. Choose the $U_i$ so that every $n$ are independent and, for each subset $J$ with $|J|<n$ and $a+|J|\le s$, the $a$ squares $U_i^2$ and the $|J|$ forms $e_l\otimes U_i+U_i\otimes e_l$ for $i\in J$ are independent. For one $J$ take distinct coordinate vectors away from $l$ on $J$, then complete by squares outside the span. Finitely many nonzero polynomial minors can be made nonzero simultaneously. (`general_position`)

**Recovering the value.** Take a point of maximal rank with all weight values positive. To make the matrix linear in its parameters we allow a common scalar multiplying the algebraic rows, then normalize it to one. At any maximal rank point with nonzero weight values, take a kernel element with $E(0)\ne0$. All variations of the parameters applied to this element must be in the range of the matrix. The ordinary potentials can produce arbitrary ordinary outputs by the existing second-order triangular argument. Weight variations independently give arbitrary divergence rows except on $J=\{i:E(0)U_i=0\}$. (`variations`)

This exceptional set has $|J|<n$ by the spanning condition. If $|J|\ge s-a$, the squares together with the mixed forms for $s-a$ of those indices span all symmetric forms and annihilate $E(0)$, a contradiction. Thus the independence condition applies to $J$. First fit all the algebraic rows. To correct divergence at derivative index $\alpha$ on $J$, vary the stress at $\alpha+e_l$, keeping its contractions with all squares zero. The resulting corrections at $\alpha$ are the mixed contractions times nonzero weights. Ordering by total degree, then by $\alpha_l$, preserves earlier values. This fits all remaining rows. The matrix would be onto, contrary to the dimension inequality. Hence $E(0)$ is recovered from the outputs. (`Position.recover`, `projected`, `kernel_at_rank`)

**Smooth inversion.** Clear a maximal minor using the adjugate. Multiplication by the product of the weight values makes the polynomial row identity valid even at zero weights. Each stress value times this common denominator is a combination of prolonged adjoint equations. Formal transposition gives a finite-order right inverse wherever the denominator is nonzero. Realize the needed finite derivatives by Taylor polynomials and shrink to an open set where the weights stay positive and the denominator stays nonzero. Together with the Spencer bound this proves item 7. (`eliminate`, `inverse_of_relations`, `local_data`)

Item 8 follows by taking one potential per weight and $b$ unweighted potentials in the [grouped pullback theorem](../gromov-75-weighted-pullbacks/PROOF.md).

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/MixedDecomposition/Statement.lean) | Mixed assignments, first variation, differential inverses and the statements |
| [Proof.lean](lean/MixedDecomposition/Proof.lean) | Jet counting, the Spencer obstruction and the first variation |
| [Sufficiency.lean](lean/MixedDecomposition/Sufficiency.lean) | Monotonicity, the dimension-two characterization and the constructions in all dimensions |
| [Audit.lean](lean/MixedDecomposition/Audit.lean) | The statements, with axiom reports |
| [Threshold.lean](lean/MixedDecomposition/Threshold.lean) and [Classification.lean](lean/MixedDecomposition/Classification.lean) | Differential inversion in every positive dimension |
| [MaximalRank.lean](lean/MixedDecomposition/MaximalRank.lean) and [Elimination.lean](lean/MixedDecomposition/Elimination.lean) | Stress recovery and the polynomial identity |
| [DifferentialInverse.lean](lean/MixedDecomposition/DifferentialInverse.lean) | The right inverse in the original chart notation |
| [Formal.lean](lean/MixedDecomposition/Formal.lean) and [ThresholdAudit.lean](lean/MixedDecomposition/ThresholdAudit.lean) | Sharp jet threshold, expanded statements and axiom checks |
| [SurfaceWeights.lean](lean/MixedDecomposition/SurfaceWeights.lean) | Signs and the closed-surface statements |
| [CriticalCurvature.lean](lean/MixedDecomposition/CriticalCurvature.lean) | Curvature and the Hessian determinant at a maximum |
| [SurfaceObstruction.lean](lean/MixedDecomposition/SurfaceObstruction.lean) and [SurfaceAudit.lean](lean/MixedDecomposition/SurfaceAudit.lean) | Compact surface example, expanded theorem and axioms |
