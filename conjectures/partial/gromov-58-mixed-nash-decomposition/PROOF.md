# Mixed Nash decompositions with weighted and unweighted squares

[Gromov, questions 57 and 58](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) ask how many terms are needed to write a metric as a sum of squares of differentials, some of them with a variable weight; this folder proves the counting bounds and decides the differential-inversion question in dimension two.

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

Existence of decompositions at $2a+b=s$ in general is not decided.

## Proof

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

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/MixedDecomposition/Statement.lean) | Mixed assignments, first variation, differential inverses and the statements |
| [Proof.lean](lean/MixedDecomposition/Proof.lean) | Jet counting, the Spencer obstruction and the first variation |
| [Sufficiency.lean](lean/MixedDecomposition/Sufficiency.lean) | Monotonicity, the dimension-two characterization and the constructions in all dimensions |
| [Audit.lean](lean/MixedDecomposition/Audit.lean) | The statements, with axiom reports |
