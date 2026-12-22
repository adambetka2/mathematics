# Weighted pullbacks of Euclidean metrics

[Gromov, question 75, p. 68](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=68) asks which metrics on $n$-manifolds are sums $`\sum_i W_i^2\,f_i^*(\text{Euclidean metric of }\mathbb R^{q_i})`$ with smooth weights $W_i$ and maps $f_i$.

Write $s=n(n+1)/2$. Flatten the $q_i$ coordinates into $d=\sum_iq_i$ potentials $Z_r$, each either unweighted or assigned to one of $a$ weight functions $W_{c(r)}$, and consider
```math
g=\sum_{r=1}^d W_{c(r)}\,(dZ_r)^2 .
```
Signed weights $W$ enlarge the attainable set; squared weights $W^2$ are Gromov's case. In Gromov's form $a+d=\sum_i(q_i+1)$.

Here a $k$-jet at $x$ consists of the partial derivatives $\partial^\alpha g_{ij}(x)$ with every entry of $\alpha$ less than $k$.

**Theorem 1 (lower bound).** Let $k>2n(a+d+1)$. If the set of $k$-jets at a point $x$ of metrics of this form, with smooth $W$ and $Z$ on an open set of $\mathbb R^n$ or with formal jets, has nonempty interior, then $a+d\ge s$. The same holds with squared weights; in grouped form,
```math
\sum_i(q_i+1)\ge \frac{n(n+1)}2 .
```
If $a+d<s$, the jets that are not attained form a dense set.

**Theorem 2 (twice the bound suffices).** Let $a=d=s$, with each potential carrying its own weight, so that $\sum_i(q_i+1)=2s$. Let $O\subset\mathbb R^n$ be open and $x\in O$.

1. With signed weights every $k$-jet at $x$ of a symmetric $2$-tensor is attained, both by formal jets and by smooth functions on $O$.
2. With squared weights the attained $k$-jets have nonempty interior.
3. For the linear potentials $Z=x_i$ and $Z=x_i+x_j$ ($i<j$), every smooth $g$ on $O$ whose coefficients in the basis $(dZ_r)^2$ are positive everywhere equals $\sum_rU_r^2(dZ_r)^2$ with smooth $U_r>0$ on all of $O$, and such $g$ exist.
4. Every conformally flat metric $e^{2\varphi}\sum_i dx_i^2$ on $O$ is realized with $a=1$, $d=n$.

Whether the squared-weight jets have nonempty interior when $s\le\sum_i(q_i+1)<2s$ is open.

## Proof

**Step 1. Finitely many inputs.** The $k$-jet of $\sum_rW_{c(r)}(dZ_r)^2$ at $x$ depends only on the jets of $W$ and $Z$ of bounded order, through a differentiable map between finite-dimensional spaces. (`factor`, `diff_finite`)

**Step 2. Counting dimensions.** For $a+d<s$ and $k>2n(a+d+1)$ the space of inputs has smaller dimension than the space of $k$-jets of symmetric $2$-tensors, which has dimension $`s\,k^n`$. (`box_gap`) The image of a differentiable map from a space of smaller dimension has dense complement. (`dense_missing`) So nonempty interior forces $a+d\ge s$. (`gromov75`)

**Step 3. Smooth and squared weights.** For smooth $W$ and $Z$ the $k$-jet of the metric equals the formal expression in the jets of $W$ and $Z$. (`prolongation`) Squares of smooth functions are smooth, and grouping columns by weight is a special assignment. (`smooth_bound`, `square_bound`, `grouped`) This proves Theorem 1. $\qquad\blacksquare$

**Step 4. A basis of squares.** The forms $dx_i^2$ and $(dx_i+dx_j)^2$ are a basis of quadratic forms, with explicit inverse coordinates. (`slotLinear`, `invBasis`, `invBasis_reconstruct`) Taking these as potentials, the weights are the coordinates of $g$ in this basis. So formal jets of weights realize every jet. (`gromov75_observe_surjective`) Smooth Taylor polynomials realize any prescribed jet of the weights. (`exists_smooth_taylor_jet`, `gromov75_smooth_actual_surjective`)

**Step 5. Positive coordinates.** Near a jet whose coordinates at order zero are positive, the square root is smooth, which gives an open set of attained jets for squared weights. (`gromov75_squared_jet_nonempty_interior`) Globally, $U_r$ is the square root of the $r$-th coordinate of $g$. (`gromov75_positive_cone_squared_weights`) For conformally flat metrics take $U=e^\varphi$ and $Z_i=x_i$. $\qquad\blacksquare$ (`gromov75_conformally_flat_realization`)

The bound $a+d=n+1<s$ for conformally flat metrics does not contradict Theorem 1, since these metrics form a set with empty interior.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/WeightedPullbacks/Statement.lean) | Weighted jets and the bound |
| [Proof.lean](lean/WeightedPullbacks/Proof.lean) | Dimension count for formal jets |
| [Smooth.lean](lean/WeightedPullbacks/Smooth.lean) | Smooth and squared weights |
| [Sufficiency.lean](lean/WeightedPullbacks/Sufficiency.lean) | Constructions with $a=d=s$ and conformally flat metrics |
| [Audit.lean](lean/WeightedPullbacks/Audit.lean) | The grouped bound, with axiom reports |
