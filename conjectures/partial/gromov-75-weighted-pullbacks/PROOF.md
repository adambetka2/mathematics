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

**Theorem 3 (sharp threshold at a point).** Suppose $n>0$ and every weight is used. For each fixed assignment the following are equivalent.

1. $a+d\ge s$.
2. Every formal symmetric tensor with positive definite value at the origin is a sum $\sum_r W_{c(r)}^2(dZ_r)^2$ of the indicated form with one choice of formal $W,Z$ for all orders and $W_i(0)>0$. An unweighted term has coefficient one.
3. At any fixed point of any open chart and any fixed $k>2n(a+d+1)$, the set of attainable $k$-jets has nonempty interior. This holds separately for smooth squared weights, smooth signed weights and formal signed weights.

Under the bound, smooth functions on the given chart realize every finite box cut from any tensor in item 2 at the chosen point. The functions may depend on the box. The proof does not give convergence of the formal solution, equality on a neighborhood or a decomposition on a whole manifold. The question about sums of conformally flat metrics also remains open.

## Proof

**Step 1. Finitely many inputs.** The $k$-jet of $\sum_rW_{c(r)}(dZ_r)^2$ at $x$ depends only on the jets of $W$ and $Z$ of bounded order, through a differentiable map between finite-dimensional spaces. (`factor`, `diff_finite`)

**Step 2. Counting dimensions.** For $a+d<s$ and $k>2n(a+d+1)$ the space of inputs has smaller dimension than the space of $k$-jets of symmetric $2$-tensors, which has dimension $`s\,k^n`$. (`box_gap`) The image of a differentiable map from a space of smaller dimension has dense complement. (`dense_missing`) So nonempty interior forces $a+d\ge s$. (`gromov75`)

**Step 3. Smooth and squared weights.** For smooth $W$ and $Z$ the $k$-jet of the metric equals the formal expression in the jets of $W$ and $Z$. (`prolongation`) Squares of smooth functions are smooth, and grouping columns by weight is a special assignment. (`smooth_bound`, `square_bound`, `grouped`) This proves Theorem 1. $\qquad\blacksquare$

**Step 4. A basis of squares.** The forms $dx_i^2$ and $(dx_i+dx_j)^2$ are a basis of quadratic forms, with explicit inverse coordinates. (`slotLinear`, `invBasis`, `invBasis_reconstruct`) Taking these as potentials, the weights are the coordinates of $g$ in this basis. So formal jets of weights realize every jet. (`gromov75_observe_surjective`) Smooth Taylor polynomials realize any prescribed jet of the weights. (`exists_smooth_taylor_jet`, `gromov75_smooth_actual_surjective`)

**Step 5. Positive coordinates.** Near a jet whose coordinates at order zero are positive, the square root is smooth, which gives an open set of attained jets for squared weights. (`gromov75_squared_jet_nonempty_interior`) Globally, $U_r$ is the square root of the $r$-th coordinate of $g$. (`gromov75_positive_cone_squared_weights`) For conformally flat metrics take $U=e^\varphi$ and $Z_i=x_i$. $\qquad\blacksquare$ (`gromov75_conformally_flat_realization`)

For $n\ge3$, the conformally flat example with $a+d=n+1<s$ in fixed conformal coordinates has empty interior among all high jets.

### Proof of Theorem 3

**Selecting the first and second derivatives.** Fix a coordinate $l$. Choose gradients $U_r$ spanning $\mathbb R^n$ so the weight forms $\sum_{c(r)=i}U_r^2$ and the forms $e_l\otimes p+p\otimes e_l$ together span a space of dimension at least $\min(n+a,s)$. Each new group can supply a square outside the span so far, since squares span all symmetric forms. A small perturbation gives the spanning condition on the gradients without losing rank. Choose normal Hessians $B_{ij}$ in the kernel of $v\mapsto\sum_r v_r U_r$. Their contractions with normal vectors can fill the remaining dimensions, since $d-n\ge s-n-a$. Each addition can be a rank-one quadratic form times a new orthogonal normal, keeping $\langle B_{ij},B_{kt}\rangle=\langle B_{ik},B_{jt}\rangle$. This identity makes the prescriptions $\langle C_{ijk},U_{\cdot t}\rangle=-\langle B_{ij},B_{kt}\rangle$ symmetric in the three derivative indices. With these third derivatives and weights one, the induced metric has positive definite value and zero first and second derivatives. (`weight_rank`, `perturb`, `shapes`, `flat_rich`)

**Finite jets.** Write $V$ for a variation of the potentials and $M_i=\sum_r\partial_i Z_r V_r$. At constant weights one the linearization in $Z$ is $\partial_i M_j+\partial_j M_i-2\langle\partial_{ij} Z,V\rangle$. Order derivative indices $\alpha$ by total degree, then by $\alpha_l$. A normal value of $\partial^\alpha V$ supplies the Hessian term. The derivatives of $V$ of degree $|\alpha|+1$ can prescribe the corresponding derivatives of $M$, supported at $\alpha+e_l$. Together with the weight variations these give any desired correction at $\alpha$, leaving earlier indices and other indices tied in the order unchanged. This gives a surjective derivative on each finite box. The finite-dimensional submersion theorem and smooth Taylor polynomials give the claimed interior. (`pulse`, `onto`, `jet_interior`)

**Passing to all orders.** The rank condition for the analogous linearization with variable weights is open. The submersion at the flat initial metric therefore realizes nearby metric two-jets while retaining this condition. At degree $m\ge3$, products of two corrections to first derivatives have degree at least $2m-2>m$. Hence the linear correction also works for the nonlinear equation up to degree $m$. Proceed through the finite layers in order. Each input coefficient stabilizes, so their limits solve all the equations at once. (`nonlinear_pulse`, `formal_limit`)

**Arbitrary positive definite constant term.** A linear change of variables using positive definite square roots identifies the desired constant term with that of the initial metric. Dilation $g(x)\mapsto g(rx)$ brings the first two derivatives into the neighborhood above. Undo the dilation by replacing $Z(x)$ with $rZ(x/r)$ and $W(x)$ with $W(x/r)$, then undo the linear change. Smooth Taylor realization now works for every finite box. Conversely, universality would realize an open set of high jets with positive definite value, so Theorem 1 forces the bound. (`universal`, `necessary`, `all_orders`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/WeightedPullbacks/Statement.lean) | Weighted jets and the bound |
| [Proof.lean](lean/WeightedPullbacks/Proof.lean) | Dimension count for formal jets |
| [Smooth.lean](lean/WeightedPullbacks/Smooth.lean) | Smooth and squared weights |
| [Sufficiency.lean](lean/WeightedPullbacks/Sufficiency.lean) | Constructions with $a=d=s$ and conformally flat metrics |
| [Audit.lean](lean/WeightedPullbacks/Audit.lean) | The grouped bound, with axiom reports |
| [JetInterior.lean](lean/WeightedPullbacks/JetInterior.lean) and [FormalMetrics.lean](lean/WeightedPullbacks/FormalMetrics.lean) | Statements for a single point |
| [Submersion.lean](lean/WeightedPullbacks/Submersion.lean) | Sharp interior criterion |
| [FlatMetric.lean](lean/WeightedPullbacks/FlatMetric.lean) and [JetLimit.lean](lean/WeightedPullbacks/JetLimit.lean) | Flat initial data and extension to every order |
| [MetricThreshold.lean](lean/WeightedPullbacks/MetricThreshold.lean) and [MetricAudit.lean](lean/WeightedPullbacks/MetricAudit.lean) | Formal equivalence, smooth finite realization and axiom checks |
