# Cross-free maps on two three-tori

[De Leo, cross-free maps with two odd factors](https://arxiv.org/abs/2609.23172) defines cross-free maps by invertibility of the mixed Hessian ([Definition 1 and Remark 6](https://arxiv.org/pdf/2609.23172)) and constructs the cases $(2,2)$ and $(3,4)$. This folder treats the product of two three-tori, the case $(3,3)$.

**Theorem.** There are nine smooth functions $F_1,\dots,F_9$ on $\mathbb R^3\times\mathbb R^3$, each $2\pi$-periodic in all six coordinates $x=(x_0,x_1,x_2)$, $y=(y_0,y_1,y_2)$, such that at every point the $9\times9$ matrix
```math
\Big(\partial_{x_j}\partial_{y_k}F_i\Big)_{1\le i\le 9,\ (j,k)\in\{0,1,2\}^2}
```
is invertible, for every ordering of the nine columns $(j,k)$. So the mixed Hessians of $F_1,\dots,F_9$ span all $3\times3$ matrices at every point of $T^3\times T^3$.

## Proof

**Step 1. The construction.** Fix integer vectors $p_i,q_i\in\mathbb Z^3$ for $0\le i<4$, put $p_4=q_4=0$, and let $P_i=p_i\cdot x+q_i\cdot y$. Let $t=x_0+y_0$, $s=x_1+y_1$, take the four harmonics $h=(0,1,0),(1,-1,0),(1,0,0),(1,1,0)$ with $\theta_h=h_0t+h_1s$, and for each row $i$ set
```math
V_i=\sum_h(a_{ih}\cos\theta_h+b_{ih}\sin\theta_h),\qquad
U_i=\sum_h(d_{ih}\cos\theta_h-c_{ih}\sin\theta_h)
```
with integer coefficients. The nine functions are the real and imaginary parts of $e^{iP_i}(L+U_i+iV_i)$ for $0\le i<4$, together with $V_4$. They are smooth and periodic for every amplitude $L$. All integer data are fixed in `SearchDefs.lean` and in [search.py](experiments/search.py). (`F`, `periodic`)

**Step 2. Rotating the rows.** Differentiate, negate, and rotate each pair of rows by $-P_i$. With $A_i=p_i\otimes q_i$ and $D_{ih}=p_i\otimes h+h\otimes q_i$, the rotated real rows are $L A_i$ plus a bounded continuous function of $(t,s)$, and the rotated imaginary rows are exactly
```math
\sum_h (a_{ih}\cos\theta_h+b_{ih}\sin\theta_h)(A_i+h\otimes h)+(c_{ih}\cos\theta_h+d_{ih}\sin\theta_h)D_{ih}.
```
(`rotated_part`, `main`)

**Step 3. Reduction to a matrix on a two-torus.** The rotation and the division of the real rows by $L$ are a left multiplication of the mixed Hessian by a fixed matrix. The product is a matrix $M(1/L,t,s)$ whose upper rows are $A_i+L^{-1}(\text{correction})$ and whose lower rows are as in Step 2. Reordering the columns changes the determinant only by a sign, and a determinant of a product is the product of the determinants. So it suffices to show $\det M(1/L,t,s)\ne0$ for all $t,s$. (`transform_eq`, `sufficient`)

**Step 4. Compactness.** $M(r,t,s)$ is continuous in $(r,t,s)$ and $2\pi$-periodic in $t$ and $s$. Its value at $r=0$ is the leading matrix $M_0(t,s)$, with upper rows $A_i$. If $\det M_0(t,s)\ne0$ on the whole torus, then by compactness of $[0,2\pi]^2$ there is $L>0$ with $\det M(1/L,t,s)\ne0$ for all $t,s$. (`uniform`)

**Step 5. The leading determinant.** Multiply $M_0$ on the right by a fixed integer matrix $W$. The four upper rows become $[20I_4\ \ 0]$, since the last five columns of $W$ annihilate every $A_i$. The lower right $5\times5$ block is a trigonometric polynomial in $t,s$. Put $u=e^{it}$, $v=e^{is}$ and multiply each row by $2uv$. This gives a $5\times5$ matrix of polynomials in $u,v$ with Gaussian integer coefficients. (`product_top`, `product_bottom`, `lower_witness`, `ev_embed`)

The determinant of this polynomial matrix is computed exactly. Its coefficient at $u^5v^5$ has absolute value $904063749590016520000$. The sum of the absolute real and imaginary parts of all other coefficients is $270539220952779460000$. On $|u|=|v|=1$ the central term therefore dominates by the triangle inequality, so the determinant does not vanish. [search.py](experiments/search.py) computes the two numbers; Lean checks the inequality by kernel evaluation of the same determinant. (`det_eval`, `nonzero`, `residual_det`)

Hence $\det M_0(t,s)\ne0$ for all real $t,s$. (`leading_det`)

**Step 6. Conclusion.** Steps 3 to 5 give the theorem. $\qquad\blacksquare$ (`cross_free_three`)

**Remark.** This case is one input of the construction of cross-free maps for all pairs $m,n\ge2$ in [free tori](../../partial/de-leo-gromov-22-free-tori/). (`cross33`, `all_pairs`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/MixedHessian/Statement.lean) | The mixed Hessian matrix and the statement `ThreeByThree` |
| [Waves.lean](lean/MixedHessian/Waves.lean) | Periodic waves and their first and second derivatives |
| [Pair.lean](lean/MixedHessian/Pair.lean) | Rotation identity for one carrier and one harmonic |
| [Construct.lean](lean/MixedHessian/Construct.lean) | The nine functions and the rotated rows |
| [Compact.lean](lean/MixedHessian/Compact.lean) | A uniform amplitude by compactness |
| [Reduction.lean](lean/MixedHessian/Reduction.lean) | Reduction of the theorem to the leading determinant |
| [SearchDefs.lean](lean/MixedHessian/SearchDefs.lean) | Integer data and the leading matrix |
| [SearchCertifier.lean](lean/MixedHessian/SearchCertifier.lean) | Polynomial determinants and the dominant-coefficient test |
| [SearchTables.lean](lean/MixedHessian/SearchTables.lean) | The witness matrix and the residual polynomial matrix |
| [SearchBridge.lean](lean/MixedHessian/SearchBridge.lean) | Identification of the residual matrix with the trigonometric block |
| [SearchProof.lean](lean/MixedHessian/SearchProof.lean) | The leading determinant does not vanish |
| [Proof.lean](lean/MixedHessian/Proof.lean) | The theorem |
| [Audit.lean](lean/MixedHessian/Audit.lean) | The statement in full, with axiom report |
