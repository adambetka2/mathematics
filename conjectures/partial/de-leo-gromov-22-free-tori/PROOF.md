# Free maps of all tori

[Gromov, question 22](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf) asks for free maps of tori of dimension at least two into the critical dimension $n(n+3)/2$. [De Leo](https://arxiv.org/abs/2609.23172) answers it ([Theorem 1 and Lemmas 4–5](https://arxiv.org/pdf/2609.23172)) with cross-free products, quaternionic seeds and induction. This folder formalizes that scheme with different seeds, and also settles the case of cross-free maps left open in [De Leo, Remark 6](https://arxiv.org/pdf/2609.23172#page=3).

Work on $\mathbb R^n$ with functions that are smooth and $2\pi$-periodic in every coordinate, that is, functions on $T^n=\mathbb R^n/(2\pi\mathbb Z)^n$. A map $F=(F_1,\dots,F_N)\colon T^n\to\mathbb R^N$ is free if at every point the $n+n(n+1)/2$ vectors
```math
\partial_iF(x),\qquad \partial_i\partial_jF(x)\quad(i\le j)
```
are linearly independent in $\mathbb R^N$. On $T^m\times T^n$ with coordinates $x\in T^m$, $y\in T^n$, a map $W\colon T^m\times T^n\to\mathbb R^{mn}$ is cross-free if at every point the $mn$ mixed vectors $\partial_{x_i}\partial_{y_j}W$ are linearly independent. Lean states both conditions in the dual form: every prescribed value of the derivatives is reached by some linear combination of the components. No injectivity of the map is required.

**Theorem 1.** For every $n\ge1$ there is a free map $T^n\to\mathbb R^{n(n+3)/2}$.

**Theorem 2.** For $m,n\ge1$ a cross-free map $T^m\times T^n\to\mathbb R^{mn}$ exists if and only if $m\ge2$ and $n\ge2$.

## Proof

**Step 1. No circle factor.** Suppose $n=1$ and $W$ is cross-free. Take one component $W_a$. The function $\partial_yW_a$ is periodic, so it has a maximum on the compact torus, where all its derivatives vanish. There $\partial_{x_i}\partial_yW_a=0$ for every $i$, so one coordinate of all $m$ mixed vectors vanishes and they cannot be independent. The case $m=1$ follows by exchanging the factors. (`Periodic.stationary`, `no_circle`, `cross_swap`)

**Step 2. Modulated waves.** Let $`n\in\{2,3\}`$, coordinates $x_0,x_1$ on $T^2$ and $y_1,\dots,y_n$ on $T^n$, and $t=x_1+\sum_jy_j$. For periodic $U_i,V_i$ and a constant $N$ take the real and imaginary parts of
```math
W_i=e^{\mathrm i(x_0+y_i)}\big(N+U_i(t)+\mathrm iV_i(t)\big),\qquad i=1,\dots,n .
```
Rotating each output pair by $e^{-\mathrm i(x_0+y_i)}$ and dividing the $x_0$ mixed columns by $N$ gives a matrix that depends only on $t$ and $z=1/N$. (`modR`, `modI`, `mod_rotate`, `rotated`) At $z=0$ it is
```math
\begin{pmatrix}
-I & (-V_i'\delta_{ij}+U_i'')_{ij}
\\ 0 & (U_i'\delta_{ij}+V_i'')_{ij}
\end{pmatrix}.
```
If the lower right block is invertible for every $t$, continuity and compactness of $[0,2\pi]$ give one $N$ for which the full matrix is invertible at every $t$. Then $W$ is cross-free. (`large`, `seed_cross`)

**Step 3. Seeds.** With $s=\sin t$ and $c=\cos t$ the following periodic functions make the lower right determinant identically $1$. (`seed2`, `seed3`)

| $n$ | $U$ | $V$ |
| --- | --- | --- |
| 2 | $(s-c,\ s+c)$ | $(s,\ -s)$ |
| 3 | $(s,\ -c,\ s-c)$ | $(\cos 2t/4,\ -\cos 2t/4,\ c+s-\sin 2t/2)$ |

So cross-free maps exist for $(2,2)$ and $(2,3)$. (`cross22`, `cross23`) These trigonometric seeds replace the quaternionic formulas of the paper.

**Step 4. All pairs.** Cross-free maps for $(a,b)$ and $(a,d)$ combine into one for $(a,b+d)$, since the two second factors have no mixed derivatives with each other. (`cross_add`) From $(a,2)$ and $(a,3)$ one gets $(a,n)$ for all $n\ge2$. (`cross_generate`) This gives $(2,n)$ for all $n\ge2$. (`cross_all`) The case $(3,3)$ is the [cross-free map on two three-tori](../../solved/de-leo-cross-free-odd-tori/). With symmetry this gives every $(m,n)$ with $m,n\ge2$, and with Step 1 it proves Theorem 2. (`cross33`, `all_pairs`, `cross_iff`)

**Step 5. Products.** Let $F$ be free on $T^m$, $G$ free on $T^n$ and $W$ cross-free on $T^m\times T^n$. Then $(F(x),G(y),W(x,y))$ is free on $T^{m+n}$. Given target values, first choose the coefficients of $W$ to match all mixed second derivatives, which $F$ and $G$ do not see. Then $F$ fits the remaining first derivatives and second derivatives in $x$, and $G$ those in $y$. The dimensions add up, since
```math
\tfrac{m(m+3)}2+\tfrac{n(n+3)}2+mn=\tfrac{(m+n)(m+n+3)}2 .
```
(`product_free`, `combine`)

**Step 6. Low dimensions.** For $n=1$ the circle $(\cos x,\sin x)$ is free. (`free1`) For $n=2$ the order-two case of [critical $`k`$-free maps of the two-torus](../../solved/de-leo-k-free-tori/) gives a free map into $\mathbb R^5$; its $5\times5$ jet matrix has a certified nonzero determinant. (`two_free`, `free2`) For $n=3$, with $s=\sin z$ and $c=\cos z$, take the four coordinates of the circles in $x$ and $y$, the real and imaginary parts of
```math
e^{\mathrm i(x+y)}\big(8+s+c+\mathrm i(-1+2s-2c)\big),\qquad e^{\mathrm i(x-y)}\big(-2+c+\mathrm is\big),
```
and the final coordinate $c$. In a linear dependence among the nine jet vectors the circle rows remove four unknowns, and the remaining five equations force all coefficients to vanish. (`rank5`, `nonsing`, `three`)

**Step 7. Induction.** For $n\ge4$ apply Step 5 with $m=2$ and $n-2\ge2$, using the cross-free map $(2,n-2)$ of Step 4 and the free maps of dimensions $2$ and $n-2$. This proves Theorem 1. The step from $3$ to $5$ uses $(2,3)$, so no separate five-dimensional seed is needed, and the induction does not use the case $(3,3)$. $\qquad\blacksquare$ (`all_of_three`, `gromov22`, `standard_torus`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/FreeTori/Statement.lean) | Periodic functions, free and cross-free maps, the statement `Gromov22` |
| [Pull.lean](lean/FreeTori/Pull.lean) | Derivatives of functions pulled back along coordinate maps |
| [Loop.lean](lean/FreeTori/Loop.lean) | Periodic functions of one variable and the seed condition |
| [Modulation.lean](lean/FreeTori/Modulation.lean) | Modulated waves and their derivatives |
| [Limit.lean](lean/FreeTori/Limit.lean) | One large $N$ for all $t$ |
| [Cross.lean](lean/FreeTori/Cross.lean) | Rotation of the mixed Hessian and cross-free maps from seeds |
| [Seeds.lean](lean/FreeTori/Seeds.lean) | The seeds for $n=2,3$ |
| [Add.lean](lean/FreeTori/Add.lean) | Additivity in the second factor |
| [Product.lean](lean/FreeTori/Product.lean) | Free maps of products |
| [Two.lean](lean/FreeTori/Two.lean) | The free map of $T^2$ |
| [ThreeRank.lean](lean/FreeTori/ThreeRank.lean) | The five-equation rank lemma |
| [ThreeCalc.lean](lean/FreeTori/ThreeCalc.lean) | Derivatives of the three-dimensional seed |
| [Three.lean](lean/FreeTori/Three.lean) | The free map of $T^3$ |
| [Induction.lean](lean/FreeTori/Induction.lean) | The circle, cross-free maps $(2,n)$, and the induction |
| [Proof.lean](lean/FreeTori/Proof.lean) | Theorem 1, also on standard coordinate labels |
| [AllPairs.lean](lean/FreeTori/AllPairs.lean) | Symmetry, the case $(3,3)$ and all pairs |
| [Classification.lean](lean/FreeTori/Classification.lean) | Theorem 2 |
| [Audit.lean](lean/FreeTori/Audit.lean) | Theorem 1 in full, with axiom reports |
