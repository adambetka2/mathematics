# Target dimension for higher isometric jets

[Gromov, question 74](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) asks for the minimum target dimension of higher-order isometric maps as a function of regularity. For smooth maps, the threshold for an open set of finite jets of the quotient forms is
$$Q(n,m)=\sum_{j=1}^m\binom{n+2j-1}{2j}.$$
This holds for every $n,m\ge1$. The theorem concerns derivatives at one point. Realizing every prescribed field on a neighborhood or a manifold, with the regularities in the source, remains a separate problem.

## Quotient forms in the source

For an open $O\subset\mathbb R^n$, $f:O\to\mathbb R^q$, take all positive order derivatives through order $j-1$ and let $P_{j-1}$ project orthogonally onto their span. The order $j$ data are
$$H_j=\mathrm{Sym}\,\langle (I-P_{j-1})D^jf,(I-P_{j-1})D^jf\rangle,$$
with the average over all permutations of the $2j$ indices. These are the pushforwards to the graded quotients in the Euclidean case. At $j=2$ the tensor uses normal acceleration. Fix $x\in O$ and take all partial derivatives of these data at $x$ with each coordinate of the multi-index below $k$.

**Theorem** (`quotient_threshold`). Among smooth maps with graded coefficients smooth at $x$, the image has nonempty interior for every $k$ if $q\ge Q(n,m)$. For $k>(q+1)nm$ the converse holds. Both statements also hold with all distinct positive-order derivative vectors through order $m$ required to be linearly independent at $x$. In fact, for $k>2(m-1)$ every map realizing an interior point must already have this independence (`forced_rank`).

**Proof.** First use the fixed-coordinate calculation below. Denote the derivative of order $c$ of $\langle D^af,D^bf\rangle$ by $M(a,b,c)$, with positive $|a|,|b|$. The difference of these quantities for two input arrays satisfies the product rule. Once all differences at lower $|a|+|b|$ vanish, moving a single index from $a$ to $b$ changes the sign, at fixed $a+b$ and $c$. Symmetry forces every odd total to vanish. At an even total $2j$, the differences with $|a|=|b|=j$ are equal to their fully symmetric mean. This inductively recovers the mixed products from the earlier symmetric data with a budget on $|a|+|b|+|c|$ (`RawSame.recover`, `RawSame.top`).

On the independent locus subtract the lower projection by successive orthogonalization. The order $j$ correction uses only products of total order below $2j$ and their derivatives. Its differentiated rational expression agrees with the actual chart derivatives and is smooth wherever the lower derivatives are independent (`projection_pair`, `change_eq`, `quotient_eq`). The submersion point from Step 7 can be perturbed to a point of independence by avoiding a finite spectrum (`free_seed`).

Use a larger box with side $K>2m+nk$, correcting levels in descending order only in slots of total cost $2j+|c|<K$. Each correction $C$ depends just on earlier output levels, which are still unchanged. If $F$ maps neighborhoods of $x$ onto neighborhoods of $F(x)$, first solve $F(u)=y+C(x)$ near $x$ and then $F(v)=y+C(u)$. The earlier outputs agree, so $C(v)=C(u)$ and $(F-C)(v)=y$. Restrict to the original box and realize the finite input by Taylor polynomials (`open_shift`, `normal_interior`).

For the converse proceed upwards in $j$. From interior data subtract a small positive symmetric increment at level $j$ in the value slot alone. Use a sum of $2j$-th powers of linear forms whose $j$-th powers span. Both outputs are interior. By induction the lower derivatives are independent, so the recovery argument applies. The difference of the full Gram matrices through $j$ vanishes except for this positive definite increment on the top block. This forces independence through $j$ for every realization. Thus interior data factor through the smooth locus of a map on $q(k+m)^n$ coordinates. For $k>(q+1)nm$ and $q<Q$ this is less than $Qk^n$. The Hausdorff dimension bound rules out interior (`Change.force`, `normal_lower`).

## Fixed-coordinate calculation

For $f\colon O\to\mathbb R^q$ on an open set $O\subseteq\mathbb R^n$ let $\Psi_2(f)=(g,K)$ with
```math
g_{ij}=\langle\partial_if,\partial_jf\rangle,\qquad
K_{ijkl}=\tfrac13\big(\langle\partial_{ij}f,\partial_{kl}f\rangle+\langle\partial_{ik}f,\partial_{jl}f\rangle+\langle\partial_{il}f,\partial_{jk}f\rangle\big).
```
Let $s_{n,d}=\binom{n+d-1}{d}$ and $q_n=s_{n,2}+s_{n,4}$, the number of independent entries of $(g,K)$. For $k\ge1$ and $x\in O$ let $J_k(f)(x)$ be the list of derivatives $\partial^ag$ and $\partial^aK$ at $x$ over all multi-indices $a$ with every $a_i<k$.

**Theorem**

1. If $k>2n(q+1)$ and the set $`\{J_k(f)(x)\}`$, over smooth $f\colon O\to\mathbb R^q$, has nonempty interior, then $q\ge q_n$. The same holds for formal jets of $f$. For $q<q_n$ the missing jets are dense.
2. If $q>q_n$, the set $`\{J_k(f)(x)\}`$ has nonempty interior for every $k$, every open $O$ and every $x\in O$.
3. For $n=1$, $q_1=2$, and the set has nonempty interior for $q=2$ and every $k$. So for $n=1$ it has nonempty interior for all large $k$ if and only if $q\ge2$. Moreover, if $G,K$ are smooth on $\mathbb R$ with $G>0$ and $(G')^2<4GK$, there is a smooth plane curve $\gamma$ with $|\gamma'|^2=G$ and $|\gamma''|^2=K$.
4. Given such pairs $(G_i,K_i)$ for $i=1,\dots,n$, there is a smooth $F\colon\mathbb R^n\to\mathbb R^{2n}$ with $`\Psi_2(F)=\big(\sum_iG_i(x_i)\,dx_i^2,\ \sum_iK_i(x_i)\,dx_i^4\big)`$.

5. Equality $q=q_n$ suffices for every $n\ge1$ and every $k$. More generally, for the fixed-coordinate data obtained by fully symmetrizing the pairings at orders $1,\ldots,m$ the threshold is $Q=\sum_{j=1}^m s_{n,2j}$, with necessity when $k>(q+1)nm$. This holds for both smooth maps and formal arrays. See [the precise statements](lean/JetDimension/HigherJets.lean).

## Proof

**Step 1. Truncation.** The box jet $J_k$ of $(g,K)$ depends only on the derivatives $\partial^bf$ with every $b_i<k+2$. So it factors through a polynomial map from $\mathbb R^{q(k+2)^n}$ to $\mathbb R^{q_nk^n}$. (`agrees`, `factor`, `diff_observe`)

**Step 2. Counting.** If $k>2n(q+1)$ then $q(k+2)^n<(q+1)k^n$, which is at most $q_nk^n$ when $q<q_n$. A differentiable map from a space of smaller dimension has an image with dense complement, so it has no interior. This proves item 1 for formal jets; for example $n=2$, $q=7$, $k=33$. (`box_gap`, `dense_missing`, `gromov74`)

**Step 3. Smooth maps.** The box jet of $\Psi_2(f)$ at $x$ equals the formal box jet computed from the Taylor coefficients of $f$ at $x$, so item 1 holds for smooth maps. (`prolongation`, `smooth_bound`)

**Step 4. Above the threshold.** For $q>q_n$ there is an open dense family of maps near which $\Psi_2$ is open in the compact $C^\infty$ sense; this is the sharp openness of [higher-order PDE](../gromov-higher-order-pde/) (`higher_isometric_sharp_openness`). Pick a map $Y$ of that family. Perturbing the target $\Psi_2(Y)$ by a bump times a Taylor polynomial at $x$ moves its box jet through a whole neighbourhood, and each small perturbation is realized by a smooth map. This gives item 2. (`gromov74_smooth_nonempty_interior_above_threshold`, `gromov74_observe_nonempty_interior_above_threshold`)

**Step 5. The line.** Write $\gamma'=re^{i\varphi}$ with $r=\sqrt G$. Then $|\gamma''|^2=r'^2+r^2\varphi'^2$, so one needs $\varphi'=\sqrt{(K-r'^2)/G}$. Since $r'=G'/(2\sqrt G)$, the radicand is positive exactly when $(G')^2<4GK$. Integrating $\varphi'$ and then $\gamma'$ gives the curve. (`gromov74_dim1_global_polar`) The jets with $G(x)>0$ and $G'(x)^2<4G(x)K(x)$ form a nonempty open set. Each of them is realized with $q=2$ by applying the construction to functions with these Taylor coefficients at $x$, which with Step 3 gives item 3. (`gromov74_dim1_equality_jet_open`, `gromov74_dim1_equality_observe_open`, `gromov74_iff_dim1`)

**Step 6. Products.** Put the curves of Step 5 for $(G_i,K_i)$ in separate coordinate planes, each depending only on $x_i$. All mixed terms of $g$ and $K$ vanish. (`gromov74_product_curves`)

**Step 7. Equality and higher orders.** Use the jet of $(\exp(u_r\cdot x))_r$ and vary entry $r$ by $\exp((t-u_r)\cdot x)$. The response in each component and derivative $\alpha$ is a coefficient times $t^\alpha$. At $t=0$ the coefficients for the different components are distinct monomials in $u_r$ times $2(-1)^j$. Choose $Q$ points $u_r$ for which they span. This persists near $t=0$. Every functional annihilating the derivative therefore vanishes by a polynomial identity in $t$. Apply the finite-dimensional submersion theorem and finite Taylor realization. The lower bound uses the same truncation as Steps 1 and 2, with $k+m$ replacing $k+2$. (`higher_threshold`, `second_threshold`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/JetDimension/Statement.lean) | The box jets of $(g,K)$ and the statement of the bound |
| [Proof.lean](lean/JetDimension/Proof.lean) | Truncation, counting and the formal bound |
| [Smooth.lean](lean/JetDimension/Smooth.lean) | Prolongation and the bound for smooth maps |
| [Sufficiency.lean](lean/JetDimension/Sufficiency.lean) | Openness above the threshold, the case $n=1$ and products of curves |
| [Audit.lean](lean/JetDimension/Audit.lean) | The statements in full, with axiom reports |
| [SecondOrder.lean](lean/JetDimension/SecondOrder.lean) | Equality for the existing second-order pair |
| [SmoothJets.lean](lean/JetDimension/SmoothJets.lean) | All fixed-coordinate orders and dimensions |
| [QuotientJets.lean](lean/JetDimension/QuotientJets.lean) | Orthogonal quotients and threshold statement |
| [QuotientThreshold.lean](lean/JetDimension/QuotientThreshold.lean) | Equivalence for the projected data |
| [QuotientAudit.lean](lean/JetDimension/QuotientAudit.lean) | Expanded statement and axiom checks |
