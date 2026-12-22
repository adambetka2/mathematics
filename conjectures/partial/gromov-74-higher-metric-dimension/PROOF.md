# Target dimension for second-order isometric data

[Gromov, question 74](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) asks for the minimum target dimension of higher-order isometric maps as a function of regularity. This folder settles the jet-counting form of the question for second-order data: realizing an open set of jets needs $q\ge s_{n,2}+s_{n,4}$, a strict inequality suffices, and equality suffices for $n=1$.

For $f\colon O\to\mathbb R^q$ on an open set $O\subseteq\mathbb R^n$ let $\Psi_2(f)=(g,K)$ with
```math
g_{ij}=\langle\partial_if,\partial_jf\rangle,\qquad
K_{ijkl}=\tfrac13\big(\langle\partial_{ij}f,\partial_{kl}f\rangle+\langle\partial_{ik}f,\partial_{jl}f\rangle+\langle\partial_{il}f,\partial_{jk}f\rangle\big).
```
Let $s_{n,d}=\binom{n+d-1}{d}$ and $q_n=s_{n,2}+s_{n,4}$, the number of independent entries of $(g,K)$. For $k\ge1$ and $x\in O$ let $J_k(f)(x)$ be the list of derivatives $\partial^ag$ and $\partial^aK$ at $x$ over all multi-indices $a$ with every $a_i<k$.

**Theorem.**

1. If $k>2n(q+1)$ and the set $`\{J_k(f)(x)\}`$, over smooth $f\colon O\to\mathbb R^q$, has nonempty interior, then $q\ge q_n$. The same holds for formal jets of $f$. For $q<q_n$ the missing jets are dense.
2. If $q>q_n$, the set $`\{J_k(f)(x)\}`$ has nonempty interior for every $k$, every open $O$ and every $x\in O$.
3. For $n=1$, $q_1=2$, and the set has nonempty interior for $q=2$ and every $k$. So for $n=1$ it has nonempty interior for all large $k$ if and only if $q\ge2$. Moreover, if $G,K$ are smooth on $\mathbb R$ with $G>0$ and $(G')^2<4GK$, there is a smooth plane curve $\gamma$ with $|\gamma'|^2=G$ and $|\gamma''|^2=K$.
4. Given such pairs $(G_i,K_i)$ for $i=1,\dots,n$, there is a smooth $F\colon\mathbb R^n\to\mathbb R^{2n}$ with $`\Psi_2(F)=\big(\sum_iG_i(x_i)\,dx_i^2,\ \sum_iK_i(x_i)\,dx_i^4\big)`$.

Whether equality $q=q_n$ suffices for $n\ge2$ is open.

## Proof

**Step 1. Truncation.** The box jet $J_k$ of $(g,K)$ depends only on the derivatives $\partial^bf$ with every $b_i<k+2$. So it factors through a polynomial map from $\mathbb R^{q(k+2)^n}$ to $\mathbb R^{q_nk^n}$. (`agrees`, `factor`, `diff_observe`)

**Step 2. Counting.** If $k>2n(q+1)$ then $q(k+2)^n<(q+1)k^n$, which is at most $q_nk^n$ when $q<q_n$. A differentiable map from a space of smaller dimension has an image with dense complement, so it has no interior. This proves item 1 for formal jets; for example $n=2$, $q=7$, $k=33$. (`box_gap`, `dense_missing`, `gromov74`)

**Step 3. Smooth maps.** The box jet of $\Psi_2(f)$ at $x$ equals the formal box jet computed from the Taylor coefficients of $f$ at $x$, so item 1 holds for smooth maps. (`prolongation`, `smooth_bound`)

**Step 4. Above the threshold.** For $q>q_n$ there is an open dense family of maps near which $\Psi_2$ is open in the compact $C^\infty$ sense; this is the sharp openness of [higher-order PDE](../gromov-higher-order-pde/) (`higher_isometric_sharp_openness`). Pick a map $Y$ of that family. Perturbing the target $\Psi_2(Y)$ by a bump times a Taylor polynomial at $x$ moves its box jet through a whole neighbourhood, and each small perturbation is realized by a smooth map. This gives item 2. (`gromov74_smooth_nonempty_interior_above_threshold`, `gromov74_observe_nonempty_interior_above_threshold`)

**Step 5. The line.** Write $\gamma'=re^{i\varphi}$ with $r=\sqrt G$. Then $|\gamma''|^2=r'^2+r^2\varphi'^2$, so one needs $\varphi'=\sqrt{(K-r'^2)/G}$. Since $r'=G'/(2\sqrt G)$, the radicand is positive exactly when $(G')^2<4GK$. Integrating $\varphi'$ and then $\gamma'$ gives the curve. (`gromov74_dim1_global_polar`) The jets with $G(x)>0$ and $G'(x)^2<4G(x)K(x)$ form a nonempty open set. Each of them is realized with $q=2$ by applying the construction to functions with these Taylor coefficients at $x$, which with Step 3 gives item 3. (`gromov74_dim1_equality_jet_open`, `gromov74_dim1_equality_observe_open`, `gromov74_iff_dim1`)

**Step 6. Products.** Put the curves of Step 5 for $(G_i,K_i)$ in separate coordinate planes, each depending only on $x_i$. All mixed terms of $g$ and $K$ vanish. $\qquad\blacksquare$ (`gromov74_product_curves`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/JetDimension/Statement.lean) | The box jets of $(g,K)$ and the statement of the bound |
| [Proof.lean](lean/JetDimension/Proof.lean) | Truncation, counting and the formal bound |
| [Smooth.lean](lean/JetDimension/Smooth.lean) | Prolongation and the bound for smooth maps |
| [Sufficiency.lean](lean/JetDimension/Sufficiency.lean) | Openness above the threshold, the case $n=1$ and products of curves |
| [Audit.lean](lean/JetDimension/Audit.lean) | The statements in full, with axiom reports |
