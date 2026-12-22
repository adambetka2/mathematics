# Global isometric embeddings near an embedded metric

[Yang and Wang, Theorem 1.1](https://hexagonmath.org/pdf/2611.00153v1) ([abstract](https://hexagonmath.org/2611.00153v1)) states that every compact Riemannian manifold of dimension $n$ has a smooth isometric embedding into $\mathbb R^{s_n+28}$, $s_n=n(n+1)/2$. Their [Lean development](https://github.com/yang-wc25/global-embedding-lean) treats parallelizable sources and their [critical-dimension project](https://github.com/yang-wc25/global-isometric-embedding-lean) is a blueprint. This folder states Theorem 1.1 in Lean and proves it for nearby metrics and in trivial dimensions. For arbitrary metrics it proves the isometric embedding theorem of Nash without a bound on the dimension.

Let $M$ be a compact Hausdorff smooth manifold of dimension $n$ without boundary. A smooth map $Y\colon M\to\mathbb R^q$ realizes a tensor $g$ if $Y$ is smooth, has injective tangent maps, is a homeomorphism onto its image, and $Y^*\delta=g$ in every chart. A jet test is a finite family of compact sets, each inside one chart. Two tensors or maps are within $\varepsilon$ to order $k$ on a test if their $k$-jets differ by less than $\varepsilon$ at every point of every set of the test.

**Open.** The statement `YangWang`: every Riemannian metric on $M$ is realized in $\mathbb R^{s_n+28}$. It is proved below only when $n=0$ or $M$ is empty.

**Theorem (Nash).** Every Riemannian metric on $M$ is realized in $\mathbb R^q$ for some $q$. The $q$ produced depends on the metric.

**Result.** Let $n\ge1$ and $q>s_n$.

1. Margin. Let $X\colon M\to\mathbb R^q$ be a smooth embedding and $a,b>0$. There are a jet test covering $M$ and $r\in(0,a]$ such that every smooth $Y$ within $r$ of $X$ to first order satisfies, for all $x,y\in M$,

   $`\displaystyle |Y(x)-X(x)|\le a,\qquad |(Y-X)(x)-(Y-X)(y)|\le b\,|X(x)-X(y)| .`$

   If $b<1$ this gives $|Y(x)-Y(y)|\ge(1-b)|X(x)-X(y)|$, so $Y$ is injective.
2. Correction. There is a set $U$ of immersions, open and dense in the strong Whitney topology, with the following property. For every embedding $X\in U$ and all $a>0$, $0<b<1$, there are a jet test, an order $k$ and a tolerance $\varepsilon>0$ such that every smooth tensor $g$ within $\varepsilon$ to order $k$ of $X^*\delta$ is realized by an embedding $Y$ with the bounds of part 1.
3. Two steps. Starting from any smooth embedding $X$, one can first move to an embedding $Z\in U$ with the bounds of part 1, and then correct. The metrics near $Z^*\delta$ are realized by embeddings $Y$ with $|Y-X|\le2a$ and $|Y(x)-Y(y)|\ge(1-b)^2|X(x)-X(y)|$.
4. Global consequences in $\mathbb R^{s_n+28}$. If $M$ is nonempty there is an embedding $Z\colon M\to\mathbb R^{s_n+28}$ with Riemannian induced metric and a jet neighbourhood of $`Z^*\delta`$ in which every smooth tensor is realized in $`\mathbb R^{s_n+28}`$. Scaling gives an open cone: for every $`\alpha>0`$, every smooth tensor within $`\alpha\varepsilon`$ of $`\alpha Z^*\delta`$ is realized. The same holds around a small perturbation of any embedding into $\mathbb R^{q_0}$ with $q_0\le s_n+28$, padded by zeros.
5. Sums. If $g_1$ is realized in $\mathbb R^{q_1}$ and $X_2\colon M\to\mathbb R^{q_2}$ is any smooth map, then $g_1+X_2^*\delta$ is realized in $\mathbb R^{q_1+q_2}$, and in $\mathbb R^{s_n+28}$ when $q_1+q_2\le s_n+28$.
6. Uniformity. Let $Z_t$, $t\in P$, be embeddings indexed by a compact space, continuous in $C^1$ with metrics continuous in $C^\infty$, each having the property of part 2. Then one jet test, one order and one tolerance serve all $t$. Every scaling ray $tZ$, $t\in[r_1,r_2]$ with $r_1>0$, satisfies the continuity hypotheses, and for a suitable embedding $Z\colon M\to\mathbb R^{s_n+28}$ one budget serves the whole ray.
7. Rates. If centers $Z_j$ with tolerances $\varepsilon_j$ approximate $g$ with errors $e_j$ and $e_j/\varepsilon_j\to0$, then $g$ is realized for all large $j$. This holds when $`\varepsilon_j\ge c\,(j+1)^{-\beta}`$ and $`e_j\le C\,(j+1)^{-\alpha}`$ with $\alpha>\beta$.

What is missing for $\mathbb R^{s_n+28}$ is to reach an arbitrary metric without extra dimensions. The tolerance in part 2 is existential and may shrink with the center. Compactness of $M$ alone does not make a family of centers compact, nor does it show that the errors of a high-frequency construction beat these tolerances. Part 7 isolates the rate that would be needed.

## Proof

**Step 1. Margin.** Around each point the embedding $X$ has a local retraction from a neighbourhood of its image, as in [ambient diffeomorphisms](../gromov-33-ambient-diffeomorphisms/). Finitely many of these cover the compact image. A smooth partition of unity in $\mathbb R^q$ subordinate to them extends the displacement $Y-X$ to an ambient function whose derivative is at most $b$ when $Y-X$ is small to first order on a finite test. This gives the chord estimate, and the sup bound follows by shrinking $r$. (`margin`, `Margin.lower`, `Margin.injective`)

**Step 2. Correction.** Take $U$ from the [local openness of the induced metric map](../de-leo-smooth-openness/). For $X\in U$ and every Whitney neighbourhood $V$ of $X$ there is a Whitney neighbourhood $W$ of $X^*\delta$ such that every smooth tensor in $W$ is the metric of an immersion in $V\cap U$. On a compact source a Whitney neighbourhood contains a jet-test neighbourhood, and conversely. (`finite_test`, `realize_test`) With the radius of Step 1 this gives the budget of part 2. (`budgets`) A smooth injective immersion of a compact space is an embedding. (`corrected`, `smooth_iff`, `tangent_injective`)

**Step 3. Two steps.** $U$ is dense, so $X$ has a member $Z$ of $U$ within the radius of Step 1. Then $Z$ is an embedding with margin $b$, and Step 2 applies at $Z$. The triangle inequality gives $2a$, and two margins give $(1-b)^2$. (`two_steps`)

**Step 4. Dimension.** For $q>s_n$ and $q>2n$ a compact $M$ has a smooth embedding into $\mathbb R^q$, by the project's Whitney construction. (`seed`) Since $2n<s_n+28$ for every $n$, this applies in $\mathbb R^{s_n+28}$. (`surplus`) If $n=0$ or $M$ is empty every tensor is realized trivially. (`trivial_source`) The induced metric of an immersion is Riemannian. (`induced`) Steps 3 and 4 give the neighbourhood in part 4. (`neighborhood`)

**Step 5. Scaling, padding, sums.** If $Y$ realizes $g$, then $`\sqrt\alpha\,Y`$ realizes $\alpha g$, and budgets scale accordingly. (`realizes_scale`, `controls_scale`, `realizable_open_cone`) Padding by zero coordinates preserves realization. (`realizes_pad`, `open_cone_around_embedded`) The map $(Y_1,X_2)$ pulls back $g_1+X_2^*\delta$, and it is an embedding because $Y_1$ is. (`realizes_add_pullback`, `realizes_add_pullback_yangWang`)

**Step 6. Uniformity.** Each $t$ has a budget for $a/2$, $b/2$ and a neighbourhood on which $Z_u$ stays within its first-order radius and $Z_u^*\delta$ within half its tolerance. Finitely many such neighbourhoods cover $P$. Merging their tests and taking the largest order and smallest tolerance gives one budget for all $t$. (`combine`, `uniform`) A scaling ray satisfies the continuity hypotheses. (`scalingRay_family`, `uniform_scaling_ray`)

**Step 7. Rates.** Once $e_j<\varepsilon_j$, Step 2 applies at $Z_j$. Polynomial rates with $\alpha>\beta$ give $e_j/\varepsilon_j\to0$. (`ratio`, `ratio_of_polynomial_rate`)

**Step 8. Primitive metrics.** Every Riemannian metric is a finite sum $`h=\sum_ka_k^2\,d\psi_k^2`$ with smooth $a_k,\psi_k$. Near a point $p$ choose linear coordinates $\eta_1,\dots,\eta_n$ in a chart that are orthonormal for $h_p$ and let $S_{lm}$ be the matrix of $h$ in them. Then
```math
h=\sum_{l,m}\Big(\tfrac1{4n}+\tfrac{S_{lm}-\delta_{lm}}4\Big)d(\eta_l+\eta_m)^2+\Big(\tfrac1{4n}-\tfrac{S_{lm}-\delta_{lm}}4\Big)d(\eta_l-\eta_m)^2 ,
```
and all coefficients are $\tfrac1{4n}$ at $p$, hence positive nearby. (`square_split`, `piece`) Finitely many such neighbourhoods cover $M$, and a partition of unity normalized so that the squares sum to one puts the pieces together. (`primitive`)

**Step 9. Arbitrary metrics.** Let $h$ be a metric and take $Z$ and $\varepsilon$ from part 4. By compactness $h-\alpha Z^*\delta$ is positive definite for some $\alpha>0$. (`compare`, `subtract`) Write it as $`\sum_ka_k^2\,d\psi_k^2`$ and put $w_\lambda=\big(\tfrac{a_k}\lambda\cos\lambda\psi_k,\tfrac{a_k}\lambda\sin\lambda\psi_k\big)_k$. Then
```math
w_\lambda^*\delta=\sum_ka_k^2\,d\psi_k^2+\lambda^{-2}\sum_kda_k^2 .
```
(`metric_wave`) The error term does not oscillate, so it is $O(\lambda^{-2})$ in every $C^k$. Hence $`h-w_\lambda^*\delta=\alpha Z^*\delta-\lambda^{-2}\sum_kda_k^2`$ lies within $\alpha\varepsilon$ of $\alpha Z^*\delta$ for large $\lambda$ and is realized by some $Y$ by part 4. By part 5, $(Y,w_\lambda)$ realizes $h$. $\qquad\blacksquare$ (`nash`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/GlobalEmbedding/Statement.lean) | Riemannian tensors, realization, and the statement `YangWang` |
| [Margin.lean](lean/GlobalEmbedding/Margin.lean) | Jet tests and the margin estimate |
| [Proof.lean](lean/GlobalEmbedding/Proof.lean) | Budgets, correction and the two-step construction |
| [Global.lean](lean/GlobalEmbedding/Global.lean) | Starting embeddings, trivial sources, the neighbourhood in $\mathbb R^{s_n+28}$, rates |
| [Family.lean](lean/GlobalEmbedding/Family.lean) | One budget for a compact family of centers |
| [Extensions.lean](lean/GlobalEmbedding/Extensions.lean) | Scaling, padding, sums, scaling rays, polynomial rates |
| [Primitive.lean](lean/GlobalEmbedding/Primitive.lean) | Metrics as sums of $`a^2\,d\psi^2`$ |
| [Nash.lean](lean/GlobalEmbedding/Nash.lean) | Oscillating maps and the embedding theorem for arbitrary metrics |
| [Audit.lean](lean/GlobalEmbedding/Audit.lean) | The statements in full, with axiom reports |
