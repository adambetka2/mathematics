# Odd-degree tensors as sums of powers of an embedding

[Gromov, question 54](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48) asks whether bending and scaling globalize. This folder proves a consequence for compact manifolds and odd degree by a different method: every smooth symmetric tensor of odd degree is induced by a smooth embedding into some Euclidean space.

**Theorem.** Let $M$ be a compact, Hausdorff, finite-dimensional smooth manifold and let $p\ge3$ be odd. Let $g$ be a function on the tangent bundle which is locally a smooth symmetric $p$-tensor: every point has a neighbourhood $U$ on which
```math
g(v)=\sum_j a_j\prod_{k=1}^p dz_{jk}(v)
```
for finitely many smooth functions $a_j$, $z_{jk}$ on $U$. Then there are $q$ and smooth functions $f_1,\dots,f_q$ on $M$ such that $f=(f_1,\dots,f_q)\colon M\to\mathbb R^q$ is a topological embedding with injective differential at every point and
```math
\sum_{i=1}^q (df_i)^p=g .
```
The dimension $q$ is not bounded in terms of $M$ and $p$ alone.

## Proof

**Step 1. Powers absorb smooth coefficients.** Let $P$ be the linear span of the $p$-th powers $(df)^p$ of exact one-forms. Write $p=2+n$. For smooth $a$ and $z$,
```math
a\,(dz)^p=\Big(d(az)\,dz-\tfrac12\,da\,d(z^2)\Big)(dz)^n ,
```
and by polarization every product of $p$ exact forms lies in $P$. Hence $`a\,(dz)^p\in P`$, $P$ is closed under multiplication by smooth functions, and every product $\prod_k dz_k$ lies in $P$. (`weighted`, `module_mul`, `monomial`)

**Step 2. Gluing.** Cover $M$ by finitely many of the neighbourhoods $U_i$ and take a smooth partition of unity $\rho_i$ subordinate to them. Extend each local coordinate $z_{jk}$ from $U_i$ to a smooth function on $M$ that agrees with it near the support of $\rho_i$. Then
```math
g=\sum_i\sum_j(\rho_ia_{ij})\prod_k dZ_{ijk}
```
with all functions global and smooth, so $g\in P$ by Step 1. (`extend`, `glue`)

**Step 3. Odd roots.** Since $p$ is odd every real number has a real $p$-th root, so $`c\,(dh)^p=(d(c^{1/p}h))^p`$ and $g=\sum_l(dh_l)^p$ for finitely many smooth $h_l$. (`unpack`)

**Step 4. Adding an embedding.** Take a Whitney embedding $e\colon M\to\mathbb R^n$ with injective differential. Use the functions $e_1,\dots,e_n$, $-e_1,\dots,-e_n$ and $h_l$. Since $p$ is odd, $(de_i)^p+(-de_i)^p=0$, so the $p$-th power sum is still $g$. The coordinates $e_i$ separate points and tangent vectors, so the combined map is an embedding with injective differential. $\qquad\blacksquare$ (`gromov54_compact`)

## Explicit dimensions

These statements are proved in [Quantitative.lean](lean/Globalization/Quantitative.lean).

Polarization. For real $u_1,\dots,u_p$,
```math
\sum_{S\subseteq\{1,\dots,p\}}(-1)^{p-|S|}\Big(\sum_{k\in S}u_k\Big)^p=p!\,u_1\cdots u_p .
```
(`polarization_finset`) For odd $p$ this writes $\prod_kdz_k$ as a sum of $2^p$ powers, $`a\,(dz)^p`$ as a sum of $2\cdot2^p$ powers, and $a\prod_kdz_k$ as a sum of $2\cdot4^p$ powers. (`realizes_monomial`, `realizes_weighted`, `realizes_weighted_monomial`)

Tensors in an ambient frame. Let $M$ be any smooth manifold, compact or not, with a smooth embedding $e\colon M\to\mathbb R^N$ with injective differential. Every tensor
```math
g=\sum_{\sigma\colon\{1,\dots,p\}\to\{1,\dots,N\}}a_\sigma\prod_k de_{\sigma(k)}
```
with smooth global coefficients $a_\sigma$ is $\sum_i(df_i)^p$ for an embedding $f$ with injective differential into dimension $2N+N^p\cdot2\cdot4^p$. On a compact manifold such an $e$ exists. (`gromov54_uniform_embedded`, `gromov54_compact_uniform_ambient`) The bound applies to tensors given in this frame form; Lean does not show that every tensor has such a form.

Closure properties. If $g$ is induced by an embedding into $\mathbb R^q$, so is $`c\,g`$ for every $c\ne0$, in the same dimension. If moreover $h=\sum_i(dh_i)^p$ with $q'$ terms, then $g+h$ is induced by an embedding into $\mathbb R^{q+q'}$. If $g_0,g_1$ are induced by embeddings into $\mathbb R^{q_0}$, $\mathbb R^{q_1}$, then $(1-t)g_0+tg_1$ is induced by an embedding into $\mathbb R^{q_0+q_1}$ for every real $t$. (`embeddedBound_scale_ne_zero`, `embeddedBound_bend`, `embeddedBound_homotopy`) These are closure properties of the realizable tensors, not a globalization of Gromov's bending and scaling.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/Globalization/Statement.lean) | Local tensors and embedded realizations |
| [Algebra.lean](lean/Globalization/Algebra.lean) | Powers of exact forms absorb smooth coefficients |
| [Glue.lean](lean/Globalization/Glue.lean) | Gluing with a partition of unity |
| [Proof.lean](lean/Globalization/Proof.lean) | The theorem |
| [Quantitative.lean](lean/Globalization/Quantitative.lean) | Polarization, explicit dimensions and closure properties |
| [Audit.lean](lean/Globalization/Audit.lean) | The statement in full, with axiom reports |
