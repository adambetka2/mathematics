# Lifting free curves under a change of metric

[Gromov, Conjecture 21](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16) asks whether free isometric immersions have the Serre homotopy lifting property over metrics when $q\ge n(n+1)/2+n+1$. This folder proves the case of the circle and several product and homogeneous variants.

**Setting.** Let $A$ be a topological space of parameters. A family $f\colon A\times\mathbb R\to\mathbb R$ is smooth if every $x$-derivative of $f$ exists and is jointly continuous in $(a,x)$. A speed is a smooth family $u>0$ of period one in $x$. A curve family $F=(F_1,\dots,F_q)$ of period one has speed $u$ if $|\partial_xF|=u$, and it is free if $\partial_xF$ and $\partial_x^2F$ are linearly independent at every $(a,x)$, that is, some minor $F_i'F_j''-F_j'F_i''$ is nonzero.

**Theorem.** Let $u,v$ be speeds and let $F$ be a smooth free curve family of period one with speed $u$. There is a smooth free curve family $G$ of period one with speed $v$ such that $G(a,\cdot)=F(a,\cdot)$ whenever $u(a,\cdot)=v(a,\cdot)$. $\qquad$(`circle`)

**Consequences.**

1. Homotopy lifting. Given a speed $v$ on $A\times\mathbb R$ and a free family $F_0$ with speed $v(\cdot,0)$, there is a free family $G$ on $A\times\mathbb R$ with speed $v$, $G(a,0)=F_0(a)$, and $G(a,t)=F_0(a)$ whenever $v(a,t)=v(a,0)$. (`serre_homotopy_lifting_circle`)
2. Product tori. For maps of $T^n$ that are products of curves in separate coordinate blocks, with product metrics $\sum_k u_k(a,x_k)^2dx_k^2$, the same transport and lifting hold, preserving independence of $\partial_kF,\partial_k^2F$ in each block. (`product_torus_transport`, `product_torus_homotopy_lifting`)
3. Homogeneous targets. Let $h(y,w)$ be a metric on $\mathbb R^q\setminus0$, homogeneous of degree $2\alpha$ in $y$ with $\alpha>-1$, quadratic in $w$, positive, and smooth off $y=0$. The theorem holds for curves avoiding the origin with speed measured by $h$. (`curved_target_transport`, `curved_target_homotopy_lifting`)
4. Free tori in $\mathbb R^6$. For product metrics $u_1(a,x_1)^2dx_1^2+u_2(a,x_2)^2dx_2^2$ on $T^2$ with $\mathop{\mathrm{len}}u_1<N\mathop{\mathrm{len}}u_2$ for all $a$, there is a map $F\colon A\times T^2\to\mathbb R^6$, with derivatives up to order two jointly continuous, inducing these metrics, such that $\partial_1F,\partial_2F,\partial_{11}F,\partial_{12}F,\partial_{22}F$ are linearly independent everywhere. If $A$ is compact such an $N$ exists. (`free_torus2_r6`, `free_torus2_r6_compact`)

Lifting for general metrics on $T^n$, $n\ge2$, and for general curved targets remains open.

## Proof

**Step 1. Normalized arclength.** Put $`\ell_u(a)=\int_0^1u(a,s)\,ds`$ and $`\alpha_u(a,x)=\ell_u(a)^{-1}\int_0^xu(a,s)\,ds`$. Each $\alpha_u(a,\cdot)$ is strictly increasing with $\alpha_u(x+1)=\alpha_u(x)+1$. Its inverse $\beta_u$ is jointly continuous, by bracketing between fixed arguments. (`normed`, `shift`, `back`, `bc`)

**Step 2. Change of parameter.** Put $\varphi=\beta_u\circ\alpha_v$ and $s=\ell_v/\ell_u$, constant in $x$. Then $\varphi(x+1)=\varphi(x)+1$, $\varphi$ is a smooth family by induction on the derivative formula, and
```math
s\,\varphi'\,u(\varphi)=v .
```
(`reparam`, `rs`, `rp`, `factor`)

**Step 3. The new curve.** Set $`G=s\,F\circ\varphi`$. Then $G'=sF'(\varphi)\varphi'$, so $|G'|=s\varphi'u(\varphi)=v$ (`first`). Next $G''=s\big(F''(\varphi)\varphi'^2+F'(\varphi)\varphi''\big)$, and the $\varphi''$ terms cancel in each minor:
```math
G_i'G_j''-G_j'G_i''=s^2\varphi'^3\big(F_i'F_j''-F_j'F_i''\big)(\varphi)\ne0 .
```
(`second`)

**Step 4. Stationarity.** If $u(a)=v(a)$ then $\ell_u=\ell_v$, $\alpha_u=\alpha_v$, $\varphi=\mathrm{id}$ and $s=1$, so $G(a)=F(a)$. $\qquad\blacksquare$ (`circle`)

**Step 5. Homotopy lifting.** Apply the theorem on the parameter space $A\times\mathbb R$ to the speeds $u(a,t)=v(a,0)$ and $v(a,t)$, starting from $F_0$ pulled back along the projection. (`serre_homotopy_lifting_circle`)

**Step 6. Products.** A product map restricts to a free curve in each block, and the metric and freeness conditions split by blocks. Apply Steps 1–5 to each factor. (`product_torus_transport`) Mixed partials of a product map vanish, so this freeness is blockwise and weaker than full freeness. The inequality $2n\le n(n+1)/2+n+1$ is checked separately. (`torus_free_dim_bound`)

**Step 7. Homogeneous targets.** Replace $s$ by $s^{1/(\alpha+1)}$. Homogeneity of $h$ in $y$ gives speed $v$, and the minor computation of Step 3 is unchanged. (`curved_target_transport`) Two examples satisfy the hypotheses: $(1+y_0^2/|y|^2)|w|^2$ with $\alpha=0$, and $(|y|^2+y_0^2)|w|^2$ with $\alpha=1$, which is smooth everywhere. (`homogCurvedMetric_angularWarped`, `homogCurvedMetric_polyWarped`, `contDiff_polyWarpedMetric`)

**Step 8. The free torus in $\mathbb R^6$.** Put $\theta_1=2\pi N\alpha_{u_1}(x_1)$, $\theta_2=2\pi\alpha_{u_2}(x_2)$, $\beta=\ell_{u_1}/(2\pi N)$ and $\gamma=\sqrt{(\ell_{u_2}/2\pi)^2-\beta^2}$, which is positive by the length condition. The map
```math
F=\big(\beta\cos\theta_1\cos\theta_2,\ \beta\cos\theta_1\sin\theta_2,\ \beta\sin\theta_1\cos\theta_2,\ \beta\sin\theta_1\sin\theta_2,\ \gamma\cos\theta_2,\ \gamma\sin\theta_2\big)
```
has $|\partial_1F|=u_1$, $|\partial_2F|=u_2$ and $\partial_1F\perp\partial_2F$, and the five derivatives are independent by a direct computation. (`free_torus2_r6`) For compact $A$ the ratio $\ell_{u_1}/\ell_{u_2}$ is bounded. (`free_torus2_r6_compact`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/Fibration/Statement.lean) | Smooth families, speeds, free curves and the transport property |
| [Jets.lean](lean/Fibration/Jets.lean) | Joint continuity of derivatives under sums, products, inverses and composition |
| [Arc.lean](lean/Fibration/Arc.lean) | Normalized arclength and its continuous inverse |
| [Change.lean](lean/Fibration/Change.lean) | The change of parameter and the length ratio |
| [Proof.lean](lean/Fibration/Proof.lean) | Derivative formulas and the theorem `circle` |
| [Extensions.lean](lean/Fibration/Extensions.lean) | Homotopy lifting, product tori, homogeneous targets and the free torus in $\mathbb R^6$ |
| [Audit.lean](lean/Fibration/Audit.lean) | The statement in full, with axiom reports |
