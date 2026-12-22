# Realization of odd power forms by immersions

[Gromov, question 53](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48) asks for local realization of higher-degree forms by maps. Here the target is the odd diagonal form $\sum_a y_a^p$: a map $f\colon\mathbb R^n\to\mathbb R^w$ pulls it back to $\Phi_p(f)=\sum_a (df_a)^p$. General curved targets are not treated.

Let $S_k=\binom{n+k-1}{k}$ and $w=(S_p+S_{p-1})\,p$.

**Theorem.** Let $n\ge1$ and let $p\ge3$ be odd. There are a smooth map $H\colon\mathbb R^n\times\operatorname{Sym}^p(\mathbb R^n)^*\to\mathbb R^w$, affine in the second variable, and a linear map $B\colon\mathbb R^w\to\mathbb R^n$ with $B(H(x,c))=x$, such that for every smooth field $c$ of symmetric $p$-forms on $\mathbb R^n$ the map
$$
f_c(x)=H\big(x,c(x)\big)
$$
is smooth, injective, an immersion, and satisfies $\Phi_p(f_c)=c$. The identity $\Phi_p(f_c)(x)=c(x)$ already holds at every point where $c$ is differentiable. Moreover, for every smooth symmetric field $h$ the map $u_h(x)=H(x,h(x))-H(x,0)$ is smooth, vanishes where $h$ vanishes, and satisfies
$$
\Phi_p(f_c+s\,u_h)=c+s\,h\qquad\text{for all }s\in\mathbb R .
$$
In particular $c$ may vanish to any order, and the realization is global on $\mathbb R^n$.

The proof is part of [higher-order PDE](../gromov-higher-order-pde/); this folder adds no new Lean code.

## Proof

**Step 1. A universal design.** Choose $S_p$ covectors $v_j$ whose $p$-th powers form a basis of $p$-forms (high rows) and $S_{p-1}$ covectors $l_k$ whose $(p-1)$-th powers form a basis of $(p-1)$-forms (low rows). Each row $a$ gets a packet of $p$ coordinates $\lambda_j\big(X_a+\nu_jY_a\big)$ with nodes $\nu_j=2j+1-p$, where $Y_a=e^{v_a\cdot x}$ on high rows and $Y_a=l_a\cdot x$ on low rows, and $X_a$ is linear in the form $c$. The weights $\lambda_j$ and signs $\pm1$ satisfy the moment identities $\sum_j\pm\lambda_j^p\nu_j^k=\delta_{k,p-1}$ for $k\le p$. In the sum of $p$-th powers of a packet these identities keep only the term linear in $X_a$. The high rows then realize $c$, and the low rows cancel the terms that come from differentiating $c$. For odd $p$ every sign is $+1$, so the signed sum is the plain sum $\Phi_p$. This gives a smooth $H$, affine in $c$, with $\Phi_p(f_c)(x)=c(x)$ at every point where $c$ is differentiable. (`moments`, `packet_exists`, `design_exists`, `Design.cancel`, `Design.odd_exact`, `universal_odd`)

**Step 2. A linear left inverse.** The moment identities also let one read $Y_a$ linearly from each packet. The low covectors $l_k$ span the dual space, so $x$ is a linear function of the low values: there is a linear $B$ with $B(H(x,c))=x$. Hence $f_c$ is injective. Differentiating $B\circ f_c=\mathrm{id}$ gives $B\circ df_c=\mathrm{id}$, so $f_c$ is an immersion. (`Design.readRow_graph`, `Design.projection`, `projection_derivative`)

**Step 3. The affine line.** Since $H$ is affine in the form, $f_{c+sh}=f_c+s\,u_h$. Step 1 applied to $c+sh$ gives $\Phi_p(f_c+s\,u_h)=c+s\,h$, and differentiating at $s=0$ shows that $u_h$ solves the linearized equation. $\qquad\blacksquare$ (`affine_line`, `vanishing`, `simultaneous`, `relative_odd`)

## Lean

| File | Content |
|---|---|
| [Packet.lean](../gromov-higher-order-pde/lean/HigherOrderPDE/Waring/ExactResult/Packet.lean) | Packets of $p$ coordinates and their moments |
| [Cancellation.lean](../gromov-higher-order-pde/lean/HigherOrderPDE/Waring/ExactResult/Cancellation.lean) | Designs and cancellation of the derivative terms |
| [Assembly.lean](../gromov-higher-order-pde/lean/HigherOrderPDE/Waring/ExactResult/Assembly.lean) | The map $H$ and its width |
| [Universal.lean](../gromov-higher-order-pde/lean/HigherOrderPDE/Waring/ExactResult/Universal.lean) | The universal map and the linear projection |
| [Lift.lean](../gromov-higher-order-pde/lean/HigherOrderPDE/Waring/ExactResult/Lift.lean) | Injectivity, immersion, and the affine line |
| [Audit.lean](../gromov-higher-order-pde/lean/HigherOrderPDE/Waring/ExactResult/Audit.lean) | Axiom reports |
