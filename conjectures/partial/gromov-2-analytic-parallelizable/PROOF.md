# Real analytic isometric immersions of tori

[Gromov, question 2](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=4) asks for real analytic isometric immersions of real analytic parallelizable manifolds into $\mathbb R^{s_n+1}$, $s_n=n(n+1)/2$. The smooth closed parallelizable case has a [public Lean proof](https://github.com/yang-wc25/global-embedding-lean/blob/main/MainTheorem.lean) and is not used here. The results below settle explicit families of metrics on tori, not the general question.

Write $T^n=\mathbb R^n/(2\pi\mathbb Z)^n$. A real analytic isometric map of a metric $g$ on $T^n$ into $\mathbb R^q$ is a real analytic map $F\colon\mathbb R^n\to\mathbb R^q$, invariant under translations by $(2\pi\mathbb Z)^n$, with $|dF_x(v)|^2=g_x(v,v)$ for all $x$ and $v$. When $g$ is positive definite such a map is an immersion. A speed is a positive, real analytic, $2\pi$-periodic function on $\mathbb R$. For $k\in\mathbb Z^n$ write $\langle k,x\rangle=\sum_i k_ix_i$.

**Result.**

1. Warped tori. Let $n=m+1$ with coordinates $(t,x_1,\dots,x_m)$ and let $a,f_1,\dots,f_m$ be speeds. The metric

   $`\displaystyle g=a(t)^2\,dt^2+\sum_{i=1}^m f_i(t)^2\,dx_i^2`$

   has a real analytic isometric map into $\mathbb R^{2n}$, and $2n\le s_n+1$.
2. Plane waves. For speeds $a_1,\dots,a_K$ and $k_1,\dots,k_K\in\mathbb Z^n$ the form $\sum_\alpha a_\alpha(\langle k_\alpha,x\rangle)^2\langle k_\alpha,v\rangle^2$ has a real analytic isometric map into $\mathbb R^{2K}$.
3. Twisted warped blocks. For a speed $a$, speeds $f_1,\dots,f_m$ and $k,l_1,\dots,l_m\in\mathbb Z^n$ the form

   $`\displaystyle a(\langle k,x\rangle)^2\langle k,v\rangle^2+\sum_{j=1}^m f_j(\langle k,x\rangle)^2\langle l_j,v\rangle^2`$

   has a real analytic isometric map into $\mathbb R^{2(m+1)}$. A finite sum of such blocks indexed by $\alpha$ has one into $\mathbb R^{\sum_\alpha 2(m_\alpha+1)}$. This covers products of warped tori in $\mathbb R^{2n}$.
4. Flat tori. For every positive definite symmetric real $n\times n$ matrix $Q$ the flat metric $v^{\mathsf T}Qv$ has a real analytic isometric map into $\mathbb R^{n(n+3)}$. Adding the plane waves of part 2 gives one into $\mathbb R^{n(n+3)+2K}$.

The dimension $n(n+3)$ in part 4 is larger than $s_n+1$.

## Proof

**Step 1. Primitives are analytic.** If $f'=g$ on $\mathbb R$ and $g$ is real analytic, then $f$ is real analytic. The local power series of $f$ is the termwise primitive of that of $g$, with the same radius. (`primitive`)

**Step 2. A closed curve with given speed.** Let $g$ be a speed and $L(t)=\int_0^t g$. With $r=L(2\pi)/2\pi$ the curve $`B(t)=r\,(\cos(L(t)/r),\sin(L(t)/r))`$ is real analytic, $2\pi$-periodic, and has speed $|B'(t)|=g(t)$. Composing with $x\mapsto\langle k,x\rangle$ for $k\in\mathbb Z^n$ gives a map on $T^n$ with $|dB(v)|^2=g(\langle k,x\rangle)^2\langle k,v\rangle^2$. (`base`, `baseCurve1D`)

**Step 3. Fiber circles.** For a speed $f$, an integer $N\ge1$ and $l\in\mathbb Z^n$, the map $`\big(f(\langle k,x\rangle)/N\big)\,(\cos N\langle l,x\rangle,\sin N\langle l,x\rangle)`$ is periodic and its squared differential is
```math
f'(\langle k,x\rangle)^2\langle k,v\rangle^2/N^2+f(\langle k,x\rangle)^2\langle l,v\rangle^2 .
```
(`fiber_energy`, and the twisted version inside `analytic_twisted_warped_block`)

**Step 4. Removing the error.** The error terms of Step 3 sum to $\sum_j f_j'^2/N^2$ times $\langle k,v\rangle^2$. The ratio $\sum_j f_j'^2/a^2$ is continuous and periodic, hence bounded, so for large $N$ the function $\sqrt{a^2-\sum_j f_j'^2/N^2}$ is again a speed. (`residual`) Applying Step 2 to it and adding the $m$ fiber circles of Step 3 gives parts 1 and 3 for one block. (`warped`, `analytic_twisted_warped_block`) The dimension inequality $2n\le n(n+1)/2+1$ is elementary. (`dimension`)

**Step 5. Sums.** If $g_1$ and $g_2$ have real analytic isometric maps into $\mathbb R^{q_1}$ and $\mathbb R^{q_2}$, then $g_1+g_2$ has one into $\mathbb R^{q_1+q_2}$, by taking both maps as coordinates. (`realAnalyticTorusImmersion_add`) This gives part 2 from Step 2 and the sums in part 3 by induction on the number of blocks. (`analytic_plane_waves`, `analytic_twisted_warped_sum`)

**Step 6. Flat tori.** Let $\lambda_0>0$ be the least eigenvalue of $Q$ and write $Q=\tfrac{\lambda_0}2 I+Q'$, where $Q'=\sum_a\mu_a u_au_a^{\mathsf T}$ has positive eigenvalues $\mu_a$ and orthonormal eigenvectors $u_a$. For a large integer $M$ replace $u_a$ by $r_a=\lfloor Mu_a\rfloor/M$, which is $1/M$ times an integer vector. The remainder $D=Q-\sum_a\mu_a r_ar_a^{\mathsf T}$ differs from $\tfrac{\lambda_0}2 I$ by entries smaller than $\lambda_0/4n$, so it is diagonally dominant. A diagonally dominant symmetric matrix satisfies
```math
v^{\mathsf T}Dv=\sum_i\Big(D_{ii}-\sum_{j\ne i}|D_{ij}|\Big)v_i^2+\sum_{i\lt j}|D_{ij}|\,(v_i\pm v_j)^2
```
with nonnegative coefficients. (`diag_dom_decomp`) So $v^{\mathsf T}Qv$ is a sum of $n+n+n(n-1)/2=n(n+3)/2$ terms $`c\,\langle k,v\rangle^2`$ with $c\ge0$ constant and $k\in\mathbb Z^n$. Each is realized by a circle of radius $\sqrt c$ turning along $\langle k,x\rangle$, which needs two coordinates. This gives $n(n+3)$ coordinates. (`analytic_arbitrary_flat_torus`) Step 5 adds the plane waves. $\qquad\blacksquare$ (`analytic_flat_plus_waves`)

The constructions allow multiple covering and do not address general real analytic metrics on parallelizable manifolds.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/AnalyticImmersions/Statement.lean) | Speeds, translations, and the warped statement `Warped` |
| [Primitive.lean](lean/AnalyticImmersions/Primitive.lean) | Primitives of real analytic functions are real analytic |
| [Circle.lean](lean/AnalyticImmersions/Circle.lean) | Polar maps and the fiber circles |
| [Speed.lean](lean/AnalyticImmersions/Speed.lean) | Choice of the frequency $N$ and the residual speed |
| [Proof.lean](lean/AnalyticImmersions/Proof.lean) | Warped tori and the dimension inequality |
| [General.lean](lean/AnalyticImmersions/General.lean) | Plane waves, twisted warped blocks, flat tori |
| [Audit.lean](lean/AnalyticImmersions/Audit.lean) | The warped statement in full, with axiom reports |
