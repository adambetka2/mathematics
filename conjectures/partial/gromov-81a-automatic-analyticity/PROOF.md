# Smooth isometric immersions of round spheres that are not analytic

[Gromov, question 81A](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=70) asks under which conditions smooth isometric immersions of a closed simply connected analytic Riemannian manifold are automatically analytic; this folder shows that for round spheres analyticity fails in every codimension at least two and holds in codimension one for $n\ge3$.

Let $S^n\subset\mathbb R^{n+1}$ be the unit sphere, $n\ge1$.

**Theorem.**

1. For every $k\ge0$ there is a smooth map $F\colon\mathbb R^{n+1}\to\mathbb R^{n+2+k}$ with injective differential that preserves the Euclidean length of every vector, $|dF_x(v)|=|v|$ for all $x,v$, and an analytic arc $c$ in $S^n$ through $c(0)$ such that $F\circ c$ is not analytic at $0$. In particular $F|_{S^n}$ is a smooth isometric immersion of the round sphere into $\mathbb R^{n+2+k}$ that is not real-analytic. (`counterexample`)
2. For $n\ge3$, if $f\colon\mathbb R^{n+1}\to\mathbb R^{n+1}$ is $C^3$ and its restriction to $S^n$ is isometric, then $f(p)=Ap+c_0$ on $S^n$ for some $A\in O(n+1)$; in particular $f\circ c$ is analytic for every analytic arc $c$ in $S^n$. (`sphere_codim1_rigidity_and_analyticity`)

So on round spheres of dimension $n\ge3$, smooth isometric immersions into $\mathbb R^q$ are automatically analytic for $q=n+1$ and not for any $q\ge n+2$. The case $n=2$, $q=3$ is not treated.

Two further facts are proved:

3. A $C^2$ map $F$ on a connected open set $U\subseteq\mathbb R^d$ with $|dF_x(v)|=|v|$ is $F(x)=Ax+b$ with $A$ orthogonal, hence analytic; so in codimension zero every $C^2$ ambient isometry is analytic along every analytic arc. (`euclidean_isometry_is_affine`, `automatic_codim_zero`)
4. A smooth unit-speed plane curve whose signed curvature $f'g''-g'f''$ is analytic at $0$ is analytic at $0$. (`curve_analytic_of_analytic_curvature`)

## Proof

**Step 1. A flat bending.** Let $b(t)=\tfrac12e^{-1/t}$ for $t>0$ and $b(t)=0$ for $t\le0$, and $a(t)=\sqrt{1-b(t)^2}$. Both are smooth and $a>0$. (`b`, `a`, `gap`, `smoothA`, `smoothB`) Replace the first coordinate $t$ of $\mathbb R^{n+1}$ by the unit-speed plane curve with velocity $(a(t),b(t))$:
```math
F(t,x_2,\dots,x_{n+1})=\Big(\int_0^ta,\ \int_0^tb,\ x_2,\dots,x_{n+1},\ 0,\dots,0\Big).
```
(`bend`) Then $`dF(v)=(a\,v_1,b\,v_1,v_2,\dots,v_{n+1},0)`$, so $|dF(v)|=|v|$ and $dF$ is injective. (`dbend`, `metric`, `immersion`)

**Step 2. An analytic arc.** The arc $c(t)=(t,\sqrt{1-t^2},0,\dots,0)$ is analytic at $0$ and lies on $S^n$. (`arc`, `arcAnalytic`, `onSphere`) The second component of $F\circ c$ is $\int_0^tb$, whose derivative $b$ is not analytic at $0$. $\qquad\blacksquare$ (`counterexample`)

**Step 3. Ambient isometries are affine.** For a $C^2$ map with $|dF(v)|=|v|$, differentiating $dF^{\mathsf T}dF=I$ and symmetrizing shows that the second derivative vanishes, so $dF$ is locally constant and $F$ is affine and orthogonal on the connected set $U$. (`euclidean_isometry_is_affine`, `automatic_codim_zero`)

**Step 4. Codimension one.** Extend $f$ radially by $F(x)=f(x/|x|)$. The Gauss equation on orthonormal tangent frames and the Beez–Killing lemma for $n\ge3$ show that the second fundamental forms of $f$ and of the round sphere agree up to sign. The unit normal $N=\tfrac1n\Delta F$ is $C^1$, and the Weingarten equation $dN+dF=0$ holds. Then $`G(x)=|x|\,(F(x)-c_0)`$ is a Euclidean isometry of a neighbourhood, and Step 3 makes it affine. $\qquad\blacksquare$ (`sphere_codim1_rigidity_and_analyticity`)

**Step 5. Curves.** For a unit-speed curve the velocity is $(\cos\theta,\sin\theta)$ with $\theta'=\kappa$; analytic curvature gives an analytic angle and hence an analytic curve. (`curve_analytic_of_analytic_curvature`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/Analyticity/Statement.lean) | Ambient isometries of $\mathbb R^{n+1}$ and the automatic analyticity property |
| [Proof.lean](lean/Analyticity/Proof.lean) | The flat bending and the counterexample |
| [Rigidity.lean](lean/Analyticity/Rigidity.lean) | Affine ambient isometries, codimension-one rigidity of spheres, analytic curves |
| [Audit.lean](lean/Analyticity/Audit.lean) | The statements, with axiom reports |
