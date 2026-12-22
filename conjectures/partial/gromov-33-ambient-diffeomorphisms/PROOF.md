# Induced metrics realized by ambient diffeomorphisms

[Gromov, question 33, p. 36](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=36) asks when a prescribed induced form on a submanifold is realized by an ambient diffeomorphism.

**Theorem.** Let $M$ be a nonempty compact smooth manifold of dimension $n\ge1$ and let $q>n(n+1)/2$. There is a set $U$ of smooth immersions $M\to\mathbb R^q$, open and dense in the strong Whitney topology, with the following property. For every $X\in U$ that is a topological embedding there is a neighborhood $W$ of the induced metric $X^*e$ such that every smooth metric $h\in W$ is
```math
h=(F\circ X)^*e
```
for a diffeomorphism $F$ of $\mathbb R^q$ with smooth inverse and $F-\mathrm{id}$ compactly supported. The equality holds in every chart of $M$. Here $F$ ranges over the full diffeomorphism group of $\mathbb R^q$; Hamiltonian maps are treated in the next theorem.

The key step of the first theorem holds for any compact embedded immersion.

**Theorem (arbitrary increments).** Let $M$ be a compact smooth manifold, let $X\colon M\to\mathbb R^q$ be a smooth embedding, and let $g'$ be any smooth positive definite form on $M$. There is an $m$ such that $X$, viewed in $\mathbb R^{q+m}=\mathbb R^q\times\mathbb R^m$ as $(X,0)$, has the following properties.

1. There is a diffeomorphism $F$ of $\mathbb R^{q+m}$ with $F-\mathrm{id}$ compactly supported and

   $`\displaystyle \big(F\circ(X,0)\big)^*e=X^*e+g' .`$
2. The same holds with $F$ replaced by a Hamiltonian diffeomorphism of $\mathbb R^{2(q+m)}$ with its standard symplectic form, where $(X,0)$ is viewed inside the zero section.

There is no smallness condition on $g'$. The dimension $m$ depends on $g'$ and is not estimated. Some added dimensions are needed in general: on a torus in $\mathbb R^3$ the form $X^*e+g'$ can be a flat metric, which no smooth immersion into $\mathbb R^3$ induces. The case of merely continuous $g'$ and general closed families of planes is not treated.

**Proposition.** Let $M$ be nonempty and compact and let $X\colon M\to\mathbb R^q$ be a smooth immersion that is a topological embedding. Every smooth map $Y\colon M\to\mathbb R^q$ that is $C^1$-close to $X$ on a fixed finite family of chart compacts equals $F\circ X$ for such a diffeomorphism $F$.

## Proof

**Step 1. Local retractions.** Near each point of $X(M)$ there is an open set $V\subset\mathbb R^q$ with compact closure and a smooth map $r\colon V\to\mathbb R^n$ into a chart of $M$ with $r(X(x))$ the chart coordinate of $x$ whenever $X(x)\in V$. Compose $X$ in the chart with a left inverse of its injective derivative and apply the inverse function theorem; the embedding property makes $V\cap X(M)$ the image of the chart domain. (`local_section`, `patches`)

**Step 2. Extending the displacement.** Cover the compact set $X(M)$ by finitely many such $V_i$ and take a smooth partition of unity $\varphi_i$ on $\mathbb R^q$ subordinate to them, summing to one on $X(M)$. Put
```math
u=\sum_i\varphi_i\cdot\big((Y-X)\circ r_i\big).
```
This is smooth, compactly supported, and $u(X(x))=Y(x)-X(x)$. (`part`, `compact_sum`)

**Step 3. First jet estimate.** If $Y$ is $C^1$-close to $X$ on compact sets in the charts, the values and first derivatives of $Y-X$ are small there, and so $`\|du\|\le1/2`$ everywhere. A single Whitney neighborhood of order one on finitely many chart compacts suffices. (`first_jet`, `estimate`, `windows`)

**Step 4. Global inversion.** A smooth map $F(y)=y+u(y)$ with $`\|du\|\le1/2`$ is a homeomorphism of $\mathbb R^q$ with smooth inverse, since its derivative is invertible everywhere and it is bi-Lipschitz. Then $F\circ X=X+(Y-X)=Y$. This proves the proposition. (`iso`, `shift`, `extension`, `ambient_extension`)

**Step 5. Metric openness.** By the [smooth openness result](../de-leo-smooth-openness/), for $q>n(n+1)/2$ there is a strong Whitney open dense set $U$ of immersions on which the induced metric map is locally open: for $X\in U$ and every neighborhood $V$ of $X$ there is a neighborhood $W$ of $X^*e$ such that every smooth metric in $W$ is $Y^*e$ for some $Y\in U\cap V$. (`joint`) Choose $V$ inside the neighborhood of the proposition. Then $h=Y^*e=(F\circ X)^*e$. (`regular`, `gromov33`)

**Step 6. Arbitrary increments.** By the [isometric embedding theorem](../yang-wang-global-isometric-embedding/) there are $m$ and a smooth $Y\colon M\to\mathbb R^m$ with $Y^*e=g'$. (`nash`) The local retractions of Step 1 and a partition of unity give a smooth $u\colon\mathbb R^q\to\mathbb R^m$ with $u\circ X=Y$. (`extend`) The shear $(x,y)\mapsto(x,y+u(x))$ takes $(X,0)$ to $(X,Y)$, whose induced form is $X^*e+g'$. To make it compactly supported, let $\chi$ be a cutoff equal to one on a ball containing all $(X(p),sY(p))$ with $0\le s\le1$. For large $N$ the map $(x,y)\mapsto(x,y+\tfrac1N\chi(x,y)u(x))$ is a diffeomorphism by Step 4, and its $N$-th iterate takes $(X,0)$ to $(X,Y)$. (`carry`, `arbitrary_increment`)

**Step 7. Hamiltonian maps.** For smooth $f$ on $\mathbb R^k$ the maps $(x,\xi)\mapsto(x,\xi+t\nabla f(x))$ are the flow of the Hamiltonian $-f(x)$, and they preserve the symplectic form because the second derivative of $f$ is symmetric. (`kick`) Take $k=q+m$ and $f(x,y)=\langle u(x),y\rangle$. At $(X,0)$ the gradient is $(0,Y)$, so the time one map takes $((X,0),0)$ to $((X,0),(0,Y))$, whose induced form is $X^*e+g'$. $\qquad\blacksquare$ (`hamiltonian_increment`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/AmbientDiffeomorphisms/Statement.lean) | Ambient openness and the regular case |
| [Patch.lean](lean/AmbientDiffeomorphisms/Patch.lean) | Local retractions onto chart coordinates |
| [Estimate.lean](lean/AmbientDiffeomorphisms/Estimate.lean) | First jet estimates for one patch |
| [Window.lean](lean/AmbientDiffeomorphisms/Window.lean) | One Whitney neighborhood and the extension |
| [Inverse.lean](lean/AmbientDiffeomorphisms/Inverse.lean) | Global inversion of small perturbations of the identity |
| [Proof.lean](lean/AmbientDiffeomorphisms/Proof.lean) | Ambient extension and the first theorem |
| [Increment.lean](lean/AmbientDiffeomorphisms/Increment.lean) | Arbitrary increments, compactly supported and Hamiltonian |
| [Audit.lean](lean/AmbientDiffeomorphisms/Audit.lean) | The statements in full, with axiom reports |
