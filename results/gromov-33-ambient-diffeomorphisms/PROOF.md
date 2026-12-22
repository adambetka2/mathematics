# Induced metrics realized by ambient diffeomorphisms

[Gromov, question 33, p. 36](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=36) asks when a prescribed induced form on a submanifold is realized by an ambient diffeomorphism.

**Theorem.** Let $M$ be a nonempty compact smooth manifold of dimension $n\ge1$ and let $q>n(n+1)/2$. There is a set $U$ of smooth immersions $M\to\mathbb R^q$, open and dense in the strong Whitney topology, with the following property. For every $X\in U$ that is a topological embedding there is a neighborhood $W$ of the induced metric $X^*e$ such that every smooth metric $h\in W$ is
$$
h=(F\circ X)^*e
$$
for a diffeomorphism $F$ of $\mathbb R^q$ with smooth inverse and $F-\mathrm{id}$ compactly supported. The equality holds in every chart of $M$. Only the full diffeomorphism group of $\mathbb R^q$ is treated; restricted pseudogroups are not.

The key step holds for any compact embedded immersion.

**Proposition.** Let $M$ be nonempty and compact and let $X\colon M\to\mathbb R^q$ be a smooth immersion that is a topological embedding. Every smooth map $Y\colon M\to\mathbb R^q$ that is $C^1$-close to $X$ on a fixed finite family of chart compacts equals $F\circ X$ for such a diffeomorphism $F$.

## Proof

**Step 1. Local retractions.** Near each point of $X(M)$ there is an open set $V\subset\mathbb R^q$ with compact closure and a smooth map $r\colon V\to\mathbb R^n$ into a chart of $M$ with $r(X(x))$ the chart coordinate of $x$ whenever $X(x)\in V$. Compose $X$ in the chart with a left inverse of its injective derivative and apply the inverse function theorem; the embedding property makes $V\cap X(M)$ the image of the chart domain. (`local_section`, `patches`)

**Step 2. Extending the displacement.** Cover the compact set $X(M)$ by finitely many such $V_i$ and take a smooth partition of unity $\varphi_i$ on $\mathbb R^q$ subordinate to them, summing to one on $X(M)$. Put
$$
u=\sum_i\varphi_i\cdot\big((Y-X)\circ r_i\big).
$$
This is smooth, compactly supported, and $u(X(x))=Y(x)-X(x)$. (`part`, `compact_sum`)

**Step 3. First jet estimate.** If $Y$ is $C^1$-close to $X$ on compact sets in the charts, the values and first derivatives of $Y-X$ are small there, and so $\|du\|\le1/2$ everywhere. A single Whitney neighborhood of order one on finitely many chart compacts suffices. (`first_jet`, `estimate`, `windows`)

**Step 4. Global inversion.** A smooth map $F(y)=y+u(y)$ with $\|du\|\le1/2$ is a homeomorphism of $\mathbb R^q$ with smooth inverse, since its derivative is invertible everywhere and it is bi-Lipschitz. Then $F\circ X=X+(Y-X)=Y$. This proves the proposition. (`iso`, `shift`, `extension`, `ambient_extension`)

**Step 5. Metric openness.** By the [smooth openness result](../de-leo-smooth-openness/), for $q>n(n+1)/2$ there is a strong Whitney open dense set $U$ of immersions on which the induced metric map is locally open: for $X\in U$ and every neighborhood $V$ of $X$ there is a neighborhood $W$ of $X^*e$ such that every smooth metric in $W$ is $Y^*e$ for some $Y\in U\cap V$. (`joint`) Choose $V$ inside the neighborhood of the proposition. Then $h=Y^*e=(F\circ X)^*e$. $\qquad\blacksquare$ (`regular`, `gromov33`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/AmbientDiffeomorphisms/Statement.lean) | Ambient openness and the regular case |
| [Patch.lean](lean/AmbientDiffeomorphisms/Patch.lean) | Local retractions onto chart coordinates |
| [Estimate.lean](lean/AmbientDiffeomorphisms/Estimate.lean) | First jet estimates for one patch |
| [Window.lean](lean/AmbientDiffeomorphisms/Window.lean) | One Whitney neighborhood and the extension |
| [Inverse.lean](lean/AmbientDiffeomorphisms/Inverse.lean) | Global inversion of small perturbations of the identity |
| [Proof.lean](lean/AmbientDiffeomorphisms/Proof.lean) | Ambient extension and the theorem |
| [Audit.lean](lean/AmbientDiffeomorphisms/Audit.lean) | The statement in full, with axiom reports |
