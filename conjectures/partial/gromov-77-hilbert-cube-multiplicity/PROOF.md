# A Hilbert cube of isometric realizations

[Gromov, the second question 77](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks about the multiplicity of maps inducing a given metric. [Multiplicity of isometric maps](../gromov-77-multiplicity/) gives finite cubes $[0,1]^l$ of realizations. Here the cube is the Hilbert cube $[0,1]^{\mathbb N}$.

Write $s=n(n+1)/2$. "Typically" means on a set of immersions $M\to\mathbb R^q$ that is open and dense among immersions in the strong Whitney topology. Two maps are congruent if $Y=BX+c$ with $B^{\mathsf T}B=I$.

**Theorem.** Let $M$ be a connected, Hausdorff, second-countable smooth manifold of dimension $n\ge1$ and let $q>s$. Typically an immersion $X\colon M\to\mathbb R^q$ has the following property. For every open set $D\subset M$ that is nonempty and not all of $M$ there are a compact set $K\subset D$ and a family $u\in[0,1]^{\mathbb N}\mapsto Y_u$ of maps $M\to\mathbb R^q$ such that

1. in every chart all derivatives of $Y_u(x)$ are jointly continuous in $(u,x)$, for the product topology on $[0,1]^{\mathbb N}$,
2. $Y_0=X$,
3. every $Y_u$ is smooth and induces the same metric as $X$,
4. every $Y_u$ equals $X$ outside $K$,
5. $Y_u$ and $Y_v$ are congruent only if $u=v$,
6. $u\mapsto Y_u$ is a topological embedding of the Hilbert cube into the maps $M\to\mathbb R^q$ with the pointwise topology.

The maps $Y_u$ need not lie in the typical class. Congruence is with the source parametrization fixed. The critical dimension $q=s$ and analytic deformations are not treated.

## Proof

**Step 1. One patch.** Let $X$ lie in the regular class of [microflexibility](../gromov-77-microflexibility/), fix a chart, a nonempty open set $D'$ inside it and a point $a$. The lifting theorem used for finite cubes gives a family $f_t$, $t\in[0,1]$, of displacements in the chart with $f_0=0$, supported in a compact subset of $D'$, with all derivatives jointly continuous in $(t,x)$, such that $X+f_t$ induces the metric of $X$. At some point $p\in D'$ it moves $X(p)$ by $`\varepsilon t\,w`$, where $w=X(p)-X(a)$ if this is nonzero and $w=(1,\dots,1)$ otherwise. (`patch`)

**Step 2. Shrinking the time interval.** Given a family as in Step 1 and an index $i$, there is $\delta_i\in(0,1]$ such that every derivative of order at most $i$ of $f_{\delta_i t}$ is bounded by $2^{-i}$ for all $t$ and $x$. This follows from joint continuity, compact support and the tube lemma. Derivatives of higher order stay bounded by a constant. (`shrink`)

**Step 3. The series.** For families $f_i$ as in Step 2 put $F_u=\sum_i f_i(\delta_iu_i)$. For each derivative order only finitely many terms exceed $2^{-i}$, so the series of derivatives of every order converges uniformly. Hence $F_u$ is smooth, all its derivatives are jointly continuous in $(u,x)$ for the product topology, and its first derivative is the sum of the first derivatives. (`series`)

**Step 4. Assembly.** Choose countably many pairwise disjoint nonempty open sets $U_i$ inside a compact $K\subset D$ in one chart, and apply Step 1 to each, with a common point $a\notin D$. Put $Y_u=X+F_u$. At any point at most one term of the series is nonzero nearby, so the first derivative of $F_u$ equals that of a single displacement or is zero. This holds also at accumulation points of the $U_i$. So $Y_u$ induces the metric of $X$. (`metric_eq`) At the point $p_i\in U_i$ of Step 1,
```math
Y_u(p_i)-Y_u(a)=X(p_i)-X(a)+\varepsilon_i\delta_iu_i\,w_i ,
```
and a rigid motion preserves the length of this chord. The length determines $u_i$, also when $X(p_i)=X(a)$. So congruence of $Y_u$ and $Y_v$ forces $u_i=v_i$ for every $i$. (`assemble`, using `recover`)

**Step 5. Infinitely many patches.** Let $p\in D$ and take a compact neighbourhood $K$ of $p$ inside $D$ and a chart. Its interior is infinite: a finite open set in a connected Hausdorff space would be closed and open, hence all of $M$, which contradicts $D\neq M$. An infinite open set contains a sequence of pairwise disjoint nonempty open sets. Step 4 then applies to every $X$ in the regular class, and above the threshold $q>s$ that class is typical. (`infiniteMany`, `gromov77`)

**Step 6. Embedding.** Joint continuity makes $u\mapsto Y_u(x)$ continuous for each $x$, and Step 4 makes it injective. The Hilbert cube is compact and the target is Hausdorff, so the map is a closed embedding. $\qquad\blacksquare$ (`embedded`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/Multiplicity/Statement.lean) | The property `InfiniteMany` |
| [Patch.lean](lean/Multiplicity/Patch.lean) | One supported family moving one chord |
| [Series.lean](lean/Multiplicity/Series.lean) | Shrinking time intervals and the convergent series |
| [Assembly.lean](lean/Multiplicity/Assembly.lean) | Disjoint patches, the metric and the chords |
| [Proof.lean](lean/Multiplicity/Proof.lean) | The main theorem and the embedding |
| [Audit.lean](lean/Multiplicity/Audit.lean) | The statement in full, with axiom reports |
