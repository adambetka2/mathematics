# Local openness of higher metrics on the flat torus

[Gromov, questions 73–74, p. 67](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) asks about maps inducing higher metric data and the target dimension they need. Here the [all-points theorem](../../docs/geometry/pde/axis.md) for the second-order data is carried over to periodic maps and periodic data.

For a map $X\colon\mathbb R^n\to\mathbb R^q$ let
$$
\Psi(X)=\big(g_X,\,E_X\big),\qquad g_X=\sum_r dX_r\otimes dX_r,\qquad E_X=\operatorname{Sym}\sum_r \nabla^2X_r\otimes\nabla^2X_r ,
$$
where $\operatorname{Sym}$ averages $\nabla^2X_r(e_{i_0},e_{i_1})\nabla^2X_r(e_{i_2},e_{i_3})$ over the three pairings of $\{i_0,i_1,i_2,i_3\}$. A map is periodic if it is smooth and invariant under translation by $\mathbb Z^n$, that is, a map from the flat torus. Write $S_k=\binom{n+k-1}{k}$.

**Theorem.** Let $n\ge1$ and $q>S_2+S_4$. There is a set $\mathcal U$ of periodic maps $\mathbb R^n\to\mathbb R^q$, open and dense among periodic maps in the $C^\infty$ topology, with the following property. For every $Y\in\mathcal U$, every $m$ and every $r>0$ there are $s$ and $\varepsilon>0$ such that for every periodic $X$ with $\|X-Y\|_{C^s}<\varepsilon$ and every periodic pair $e=(e_2,e_4)$ of a symmetric $2$-tensor and a symmetric $4$-tensor with $\|e\|_{C^s}<\varepsilon$, there is a periodic $u$ with $\|u\|_{C^m}<r$ and
$$
\Psi(X+u)=\Psi(X)+e .
$$
One finite order $d$ and one smooth differential right inverse on $d$-jets serve the whole family: every $Y\in\mathcal U$ has all its $d$-jets in the domain of that inverse.

The statement is local openness near generic maps. Large data and the least admissible $q$ are not addressed.

## Proof

**Step 1. The nonperiodic inverse.** For $q>S_2+S_4$ the [higher-order PDE](../gromov-higher-order-pde/) results give an order $d$, an open set $D$ of $d$-jets, and a smooth right inverse of the linearization of $\Psi$ on $D$. Maps whose $d$-jets lie in $D$ everywhere are open and dense in the strong Whitney topology. (`Axis.cover`, `higher_isometric_machine_of_multiplier`, `strongGeneric_of_cover`)

**Step 2. The periodic family.** Let $\mathcal U$ be the set of periodic maps whose $d$-jets lie in $D$ everywhere. The closed balls of radius $1/8$ around a finite set of points cover the unit cube, so their $\mathbb Z^n$-translates cover $\mathbb R^n$. Since jets of periodic maps are periodic, it suffices to check $D$ on these compact balls, and compactness gives a $C^d$ margin; this proves openness. For density, perturb on one ball at a time: cut off a Euclidean perturbation from Step 1 and repeat it periodically, keeping it so small that the earlier balls stay inside $D$. (`cover`, `stable`, `on_window`, `on_patch`, `on_finite`, `periodic_dense`, `periodic_generic`)

**Step 3. Periodization.** If $f$ vanishes outside the closed ball of radius $1/3$ around $a$, then $\sum_{z\in\mathbb Z^n}f(x+z)$ is locally a single translate, because distinct translates of that ball are disjoint. The sum is periodic, smooth and has the same $C^m$ bounds. Since $\Psi$ commutes with translations and is local, a local solution of $\Psi(X+u)=\Psi(X)+b$ near the ball gives a periodic solution with the periodized $u$ and $b$. (`tile`, `tile_local`, `tiled`, `small_tile`, `psi_shift`, `tile_solution`)

**Step 4. One ball.** Let $\varphi$ equal $1$ near the ball of radius $1/8$ around $a$ and vanish outside radius $1/4$. Apply the local solver of Step 1 on radius $1/3$ to the cut-off data $\varphi e$ and periodize. The resulting change $b$ is periodic and small, vanishes where $e$ vanishes, and equals $e$ on all translates of the ball of radius $1/8$. (`cutoff`, `local_slice`, `single`)

**Step 5. Successive corrections.** Treat the balls of Step 2 one after another, each time with the remaining data. The new residual vanishes on the plateau just treated and wherever the previous residual vanished. The tolerances are chosen backwards, so that every intermediate map stays in the neighbourhood where the next solver works and the total displacement is less than $r$ in $C^m$. After the last ball the residual vanishes on all translates of all balls, that is, everywhere. $\qquad\blacksquare$ (`successive`, `gromov73`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/PeriodicMetrics/Statement.lean) | Periodic maps, the periodic generic family, the statement |
| [Tile.lean](lean/PeriodicMetrics/Tile.lean) | Sums over integer translates |
| [Cut.lean](lean/PeriodicMetrics/Cut.lean) | Cut-off functions on balls of radius $1/8$, $1/4$, $1/3$ |
| [Translate.lean](lean/PeriodicMetrics/Translate.lean) | Translation invariance and locality of $\Psi$ |
| [Region.lean](lean/PeriodicMetrics/Region.lean) | A finite cover of the unit cube and stability of the jet condition |
| [Density.lean](lean/PeriodicMetrics/Density.lean) | Density of the periodic family |
| [Correction.lean](lean/PeriodicMetrics/Correction.lean) | One ball, then successive corrections |
| [Proof.lean](lean/PeriodicMetrics/Proof.lean) | The theorem |
| [Audit.lean](lean/PeriodicMetrics/Audit.lean) | The statement in full, with the axiom report |
