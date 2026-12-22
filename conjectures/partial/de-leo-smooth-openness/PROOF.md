# Local openness of the induced metric map

[De Leo (arXiv:1711.01709, Asian J. Math. 2019)](https://arxiv.org/pdf/1711.01709#page=2) proved Gromov's conjecture that the operator $\Phi(X)=(dX)^\top dX$, sending a map $X\colon M\to\mathbb R^q$ to its induced metric, is infinitesimally invertible and open on generic maps when $q>n(n+1)/2$. This folder formalizes the openness, on the same generic set on which the linearization is inverted in [microflexibility](../gromov-77-microflexibility/).

**Theorem.** Let $n\ge1$, $s=n(n+1)/2$ and $q>s$. Let $M$ be a nonempty smooth, Hausdorff, second-countable manifold of dimension $n$. There is a set $\mathcal U$ of smooth immersions $M\to\mathbb R^q$ with the following properties, all for the strong (Whitney) $C^\infty$ topology.

1. $\mathcal U$ is open and dense in $C^\infty(M,\mathbb R^q)$.
2. For $X\in\mathcal U$ the linearization $L_XY=\frac{d}{dt}\Phi(X+tY)\big|_{t=0}$ has a right inverse which is a linear differential operator of finite order, with coefficients depending smoothly on a finite jet of $X$.
3. For every $X\in\mathcal U$ and every neighbourhood $V$ of $X$ there is a neighbourhood $W$ of $\Phi(X)$ in the smooth symmetric two-tensors such that every $h\in W$ equals $\Phi(Y)$ for some $Y\in V\cap\mathcal U$:

   $`\displaystyle \forall X\in\mathcal U,\ \forall V\ni X,\ \exists W\ni\Phi(X),\qquad W\subseteq \Phi(V\cap\mathcal U).`$

Equivalently, $\Phi$ restricted to $\mathcal U$ is an open map into smooth symmetric two-tensors, and into Riemannian metrics.

## Proof

**Step 1. The generic set and the linear inverse.** From [microflexibility](../gromov-77-microflexibility/): there are a locally finite cover of $M$ by compact sets in charts, a partition of unity, and a finite-order rule $A$ with a polynomial denominator $b$ in the jets of $X$, such that the set $\mathcal U$ of maps on which $b$ does not vanish in any chart is open, dense, consists of immersions, and carries the inverse in item 2. (`global_linear`, `infinitesimal`)

In one chart this gives an open set of $k$-jets and smooth coefficients $\mathrm{coeff}$ such that $Y=\mathrm{coeff}(j^kX)(j^kh)$ solves $L_XY=h$ for every smooth symmetric $h$. (`Machine`, `fromPlan`, `Machine.solves`)

**Step 2. The quadratic identity.** $\Phi(X+Y)=\Phi(X)+L_XY+\Phi(Y)$. Hence if $L_XV=h-\Phi(X)$, then $h-\Phi(X+Y)=L_X(V-Y)-\Phi(Y)$. (`metric_sum`, `error_step`)

**Step 3. Smoothing operators.** On $\mathbb R^n$ let $S_{t,p}$ be convolution at scale $1/t$ with a fixed bump, corrected $p$ times so that low-degree Taylor terms are reproduced. For compactly supported $f$ there are tame bounds
```math
\|S_{t,p}f\|_{C^j}\le C\,t^j2^p\|f\|_{C^0},\qquad \|f-S_{t,p}f\|_{C^j}\le 2^p\,t^{-r}\|f\|_{C^{j+r}}\quad(r\le p),
```
and $S_{t,p}$ moves supports by at most $p/t$. (`smooth_high`, `smooth_error`, `smooth_local`, `smoother_exists`)

**Step 4. The iteration in one chart.** Fix $X$ and a target $g_0$ on a compact set. Starting from $u_0=0$ put
```math
u_{i+1}=u_i+S_{t_i,p_i}\big(\mathrm{coeff}(j^k(X+u_i))\,j^k(g_0-\Phi(X+u_i))\big),\qquad t_{i+1}^2=t_i^3 .
```
If $g_0-\Phi(X)$ is small in $C^k$ and $t_0$ is large, every $u_i$ stays in the domain of the machine, its support stays in a fixed neighbourhood of the compact set, and the error $g_0-\Phi(X+u_i)$ is at most $t_i^{-(4m+12)}$ in $C^k$. By Step 2 and the tame bounds, the error decays faster than every power of $t_i$. (`step`, `Setup.run`, `Setup.improvement`, `rapid`)

The series $\sum_i(u_{i+1}-u_i)$ converges in every $C^j$, so its limit $u$ is smooth and small in $C^m$, and $\Phi(X+u)=g_0$. (`limit_smooth`, `small`, `off_outer`, `exact`, `compact_inversion`)

Uniformly for $X$ near a fixed reference map on a compact set $L$, this gives: for every compact $K\subset\mathop{\mathrm{int}}L$ and $r>0$ there is $\varepsilon>0$ such that every smooth symmetric $e$ supported in $K$ with $`\|e\|_{C^{m'}}<\varepsilon`$ is $\Phi(X+u)-\Phi(X)$ for some smooth $u$ supported in $L$ with $`\|u\|_{C^m}<r`$. Here $m'$ is a fixed larger order. (`localized`)

**Step 5. A coloured refinement.** Refine the cover so that the pieces carry colours $0,\dots,n+1$ and pieces of one colour are disjoint. The colouring compares the partition functions $\rho_i$ multiplied by weights $e^{\sum_b i^b z_b}$ with $z\in\mathbb R^{n+2}$. A Hausdorff-dimension count shows that for generic $z$ no $n+2$ of the weighted functions take one common positive value at one point. (`untie`, `front_cover`, `refine_cover`)

**Step 6. Patching.** Cut the change $h-\Phi(X)$ into the pieces $`\rho_i\,(h-\Phi(X))`$. Solve each piece in its chart by Step 4, extend the correction by zero, and add all corrections of one colour at once; they have disjoint supports. After $n+2$ rounds, one per colour, the full change is realized. The tolerances of each round are chosen from those of the next round, piece by piece, which gives one strong neighbourhood. (`cut_small`, `one_patch`, `batch`, `rounds`, `nonlinear`)

**Step 7. Conclusion.** Steps 1 and 6 give items 1 to 3. $\qquad\blacksquare$ (`locally_open`, `joint`)

The [statement audit](../gromov-77-microflexibility/lean/StatementAudit.lean) unfolds the windows into the strong Whitney topology and shows that item 3 is equivalent to openness of $\Phi|_{\mathcal U}$, also as a map into Riemannian metrics. (`open_iff`, `open_on_metrics`, `audited_joint`)

**Remark.** For $q\le s$ there is no finite-order linear differential right inverse on any nonempty chart ([Lower.lean](../gromov-77-microflexibility/lean/Gromov/Lower.lean), `audited_threshold`). Whether $\Phi$ is still open for $q\le s$ is not decided here. Global realization of a prescribed metric is also not addressed.

## Lean

| File | Content |
|---|---|
| [Quadratic.lean](lean/Gromov/Quadratic.lean) | The quadratic identity and the error after one step |
| [Gram.lean](lean/Gromov/Gram.lean) | The induced metric in coordinates |
| [Control.lean](lean/Gromov/Control.lean) | Pointwise jet bounds |
| [Products.lean](lean/Gromov/Products.lean) | Jet bounds for products and compositions |
| [Machine.lean](lean/Gromov/Machine.lean) | The local linear inverse as a jet rule |
| [Mollify.lean](lean/Gromov/Mollify.lean) | Mollification and its derivative bounds |
| [Residual.lean](lean/Gromov/Residual.lean) | Removal of low-order terms and rescaling |
| [Smoothing.lean](lean/Gromov/Smoothing.lean) | The smoothing operators and their tame bounds |
| [Frequency.lean](lean/Gromov/Frequency.lean) | The scales $t_{i+1}^2=t_i^3$ and the orders used |
| [Balance.lean](lean/Gromov/Balance.lean) | Arithmetic of gains and losses along the scales |
| [Update.lean](lean/Gromov/Update.lean) | Smoothed updates and their bounds |
| [OrbitBounds.lean](lean/Gromov/OrbitBounds.lean) | Bounds and supports along the iteration |
| [Stage.lean](lean/Gromov/Stage.lean) | Hypotheses of the iteration in one chart |
| [Advance.lean](lean/Gromov/Advance.lean) | One iteration step improves the error |
| [Rapid.lean](lean/Gromov/Rapid.lean) | The iteration runs and the error decays rapidly |
| [Limit.lean](lean/Gromov/Limit.lean) | The limit is smooth and small |
| [ExactResult.lean](lean/Gromov/ExactResult.lean) | The limit solves the equation exactly |
| [Localized.lean](lean/Gromov/Localized.lean) | Solution of compactly supported changes in one chart |
| [Ties.lean](lean/Gromov/Ties.lean) | Generic weights have no ties |
| [TopSets.lean](lean/Gromov/TopSets.lean) | Each point lies in a top set of at most $n+1$ pieces |
| [Colors.lean](lean/Gromov/Colors.lean) | The coloured refinement of the cover |
| [Gauge.lean](lean/Gromov/Gauge.lean) | Piecewise tolerances and strong windows |
| [Cut.lean](lean/Gromov/Cut.lean) | Cutting a tensor by the partition of unity |
| [Place.lean](lean/Gromov/Place.lean) | Solution on one piece |
| [Round.lean](lean/Gromov/Round.lean) | Simultaneous solution on all pieces of one colour |
| [Rounds.lean](lean/Gromov/Rounds.lean) | All colours, and the nonlinear statement |
| [Joint.lean](lean/Gromov/Joint.lean) | The theorem |
