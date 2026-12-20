# Short lifting for families of regular isometric maps

[Statement](../../../results/gromov-77-microflexibility/lean/gromov/lifting/statement.lean) · [Proof](../../../results/gromov-77-microflexibility/lean/gromov/lifting/conclusion.lean) · [Roots](../../../results/gromov-77-microflexibility/lean/gromov/lifting/audit.lean) · [Gromov, pp. 51–52](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=51) · [Item 77](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)

**Proved in Lean.** `Gromov.Lifting.parametric : Parametric`. Put $s=n(n+1)/2$. For $n>0$ and $q>s$, the same Euclidean class has strong Whitney openness and density, a simultaneous differential inverse, local metric openness, and the following property.

Fix a smooth source $M$ as in the [base problem](statement.md). Fix a tensor $g$ and consider solutions of
$$
\Phi(X)=(dX)^\top dX=g.
$$
Take a compact parameter space $P$, open $V\subset U\subset M$ and compact $K\subset V$. Suppose $X_p$ are regular solutions on $U$ and $H_{t,p}$ are solutions on $V$ with $H_{0,p}=X_p$ there. Families are continuous jointly with all spatial derivatives. No derivatives in $p$ or $t$ are needed.

There is **one** $\epsilon>0$ for all parameters, an open $K\subset W\subset V$, a compact $D\subset V$, and a continuous family of regular solutions on $U$ satisfying
$$
Y_{0,p}=X_p,\quad
Y_{t,p}|_W=H_{t,p}|_W\quad(0\le t\le\epsilon),\quad
Y_{t,p}|_{U\setminus D}=X_p|_{U\setminus D}.
$$
If the input stays fixed for a particular $p$ on $V$, so does the lift on $U$. The code extends time to the unit interval by clipping. The agreement with the original homotopy is only asserted for short time.

For a compact pair $K\subset B$, take $U$ to be an open neighborhood of $B$ and restrict the result there. Germs here use **common representatives**. Initial equality must hold on a common neighborhood of $K$, after shrinking if necessary. This avoids any assumption about which maps to a direct limit of spaces of germs have joint representatives. Regularity tests the chosen open jet condition on each compact chart containing a point. The lemma `same_class` identifies its global sections with the original good set. No assertion covers arbitrary singular solutions or the existence of solutions for every $g$.

## Where the parameter matters

1. [Family](../../../results/gromov-77-microflexibility/lean/gromov/lifting/family.lean) and [Smoothing](../../../results/gromov-77-microflexibility/lean/gromov/lifting/smoothing.lean) keep spatial derivatives jointly continuous under the operations of the local inverse. [Uniform](../../../results/gromov-77-microflexibility/lean/gromov/lifting/uniform.lean) and [Convergence](../../../results/gromov-77-microflexibility/lean/gromov/lifting/convergence.lean) give a common iteration and summable bounds for each derivative. Pointwise existence of corrections would allow discontinuous choices.
2. [Local](../../../results/gromov-77-microflexibility/lean/gromov/lifting/local_result.lean) and [Repair](../../../results/gromov-77-microflexibility/lean/gromov/lifting/repair.lean) correct a compactly supported error. A vanishing error produces zero displacement. This preserves the initial section and stationary parameters.
3. [Step](../../../results/gromov-77-microflexibility/lean/gromov/lifting/step.lean) blends the previous lift with the required homotopy by a cutoff. The defect vanishes on the regions of agreement, so the repair can be supported away from both the old and new compact pieces. A finite cover completes the construction.
4. [Conclusion](../../../results/gromov-77-microflexibility/lean/gromov/lifting/conclusion.lean) uses compactness, local finiteness of the chart tests and openness of the good jets to keep the result regular for a uniform time. It combines the lifting theorem with the base results.

Run `./verify.sh lifting` from `math`. The audit checks the roots and exports their dependencies for kernel replay.

## A second result for a formal parameter

[Formal](../../../results/gromov-77-microflexibility/lean/gromov/lifting/formal.lean) treats a different question. Start with a map $X$ in the same class and any smooth first variation $Y_1$. For a formal series $X(t)=X+\sum_{j\geq1}t^jY_j$ the coefficient of order $m\geq2$ in its metric is
$$
L_XY_m+\tfrac12\sum_{j=1}^{m-1} L_{Y_j}Y_{m-j}.
$$
The sum involves previously determined maps. Subtract it from the prescribed tensor at order $m$ and apply the original differential inverse at $X$. `Formal.extend` solves the whole sequence by induction. `Formal.bending` sets the desired higher coefficients to zero and assumes $L_XY_1=0$. Thus every infinitesimal isometric bending at such an $X$ extends to all formal orders. Existence of a convergent series, or of a smooth path with that tangent, does not follow from the recursion. The short lifting theorem above takes an already existing family on $V$.

## Integrating an infinitesimal bending on a patch

[Velocity](../../../results/gromov-77-microflexibility/lean/gromov/lifting/velocity.lean) proves `Bending.generic`. For $M=\mathbb R^n$ the regular family can be chosen to satisfy the following additional property. Take a compact family of maps $X_p$ in this family, with smooth spatial velocities $V_p$ satisfying $L_{X_p}V_p=0$. Suppose the velocities vanish off a common compact $K\subset\operatorname{int}L$, with $L$ compact. All spatial derivatives of the data must be jointly continuous. Then for a common short time there are exact isometries relative to the starting metrics,
$$
\Phi(Y_{t,p})=\Phi(X_p),\quad Y_{0,p}=X_p,\quad
\|\partial^j(Y_{t,p}-X_p-tV_p)\|_\infty\le C_j t^{3/2}.
$$
For each $j$ the estimate is uniform over $P$. The change vanishes off $L$ and the maps remain regular. In particular the right derivative at zero is $V_p$ in every spatial order. One can include both $V_p$ and $-V_p$ in the parameter space. There is no assertion of smooth dependence at positive times or convergence of the formal series.

The proof uses the same iteration as the lifting theorem. Write $T_i$ for its smoothing frequencies. If the initial error through order $k$ is at most $r^4$, [Dependence](../../../results/gromov-77-microflexibility/lean/gromov/lifting/dependence.lean) bounds the $j$th derivative of the $i$th update by $A T_i^d r^4$. Here $d$ can depend on $j$ and the setup. The product of earlier losses is bounded by a fixed power of $T_i$ since $T_{i+1}^2=T_i^3$. Uniform rapid decay also gives the bound $A T_i^{-3d-4}$ after increasing $A$. Multiplying three copies of the first estimate and one of the second, then taking fourth roots, gives $Ar^3/T_i$. This is summable. [Holder](../../../results/gromov-77-microflexibility/lean/gromov/lifting/holder.lean) proves the resulting three-quarter power estimate at zero residual. [Bending](../../../results/gromov-77-microflexibility/lean/gromov/lifting/bending.lean) applies it to $X+tV$, whose error is exactly $-t^2\Phi(V)$, so $r$ can be chosen proportional to $\sqrt t$.
