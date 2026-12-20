# Item 42 for surfaces

[Theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_manifold.lean) · [Local solver](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_solver.lean) · [Statement of item 42](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean) · [Dimension ranges](../../../results/gromov-42-curved-targets/README.md)

For a smooth surface $M$ and a smooth manifold $N$ of dimension $q\ge4$ with **any fixed smooth nondegenerate symmetric metric** $h$, the formal result is

$$
\exists\,\mathcal U\subset C^\infty(M,N)\ \text{strong Whitney open dense},\qquad
d\Phi_h(X)R_X g=g\quad(X\in\mathcal U).
$$

Here $\Phi_h(X)=X^*h$. A single rule depends smoothly on finitely many derivatives of $X$ and linearly on finitely many derivatives of the symmetric tensor $g$. This is an infinitesimal assertion. It does not assert global existence for a specified nonlinear metric, or integration of a parametric deformation into a curved target.

For $q\ge5$ use [the differentiated minor](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_improved.lean). The rest of this note explains the $q=4$ case.

## The four moments

In coordinates set $U_i=\partial_iX$, $H_{ij}=X_{ij}+\Gamma(X)(U_i,U_j)$ and $W=h(X)V$. From [the linearization](../../../results/gromov-42-curved-targets/lean/gromov/curved/minor_identity.lean),

$$
d\Phi_h(X)[V]_{ij}=\partial_i(U_j\cdot W)+\partial_j(U_i\cdot W)-2H_{ij}\cdot W .
$$

At an immersion choose two coordinate axes $e_r,e_s$ completing $Z=(U_0,U_1,e_r,e_s)$ to a basis. Write the three vectors $H_{00},2H_{01},H_{11}$ in that basis. Denote the four rows of coefficients by $a,t,u,v$, each a triple. For $w=Z^\top W$ the system becomes

$$
(\partial_0w_0,\ \partial_1w_0+\partial_0w_1,\ \partial_1w_1)
-aw_0-tw_1-uw_2-vw_3
=(g_{00}/2,g_{01},g_{11}/2).
$$

The advantage is that varying $\partial_{00} X^r$, $\partial_{01} X^r$ or $\partial_{11} X^r$ moves the corresponding entry of $u$ at rate $1,2,1$ respectively, with other entries fixed. The same holds for $s,v$. Neither the frame nor the connection term changes. See [BasisShift](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_basis_shift.lean) and [Moments](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_moments.lean).

## An obstruction to adjoint solutions

Use the polynomial differential algebra on the twelve entries of $a,t,u,v$ before substituting any map. In the quotient by the adjoint equations and all their derivatives the three symbols $e=(e_0,e_1,e_2)$ obey

$$
D_0e_0+D_1e_1+a\cdot e=0,\quad
D_0e_1+D_1e_2+t\cdot e=0,\quad
u\cdot e=v\cdot e=0.
$$

Let $I$ be the ideal of scalars annihilating all three entries. A scalar $b\in I$ gives finite differential identities, one for each entry. Transposing gives a local inverse where $b\ne0$, with division by $b$ applied to the input. [Universal](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_universal.lean), [Plan](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_plan.lean) and [Transpose](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_transpose.lean) check this implication.

Set
$$
B=u\times v,\qquad A=\begin{pmatrix} B_0&B_1\\ B_1&B_2\end{pmatrix},\qquad \Delta=\det A,\qquad
r=\operatorname{adj}(A)\left(\operatorname{div} A + (a\cdot B,t\cdot B)^\top\right).
$$

Where $\Delta\ne0$, writing $e=\lambda B$ suggests $\Delta\,D\lambda=-r\lambda$. Commuting derivatives gives the compatibility polynomial
$$
C=\Delta(D_0r_1-D_1r_0)-r_1D_0\Delta+r_0D_1\Delta.
$$

[Compatibility](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_compat.lean) proves $B_j^3C\in I$ without any division. This scalar alone does not give a generic everywhere test.

## Why three independent conditions survive

[Symbol](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_symbol.lean) and [Characteristic](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_char.lean) work at a minimal prime $Q$ above $I$. If $f\in Q$, a least-power argument applied to the adjoint gives
$$
A\,Df=0,\qquad u_0(D_1 f)^2-u_1D_0fD_1f+u_2(D_0 f)^2=0\pmod Q
$$
and the analogous quadratic for $v$. The identities must also control specializations of $Q$. In [Detect](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_detect.lean) the alternatives are transferred to a possibly larger prime. [Pull](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_pull.lean) then works with the actual coefficients by contracting a prime of the smooth jet algebra back to the polynomial ring.

* **Invariant component.** If $\Delta\notin Q$, every $D_0^k C$ belongs to $Q$. Write $V_{\ell,j,k}$ for differentiation with respect to the $(j,k)$ map derivative in the first or second extra coordinate, $\ell=0,1$. If there are no three independent triangular tests in the specialized prime $P$, all sufficiently high $V$ send $P$ into $P$. The ideal of $f$ for which $D_0^j f\in P$ for every $j$ is then stable under **all** $V$. Indeed the sequence $V_{\ell,j+t,k}D_0^t f$ vanishes modulo $P$ for large $t$. Its $m$-th finite difference is $D_0^m V_{\ell,j+t+m,k}D_0^t f$, identically zero for large $m$ by finite order. Descending differences give the assertion at $t=0$, and the commutator gives stability of the whole ideal. Now $V_{1,4,0}C=\Delta B_0u_2$. Applying $V_{1,2,0}$ twice, $V_{1,1,1}$ once and $V_{0,0,2}$ four times gives $96$. A proper ideal over the rationals cannot contain this constant. See [Difference](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_difference.lean), [Vertical](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_vertical.lean) and [Highest](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_highest.lean).
* **Singular matrix, nonzero cross product.** If $\Delta\in Q$, each row of $A$ defines a directional derivative preserving $Q$. For $B_0\notin P$ take $\Delta,T\Delta,T^2\Delta$ with $T=B_0D_0+B_1D_1$. They have a triangular nonzero minor using second, third and fourth derivatives. The second row works when $B_2\notin P$. See [Simple](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_simple.lean).
* **Vanishing cross product after specialization.** Two constraints can come from proportionality of $u,v$. A third follows directly in the exceptional coefficient and repeated-root cases. Otherwise $u_2\ne0$ and $u_1^2-4u_0u_2\ne0$ modulo $P$. If $B$ already vanishes on $Q$, use the characteristic quadratic for $f=B_1$. If it does not, eliminate the direction $y=B_1/B_0$ between $u_0+u_1y+u_2y^2$ and $(D_0+yD_1)(B_2-2yB_1+y^2 B_0)$, holding $y$ fixed in the differentiation. The eliminant remains valid even when $B_0$ specializes to zero. The second derivatives of the two respective tests in direction $V_{1,3,0}$ are $2u_2^3$ and $-2u_2^5(u_1^2-4u_0u_2)$. The test or its first derivative supplies the missing independent equation. See [Resultant](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_resultant.lean), [Double](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_double.lean) and [Probes](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_probes.lean).

## From formal algebra to one generic operator

[Compact](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_compact.lean) uses an ultrafilter to extract a finite list of multipliers and tests. Sum the squares of the multipliers. [Cylinder](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_cylinder.lean) through [Specialize](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_specialize.lean) implement the differential algebra of smooth functions depending on finitely many map derivatives, uniformly over the smooth correction functions. [Trace](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_trace.lean) verifies substitution along actual maps. [Bounds](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_bounds.lean) takes one finite order across all frame choices and tests. This part is nonconstructive. There is no numerical order estimate or implemented numerical solver for the four-dimensional case.

[Submersion](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_submersion.lean) realizes each triangular test in one finite family of polynomial perturbations. With $d$ parameters and two source variables, the regular zero sets have Hausdorff dimension at most $d+2-3=d-1$. [Dense](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_dense.lean) avoids their projections along with nonimmersions. [Local](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_local.lean) verifies the exact equation in each frame.

Finally, choose smooth weights on the union of the good frame domains in jet space. Each vanishes near each point where its frame rule is unavailable. Apply the individual rules to the **weighted inputs**. [Scale](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_scale.lean) and [Glue](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_glue.lean) include every derivative of the weights. This gives one operator in [Solver](../../../results/gromov-42-curved-targets/lean/gromov/curved/surface_solver.lean). [The atlas theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/atlas_reduction.lean) then handles chart changes on both manifolds.

The reduction to one scalar $\lambda$ uses the two normal rows in a space of dimension three. At $n=3,q=7$ there are four normal rows in a space of dimension six. Even at full row rank the undetermined adjoint density has two components. The scalar argument above does not settle that system.
