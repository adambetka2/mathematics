# Minimum number of cubes for $`y\,(dx)^3`$ on the plane

[Gromov, question 44](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) asks for the least number of exact $p$-th powers needed to write a given form; in the cubic case on the whole plane the known bounds were $5\le l\le6$, and this folder shows $l=5$.

**Theorem.** There is a smooth map $H=(H_1,\dots,H_5)\colon\mathbb R^2\to\mathbb R^5$ with
```math
\sum_{i=1}^5\big(dH_i(u,v)\big)^3=y\,u^3\qquad\text{at every }(x,y)\in\mathbb R^2\text{ and for all }(u,v).
```
No smooth map into $\mathbb R^q$ with $q\le4$ has this property, so the minimum is $5$. (`five`, `minimum_whole_plane`)

## Proof

**Step 1. Lower bound.** Any smooth solution on the strip $|y|<1$ with $q$ components for the $p$-th power has $q\ge p+2$, so $q\ge5$ for $p=3$. (`HigherOrderPDE.Waring.Cone.lower`, from [higher order PDE](../gromov-higher-order-pde/))

**Step 2. The equations.** Write $`dH=A\,dx+B\,dy`$ with $A,B$ valued in $\mathbb R^5$, and let $P(a)=\sum_ia_i^3$ with polarization $T$. The identity for all $(u,v)$ is equivalent to
```math
P(A)=y,\qquad T(A,A,B)=0,\qquad T(A,B,B)=0,\qquad P(B)=0,
```
together with the integrability condition $\partial_yA=\partial_xB$.

**Step 3. Compactification.** Put $s=y/\sqrt{1+y^2}\in(-1,1)$ and
```math
A(x,y)=(1+y^2)^{1/6}\,\hat A(x,s),\qquad B(x,y)=(1+y^2)^{-1/3}\,\hat B(x,s).
```
Since $1-s^2=(1+y^2)^{-1}$, the equations of Step 2 become
```math
P(\hat A)=s,\quad T(\hat A,\hat A,\hat B)=T(\hat A,\hat B,\hat B)=P(\hat B)=0,\quad \partial_x\hat B=(1-s^2)\,\partial_s\hat A+\tfrac13s\,\hat A .
```
(`sOfY`, `uncompA`, `uncompB`, `uncomp_alg`, `uncomp_cross_partial`) The whole line $y\in\mathbb R$ corresponds to $|s|<1$.

**Step 4. An analytic solution near $x=0$.** There is $\varepsilon>0$ and real-analytic $\hat A,\hat B$ on $|x|<\varepsilon$, $|s|<11/8$ satisfying the system of Step 3. (`exists_ck_solution`) It is obtained as a Cauchy–Kovalevskaya problem in $x$:

- The initial data at $x=0$ are built from the fourth-difference weights $w=(1,-4,6,-4,1)$ at the nodes $r=(-2,-1,0,1,2)$, whose moments $\sum_ir_i^kw_i$ vanish for $k\le3$ and equal $24$ for $k=4$. With $`B^*_i=w_i^{1/3}`$, $`A^*_i=r_iB^*_i`$, $`C^*_i=r_i^2B^*_i`$ as leading coefficients in $s$, these moments give initial series that satisfy the constraints at $x=0$ and have invertible Jacobians. A rescaling by a small $\delta$ makes the data fit the radius $11/8$. (`BStar`, `AStar`, `CStar`, `J0_ker_eq_zero`, `exists_initData`)
- The algebraic constraints drop rank at $s=0$. Introducing $q=T(\hat A,\hat A,\partial_s\hat B)$ and splitting $\hat A=\tilde A+\mu\hat B$ with $\mu$ independent of $s$ removes the resulting pole and leaves a nonsingular first-order analytic system for $(\tilde A,\hat B,q)$.
- Its power series solution is defined by a forward recursion in the $x$-degree, converges in Wiener algebras of bivariate series, and preserves the four constraints. (`ckRec`, `ck_convergence`, `ck_constraints`)

**Step 5. Back to the strip.** Undoing Step 3 gives smooth fields $A,B$ on $|x|<\varepsilon$, $y\in\mathbb R$ with $\partial_yA=\partial_xB$ and the cubic identities. Their primitive
```math
H_{\mathrm{strip}}(x,y)=x\int_0^1A(tx,0)\,dt+y\int_0^1B(x,ty)\,dt
```
has $`dH_{\mathrm{strip}}=A\,dx+B\,dy`$. (`Hstrip`, `hasFDerivAt_Hstrip`)

**Step 6. The whole plane.** Let $\Phi(x,y)=\big(\tfrac\varepsilon2\tanh x,\ (\tfrac\varepsilon2)^{-3}\cosh^6x\cdot y\big)$, a smooth map of $\mathbb R^2$ into the strip. Its first component has derivative $\tfrac\varepsilon2\cosh^{-2}x$, so with $`U=\tfrac\varepsilon2\cosh^{-2}x\,u`$ and $`Y=(\tfrac\varepsilon2)^{-3}\cosh^6x\,y`$ the map $H=H_{\mathrm{strip}}\circ\Phi$ satisfies $`\sum_i(dH_i(u,v))^3=Y\,U^3=y\,u^3`$. $\qquad\blacksquare$ (`stripMap`, `five`, `minimum_whole_plane`)

## Shape of five-component solutions

Lean also proves that a five-component solution cannot be simple in the vertical direction, which explains why the solution above has curved vertical trajectories.

1. No solution has the form $`H(x,y)=D(x)+t(x,y)\,B(x)`$ with smooth $D,B,t$, and no monotonicity of $t$ is assumed. If the vertical derivative vanished on a horizontal interval, the mixed derivative would vanish there, against the $y$-derivative of the cubic identity. So the identity holds for all slopes along $B$. On the coordinates where $B\ne0$, the vectors $D'$, $B'$, $B$ span a totally isotropic subspace for the nondegenerate diagonal form with entries $B_i$, which has dimension at most two. This forces the horizontal cubic, as a function of $t$, to have a critical point, while $t$ covers the whole line. (`ruled`, `no_lines`)
2. Every solution has $H_y\ne0$ everywhere: if $B=H_y$ vanished at a point, differentiating $T(A,A,B)=0$ in $x$ would give $T(A,A,A_y)=0$, against $3T(A,A,A_y)=\partial_yP(A)=1$. (`nonvanish`)
3. The cubic $P$ cannot vanish on the plane spanned by $H_y$ and $H_{yy}$ at every point. Otherwise $A$, $H_y$, $H_{yy}$ would be totally isotropic for the form with entries $B_i$ near a point of maximal support, which forces $H_y,H_{yy}$ to be dependent everywhere; then the projection $B_iB_j/\sum_kB_k^2$ is constant in $y$ and $H$ has the ruled form of item 1. (`parallel`, `affine`, `obstruction`)
4. In particular no solution is quadratic in $y$, $`H=D(x)+y\,E(x)+y^2F(x)`$, since then $H_y(x,y)+sH_{yy}(x,y)=H_y(x,y+s)$ and item 3 fails. (`quadratic`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/MinimumWidth/Statement.lean) | The five-component statement and the algebraic obstruction for ruled maps |
| [Proof.lean](lean/MinimumWidth/Proof.lean) | Isotropic subspaces and the algebraic obstruction |
| [Curves.lean](lean/MinimumWidth/Curves.lean) | No ruled solution $D(x)+t(x,y)B(x)$ |
| [Audit.lean](lean/MinimumWidth/Audit.lean) | The ruled obstruction in full, with axiom reports |
| [GeneralDefs.lean](lean/MinimumWidth/GeneralDefs.lean) | Velocity, acceleration and the null-plane condition |
| [GeneralJets.lean](lean/MinimumWidth/GeneralJets.lean) | Differentiated identities and nonvanishing of $H_y$ |
| [GeneralSupport.lean](lean/MinimumWidth/GeneralSupport.lean) | Locally constant support and isotropy |
| [GeneralLines.lean](lean/MinimumWidth/GeneralLines.lean) | Dependent velocity and acceleration force a ruled map |
| [GeneralQuadratic.lean](lean/MinimumWidth/GeneralQuadratic.lean) | No solution quadratic in $y$ |
| [GeneralAudit.lean](lean/MinimumWidth/GeneralAudit.lean) | The shape statements in full, with axiom reports |
| [Wiener.lean](lean/MinimumWidth/Wiener.lean) | Wiener algebras on disks and matrix inversion |
| [Biseries.lean](lean/MinimumWidth/Biseries.lean) | Bivariate power series, majorant bounds and smooth evaluation |
| [VandermondeInit.lean](lean/MinimumWidth/VandermondeInit.lean) | The Vandermonde initial data and their invertibility |
| [CKSolution.lean](lean/MinimumWidth/CKSolution.lean) | The recursion, its convergence and the preserved constraints |
| [GlobalFive.lean](lean/MinimumWidth/GlobalFive.lean) | Uncompactification, primitive, pullback and the minimum |
| [FiveAudit.lean](lean/MinimumWidth/FiveAudit.lean) | The theorem in full, with axiom reports |
