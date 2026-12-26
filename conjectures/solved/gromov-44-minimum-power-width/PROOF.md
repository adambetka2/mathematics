# Minimum number of exact powers for $y\,(dx)^p$ on the plane

[Gromov, question 44, p. 43](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) asks for a minimum in the smooth and real-analytic classes. We use $x$ for his $z$. The preceding display and question 49 use $p$th powers. The question itself prints squares on the right. [Both statements](lean/MinimumWidth/Powers/Statement.lean) are treated here.

**Theorem.** For natural numbers $p,q$, there is a smooth $H\colon\mathbb R^2\to\mathbb R^q$ with
$$
\sum_{i=1}^{q}\big(dH_i(x,y)[u,v]\big)^p = y u^p
\qquad (x,y,u,v\in\mathbb R)
$$
if and only if $p$ is odd, $p\ge3$ and $q\ge p+2$. The same equivalence holds for real-analytic $H$. For squares on the right the equation is impossible for all $p,q$, since $y=-1$ and $u=1$ give a negative right side in the displayed convention.

[Classification.lean](lean/MinimumWidth/Powers/Classification.lean) proves `question44`, `minimum_smooth` and `minimum_analytic` in `Wave3.Width.Powers`. [Obstructions.lean](lean/MinimumWidth/Powers/Obstructions.lean) proves `literal_squares`. [Audit.lean](lean/MinimumWidth/Powers/Audit.lean) checks the expanded statement and reports the axioms. Run `lake build MinimumWidth`.

## Proof for all degrees

**Necessity.** The same sign test excludes every even degree including zero. For $p=1$, the sum of the components is constant on every vertical line, yet its horizontal derivative is $y$. For $p>0$, restriction to $|y|<1$ gives $q\ge p+2$ by [the strip lower bound](../../partial/gromov-higher-order-pde/lean/HigherOrderPDE/Waring/Cone/Line.lean). Zero components can be appended in positive degree.

**Initial curve.** Suppose $p\ge3$ is odd. Take $p+2$ distinct nodes $r_i$ and nonzero weights $w_i$ with moments zero in degrees $0,\ldots,p$ and one in degree $p+1$. Set $B_i^p=w_i$, $A_i=r_iB_i$, and prescribe initial velocity $B'_i=r_i^{p-1}B_i$. The moment rows have Vandermonde rank. Two coordinate rows complete them to an invertible matrix. Solve first for the velocity of $B$ and then for that of $A$ by differentiating the equations for
$$
T_j=\sum_i A_i^j B_i^{p-j}.
$$
The resulting analytic curve has $T_p=s$, $T_j=0$ for $j<p$ and $\sum_i A_i B_i^{p-2}B'_i=0$. Replacing $s$ by $\lambda s$ for small $\lambda>0$ gives convergent initial data on a disk of radius greater than one, with $T_p=\lambda s$. See [Nodes](lean/MinimumWidth/Powers/Nodes.lean), [InitialFlow](lean/MinimumWidth/Powers/InitialFlow.lean) and [Seed](lean/MinimumWidth/Powers/Seed.lean).

**Evolution.** Put $L=(1-s^2)\partial_s+s/p$. The top moment equation loses rank at $s=0$. Before imposing it, solve for a velocity $X$ using the lower moment equations and one differentiated constraint. Write $F=p\sum_i A_i^{p-1}X_i$. Use the evolution
$$
A_x=X+aA+\mu LA,\qquad B_x=LA+\mu LB,
\qquad
\mu=-\frac{F(x,0)}{\lambda},\qquad
a=-\frac{F(x,s)-F(x,0)}{p\lambda s}.
$$
The divided difference is a coefficient shift even at zero. Introducing variables for $\sum_i A_i^j B_i^{p-1-j}\partial_s B_i$ keeps the entire system first order in $s$. The [constraint calculation](docs/odd_powers.md) shows that the moment equations propagate, then identifies the auxiliary variables in descending order. Absorbing the shear $A\gets A+\mu B$ gives
$$
B_x=LA,\qquad \sum_i (u A_i+v B_i)^p=\lambda s\,u^p.
$$
[Convergence](lean/MinimumWidth/Powers/Convergence.lean) proves common geometric bounds by induction on the $x$ order using the Wiener estimates from the cubic proof. [StripData](lean/MinimumWidth/Powers/StripData.lean) obtains these two formal identities. [AnalyticSeries](lean/MinimumWidth/Powers/AnalyticSeries.lean) groups the series by total degree to prove real analyticity. [StripEvaluation](lean/MinimumWidth/Powers/StripEvaluation.lean) evaluates the identities on $|x|<\varepsilon$, $|s|<1$.

**Primitive.** Write $s(y)=y/\sqrt{1+y^2}$, $\rho(y)=(1+y^2)^{1/(2p)}$ and $\tau(y)=\rho(y)/\sqrt{1+y^2}$. Let $P$ be the termwise $x$-primitive of $A$ with $P(0,s)=0$. Then $LP=B(x,s)-B(0,s)$. Thus
$$
K_i(x,y)=\rho(y)P_i(x,s(y))+\int_0^y \tau(t) B_i(0,s(t))\,dt
$$
has derivatives $(\rho A_i,\tau B_i)$, so $\sum_i (dK_i)^p=\lambda y\,(dx)^p$. Analyticity of the one-variable primitive follows from [the analytic primitive lemma](../../partial/gromov-2-analytic-parallelizable/lean/AnalyticImmersions/Primitive.lean). See [AnalyticPrimitive](lean/MinimumWidth/Powers/AnalyticPrimitive.lean).

**Whole plane.** For $\chi(x)=\varepsilon s(x)$ the derivative is everywhere positive. The map
$$
H(x,y)=K\!\left(\chi(x),\frac{y}{\lambda\chi'(x)^p}\right)
$$
is real analytic everywhere and satisfies the required identity by the chain rule. This is [Plane.lean](lean/MinimumWidth/Powers/Plane.lean), theorem `analytic_minimal`.

## Earlier cubic construction

**Theorem.** There is a smooth map $H=(H_1,\dots,H_5)\colon\mathbb R^2\to\mathbb R^5$ with
```math
\sum_{i=1}^5\big(dH_i(u,v)\big)^3=y\,u^3\qquad\text{at every }(x,y)\in\mathbb R^2\text{ and for all }(u,v).
```
No smooth map into $\mathbb R^q$ with $q\le4$ has this property, so the minimum is $5$. (`five`, `minimum_whole_plane`)

### Cubic proof

**Step 1. Lower bound.** Any smooth solution on the strip $|y|<1$ with $q$ components for the $p$-th power has $q\ge p+2$, so $q\ge5$ for $p=3$. (`HigherOrderPDE.Waring.Cone.lower`, from [higher order PDE](../../partial/gromov-higher-order-pde/))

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

## Lean files for the cubic case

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
