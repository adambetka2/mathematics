# Two translations, two transitions

[General theorem](projected.md) · [Vacuum family, norms and conventions](sharp-cost.md#proposed-result-on-the-vacuum-family) · [Lean module](../../constraints/lean/gromov/physics/projected.lean)

How much does a particular change of the Einstein constraints cost? At the degenerate member of our vacuum family, two mean momenta are responsible for the worst rate. A second transition only becomes visible once those momenta vanish. In particular a dipole that costs at most $O_t(r^{-2})$ for each fixed background can cost order $r^{-5/2}$ when $t=\sqrt r$.

Lean proves the [uniform linear result](../../constraints/lean/gromov/physics/cost_law/statement_audit.lean) for the actual weak operator in this family, including the cost of each individual source. [Three samples are optimal](cost-law.md). The [real exponent classification](../../constraints/lean/gromov/physics/exponents/statement_audit.lean) includes matching lower bounds. The [fixed-background ranks](../../constraints/lean/gromov/physics/fixed/statement_audit.lean) include both signs of every nonzero parameter in the interval. The nonlinear estimates at the end assume the indicated remainder bound. Everything here concerns a constraint equation on a spatial slice.

## What we measure

Use $|t|\le1$, small $r>0$, and the unit-ball variables of [the scaling calculation](sharp-cost.md#1-put-the-problem-on-the-unit-ball). A fixed source $f=(\rho,J)$ is fixed **after** the unitary change of variables. Write $L=L_{t,r}$ for the derivative at $(I,\bar K)$ with $\bar K(\xi)=rK_t(r\xi)$. Take $X=H^2_0\times H^1_0$ on symmetric tensors and $Y=L^2$ on the scalar and vector sources. The cost is $\inf_{Lx=f}\|x\|_X$.

The table counts independent linear conditions for cost $O(r^{-m})$. Between the displayed exponents the count is constant, using the entry to the left. The fixed rows permit the bound and the cutoff radius to depend on $t$.

| Background | $m=0$ | $1/2$ | $1$ | $3/2$ | $2$ | $5/2$ | $3$ | $7/2$ | $4$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Fixed $t=0$ | 22 | 22 | 15 | 15 | 8 | 8 | 2 | 2 | 0 |
| Fixed $t\ne0$ | 19 | 19 | 11 | 11 | 4 | 4 | 0 | 0 | 0 |
| Uniform in $t$ | 26 | 24 | 16 | 15 | 10 | 8 | 2 | 2 | 0 |

For $m=3$ uniformly, exactly $\int J_y=\int J_z=0$ is needed. For $m=2$ at $t=0$, the eight integrands whose integrals must vanish are

$$
\rho,\quad x\rho,\quad(2y-z)\rho,\quad J_x,\quad J_y,\quad J_z,\quad
-yJ_x+xJ_y,\quad -zJ_y+yJ_z .
$$

For the uniform $m=2$ bound also require $\int y\rho=0$ and $\int(-zJ_x+xJ_z)=0$. These ten conditions span the flat moments. Independently of the size of the source space, polynomial test fields independent on the ball remain independent on sources supported in any smaller open ball. Pair with their Gram duals using a positive interior bump.

Two useful attempts to falsify the count use a compactly supported smooth bump $\psi$ of integral one and $J=0$.

* Take $\rho=\partial_y\psi$. The six leading tests at $t=0$ miss $(2y-z)\rho$ and the $xy$ rotation. The dipole passes all six but $\int(2y-z)\rho=-2$. The predicted cost is order $r^{-3}$.
* Take $\rho=(\partial_y+2\partial_z)\psi$. This passes the eight tests. Column 8 (numbered from zero) below has first-order pairing $t/3$. Its weighted contribution at $t=\sqrt r$ is $r^{-5/2}/6+O(r^{-2})$. The extra half-power is sharp even though the eight conditions give cost $O_t(r^{-2})$ at every fixed $t$.

## Ten approximate adjoint fields

For a lapse and shift $(N,Y)$ put $S=\operatorname{sym}DY+N\bar K$. At the Euclidean metric the formal adjoint is

$$
\begin{aligned}
\alpha&=D^2N-I\Delta N+2N(\bar K^2-(\operatorname{tr}\bar K)\bar K)
+\mathcal L_Y\bar K-(\operatorname{div}Y)\bar K-I\operatorname{div}(\bar K Y),\\
\beta&=2(I\operatorname{tr}S-S).
\end{aligned}
$$

The symbol $\mathcal L_Y$ here denotes the Lie derivative. Use [the direct recursion](../../constraints/experiments/projected_jets.py). At each power of $r$ the lower coefficients prescribe a desired Hessian and symmetric gradient. For a prescribed strain $e$, the candidate Hessian of $Y_k$ has entries $\partial_i e_{jk}+\partial_j e_{ik}-\partial_k e_{ij}$. For a homogeneous term of degree $d-2$ in a Hessian $H$ recover the degree $d$ term by $\xi^T H\xi/[d(d-1)]$. Insert the constant strain as a linear term. Substitute back into the original equations to retain all compatibility errors.

The free data at the centre are a value $n$, gradient $p$, shift $b$ and rotation $\omega$. Use the following coordinates $u=(u_0,\dots,u_9)$, with values entering at degree zero and first derivatives at degree one. The skew part acts by $(-\omega_{xy}y-\omega_{xz}z,\omega_{xy}x-\omega_{yz}z,\omega_{xz}x+\omega_{yz}y)$.

$$
\begin{aligned}
(n,b_x,b_y,b_z,p_x,\omega_{yz})&=(u_4,u_5,u_6,u_7,u_8,u_9),\\
3p_y&=-tp_x-2b_y+b_z-u_1,& 3p_z&=b_y-b_z/2-u_3,\\
3\omega_{xy}&=u_2+b_y-7tn/2,&3\omega_{xz}&=-u_0-2tn+t\omega_{yz}.
\end{aligned}
$$

Set all higher free data to zero. This yields $E u=\sum_{j=0}^4 r^j E_j(t)u$, with $E_j$ homogeneous of spatial degree $j$. For $D=\operatorname{diag}(1,1,1,1,1,1,t,t,t^2,t^2)$ the residual has the form

$$
L^* E=r^3 R_3(t) D + r^4 R_4(t) + O(r^5).
$$

The order-three **raw** residual is columnwise divisible by $D$ as a polynomial, including at zero. At order $j=3,4$ the two residual tensors have spatial degrees $j-2,j-1$. The smooth coefficients of $K_t$ have bounded derivatives on the common compact patch. Taylor's estimate gives the remainder uniformly in $X^*$, by testing the bounded tensor remainder against $X$. This immediately bounds $\|QL\|$ uniformly for the ten measurements

$$
(Qf)_i=\frac{\langle E e_i,f\rangle}{r^3(|D_{ii}|+r)} .
$$

## Why these measurements suffice

Write $Ff=(\langle E e_i,f\rangle)_i$. We can manufacture ten smooth source profiles $\Gamma_j$ for which $F\Gamma=rI$ exactly. We recover both the value and the first derivative of a polynomial from integrals, uniformly as the radius shrinks.

1. Choose a smooth compactly supported scalar function $\phi$ on the ball with $\int\phi P=P(0)$ for all polynomials of degree at most four. The [existence proof](../../constraints/lean/gromov/physics/moments/prescribe.lean) uses independent monomials on an open cube and finite dimensional duality. There is no positivity requirement. Pairing against $-\partial_i\phi$ returns the $i$th derivative at the origin.

2. In [the ten columns](../../constraints/lean/gromov/physics/sensors/loads.lean), use $r\phi$ for values and derivatives of $\phi$ for physical first derivatives. The rotation uses the skew part of the shift derivative. The [polynomial pairing](../../constraints/lean/gromov/physics/frames/system.lean) is exact on all 82 coefficients, and the [calibration](../../constraints/lean/gromov/physics/moments/calibrate.lean) reads off the ten coordinates $u$ at the centre.

3. Apply the [original and augmented curvature decoders](../../constraints/lean/gromov/physics/sensors/pencil.lean) to these coordinates, correcting for the spatial variation of the original decoder. Their [scaled transposes](../../constraints/lean/gromov/physics/sensors/lift.lean) supply uniformly bounded $U,V:\mathbb R^{10}\to X$ with

$$
LU=r^2\Gamma D,\qquad LV=r^3\Gamma,\qquad FLU=r^3D,\qquad FLV=r^4I.
$$

4. The full adjoint [factors exactly](../../constraints/lean/gromov/physics/defect/factor.lean) as $r^3$ times a smooth pair. At radius zero its $i$th column is divisible by $D_{ii}$. A [mean value estimate](../../constraints/lean/gromov/physics/defect/estimate.lean) in radius followed by [Green's identity and density](../../constraints/lean/gromov/physics/defect/weak.lean) gives $\|QL\|\le C$, including $t=0$. Only the value at zero and the bounded radial derivative are needed. The quartic residual determinant in the [independent symbolic calculation](../../constraints/experiments/projected_channels.py) is optional.

5. Put $\widetilde L=L-\Gamma FL/r$. Both lifts lie in its kernel. Since $\|FL\|\lesssim r^3$, we have $\|\widetilde L-L\|\lesssim r^2$. Apply the [flat reduction](shrinking.md) to $\widetilde L$ and use the exact lifts for the remaining ten directions. [The resulting linear solver](../../constraints/lean/gromov/physics/cost_law/uniform.lean) obeys

$$
LR=I,\qquad\|RL\|\le C,\qquad
\boxed{\quad \inf_{Lx=f}\|x\|_X\asymp\|f\|_Y+\|Qf\|_\infty.\quad}
$$

The upper bound uses the same $R$ for every source at a given $(t,r)$. The reverse bound holds for every preimage. Thus the comparison also applies when the source depends on either parameter.

## Recovering the table

For a fixed $t$, each nonzero weighted numerator is a polynomial in $r$. Test the coefficients below the first allowed power. For uniformity, consider each monomial $r^j t^a$ in column $i$, and put $p=0,1,2$ according to $D_{ii}=t^p$. Its possible cost exponent is

$$
3-j+\begin{cases}
0 & p=0,\\
\max(0,1-a/p)& p>0.
\end{cases}
$$

This upper bound follows by splitting at $|t|^p=r$. To see necessity, first test every fixed nonzero $t$ to kill all coefficients with $j<3-m$ identically. At $t=0$ kill the constant terms for $p>0$ with $j<4-m$. Of the remaining terms, only $p=2,a=1$ can demand an extra half-power. At $t=\sqrt r$ the first such term dominates the next integer degree. This rules out hidden cancellation. Take the span of the resulting polynomial fields. [The uniform computation](../../constraints/experiments/projected_uniform.py) gives the ranks in the table.

[The independent full-jet calculation](../../constraints/experiments/projected_profile.py) allows fresh affine and Killing data at every order and tests the coefficient in slot $k-m$ of an adjoint polynomial solving through degree $k$. The recursion exhausts distributional solutions because, once the lower orders are polynomial, two candidate solutions differ by fields with zero Hessian on a connected ball. The remaining shift derivative is skew. At $t=0$ the linear equations on 50 coefficients have rank 22 through order four. For every $t\ne0$ the order-three equations on 40 coefficients have rank 16, with a pivot proportional to $t^{11}(7t^2+6)$. The script checks the projected ranks symbolically and substitutes the full free basis into the adjoint at $t=0,1$. The finite-probe proof of the estimate above avoids needing this exhaustion argument.

## What the formal table covers

The [sampling theorem](../../constraints/lean/gromov/physics/projected/crossover.lean) checks a uniform bound for a real polynomial $F(s,t)=\sum a_{ij}s^it^j$. Given nonnegative integers $b,p,q$, we have

$
|F(s,t)|\lesssim s^b(|t|^p+s^q),\quad 0<s\ll1,\quad |t|\le1
$

if and only if every nonzero coefficient satisfies

$
i\ge b,\qquad pi+qj\ge pb+pq.
$

To see necessity, extract the coefficients by Vandermonde interpolation on a fixed positive grid scaled first by $(z,1)$, then by $(z^p,z^q)$ for $p>0$. Sufficiency follows by estimating each monomial on either side of $|t|^p=s^q$. This is an elementary Newton polygon calculation.

For column $i$, take $s=\sqrt r$, $F=s^2\langle E e_i,f\rangle$, $b=8-d$, $q=2$ and $p$ equal to the column's power of $t$. The requested cost is $O(r^{-d/2})$. The extra factor $s^2$ keeps all exponents nonnegative, even at $d=8$. Our [formal coefficients](../../constraints/lean/gromov/physics/projected/measurements.lean) are the 82 nonzero rows on 140 raw moments against the 35 spatial monomials through degree four in each of four components. Lean [reduces the 35 rows of positive weight](../../constraints/lean/gromov/physics/projected/profile.lean) to 26 independent measurements and checks a right inverse. The argument includes all the other rows in the polynomial. [The explicit moment tests](../../constraints/lean/gromov/physics/projected/observable.lean) recover the two, eight and ten conditions without a rank assumption. The finite source space is exact once raw moments can be prescribed by the interior Gram construction above.

Run from the math checkout with Python and SymPy.

```sh
uv run python -B constraints/experiments/projected_profile.py
uv run python -B constraints/experiments/projected_channels.py
uv run python -B constraints/experiments/projected_uniform.py
uv run python -B constraints/experiments/projected_decode.py
uv run python -B constraints/experiments/projected_lean_table.py
uv run python -B constraints/experiments/projected_fields.py
uv run python -B constraints/experiments/projected_cancel.py
uv run python -B constraints/experiments/projected_fixed.py
./verify.sh projected
./verify.sh sensors
./verify.sh moments
./verify.sh frames
./verify.sh defect
./verify.sh costlaw
./verify.sh exponents
./verify.sh fixed
```

## Applying the criterion to the equation

The abstract [input estimates](../../constraints/lean/gromov/physics/projected/solver.lean) require the flat solver modulo ten modes, bounds on the operators and perturbation, and two bounded test maps in the flat kernel that give the cubic and quartic measurements up to order-five error. They also require the column bounds on the raw adjoint residual. These inputs give a linear solver with an explicit two-sided bound and a uniform bound on $RL$.

[The transfer theorem](../../constraints/lean/gromov/physics/projected/bridge.lean) requires those estimates for each small $s=\sqrt r$ and $|t|\le1$, with the same bound, and requires the polynomial pairings to agree with the 140 raw moments. These hypotheses hold by [Defect.tests](../../constraints/lean/gromov/physics/defect/tests.lean), [Frames.matches_all](../../constraints/lean/gromov/physics/frames/system.lean) and [Moments.table_onto](../../constraints/lean/gromov/physics/moments/raw.lean). [The resulting statements](../../constraints/lean/gromov/physics/projected/consequences.lean) include

* all nine codimensions if raw moments can be prescribed.
* the two transverse means as an exact test for the order-three bound.
* all ten flat moments as an exact test for the order-two bound.
* a single dipole with cost $O_t(r^{-2})$ on each fixed background and matching upper and lower bounds of order $r^{-5/2}$ along $t=\sqrt r$.

For the last statement [the polynomial proof](../../constraints/lean/gromov/physics/projected/dipole.lean) separates the two exceptional terms from all the others. It works for arbitrary values of the higher source moments. The lower bound in the normalized measurement is $s^5 |(Qf)_8|\ge1/12$ for all sufficiently small $s$.

## Small nonlinear sources

Write the scaled constraint map as $Lx+N(x)$, with $s=\sqrt r$, $N(0)=0$ and the [quadratic estimate](sharp-cost.md) $\|N(x)-N(y)\|\le As(\|x\|+\|y\|)\|x-y\|$ on $s\|x\|,s\|y\|\le1$. The map $R$ above has uniformly bounded $RL$ by the two-sided measurement estimate. Set $d_*=r^3(\lvert t\rvert+r)$. The first four and last two columns of $E$ are $O(r)$, columns 4 and 5 are bounded, and columns 6 and 7 are the two transverse shifts plus $O(r)$. Hence $\|R\|\lesssim1/d_*$ and $\|Rf\|\lesssim r^{-3}\|f\|$ when the two mean momenta vanish. In the last two columns use $r/(t^2+r)\le1$.

The [uniform inverse estimates](../../constraints/lean/gromov/physics/projected/uniform_price.lean) take the bound on $E$ after removing the two translations as a hypothesis. Let $P$ act on the nonlinear residual. Take $e\|Rf\|\le D\|f\|$ and $d\|RP\|\le D$, with $0<d\le2$, $e>0$ and $A,D\ge1$. [The mixed estimate in Lean](../../constraints/lean/gromov/physics/projected/nonlinear.lean) gives

$$
8AsD^2\|f\|\le de\quad\Longrightarrow\quad
Lx+PN(x)=f,\qquad e\|x\|\le 2D\|f\|,\qquad s\|x\|\le1
$$

for some $x$. Every solution has $(1+\|RL\|)\|x\|\ge\|Rf\|$. The existence proof contracts $x\mapsto Rf-RPN(x)$ on the ball of radius $2\|Rf\|$. The reverse estimate follows from $Rf=RLx+RPN(x)$ inside that ball and is automatic outside.

| Problem | $e$ | $d$ | Sufficient size up to a constant |
|---|---:|---:|---:|
| Original equation, all sources | $d_*$ | $d_*$ | $r^{11/2} (\lvert t\rvert+r)^2$ |
| Original equation, both transverse means zero | $r^3$ | $d_*$ | $r^{11/2} (\lvert t\rvert+r)$ |
| Two adjustable momenta, both initial means zero | $r^3$ | $r^3$ | $r^{11/2}$ |

In the last row $M$ extracts the two means, $B$ returns centred bumps in the two components with $MB=I$, and $P=I-BM$. The actual source is $f+BMN(x)$, with $\|MN(x)\|\lesssim s r^{-6}\|f\|^2$. The centred bumps preserve the other eight flat moments. This variant changes the problem. None of the sufficient radii is asserted to be optimal for the Einstein equation.
