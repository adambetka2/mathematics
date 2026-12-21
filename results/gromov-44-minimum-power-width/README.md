# 21. G44, minimum number of powers

Source — [G44, minimum number of powers](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43)

## Target from the shortlist

**Direct bounds.** For odd $p$ on the whole real plane, $p+2\le l\le2p$. The strip minimum is $p+2$ and the global affine-in-$y$ minimum is $2p$. Close the first gap $5\le l\le6$ at $p=3$. See [proof note C](../../docs/plan/targets.md).

## Statement check

Gromov p. 43, item 44, read with item 45 as in note C. The whole-plane
cubic question is Five. The repository excludes affine dependence on y
with five components. The public Lean search found no general solution.
A wider test is a smooth ruling H = D(x) + t(x,y)B(x) with each t(x,·)
a diffeomorphism of the line. Set A = D′, C = B′ at an x with locally
constant support of B. The missing mixed term is exactly the quadratic
identity in RuledObstruction for all slopes s. A critical point of the
horizontal cubic obstructs a diffeomorphic parametrization. The test
does not cover curved vertical trajectories.

## Checked obstruction

[no_lines](lean/minimum_width/curves.lean) rules out **every** smooth five-component
formula of the form H(x,y) = D(x) + t(x,y)B(x). No invertibility,
monotonicity or nonvanishing derivative is assumed for t.

1. At fixed y, the vertical derivative of H cannot vanish throughout
   any horizontal interval. Otherwise the mixed derivative is zero,
   contradicting the derivative of the prescribed cubic in y. By
   continuity, the cubic identity therefore holds for all slopes along B.
2. Use the existing stable support lemma for B. On active components,
   the vectors D′, B′, B span a totally isotropic subspace for the
   nondegenerate diagonal form with entries B_i. Its dimension is at
   most two. The [algebraic proof](lean/minimum_width/proof.lean) turns the dependence
   into a zero derivative of the horizontal cubic as a function of t.
3. A continuous right inverse of a real function on the whole line,
   when the function is continuous, is onto by connectedness and
   strict monotonicity of the inverse. The chain rule now contradicts
   the zero derivative.

The [audit](lean/minimum_width/audit.lean) checks the original directional identity for
this family. General five-component formulas with curved trajectories
remain unresolved, so this is a partial result.

[Further obstruction](general.md) with [Lean proof](lean/minimum_width/general_quadratic.lean)
and [audit](lean/minimum_width/general_audit.lean). Every five-row solution has nonzero vertical
velocity. Its vertical velocity and acceleration cannot span a totally
cubic-null space everywhere. In particular this rules out every quadratic
trajectory D(x)+yE(x)+y²F(x) with arbitrary smooth coefficients.

## Complete resolution (`l = 5`)

The unrestricted whole-plane problem at $p = 3$ is **resolved affirmatively**:
there exists a globally smooth ($C^\infty$) five-component solution
$H : \mathbb{R}^2 \to \mathbb{R}^5$ realizing $y\,(dx)^3$, so the exact minimum
power width on $\mathbb{R}^2$ at $p = 3$ is **$l = 5$** (closing the gap
$5 \le l \le 6$).

### Proof architecture

1. **Compactification to a bounded strip.** Set $s = y / \sqrt{1 + y^2} \in (-1, 1)$
   and rescale the differential $dH = A\,dx + B\,dy$ via
   $A(x,y) = (1+y^2)^{1/6}\widehat{A}(x,s)$ and
   $B(x,y) = (1+y^2)^{-1/3}\widehat{B}(x,s)$. The four cubic identities become
   $P(\widehat{A}) = s$, $T(\widehat{A},\widehat{A},\widehat{B}) = 0$,
   $T(\widehat{A},\widehat{B},\widehat{B}) = 0$, $P(\widehat{B}) = 0$, and the
   integrability condition $\partial_y A = \partial_x B$ becomes
   $\partial_x \widehat{B} = (1 - s^2)\partial_s \widehat{A} + \frac{1}{3} s \widehat{A}$.
2. **Real-analytic Cauchy–Kovalevskaya solution across $s = 0$ and $s = \pm 1$.**
   Because the algebraic constraints have an apparent rank drop at $s = 0$
   ($\operatorname{rank} M_4|_{s=0} = 3$), introducing the auxiliary variable
   $q = T(\widehat{A},\widehat{A},\widehat{B}_s)$ and decomposing
   $\widehat{A} = \widetilde{A} + \mu\,\widehat{B}$ (with $\mu$ independent of $s$)
   removes the pole at $s = 0$ via a left-nullspace cancellation
   ($\mu - \mu + 0\,\mu^2 = 0$), reducing the PDE to a nonsingular first-order
   analytic system for $(\widetilde{A}, \widehat{B}, q)$ solved in Wiener–Banach
   power-series spaces on $(-\varepsilon, \varepsilon) \times (-11/8, 11/8)$,
   strictly containing $[-1, 1]$.
3. **Poincaré integration and global pullback.** Uncompactifying produces $C^\infty$
   fields $(A, B)$ with $\partial_y A = \partial_x B$ on $(-\varepsilon, \varepsilon) \times \mathbb{R}$,
   integrated to $H_{\mathrm{strip}}$ on $(-\varepsilon, \varepsilon) \times \mathbb{R}$.
   Pulling back along the global smooth diffeomorphism
   $\Phi(x, y) = \bigl(\frac{\varepsilon}{2}\tanh x,\, (\frac{\varepsilon}{2})^{-3}(\cosh x)^6 y\bigr)$
   yields a global $C^\infty$ map $H = H_{\mathrm{strip}} \circ \Phi : \mathbb{R}^2 \to \mathbb{R}^5$
   with $\sum_{i=1}^5 (dH_i(x,y)(u,v))^3 = y u^3$ everywhere on $\mathbb{R}^2$.

### Lean formalization

- [wiener.lean](lean/minimum_width/wiener.lean): Wiener algebras on disks $|s| < \rho$ and Banach-algebra matrix inversion.
- [biseries.lean](lean/minimum_width/biseries.lean): Bivariate power series, Banach-scale majorant calculus (`Bound2`/`Bound3`), and analytic evaluation (`ContDiffAt ℝ ∞`).
- [vandermonde_init.lean](lean/minimum_width/vandermonde_init.lean): Explicit real-analytic Vandermonde initial data at $x = 0$ on $|s| \le 3/2$ with certified nonsingularity of $G_0$ and $K_0$.
- [ck_solution.lean](lean/minimum_width/ck_solution.lean): 11-variable forward recurrence, Banach-scale convergence, 6-invariant algebraic preservation, and `Wave3.Width.CK.exists_ck_solution`.
- [global_five.lean](lean/minimum_width/global_five.lean): Uncompactification, Poincaré primitive, global diffeomorphism pullback, `Wave3.Width.five`, and `Wave3.Width.minimum_whole_plane`.
- [five_audit.lean](lean/minimum_width/five_audit.lean): Standalone audit of the directional cubic statement, `IsLeast ... 5`, and `#print axioms`.
