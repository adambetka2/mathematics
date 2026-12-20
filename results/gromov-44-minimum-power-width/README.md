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
trajectory D(x)+yE(x)+y²F(x) with arbitrary smooth coefficients. The
unrestricted problem remains open.
