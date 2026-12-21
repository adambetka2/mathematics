# 14. G81A, automatic analyticity

Source — [G81A, automatic analyticity](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=70)

## Target from the shortlist

**Direct negative range.** A regular analytic immersion with a nontrivial supported bending gives a smooth nonanalytic isometric immersion. Use an analytic approximation to a generic immersion of a sphere, with the metric it induces. See [proof note G](../../docs/plan/targets.md).

## Statement check

[Gromov p. 70, question 81A](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=70)
asks for conditions implying analyticity on a closed simply connected analytic
Riemannian manifold. It does not assert an unconditional conjecture.
A search of the repository and public results for Gromov 81A, Lean and
nonanalytic isometric immersions found no matching formalization.

Test the standard round sphere of dimension n = m + 1 ≥ 2 in Euclidean
coordinates, with target dimension n + 2 + k for any k ≥ 0. The proposed
necessary consequence of automatic analyticity tests an analytic arc on the
sphere. The map extends smoothly to all ambient coordinates, preserving
the entire Euclidean quadratic form on differentials, hence in particular
its restriction to tangent vectors. No genericity or substantiality
assumption is imposed. The statement concerns the explicit sphere equation
and analytic arcs, without formalizing the topology of spheres.

## Result

[Lean proof](lean/analyticity/proof.lean) and [audit](lean/analyticity/audit.lean). Replace the first Euclidean
coordinate t by a plane curve with velocity
$(\sqrt{1-b(t)^2}, b(t))$, where $b(t)=\tfrac12\exp(-1/t)$ for positive
t and zero elsewhere. This has unit speed. The analytic arc
$(t,\sqrt{1-t^2},0)$ on the sphere exposes the second component, whose
derivative is not analytic at zero. This explicit construction bypasses
genericity and analytic approximation.

Consequently automatic analyticity fails on round spheres for all
$n\ge2$ and $q\ge n+2$, in particular throughout $q>n(n+1)/2$.

## Sharp positive threshold (codimension 0 and codimension 1)

[Rigidity and positive automatic analyticity](lean/analyticity/rigidity.lean)
and [audit](lean/analyticity/audit.lean) establish the sharp complementary
positive side right up to the dimension threshold $q = n+1$ (one dimension
below the counterexample range $q \ge n+2$):

1. **`euclidean_isometry_is_affine`**: Every $C^2$ local isometry $F : U \to \mathbb{R}^d$
   on a connected open set $U \subseteq \mathbb{R}^d$ is an affine orthogonal
   isometry $F(x) = Ax + b$ ($A \in O(d)$), hence real-analytic everywhere on $U$.
2. **`automatic_codim_zero`**: In codimension $0$ (ambient maps $\mathbb{R}^{m+2} \to \mathbb{R}^{m+2}$,
   one dimension below `bend`), every $C^2$ ambient isometry is automatically
   real-analytic along every analytic arc.
3. **`sphere_codim1_rigidity_and_analyticity`** (Beez–Killing + Gauss + Weingarten):
   For every $n \ge 3$ and target dimension $q = n+1$, every $C^3$ intrinsic
   isometric immersion $f : S^n \to \mathbb{R}^{n+1}$ is a global rigid motion
   $f(p) = Ap + c_0$ with $A \in O(n+1)$, hence automatically real-analytic
   along every analytic arc on $S^n$. The proof works via radial homogeneity
   $F(x) = f(x/\|x\|)$, the second-order Gauss equation on orthonormal tangent
   frames, the Beez–Killing rigidity lemma for $n \ge 3$, the global $C^1$
   Laplace unit normal $N(p) = \frac{1}{n}\Delta F(p)$, the Weingarten equation
   $dN + dF = 0$, and the radial Euclidean isometry extension $G(x) = \|x\|(F(x)-c_0)$.
4. **`curve_analytic_of_analytic_curvature`**: Any smooth unit-speed plane curve
   whose signed curvature $\kappa = f' g'' - g' f''$ is real-analytic at $0$ is
   automatically real-analytic at $0$.

Together with `counterexample` ($q \ge n+2$), this pins down the exact
codimension threshold on round spheres $S^n$ ($n \ge 3$): automatic analyticity
holds unconditionally at $q = n+1$ and fails for all $q \ge n+2$. All five
audited theorems depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`. No priority claim is intended.
