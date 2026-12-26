# Weighted differential powers

[Gromov, question 59](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) asks which symmetric forms are weighted sums $`\sum_i \psi_i^p\,(d\varphi_i)^p`$ with weights and potentials in a given class of functions.

Let $K=\mathbb C$ or $\mathbb R$ and let $A$ be one of the following algebras of functions on $K^n$: complex polynomials, entire functions on $\mathbb C^n$, or real polynomials. A form of degree $p$ with coefficients in $A$ is a function
```math
T(x,v)=\sum_j a_j(x)\,\ell_j(v)^p ,\qquad a_j\in A,\ \ell_j \text{ linear},
```
on pairs of a point $x$ and a tangent vector $v$. By polarization these are exactly the homogeneous polynomials of degree $p$ in $v$ with coefficients in $A$. A weighted sum is a function of the form $`\sum_{i=1}^m \psi_i(x)^p\,\big(d\varphi_i(x)\,v\big)^p`$ with all $\psi_i,\varphi_i\in A$.

**Theorem.** Let $p\ge2$.

1. If $A$ is the algebra of complex polynomials or of entire functions on $\mathbb C^n$, then $T$ is a weighted sum if and only if $T$ is a form of degree $p$ with coefficients in $A$.
2. The same holds for real polynomials on $\mathbb R^n$ when $p$ is odd.
3. For even real powers the equivalent grid criteria below characterize the weighted sums. Nonnegativity is necessary, and even strict positivity away from the zero tangent vector is insufficient.

In cases 1 and 2 the weights can all be taken equal to $1$.

## Complex powers and odd real powers

Call $A$ closed if it contains the linear functions, its elements are differentiable, and it is closed under directional derivatives $`x\mapsto df(x)\,v`$. Complex polynomials, real polynomials and entire functions are closed. (`polynomial_closed`, `entire_closed`)

**Step 1. Weighted sums are forms.** Let $A$ be closed. For $\varphi\in A$,
$`d\varphi(x)\,v=\sum_k \partial_k\varphi(x)\,v_k`$ is a form of degree $1$ with coefficients in $A$. (`first`) Forms of degrees $p$ and $q$ multiply to a form of degree $p+q$, by the polarization of [entire differential powers](../../solved/gromov-45-entire-differential-powers/). (`product`) So each $`\big(\psi_i\,d\varphi_i\big)^p`$ is a form of degree $p$, and so is their sum. (`necessary`)

**Step 2. Forms are sums of exact powers.** Let $A$ be closed and $p\ge2$. A form $`a(x)\,\ell(v)^p`$ with $a\in A$ and $\ell=dz$ for a linear function $z$ satisfies
```math
a\,(dz)^p=\Big(d(az)\,(dz)^{p-1}-\tfrac12\,da\,d(z^2)\,(dz)^{p-2}\Big),
```
and $a,z,az,z^2\in A$. Polarization then writes it as a linear combination of $p$-th powers $(df)^p$ with $f\in A$. This is the argument of [entire differential powers](../../solved/gromov-45-entire-differential-powers/) with $y$ replaced by $a$. By linearity the same holds for every form with coefficients in $A$. (`expand`, using `cancel`)

**Step 3. Removing the coefficients.** If every scalar has a $p$-th root, then $`c\,(df)^p=(d(c^{1/p}f))^p`$, so a linear combination of $p$-th powers is a plain sum $\sum_i (df_i)^p$ with $f_i\in A$. This is a weighted sum with all weights $1$. Over $\mathbb C$ roots exist for every $p$. Over $\mathbb R$ they exist when $p$ is odd. (`realize`, `classify`)

**Step 4. Conclusion.** Steps 1 to 3 give parts 1 and 2. (`complex_polynomial`, `complex_entire`, `real_polynomial`) For part 3, when $p$ is even each term $`\psi_i^p\,(d\varphi_i\,v)^p`$ is a product of two even powers of real numbers, hence nonnegative. $\qquad\blacksquare$ (`even_obstruction`)

## Even real polynomials

For even $p\ge2$ write $T(x,v)$ for the form, with base degree at most $d$ and tangent degree at most $p$. Use the grid
$$
G=\{0,\ldots,d\}^n\times\{0,\ldots,p\}^n
$$
and let $A_{P,Q}(x,v)=(P(x)dQ_x(v))^p$, where $P,Q$ are real polynomials satisfying $\deg P+\deg Q\le\lfloor d/p\rfloor+1$.

**Theorem.** The following conditions are equivalent.

1. $T$ is a weighted sum of polynomial differential powers, with no bounds on the data.
2. Every $c\in\mathbb R^G$ with $\sum_{g\in G} c_g A_{P,Q}(g)\ge0$ for every such pair satisfies $\sum_{g\in G} c_g T(g)\ge0$.
3. At most $|G|+1$ such pairs suffice to represent $T$ at all grid points.

Condition 2 characterizes the forms by linear inequalities. Condition 3 is a bounded system of polynomial equations in the coefficients of the pairs. The equivalence of 1 and 3 holds also when imposing global strict positivity on every $P$, every $Q$ or both. The sign constraints remain global in the test. This addresses the convention on positive forms in the paragraph before Gromov's question. The complex entire category above is on $\mathbb C^n$ with complex values.

**Proof.** For any fixed $v$, the highest homogeneous component of an even power is nonnegative on real points. If a sum of such powers has degree at most $d$, every base polynomial before taking powers has degree at most $\lfloor d/p\rfloor$. Apply this in each coordinate direction to $P\partial_j Q$. For nonconstant $Q$, some $\partial_j Q$ has degree $\deg Q-1$, giving the asserted bound. Zero terms can be discarded. Conversely the bound on a pair implies both degree bounds on its atom. Polynomial interpolation, first in $x$ and then in $v$, makes equality on $G$ sufficient. See [Degree](lean/WeightedPowers/Degree.lean), [EvenDegree](lean/WeightedPowers/EvenDegree.lean), [Bounds](lean/WeightedPowers/Bounds.lean) and [Interpolation](lean/WeightedPowers/Interpolation.lean).

A positive multiple of an atom can be absorbed into the weight. Apply Carathéodory's theorem to the average of a nonempty finite sum of grid arrays, then absorb the positive scalars. This proves 1 equivalent to 3 with all four choices of signs. See [FiniteSums](lean/WeightedPowers/FiniteSums.lean).

For the unrestricted cone, subtract the constant term of $Q$ and normalize both coefficient vectors to unit norm. For each of the finitely many degree splits the parameter set is compact and its image avoids zero, by the derivative degree drop and interpolation. The sum of the entries is positive on the image. Dividing by this sum gives a compact set of representatives of all nonzero rays. For a bound $M$ on the sum of the entries, every summand has mass at most $M$. Sums of at most $|G|+1$ representatives multiplied by scalars in $[0,M]$, allowing zero terms, form a compact set. It follows that the cone is closed. Separating a point outside it gives the array in 2 witnessing failure. See [Parameters](lean/WeightedPowers/Parameters.lean), [CompactBase](lean/WeightedPowers/CompactBase.lean), [ClosedCone](lean/WeightedPowers/ClosedCone.lean) and [Separation](lean/WeightedPowers/Separation.lean).

**Positive counterexample.** If the polynomial $x\mapsto T(x,x)$ has degree at most $p$, every weighted decomposition makes $T$ independent of $x$. Indeed $\sum x_j\partial_j Q$ has the same degree as a nonconstant $Q$. Applying the even-power bound on the diagonal gives $\deg P+\deg Q\le1$ for each nonzero term. Now
$$
T(x,v)=v_1^p+v_2^p+(x_1 v_2-x_2 v_1)^p
$$
is strictly positive for $v\ne0$, is a sum of powers of polynomial covectors, and has diagonal $x_1^p+x_2^p$. It depends on $x$, so admits no weighted polynomial decomposition. See [RadialObstruction](lean/WeightedPowers/RadialObstruction.lean).

[Classification](lean/WeightedPowers/Classification.lean) combines the real and complex theorems as `Wave3.Weighted.EvenPowers.question59`. [GridAudit](lean/WeightedPowers/GridAudit.lean) expands the grid test and reports the axioms, including those of `sign_classification` and `positive_obstruction`. Run `lake build WeightedPowers`.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/WeightedPowers/Statement.lean) | Forms, weighted sums, and the statement `Classifies` |
| [Algebra.lean](lean/WeightedPowers/Algebra.lean) | Both directions of the classification for a closed algebra |
| [Proof.lean](lean/WeightedPowers/Proof.lean) | The four results for polynomials, entire functions and even degree |
| [Audit.lean](lean/WeightedPowers/Audit.lean) | Entire coefficient arrays in full, with axiom reports |
| [Grid.lean](lean/WeightedPowers/Grid.lean) | Unrestricted real polynomial criteria and combined statement |
| [Signs.lean](lean/WeightedPowers/Signs.lean) | Positive weight and potential conventions |
| [Differential.lean](lean/WeightedPowers/Differential.lean) | Evaluation, polynomial functions and derivatives |
| [GridAudit.lean](lean/WeightedPowers/GridAudit.lean) | Expanded dual criterion and axiom reports |
