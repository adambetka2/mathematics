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
3. When $p$ is even, every weighted sum over real polynomials satisfies $T(x,v)\ge0$ for all $x$ and $v$.

In cases 1 and 2 the weights can all be taken equal to $1$.

## Proof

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

Part 3 is an obstruction only. A classification of the nonnegative forms in even real degree is not attempted.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/WeightedPowers/Statement.lean) | Forms, weighted sums, and the statement `Classifies` |
| [Algebra.lean](lean/WeightedPowers/Algebra.lean) | Both directions of the classification for a closed algebra |
| [Proof.lean](lean/WeightedPowers/Proof.lean) | The four results for polynomials, entire functions and even degree |
| [Audit.lean](lean/WeightedPowers/Audit.lean) | Entire coefficient arrays in full, with axiom reports |
