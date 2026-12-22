# Entire differential powers

[Gromov, question 45](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43) asks whether the form $`y\,(dz)^p`$ on $\mathbb C^2$ is a finite sum of $p$-th powers of differentials of entire functions.

**Theorem.** For every integer $p\ge2$ there are finitely many holomorphic functions $f_1,\dots,f_m\colon\mathbb C^2\to\mathbb C$ with
```math
\sum_{i=1}^m (df_i)^p = y\,(dz)^p
```
at every point $(y,z)\in\mathbb C^2$ and for every tangent vector $(u,v)$, that is $`\sum_i \big(df_i(y,z)(u,v)\big)^p=y\,v^p`$. The $f_i$ can be taken in the linear span of $y,\ z,\ yz,\ z^2$.

The degree $p$ is the homogeneous one from Gromov's display before question 45. The square printed in question 44 would give mismatched degrees for $p>2$. The statement quantifies over all points and all tangent vectors at once, so the primitives do not depend on the point.

## Proof

**Step 1. The product rule.** For differentiable $y,z$,
```math
d(yz)\,(dz)^{p-1}-\tfrac12\,dy\,d(z^2)\,(dz)^{p-2}=y\,(dz)^p ,
```
because $`d(yz)=z\,dy+y\,dz`$ and $`d(z^2)=2z\,dz`$. So $`y\,(dz)^p`$ is a linear combination of products of $p$ exact one-forms whose primitives lie in the span $A$ of $y,z,yz,z^2$. (`cancel`)

**Step 2. Polarization.** Let $L$ be a space of functions over a field of characteristic zero, and let $\mathrm{Pow}_p(L)$ be the span of the $p$-th powers of elements of $L$. For $f,g\in L$ and $a+b=p$ there are constants $c_0,\dots,c_p$ with
```math
f^a g^b=\sum_{j=0}^{p} c_j\,(jf+g)^{p} .
```
The $c_j$ solve a Vandermonde system, which is invertible because the nodes $0,1,\dots,p$ are distinct. (`isolate`, `mixed`) It follows that $`\mathrm{Pow}_a(L)\cdot\mathrm{Pow}_b(L)\subseteq\mathrm{Pow}_{a+b}(L)`$. (`combine`) Applied to the exact one-forms with primitives in $A$, Step 1 puts $`y\,(dz)^p`$ in $\mathrm{Pow}_p$ of these forms.

**Step 3. Absorbing coefficients.** Every complex number has a $p$-th root, so $`c\,\omega^p=(c^{1/p}\omega)^p`$. A linear combination of $p$-th powers is therefore a plain sum of $p$-th powers. (`unpack`) Each one-form in the sum is $df$ for some $f\in A$, and $A$ is closed under linear combinations, so the sum is $\sum_i (df_i)^p$ with $f_i\in A$. (`realize`)

**Step 4. Conclusion.** Steps 1 to 3 with $y,z$ the coordinate functions on $\mathbb C^2$ give the theorem. The $f_i$ are polynomials of degree at most two, hence entire. $\qquad\blacksquare$ (`polynomial_powers`, `gromov45`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/DifferentialPowers/Statement.lean) | The statement `EntirePowers` |
| [Polarization.lean](lean/DifferentialPowers/Polarization.lean) | Vandermonde polarization and products of power spans |
| [Proof.lean](lean/DifferentialPowers/Proof.lean) | Product rule identity and the proof |
| [Audit.lean](lean/DifferentialPowers/Audit.lean) | The statement in full, with axiom reports |
