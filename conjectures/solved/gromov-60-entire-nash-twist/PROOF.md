# Entire Nash twists for diagonal forms

[Gromov's question 60](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=51) displays cubic systems for an entire curve together with a mixed contraction, and asks for higher analogues.

**Theorem.** For every $p\ge2$ there are polynomials $e_1,\dots,e_m\in\mathbb C[x]$ with
```math
\sum_{i=1}^m\big(u\,e_i(x)+v\,e_i'(x)\big)^p=u^p+v^p\qquad\text{for all }x,u,v\in\mathbb C .
```
In particular the $e_i$ are entire functions. $\qquad$(`polynomial_twist`, `gromov60`)

Comparing coefficients of the binary form in $(u,v)$, this says $\sum e_i^p=1$, $\sum (e_i')^p=1$ and that every mixed sum $\sum e_i^{p-j}(e_i')^j$, $0<j<p$, vanishes. For $p=3$ these are the three displayed equations $\sum e_i^3=1$, $\sum (e_i')^3=1$ and $\sum e_i^2e_i'=0$. No target dimension $m$ is prescribed.

## Proof

**Step 1. Jets of polynomials.** On triples $(x,u,v)$ put $`J_f=u\,f(x)+v\,f'(x)`$ for $f\in\mathbb C[x]$. These functions form a linear space $\mathcal J$. Write $U=u=J_1$ and $V=v$. Let $\mathcal P_p$ be the span of $p$-th powers of elements of $\mathcal J$. (`jets`, `basic`)

**Step 2. The square and the cube of $V$.** Direct expansion gives
```math
V^2=J_x^2-J_1J_{x^2},\qquad
V^3=J_x^3-\tfrac32J_1J_xJ_{x^2}+\tfrac12J_1^2J_{x^3}.
```
By polarization a product of $p$ elements of $\mathcal J$ lies in $\mathcal P_p$, so $V^2\in\mathcal P_2$ and $V^3\in\mathcal P_3$. (`quadratic`, `cubic`)

**Step 3. All degrees.** For $p\ge4$ write $V^p=V^{p-2}V^2$ and use that products of elements of $\mathcal P_a$ and $\mathcal P_b$ lie in $\mathcal P_{a+b}$. By induction $V^p\in\mathcal P_p$ for all $p\ge2$. (`velocity`)

**Step 4. Roots.** Since $U\in\mathcal J$, also $U^p+V^p\in\mathcal P_p$, a finite linear combination $\sum c_iJ_{f_i}^p$. Every complex number has a $p$-th root, so $c_iJ_{f_i}^p=J_{c_i^{1/p}f_i}^p$. Put $e_i=c_i^{1/p}f_i$. $\qquad\blacksquare$ (`polynomial_twist`)

**Step 5. The cubic system.** For $p=3$, setting $(u,v)=(1,0)$ and $(0,1)$ gives the first two equations. The mixed one follows from
```math
6\,e^2e'=(e+e')^3-(e-e')^3-2(e')^3
```
summed over $i$. This derivation is checked in the audit file.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/NashTwist/Statement.lean) | The statement `EntireTwist` for all $p\ge2$ |
| [Proof.lean](lean/NashTwist/Proof.lean) | Jets of polynomials, the square and cube of the velocity, `polynomial_twist`, `gromov60` |
| [Audit.lean](lean/NashTwist/Audit.lean) | The three cubic equations derived from the theorem, with axiom reports |

Polarization and root extraction come from [Polarization.lean](../gromov-45-entire-differential-powers/lean/DifferentialPowers/Polarization.lean).
