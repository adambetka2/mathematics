# What the equality case forces

[Item 42](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean) · [Displacement](slice.md) · [New range and exact remainder](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/range.lean)

Put $s=n(n+1)/2$ and $r=q-s>0$. The generic finite differential right inverse exists for every allowed smooth target metric if
$$
n\le 2(r+2).
$$
The new cases are $6\to22$, $8\to38$ and the rest of the equality family $n=2(r+2)$. The previous count allowed equality. To rule it out we use what is left free when that count is exact.

## Two kernels and three measurements

Assume a bad prime survives the avoidance tests. The [graded argument](../../../results/gromov-42-curved-targets/lean/gromov/curved/graded_stationary.lean) excludes a persistent component up to and including equality. [Displacement](../../../results/gromov-42-curved-targets/lean/gromov/curved/slice/range.lean) then gives a point $\psi$ on a prime $J$ closed under Poisson brackets. Write $\xi\ne0$ for its covector, $M$ for the matrix of $m$ normal rows and $C_\xi z=z\xi$ on symmetric matrices. Set $S=M(\ker C_\xi)$. All maximal minors of the symbol stack vanish modulo $J$. At $\psi$ the stack is $(p(\mathrm{scale})C_\xi,M)$ with nonzero scale.

There are independent $b,c$ in the joint kernel. Every change of $M$ realized by a field derivative fixing $\xi$ satisfies
$$
\dot M b,\ \dot M c\in S.
$$
Before constraints both outputs modulo $S$ can be assigned arbitrarily. At most $n$ linear restrictions are available. Since $m\ge q-n$ and $\dim S\le s-n-2$, one gets
$$
n\ge2(m-\dim S)\ge2(r+2)=n.
$$
Thus the joint kernel has dimension two. The two displayed conditions exhaust the restrictions. [Tight](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/tight.lean) proves that every compatible matrix change lifts. [Cubic](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/cubic.lean) adds one more scalar variation to the test and shows that every pure third derivative of the map lifts with $\xi$ fixed. The argument works on finite lists of polynomials, then descends through the kernel of evaluation.

Choose coordinate rows identifying $S$ with a coordinate space. There are $n/2\ge3$ omitted normal rows. Keep three, indexed by $a$. Form a square matrix $Z$ from the contraction rows, the chosen normal rows and two coordinate rows which separate the joint kernel. At $\psi$ it is invertible. Let $b_0,b_1$ be the two adjugate columns for those coordinate rows. Measure the omitted rows on them to obtain a $3\times2$ polynomial matrix $f$.

All six entries vanish at $\psi$. Its three minors belong to $J$. Indeed, over the fraction field modulo $J$ the original stack has a nonzero kernel vector. The adjugate identity expresses that vector up to scale in terms of the two columns. The three rows therefore have a common nonzero null vector. This [argument](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/minors.lean) allows the original kernel over the fraction field to be smaller than at $\psi$.

## Calculating the two gradients

A normalized left relation for omitted row $a$ is $\lambda_a M=u_a^\top C_\xi$. Its coefficients on the omitted rows are the coordinate vector at $a$. Denote the two specialized columns again by $b,c$.

* [Momentum](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/momentum.lean) differentiates the defining equations of the columns. For $k=0,1$ this gives $\partial_\xi f_{ak}=-b_k u_a$ at $\psi$.
* For a pure cubic map jet $w^{\otimes3}$ in omitted direction $a$, the six entries and their momentum gradients are fixed. The [change](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/vertical.lean) in the horizontal gradient of $f_{ak}$ is $p(\mathrm{scale})(w^\top b_k w)w$. The other two rows have zero change. Here $[V_1,D_i]=w_i V_0$ converts a cubic variation into a Hessian variation.

Two independence checks are essential.

1. For integral $w$ the pairs $((w^\top b w)w,(w^\top c w)w)$ span $K^{2n}$. Suppose vectors $v,v'$ annihilate every pair. [Move](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/move.lean) changes $b$ arbitrarily in $\ker C_\xi$ modulo $b,c$, with $c$ fixed modulo the same span. Differentiate the relation. Every function $(w^\top y w)(w\cdot v)$ for $y\in\ker C_\xi$ must then lie in the image of the original $2n$ coefficients. If $v\ne0$ this assignment is injective by polarization. Yet $s-n>2n$ for $n\ge6$. [Probe](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/probe.lean) proves that both vectors must vanish.
2. The six vectors $b_k u_a$ have rank at least five. [Frame](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/frame.lean) first varies $M$ by rows factoring through $C_\xi$. This moves the three $u_a$ independently, proving independence modulo $\xi$. Now suppose there is a nonzero relation among the six vectors. Move either $b$ or $c$ as in step 1 with all changes of $M$ taking values in $S$. This fixes the normalized left relations. Differentiating forces their six gradients to span the image of $y\mapsto yu$ on $\ker C_\xi$ for some $u\notin K\xi$. That image contains $\xi^\perp$, of dimension $n-1\ge5$. See [Gradients](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/gradients.lean).

Consequently the six-by-six matrix $\Omega_{ij}=\psi\{f_i,f_j\}$ can be differentiated in every skew direction. A skew functional annihilating the changes would have all its rows in a space of dimension at most one. A nonzero skew matrix has at least two independent rows. [Steer](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/steer.lean) and [Response](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/response.lean) carry this argument out over the field.

## Why motion of the bracket matrix is impossible

Index the six entries in row order from zero. Consider the products $f_i f_j$ modulo $J$. Unless all $f_i$ belong to $J$, a [nonzero symmetric witness](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/bracket.lean) on these products survives at $\psi$. It annihilates each minor. Each Hamiltonian of a minor preserves $J$ and acts trivially on scalar coefficients at $\psi$. The product rule thus gives a linear action on witnesses, with entries linear in $\Omega$. The three measurements vanish after every word in these actions.

For the skew matrix $\Omega_*$ with upper entries $(0,2),(1,4),(3,5)$ equal to one and all others zero, words of length at most three already force every one of the 21 symmetric coordinates to vanish. [Sparse](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/sparse.lean) gives explicit rational linear combinations. To transfer this calculation introduce one state per word and include the equations linking parent and child. This makes the test a linear pencil $A(\Omega)$. Choose the available derivation with $\delta\Omega=\Omega_*-\Omega$. With $T=A(\Omega_*)$, any kernel vector would start the chain
$$
x_{j+1}=\delta x_j-jx_j,\qquad A(\Omega)x_{j+1}=-(j+1)T x_j.
$$
Injectivity of $T$ in finite dimensions [forces](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/shift.lean) $x_0=0$. If all $f_i$ belong to $J$, bracket closure gives $\Omega=0$, also impossible under this derivative. [Eliminate](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/eliminate.lean) joins the alternatives.

The contradiction yields the finite avoidance tests for the original smooth problem. The [range theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/quadratic/range.lean) invokes the existing chart and manifold construction. No analyticity or numerical bound on inverse order is assumed. The first pair outside this proof is $7\to29$. There the count allows a spare restriction and the existing exclusion of persistent components no longer applies. The [two-layer calculation](symbol-pair.md) and [projective line of tests](pencil.md) handle this next case.
