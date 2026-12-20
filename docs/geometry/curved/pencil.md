# The odd-dimensional boundary

[Exact dimension theorem](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/range.lean) · [Persistent case](symbol-pair.md) · [Even-dimensional boundary](quadratic.md) · [Statement of item 42](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean)

Let $s=n(n+1)/2$ and $r=q-s>0$. The generic simultaneous differential inverse exists for arbitrary smooth nondegenerate target metrics of any signature when
$$
n\le 2(r+2)+1.
$$
This includes all $n\le7$. The new cases have $n=2r+5$, beginning with $7\to29$ and $9\to47$. The result concerns the first variation. Neither global realization of a prescribed metric nor a numerical order bound is part of the conclusion.

## The spare condition

The [two-layer argument](symbol-pair.md) excludes a persistent component. [Displacement](slice.md) then gives a point of a prime closed under Poisson brackets, with a nonzero covector $\xi$. With $\xi$ fixed, variations of the positive map derivatives are subject to at most $n$ linear restrictions. In the notation of the [quadratic proof](quadratic.md), the normal matrix is $M$ and $S=M(\ker C_\xi)$, where $C_\xi z=z\xi$.

Two independent kernel vectors $b,c$ are already known. Varying $M$ requires $\dot M b,\dot M c\in S$, hence
$$
n-1=2(r+2)\le 2\operatorname{codim} S\le n .
$$
The middle number is even. Equality on the left forces the joint kernel to have dimension two. One other restriction is possible. The [linear algebra](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/loss.lean) used throughout is simple. From any two changes obeying the displayed compatibility conditions, some combination with coefficients not both zero can still be realized. Conversely, if every pair of vectors in $U$ has such a combination in $V$, then $\dim U\le\dim V+1$.

This changes three parts of the earlier argument.

1. For the [quadratic probes](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/products.lean), a relation would force $s-n\le2n+1$ by moving the two kernel vectors. This fails for $n\ge7$.
2. To show that the three normalized left relations are independent modulo $\xi$, choose [two test vectors](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/frame.lean) orthogonal to them and to $\xi$, the second vanishing at a pivot of the first. Two proposed changes then give an invertible triangular pairing. No nontrivial combination can preserve a dependence.
3. If the six momentum gradients are dependent, their span has [dimension at least](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/rank.lean) $n-2\ge5$. The space of possible velocities of $yu$ for $y\xi=0$ still contains $\xi^\perp$ for the relevant $u$. In applying the count to that space, at most one dimension is lost.

Consequently [unrestricted cubic variations](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/steer.lean) span the skew forms on six coordinates. Choose two of these forms in advance. [Lift](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/lift.lean) treats the corresponding variations and the matrix variations together. Some nontrivial combination of the two survives as a derivative of the Poisson matrix $\Omega$ at the point, with $\xi$ fixed. The same spare condition covers all three arguments.

## A projective line of tests

Choose a skew matrix $P(x,y)$ with upper entries
$$
P_{04}=P_{12}=P_{35}=x,\qquad P_{15}=P_{23}=P_{24}=y
$$
and other upper entries zero. For every $(x,y)\ne(0,0)$ in every field of characteristic zero, the only symmetric state annihilated by all words of the three minor actions is zero. Homogeneity reduces this claim to $P(1,t)$ and $P(0,1)$. [Affine](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/affine.lean) proves the former by exact identities for an arbitrary field element $t$. [Endpoint](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/endpoint.lean) proves the latter. The certificates use words of length at most four. The proof does not depend on sampling $t$ or a numerical rank threshold.

A [nonzero functional](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/words.lean) on the products $f_i f_j$ would be annihilated by all those measurements for $\Omega$. To transfer this state to the projective line, let $\delta\Omega=P(a,b)$ with $(a,b)\ne(0,0)$. Write
$$
u=\Omega_{04},\quad v=\Omega_{15},\quad C=\Omega-P(u,v).
$$
All entries of $C$ are constants of $\delta$. At least one of $u,v$ is moved, so it is transcendental over the constants. [Pole](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/pole.lean) chooses a valuation trivial on those constants where the inverse of that element has zero residue. Normalize the pair $(u,v)$ to be integral with a unit coordinate. Its scaling factor now has zero residue, so the normalized $\Omega$ reduces to a nonzero member of the chosen line. Normalize the functional separately. Each word is homogeneous in both the form and the functional. [Reducing the equations](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/limit.lean) thus leaves a nonzero functional in characteristic zero, a contradiction.

## Scope of the method

[The remaining implication at this stage](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/range.lean) has $n\ge8$ and $1\le r\le\lfloor n/2\rfloor-3$. The first case is $8\to37$. There can be two spare restrictions at the displaced point. A two-dimensional family is then insufficient for the dimension argument. At larger dimensions the kernel itself may grow. The [projective ratio argument](mixed.md) resolves the next boundary by retaining an extra variable.

## Why a third parameter fails

[Barrier.maximum](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/maximum.lean) determines the exact limit of this test. Over any algebraically closed field of characteristic zero, the largest $d$ admitting a linear family of skew forms $F:K^d\to\bigwedge^2 K^{6*}$ for which all nonzero parameters separate every symmetric state is **two**. The upper bound allows words of arbitrary length.

Take three skew forms. For each $(x,y)$ restrict them to the three-plane spanned by $x e_{2i}+y e_{2i+1}$ for $i=0,1,2$. Make a three-by-three matrix whose columns are their three independent entries on that plane. Its determinant is homogeneous of degree six. It [vanishes somewhere](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/net.lean) on the projective line, even if it is identically zero. A nonzero vector in the matrix kernel selects a combination of the forms with isotropic restriction there.

For that combination the vectors with pairs $(v_{2j},v_{2j+1})=c_j(y,-x)$ form an invariant subspace of each linear minor action. Every two-by-two minor vanishes on this subspace. The [product rule and induction](../../../results/gromov-42-curved-targets/lean/gromov/curved/pencil/blind.lean) give a nonzero state $v\otimes v$ invisible after every word. Restrict any larger parameter family to three directions to obtain the same obstruction. The pencil above attains the upper bound.

This rules out adding another parameter to the same three-by-two experiment over these fields. It leaves open using more rows, higher transverse derivatives or other equations. In particular it gives no metric violating item 42.
