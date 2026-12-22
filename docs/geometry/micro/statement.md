# The precise targets

[The original Lean declarations](../../../results/gromov-77-microflexibility/lean/Gromov/Targets.lean) fix the targets. [The joint theorem](../../../results/de-leo-smooth-openness/lean/Gromov/Joint.lean) proves A and B. [The sharp threshold](../../../results/gromov-77-microflexibility/lean/Gromov/Threshold.lean) and [the obstruction on any nonempty chart](../../../results/gromov-77-microflexibility/lean/Gromov/Lower.lean) establish C.
The source is [Gromov, item 77, printed p. 69, and the definition around item 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69).
For the nonlinear question see [De Leo, introduction and §2](https://arxiv.org/pdf/1711.01709).

Fix integers $n\ge1$, $q\ge0$, and $s=n(n+1)/2$. Let $M$ be a nonempty Hausdorff,
second-countable smooth real $n$-manifold without boundary. Write
$\mathcal X=C^\infty(M,\mathbb R^q)$ and
$\mathcal H=\Gamma^\infty(\operatorname{Sym}^2 T^*M)$.
Use the strong Whitney $C^\infty$ topology on both. A basic neighborhood allows a
locally finite family of compact coordinate sets, a common arbitrary finite order
$k$, and individual positive tolerances on every component and partial derivative
of order at most $k$ on each set. On a noncompact manifold we do not restrict
to finitely many compact sets.

Use the Euclidean scalar product in the target. For every $x\in M$ and
$u,v\in T_xM$ set
$$
  \Phi(X)_x(u,v)=\langle dX_xu,dX_xv\rangle,\qquad
  L_X Y(u,v)=\langle dX\,u,dY\,v\rangle+\langle dX\,v,dY\,u\rangle .
$$
In particular $\Phi(X+tY)=\Phi(X)+tL_XY+t^2\Phi(Y)$ exactly.

## A. Infinitesimal inversion (Microflexibility Conjecture)

If $q>s$, there are integers $a,b\ge0$, a Whitney-open dense
$\mathcal U\subset\mathcal X$ consisting of immersions, an open subset
$\Omega\subset J^a(M,\mathbb R^q)$ containing $j^a X(M)$ for **every** $X\in\mathcal U$,
and a smooth map over $M$
$$
 r:\Omega\times_M J^b(\operatorname{Sym}^2T^*M)\longrightarrow \mathbb R^q
$$
linear on the second jet fiber, such that for every $X\in\mathcal U$ and
every $h\in\mathcal H$,
$$
 R_X h(x)=r(j_x^a X,j_x^b h),\qquad L_X(R_X h)=h .
$$
The coefficients may use the base point, a fixed atlas and cutoffs. The identity
is of differential operators. It is local in $h$ and extends to germs. The term
“Microflexibility Conjecture” here denotes precisely item 77, not an additional
global homotopy principle. The construction also uses uniform orders independent of $M$.

**Coordinate interpretation in Lean.** [The predicate `Infinitesimal`](../../../results/gromov-77-microflexibility/lean/Gromov/Targets.lean) uses one open set and one smooth rule per atlas chart, with the same orders $a,b$ everywhere. Compatibility is imposed by requiring all evaluations on actual input fields to equal a single global smooth variation $Y$. The formula is constructed from one locally finite sum in [Micro](../../../results/gromov-77-microflexibility/lean/Gromov/Micro.lean). [The gluing argument](PROOF.md#4-a-single-global-differential-formula) explains the bundle notation above. The theorem does not impose compatibility on arbitrary nonsymmetric derivative arrays outside the realized jets.

## B. Local openness

For $q>s$ the same $\mathcal U$ can be chosen so that for **each** $X\in\mathcal U$
and **each** Whitney neighborhood $V$ of $X$ there exists a Whitney neighborhood
$W$ of $\Phi(X)$ in $\mathcal H$ with $W\subseteq\Phi(V\cap\mathcal U)$.
Positive definite tensors form a Whitney-open neighborhood at every induced
metric of an immersion. This asks for exact solutions of the nonlinear equation.
An infinitesimal formula on a single map does not give B. A proof via a smooth
implicit function theorem with derivative loss must justify that theorem and its
hypotheses for this topology.

## C. Sharp threshold for differential right inverses

If $q\le s$, for every nonempty coordinate domain $O\subset\mathbb R^n$ and
every smooth $X:O\to\mathbb R^q$, there is no finite-order linear differential
operator with smooth coefficients $R$ on $O$ such that $L_X R h=h$
for all smooth symmetric tensors $h$ on $O$. Here $R$ may be tailored to the
single $X$. Together A and C make $s+1$ sharp for the stated generic inverse
property. C makes no claim about nonlinear openness at equality, integration
operators, or the minimum dimension for individual isometric immersions.

## Coordinate conventions and proof structure

* Represent each component of a symmetric density $E$ by a finite differential
  combination of $F_X(E)^A=\partial_i(E^{ij}\partial_jX^A)$ after multiplication
  by a polynomial in positive jets of $X$. Full contraction counts off-diagonal
  terms twice, so $L_X^*=-2F_X$.
* Starting at $q=s+1$, produce a nonzero polynomial multiplier, then show that the
  common zero locus of bounded-order multipliers has codimension greater than $n$.
  The contraction of the full differential module to finite coefficients allows
  witnesses of higher order. The coefficient order alone does not bound $b$.
* Pass to smooth maps by jet avoidance, finite generation and transposition.
  Glue by $R_Xh=\sum_\ell R_{X,\ell}(\chi_\ell h)$, with the cutoff inside.
  Establish B separately. Establish the obstruction in C including the square case.
