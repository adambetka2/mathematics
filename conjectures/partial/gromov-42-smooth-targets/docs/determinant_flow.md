# Determinant flow

This is the proof of the $11\to67$ case of [Gromov 42](../../gromov-42-curved-targets/docs/smooth_targets.md). Names below are in `Gromov.CurvedNonlinear.Frontier` unless otherwise indicated.

## What the determinant detects

Let $X$ map an eleven-dimensional manifold into a smooth target with metric $h$. Changing $X$ by a vector field $V$ along it changes the induced metric to first order by
$$
L_X(V)_{ij}=h(\nabla_i V,\partial_j X)+h(\nabla_j V,\partial_i X).
$$
There are $66$ independent components on the right and $67$ components of $V$. Given a symmetric tensor $g$, we want to obtain $V$ with $L_X(V)=g$ by a formula using finitely many derivatives of $X$ and $g$. The usual free-map construction would require $11$ independent first derivatives and $66$ independent second derivatives, all independent together in a space of dimension $67$.

The [reduction to a residual point](../PROOF.md#theorem-2) asks what could prevent a differential right inverse on an open dense set. The obstruction that survives the earlier tests would give a nonzero module with two generators. Each two-row determinant acts by zero there. We keep the first-order correction to that zero action. It remembers the order in which the factors act, through their commutators.

The key finiteness is a bound on the possible weights of this correction. The weight spaces themselves can be infinite-dimensional. For the bracket pattern below, the two orders of the determinant would force the largest weight to be $0$ and the smallest to be $2$. This rules out that pattern. The final step uses all choices of two rows to show that avoiding the pattern would leave too little freedom in the derivatives of $X$.

## From the symbol to two generators

Assume a failure in the region $n\ge11$, $r=q-n(n+1)/2>0$, $n\le 2r+9$. The previous moving-component argument leaves a persistent component. Dilation supplies a stable mobile point. Passing to an algebraically closed extension and normalizing the characteristic covector gives a board with $\texttt{Eleven.ResidualPoint5}$ by `mobile_reduces_loss5`.

Write $M$ for the graded adjoint module and $J$ for its annihilator. A nonzero pivot leaves two generators $x,y$ and three relations $u_i x+v_i y=0$. The six entries vanish at every minimal prime over $J$ below the evaluation prime. Indeed the Hamiltonian derivations of the three two-by-two minors preserve each such prime after clearing the pivot. These derivations suffice for the moving-component calculation in `Eleven.columns_vanish_loss5`. Equivalently a power of the ideal of the six entries is contained in the localized annihilator by `symbol_nilpotent`.

Localize at one such minimal prime. The module remains nonzero by finite generation, and every element of the maximal ideal is nilpotent modulo its annihilator. The localized first-order deformation is exact. For a lift $\widehat r$ of $r$ its product rule has first-order term $C(a,b)$, with $\{a,b\}=C(a,b)-C(b,a)$. The following argument uses finitely generated ideals in this local ring. The ring itself need not be Noetherian.

## Two rows

Take a two-by-two matrix with rows $(a,b),(c,d)$ annihilating the generator column. We also allow the transpose to annihilate it. All four entries vanish in the residue field. Suppose the bracket values in that field satisfy
$$
\{a,d\}=\{b,c\}=1,\qquad \{a,c\}=\{b,d\}=\{c,d\}=0.
$$
Write $E=(a,b,c,d)$, and let $T$ add the five errors in the bracket equations to $E$. There exists $N\ge1$ with $T^N M=0$. The determinant $Q=ad-cb$ annihilates $M$. The derivation $D=\{Q,-\}$ maps the ring into $E$ and preserves $T$. Modulo $ET$ its values on the four entries are
$$
-a+e c,\quad b+e d,\quad -c,\quad d,\qquad e=\{a,b\}.
$$
Thus the entries have generalized weights $-1,1,-1,1$. Products add weights. On $T/T^2$, the remaining generators have derivative in the span of the entries. Filtering by powers of $T$ gives a decomposition into integral generalized weights of bounded size modulo each $T^m$. These decompositions use rational linear algebra and require no finite-dimensionality. See `Minor.filtration` and `Weights.Filtration.split`.

Acting on a lifted vector with $\widehat a\widehat d-\widehat c\widehat b$ gives the inclusion of a unique vector depending only on the original vector. Call this operator $H$. Its commutator with $r$ is multiplication by $D(r)$. Taking the two combinations of the lifted relations given by the adjugate yields, modulo $TM$,
$$
(Hx,Hy)=(2x,0)\quad\text{or, for transposed relations,}\quad (Hx,Hy)=(x,y-e x).
$$
Hence $H$ has bounded integral generalized weights on $M$ by `Minor.first_module` and `Weights.Filtration.module_split`.

Choose $m=3N$. The lift $(r,0)$ acts by zero on the deformed module for $r\in T^m$. In fact a product of two elements of $T^N$ acts by zero when their lifts are multiplied, and the correction term for $T^{2N}$ times $T^N$ is in $T^N$. Lift the four generalized weight vectors to their respective weights modulo $T^m$, with errors in $ET$. Their products in $Q$ give a weight-zero expression up to an error in $ET^2$. The new entries generate $E$ by Nakayama's lemma. Write each error as a sum of products of a lifted entry and an element of $T^2$. Keep only the weight opposite to that of the entry in the second factor. All other terms sum to zero modulo $T^m$ by generalized eigenspace independence. The retained second factors still lie in $T^2$, so both first-order corrections have residue zero. This proves `Minor.ordered_det`.

Order each product with its negative factor on the left. The residue of the correction is $C(a,d)-C(c,b)$. Reversing the order decreases it by two. At a vector of highest weight the positive right factor acts by zero on the original module. The first-order contribution therefore comes from the negative factor acting on another vector, and lies in the sum of strictly lower weights. The analogous statement holds at the lowest weight in the opposite order. A scalar taking an extremal eigenvector into strictly inward weights must have zero residue by `Weights.Edge.scalar`. Applying this to the difference from $H$ forces the highest weight to be zero and the lowest to be two. This contradiction proves `Minor.exclusion`.

## Choosing the rows

For a two-row matrix form the binary quadratic with coefficients $\{a,b\},\{a,d\}+\{c,b\},\{c,d\}$ in the residue field. Also form the quadratic for the transpose. Their discriminants must vanish together. Otherwise transform the singular form to a multiple of the first square and the nonsingular form to $2XY$. The row and column transformations preserve generation and the relations, up to changing generators. These are exactly the excluded bracket values. A square root for splitting the nonsingular form is allowed by `LocalModel.adjoin`. It extends derivations across a quadratic algebra by differentiating the root equation, and uses the free right basis $1,\widehat{\sqrt a}$ to extend the entire deformed module. The argument works over every characteristic-zero residue field.

For the three original rows set $B_{ij}=\{u_i,v_j\}$, $S=B+B^\mathsf{T}$ and let the columns of $P$ be the cyclic entries of the $u,u$ brackets, the reversed skew part of $B$, and the $v,v$ brackets. Let $G=PDP^\mathsf{T}$ where $D$ represents $Y^2-4XZ$. For rows obtained by combinations with coefficient vectors $x,y$, the two discriminants are the quadratic forms of $-\operatorname{adj}(S)$ and $G$ at $x\times y$. Every three-vector has this form. Restricting to any line and adjoining a square root of the discriminant also handles double roots. Equality of zero sets then implies proportionality by polarization. In particular $SG$ is scalar, a polynomial condition that persists at the original evaluation point by `PrimeSymbol.scalar` and `symbol_scalar`.

At that point `bracket_wide` allows a nonzero variation of the fifteen bracket entries even after fixing any ten scalars. Indeed the steering map onto the fifteen skew entries has an obstruction of rank at most four. The scalar condition contradicts this freedom by `Gram.Wide.not_scalar`. For an invertible $G$ fix $P$ and the scalar. If $G$ has a nonsingular principal two-by-two minor, fix $P$ and the complementary diagonal entry of $S$. When all these minors vanish, a nonzero diagonal entry of $G$ lets one fix its row of $P$, two entries or parameters for each other row, and three symmetric entries of $S$. The remaining entries are algebraic by the two-by-two equations and $SG=0$. Finally $G=0$ forces the rows of $P$ to belong to a common isotropic line, requiring at most four scalars in addition to the six entries of $S$.

This excludes the residual point by `no_residual5`. The resulting theorems are `case42_11_67`, `nonlinear_case42_11_67`, `case42_nullity_two` and `nonlinear_case42_nullity_two`. The last two cover $0<n<3(r+3)$ for $r>0$. The reduction of the full statement is `conjecture42_iff_higher_nullity`.
