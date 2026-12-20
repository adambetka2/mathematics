# 27. De Leo, formal homotopy classes

Source — [De Leo, formal homotopy classes](https://arxiv.org/pdf/2605.24610)

## Target from the shortlist

**Question.** Which components of the formal free-map relation on tori contain genuine free maps? Start with the unresolved invariants beyond the low-dimensional examples.

## Statement check

De Leo [pp. 38–39](https://arxiv.org/pdf/2605.24610#page=38) asks for
surjectivity on components at the critical dimension. The two-torus case
is settled there. The examples on tori of dimensions three through five
have vanishing third invariant. Searches for subsequent work on De Leo's
formal free maps, homotopy invariants and public Lean files found no match.

We use smooth periodic matrices for formal derivative data, with one
column per first and unordered second derivative. The value coordinate
of a formal jet is unrestricted and interpolates linearly. Homotopies
are jointly continuous periodic matrices of nonzero determinant, as in
the paper's identification with homotopy classes into GL. No restriction
on the determinant sign, winding or third invariant is imposed.

## Result

[Theorem](lean/homotopy_classes/proof.lean) · [expanded audit](lean/homotopy_classes/audit.lean) · [kernel replay](verify.sh)

For every $n\ge2$ and $q=n(n+3)/2$, **every smooth formal frame** on
the flat torus with values in $GL_q(\mathbb R)$ is homotopic through
invertible frames to the first and second derivative frame of a smooth
free map to $\mathbb R^q$. This gives surjectivity in the homotopy-class
formulation on p. 38. In particular the third invariant is unrestricted
in the low dimensions where De Leo uses it. No choice of generators of
the cohomology groups is needed.

The proof works with periodic lifts to Euclidean space and continuous
homotopies of frames. It does not assert injectivity on components or a
relative parametric h-principle. No publication priority is claimed.

### A rapidly oscillating realization

Write $J(F)$ for the square matrix with rows indexed by target components
and columns by first and unordered second derivatives. Start with a free
map F for which $J(F)(2x)$ deforms to a constant C. Given any desired
formal matrix A, take $B(x)=A(x)C^{-1}$ and
$$G_N(x)=B(x)F(Nx)$$
for sufficiently large even integers N.

Divide the first columns of $J(G_N)$ by N and the second columns by
$N^2$. The leading matrix is $B(x)J(F)(Nx)$. The [product rule](lean/homotopy_classes/calculus.lean)
gives the exact remaining terms. With $y=Nx$ and $r=1/N$ they are
$rB_i(x)F(y)$ in column i and
$$r(B_i(x)F_j(y)+B_j(x)F_i(y))+r^2 B_{ij}(x)F(y)$$
in column ij. Treat x and y as independent torus variables. At $r=0$ the
determinant never vanishes. [Compactness](lean/homotopy_classes/compact.lean) makes that true
simultaneously for all x, y and $r=t/N$ with $0\le t\le1$ once N is
large enough. [Restore the positive column factors](lean/homotopy_classes/twist.lean) along
the same path. Since N is even, the leading matrix deforms to $BC=A$
by precomposition of the original deformation with $x\mapsto Nx/2$.
[This proves the realization criterion](lean/homotopy_classes/realize.lean).

### Building the required frames

* [Doubled loops](lean/homotopy_classes/loop.lean). A smooth periodic loop in $GL_q$ with
  $q\ge3$ becomes null-homotopic after going round twice. We prove this
  directly. During elimination, perturb a pivot pair by an arbitrarily
  small constant outside the negative of its plane curve. The curve has
  Hausdorff dimension at most one. Compactness preserves invertibility
  along the perturbation. Givens rotations then clear one subdiagonal
  entry at a time. Each rotation loop lifts to an angle, and doubling its
  argument allows [a quaternionic contraction](lean/homotopy_classes/rotation.lean) in three
  rows. Upper triangular loops contract by linear interpolation since
  every diagonal entry has fixed sign.
* [Two and three variables](lean/homotopy_classes/small.lean). The derivative matrices from
  problem 25 factor into rotations with integral phases and a single
  smooth loop. Doubling all coordinates contracts each factor.
* [Mixed derivatives](lean/homotopy_classes/mixed.lean). The same argument applies to the
  mixed blocks of sizes 2 by 2 and 2 by 3. Direct sums give [2 by n](lean/homotopy_classes/add.lean).
* [Products](lean/homotopy_classes/product.lean). Stacking the free rows from two factors with
  the mixed rows gives a block lower triangular frame. Scale the
  off-diagonal block to zero while contracting the diagonal blocks.
  [Induction](lean/homotopy_classes/induction.lean) adds two source dimensions at each step.
  [Reordering](lean/homotopy_classes/orders.lean) uses symmetry of the second derivative and
  gives every ordering of the required columns.

### Verification

Run `sh results/de-leo-formal-homotopy-classes/verify.sh` from the checkout root. The
expanded audit checks that every symmetric list of derivative values is
realized by a linear functional, independently of the homotopy endpoint
test. All five audited results use only propext, Classical.choice and
Quot.sound. The export of `Wave3.Classes.deLeo` passed Lean paranoid,
con-leche, con-ron and the default kernel (45,586 declarations).
