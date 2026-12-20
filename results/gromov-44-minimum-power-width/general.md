# A necessary condition on curved trajectories

The question is Gromov 44 under the cubic interpretation in the
[statement check](README.md). The [additional propositions](lean/minimum_width/general_defs.lean)
test a larger class than the reparametrized lines. In particular a
quadratic parametrization of any vertical trajectory has velocity
$E+2yF$ and acceleration $2F$. The identity in the slope forces the
cubic to vanish on the span of these vectors. A general curved trajectory
need not satisfy this extra hypothesis.

## Checked conclusion

Write $P(u)=\sum_i u_i^3$, with symmetric trilinear polarization $T$,
and put $A=H_x$, $B=H_y$, $C=H_{yy}$. Every solution satisfies
$B\ne0$ everywhere. Moreover there must exist a point where $P$
is nonzero somewhere on the plane spanned by $B,C$. Thus the vertical
trajectories cannot all be quadratic in $y$, even with arbitrary
smooth coefficients depending on $x$.

1. [Differentiate the slope identity](lean/minimum_width/general_jets.lean). It gives
   $P(A)=y$, $T(A,A,B)=T(A,B,B)=P(B)=0$. If $B$ vanished at any
   point, the $x$ derivative of $T(A,A,B)$ there would give
   $T(A,A,B_x)=0$, contrary to $3T(A,A,A_y)=1$. Also
   $T(A,B,C)=0$ by differentiating $T(A,B,B)$ in $y$ and $P(B)$ in $x$.
2. Suppose $P$ vanishes on every such plane. The preceding identities
   make $A,B,C$ totally isotropic for the diagonal form with entries
   $B_i$. If $B,C$ were independent somewhere, they would remain
   independent in a neighborhood. [Choose a point of maximal support](lean/minimum_width/general_support.lean)
   of $B$ there and shrink so that the support is constant. On the active
   coordinates the form is nondegenerate, so the isotropic subspace has
   dimension at most two. Hence the active part of $A$ is a combination
   of $B,C$, which both vanish on inactive coordinates. Its cubic vanishes.
   The remaining coordinates of $A$ have zero vertical derivative since
   $A_y=B_x$. This contradicts $P(A)=y$.
3. Thus $B,C$ are dependent everywhere. The [orthogonal projection](lean/minimum_width/general_lines.lean)
   with entries $B_i B_j/\sum_k B_k^2$ has zero vertical derivative.
   Integration gives $H(x,y)=H(x,0)+t(x,y)B(x,0)$, where the scalar
   $t$ is smooth by the explicit projection formula. This contradicts
   [no_lines](lean/minimum_width/curves.lean).
4. For a [quadratic](lean/minimum_width/general_quadratic.lean), $B(x,y)+sC(x,y)=B(x,y+s)$.
   Homogeneity and the vanishing cubic coefficient in $s$ give the
   required null plane. The [audit](lean/minimum_width/general_audit.lean) checks these
   claims with the derivatives and sums expanded.

This leaves the unrestricted whole-plane minimum unresolved.
