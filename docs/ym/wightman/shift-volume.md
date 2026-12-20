# The field-strength volume and its contribution to a Wilson seam

[Link reconstruction](shift-reconstruction.md) · [Local cube estimate](shift-hodge.md) · [Physical seam](shift-edge.md)

Take the even periodic four-torus of side $L$ or its version translated by any spatial shift $s$ on the temporal seam. Let $Z_0,Z_s$ be their partition functions with common Wilson weight $e^{-\beta S}$ and Haar probability. Put $B=1+\beta$ and assume $L\ge\log(2+\beta)$. We use the faithful compact connected simple group setup of [the reconstruction theorem](shift-reconstruction.md).

We will give positive integrals $Z_s^{(r)}$ **on the plaquette matrices** whose densities relative to their induced surface volumes use only a common local rule of radius $O(r)$, including at the seam in the local coordinates of the quotient lattice. For $r\ge 4$ an integer and $L\ge 16r+64$,
$$
        \boxed{\quad 0\le \frac{Z_s-Z_s^{(r)}}{Z_0}
                      \le C L^4 B e^{-c r/\sqrt B}.\quad}      \tag{1}
$$
This includes $s=0$. The normalizer on the right is always the ordinary partition function. In particular with $L=R_pD_N$, at fixed $p$ and the supplied $\beta_{Np}=O(1+\log D_N)$ one can take $r=\lceil \sqrt B\,\log^2 L\rceil$. The error is then smaller than any fixed inverse power of the cutoff, and $r/D_N\to0$. This controls the **actual change of variables factor** for the seam. It does not show decorrelation of the resulting local constrained measure.

## 1. Exact positive integral

Let $V=L^4$, $d=\dim G$, $m=4dV$ and $\omega$ be the Riemannian volume of one copy of $G$ for the bi-invariant link metric. Let $\mathcal I_s$ be the image of the plaquette map $P$ of [equation (1)](shift-reconstruction.md) on this torus. Equip it with $m$-dimensional Hausdorff measure $\sigma_m$ in the product metric, normalized to Riemannian volume on smooth pieces.

One description of the image away from the zero denominators of the reconstruction is as follows. Recover the projective links in $G/Z(G)$ by (2) there, requiring that the rational matrices belong to $\operatorname{Ad}G$. Lift these links arbitrarily to $G$. The difference of their plaquettes from the prescribed ones must be center valued, and the resulting center two-cochain must be a coboundary. These conditions are sufficient, by multiplying the lifts by a center one-cochain giving the required corrections. They are independent of the lifts. Equivalently one can impose the local cube conditions on the center discrepancy and require trivial product on a basis of the six period two-tori. The latter follows from cellular cohomology of a four-torus with finite abelian coefficients, including the translated lattice with its own basis of periods. The coboundary version can also be tested directly by a finite system of equations.

Store link variations at their final vertices. Let
$$
       A=d_1^*d_1,\qquad
       \ell_x=\operatorname{tr}(\log A)_{xx}
$$
with $d_1$ the covariant curl from [the cube calculation](shift-hodge.md#1-statement) in these reordered coordinates. There is **no** added divergence term. The differential of a tip plaquette is the curl up to an orthogonal output frame by the product rule. Consequently the area Jacobian of $P$ is $\sqrt{\det A}$. The matrix $A$ depends only on the adjoint links and is positive definite almost surely by the four incoming equations at every site. The area formula gives
$$
 Z_s=\frac{\omega^{-4V}}{|Z(G)|^{V+3}}\int_{\mathcal I_s}
       \exp\left(-\beta\sum_p(1-\tau(P_p))-\tfrac12\sum_x\ell_x\right)
                                d\sigma_m(P).                   \tag{2}
$$
Here $\tau$ is the normalized real trace. Indeed each generic fiber has exactly the size in [reconstruction (6)](shift-reconstruction.md#5-what-can-still-be-hidden-from-the-readings). The exceptional set in link space is null and its image has zero $\sigma_m$ measure by Lipschitz continuity on the compact domain. All terms only need definition off this null set. The same formula holds with any nonnegative measurable plaquette insertion.

Let $I_r(x)$ consist of sites of lattice distance at most $r$ from $x$, and $A_I$ be the principal compression of $A$ to links with tips in $I=I_r(x)$. Define $\ell_x^{(r)}=\operatorname{tr}(\log A_I)_{xx}$. Replace $\ell_x$ by $\ell_x^{(r)}$ in (2) to define $Z_s^{(r)}$. The stencil of $A$ and the rational reconstruction patches are fixed, so the claimed locality follows. This retains the exact domain and induced volume. In particular no claim of product measure for the six plaquettes per site is used.

## 2. A positive logarithm error

The inverse of a positive definite compression is bounded above by the compression of the full inverse, by minimizing the positive quadratic form with and without the exterior variables. Thus with $G_\lambda=(A+\lambda I)^{-1}$ and $G_{I,\lambda}=(A_I+\lambda I)^{-1}$,
$$
  E_x=\ell_x^{(r)}-\ell_x
     =\int_0^\infty \operatorname{tr}(G_\lambda-G_{I,\lambda})_{xx}\,d\lambda
     \ \ge0.                                                   \tag{3}
$$
This is the scalar logarithm formula applied by the spectral theorem. Write $\tilde\mu_s$ for the link law on the translated torus normalized by $Z_0$. Equation (2) and $1-e^{-u}\le u$ give
$$
    0\le (Z_s-Z_s^{(r)})/Z_0\le \tfrac12\sum_x\int E_x\,d\tilde\mu_s.
                                                                  \tag{4}
$$
The sign avoids an exponential moment assumption on the random determinant error. In fact (1) controls the total variation norm of the difference of the two plaquette measures divided by $Z_0$.

For a nonnegative measurable reading $H$ localized in a time interval of length strictly less than $L/2$ one has the useful comparison
$$
               \int H\,d\tilde\mu_s\le(\mathbb E_0 H^2)^{1/2}. \tag{5}
$$
Choose a half-period containing it, expressing that slab in ordinary lattice coordinates. If it crosses the original seam, move the seam by translation of the layers. For bounded $H$ write $K_H$ for the marked half and $K$ for an unmarked half. Pair them in Hilbert–Schmidt norm with the unitary translation on the other boundary. The squared norm of $K$ is $Z_0$, and that of $K_H$ is the ordinary integral of $H$ times its reflection, at most $Z_0\mathbb E_0 H^2$. Monotone convergence gives the result. In particular $\tilde\mu_s$ has mass at most one. For a local set of links, the reading on the right is always the same one expressed in the ordinary slab coordinates.

## 3. Separating a point from the exterior

Write $s_y$ for the least singular value of the four-cell matrix $F_y$ in [the local identity](shift-hodge.md#2-an-exact-identity-at-the-tip-of-a-cube). Boundedness of $d_2$ in $d_2 d_1 h=F h_{\rm in}$ gives the form estimate
$$
               A\ge c_0\,\operatorname{diag}(s_y^2 I_{4d}).
                                                                  \tag{6}
$$
Use the graph joining all distinct sites at lattice distance at most two. This includes every possible off-diagonal entry of $A$, which only couples links of a common square, and has bounded degree. Mark $y$ when $s_y\ge\delta/\sqrt B$. Give a graph edge length one if both ends are marked and zero otherwise. Call the distance in these lengths $d_*$. With $\delta>0$ sufficiently small,
$$
   \tilde\mu_s\{d_*(x,I^c)<r/5\}\le C e^{-c r},
       \qquad
   \tilde\mu_s\{B s_x^2\le u\}\le C u^a\quad(0<u\le1)          \tag{7}
$$
for fixed $a>0$. Indeed the first event can be witnessed by a simple path up to its **first exit**. It has at least $r/2$ edges and at least a quarter of its length in unmarked vertices, since each such vertex erases at most two units of length. On the ordinary torus use [the simultaneous small-singular-value bound](shift-hodge.md#3-quantitative-transversality) on a bounded-overlap selection of disjoint unit patches. The probability of any specified set of $k$ unmarked vertices is at most $\varepsilon^k$ for arbitrarily small fixed $\varepsilon$ by choosing $\delta$ small. Sum over paths of length $j$ and subsets of their vertices, at most $2(2D)^j$ choices if $D$ is the graph degree. This gives the first estimate in the ordinary law. Use the same one-site bound for the second. Both events are confined to the radius $r+O(1)$ neighborhood in (5), which transfers the bounds with possibly smaller exponents. This step does not use any lower bound on $Z_s/Z_0$.

For $\lambda>0$ and a unit source at $x$ put $h=G_\lambda\delta_x b$. Use the weight
$$
               w_y=\exp(\eta\,d_*(x,y)/\sqrt B).
$$
Pair each off-diagonal entry with its adjoint as in [the weighted inverse bound](shift-hodge.md#5-exponential-propagation-bound). The difference between $\operatorname{Re}\langle w^2 h,Ah\rangle$ and $\langle wh,Awh\rangle$ is bounded in absolute value by the sum of $C(w_y-w_z)^2|h_y||h_z|$ over edges. Only edges with both endpoints marked contribute. For $\eta\le1$ this costs at most $C\eta^2/B$ times the squared norm of $wh$ at marked sites. By (6), fixing a sufficiently small $\eta>0$ absorbs the error in half of the weighted energy. Since $w_x=1$ the remaining inequality gives $\|wh\|\le1/\lambda$. The compression resolvent identity and $\|A\|\le C$ now imply
$$
  0\le \operatorname{tr}(G_\lambda-G_{I,\lambda})_{xx}
       \le C\lambda^{-2}\exp(-\eta\,d_*(x,I^c)/\sqrt B).       \tag{8}
$$
Indeed the correction on $I$ is $-G_{I,\lambda}A_{I,I^c}h_{I^c}$. This calculation needs no moment of $s_x^{-2}$.

## 4. Integrating down to zero mass

For the part of (3) above $\epsilon>0$, (7)–(8) give an integral in $\tilde\mu_s$ bounded by $C\epsilon^{-1}e^{-c_1 r/\sqrt B}$. Below $\epsilon$, use (6) to bound the pointwise contribution by
$$
                  4d\log(1+\epsilon/(c_0 s_x^2)).
$$
The second part of (7) bounds its integral by $C(B\epsilon)^{a'}$ for any $0<a'<\min(a,1)$, using $\log(1+t)\le C_{a'}t^{a'}$. With $\epsilon=B^{-1}e^{-c_1 r/(2\sqrt B)}$ these estimates and (4) prove (1).

In particular for $r=\lceil\sqrt B\,\log^2 L\rceil$ the actual seam ratio differs from $Z_s^{(r)}/Z_0^{(r)}$ by at most twice the bound in (1) for large $L$, by $Z_s^{(r)}\le Z_s\le Z_0$ and the unshifted lower estimate. All the Jacobian factors retained in this integral are supported on regions shrinking to zero in physical units. Long-range correlations of the plaquette matrices under the local density with its geometric constraints remain possible. Controlling those is necessary for [the physical rate](shift-edge.md).

