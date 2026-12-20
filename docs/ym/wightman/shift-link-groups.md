# Single-link propagation for every compact simple group

[Quaternion calculation and estimate](shift-link.md) · [Time cuts](shift-propagation.md) · [Continuum gap test](shift-edge.md)

The [single-link theorem (1)](shift-link.md#1-statement) holds for any compact connected group with simple non-Abelian Lie algebra and any fixed faithful unitary matrix realization, with $K$ depending on the realization. The constant may be large. This extension also explains the three distinct weights in the quaternion computation. Only two possible coincidences need to be considered, and neither obstructs the proof.

Use the real matrix scalar product $\langle A,B\rangle=\operatorname{Re}\operatorname{Tr}(AB^*)/d$, with $d$ the matrix size, and $\pi$ for orthogonal projection onto $\mathfrak g$. Write $E_j$ for an orthonormal Lie basis. The adjoint Casimir satisfies $-\sum_j \operatorname{ad}_{E_j}^2=C_A I$ with $C_A>0$. This follows by invariance, symmetry and simplicity.

## 1. Initial fields

Keep the six paths $z_m=A_m R_m C_m^{-1}$ and $U$ of [the local calculation](shift-link.md#3-separating-six-paths). The part of $S$ involving $U$ has variable term $-\langle U,\sum_m z_m\rangle$. Write $M$ for the real linear span of all differences of group matrices. At any $U$ the positive order invariant derivatives of the matrix $U$ span $M$. Indeed they belong to $M$, and a scalar product with all of them zero makes the scalar product with the group matrix locally constant by analyticity and then constant by connectedness. At the identity choose finitely many of the derivatives giving a basis. Their right translates remain a basis, since right translation preserves $M$. All differentials of group elements take values in $M$.

Apply [the Killing rules](shift-link.md#2-two-rules-for-propagating-information) for these derivative words on the observed link. Contributions from differentiating the coefficient at $U$ are controlled by the original observation. The constant Gram inverse recovers the differential of $\sum_m z_m$ on $h$, hence the pairings with
$$
                  Z_v=\nabla\sum_m\langle v,z_m\rangle
$$
for **all** matrices $v$.

## 2. A bracket using a complete matrix basis

On a single path write $x=A,\ y=AR,\ z=ARC^{-1}$. In these coordinates the three left velocities of $Z_v$ are $r a_v$, $r=1,2,3$, where
$$
                        a_v=\pi(v z^*).
$$
This follows by transporting the three independent original link rotations through the partial products. Use the same coordinates on each path. For fixed $a\in\mathfrak g$ sum $[Z_v,Z_{a v}]$ over a real orthonormal basis $v$ of the entire matrix space. Set $K_0=-\sum_j E_j^2$, which commutes with the representation. There is a scalar $\Lambda$ such that $\pi(aK_0)=\Lambda a$ for all $a$. Indeed this map is self-adjoint and equivariant on the simple Lie algebra. The resulting velocities at coordinate $r$ on **every** path are
$$
                 \boxed{\quad w_r a,\qquad
             w_r=6r\Lambda-\tfrac12 r^2 C_A.\quad}              \tag{1}
$$
In particular the sum has removed the endpoint dependence.

To verify (1) set $u=v z^*$, still an orthonormal basis as $v$ varies. Since $Z_v z^*=-3 z^* a_v$, the derivative contributions are
$$
 3r\,\pi\sum_u \big( u\pi(a u)-a u\pi(u)\big)
      = 6r\,\pi(a K_0).
$$
For the first sum use $\sum_u u\langle au,E_j\rangle=-aE_j$, and for the second use $\sum_u u\langle u,E_j\rangle=E_j$. The remaining term in the bracket of left velocities is
$$
 -r^2\sum_u[\pi(u),\pi(a u)]
       =-r^2\sum_j[E_j,\pi(a E_j)]=-\tfrac12 r^2 C_A a ,
$$
since the skew-Hermitian part of $aE_j$ is $[a,E_j]/2$. This gives the stated formula. With quaternion normalization $\Lambda=3$, $C_A=8$, so (1) gives twice $(7,10,9)$ in that convention.

Set $s=12\Lambda/C_A$. We have $s>3$. In fact for a unit $a$,
$$
 4\Lambda =\sum_j (\|[E_j,a]\|^2+\|E_j a+a E_j\|^2)>C_A .
$$
Expand the two squares, using $\sum\|E_j a\|^2=\sum\|a E_j\|^2=\Lambda$. The anticommutator cannot vanish for all $j$ since $a^2\ne0$. All $w_r$ are therefore positive. Two weights with distinct indices coincide only if their indices sum to $s$. Thus $w_1$ is isolated unless $s=4$, in which case $w_2$ is isolated.

The positive powers of $(w_1,w_2,w_3)$ are obtained by brackets of constant fields, in every color by the span of brackets. A polynomial with zero constant term interpolates the projector onto the isolated coordinate. Hence for either $r=1$ or $r=2$ we have produced arbitrary constant left velocities on just that partial product, simultaneously on all paths. Either partial product leaves the endpoint $z$ fixed.

## 3. Separating the paths

Write $L_c$ for these simultaneous fields, allowing $c=c(z)$ evaluated at the respective endpoints. The bracket $[L_c,Z_v]$ for **constant** $c$ gives $L_{-[c,a_v]}$. Constant brackets generate $L_{T a_v}$ for every real endomorphism $T$ of $\mathfrak g$. Here are details of this last algebraic fact.

The unital algebra spanned by products of $\operatorname{ad}_c$ is already spanned by positive length products by the Casimir identity. It contains every $\operatorname{Ad}_g$, by exponentiating and connectedness. Its commutant is scalar. Indeed the symmetric part of a commuting endomorphism is scalar by invariance of eigenspaces. For the skew part $J$, $J\operatorname{ad}_x=\operatorname{ad}_{Jx}$ by antisymmetry and commutation. The left side is symmetric and the right side is skew, so $J=0$ by the zero Lie center. The Haar average of $\operatorname{Ad}_g T\operatorname{Ad}_g^{-1}$ is thus $(\operatorname{tr} T/\dim\mathfrak g)I$. Taking rank-one $T$ and reading matrix entries shows that
$$
             \int \langle u,\operatorname{Ad}_g v\rangle
                               \operatorname{Ad}_g\,dg
                     =u v^\top/\dim\mathfrak g .
$$
Consequently the algebra contains all matrix units.

The scalar components of $a_v$ are the functions $\langle v,E_j z\rangle$. Their span, with constants, contains every matrix coordinate of $z$. To see this, $\sum_j E_j^* E_j z=K_0 z$ determines $z$ on the complement of the trivial summand since $K_0$ is invertible there, and $z$ is constant on the trivial summand. As in the quaternion proof the brackets of two $L$ fields multiply scalar weights since they leave $z$ fixed. The colour brackets span. Equation (5) of that proof now uses the real matrix scalar product in place of the dot product, with unchanged degree five. Each $z$ has unit norm, and $1-\langle z,z'\rangle=\|z-z'\|^2/2$.

For isolated $r=1$ we have obtained arbitrary rotations of $A$ with $AR$ fixed, separately on each path. For $r=2$ we can rotate $AR$ with $A$ and $z$ fixed. This is the partial gauge rotation on the two links at the far intermediate vertex. Reversing the orientation of the observed link swaps the two intermediate vertices. Reversal is an isometry, inverts the six endpoint products, and preserves their pairwise distances. Thus in either case we have [the field (6)](shift-link.md#3-separating-six-paths) at the desired intermediate vertex.

## 4. The crossing face and the norms

For the single face at the two neighboring paths, use the differential on $h$ of
$$
                   \tau(g P k Q),\qquad g,k\in G .
$$
The mixed derivatives in $g,k$ at the identity, positive in both sets of variables, are available by the two Killing fields. They recover the full pair of variations of $P,Q$. Indeed, if all such mixed derivatives vanish, the differential is a sum of functions of one variable by analyticity and connectedness. Its Haar marginals both vanish because tangents kill the trivial summand. Hence the differential is zero for all $g,k$. For left velocities $a,b$ of $P,Q$ this says
$$
              \tau\big(g (a+\operatorname{Ad}_{Pk} b) PkQ\big)=0 .
$$
Vary $g$ to test the Lie vector against every tangent direction, giving $a+\operatorname{Ad}_{Pk} b=0$ for every $k$. The Lie center is zero, so both vanish. Compactness gives a finite order of derivatives and a uniformly bounded analytic left inverse by the Gram matrix argument. The remaining difference-of-rotations calculation in [section 4](shift-link.md#4-a-different-face-recovers-a-single-neighboring-link) is unchanged.

All estimates in [sections 5–6](shift-link.md#5-quantitative-bounds-away-from-coincidences) now apply with constants depending on the realization. In particular a ball of radius $\rho$ in the chord metric is contained in a Riemannian ball of radius $C\rho$ by compactness, faithfulness and the tangent metric. For dimension $r=\dim\mathfrak g\ge3$ use $H^1(G)\to L^{2r/(r-2)}(G)$ and the ball volume bound $C\rho^r$ to obtain exactly the factor $C\rho^2$ in the small-set estimate. No dimension or coupling dependent group choice is made within the estimate.


## 5. Formal and numerical checks

[The Lean file](../../../ym/lean/ym_mass_gap/shift/staples.lean) checks the change from the matrix frame to the Lie frame, the contraction in (1) with the two Casimir sums as inputs, the strict weight separation and the positive-power interpolation. It also checks independent values at arbitrary finitely many distinct endpoints once the constant and linear weights are available in a bracket-closed space with the color Casimir. Run `./verify.sh ym-shift`. The geometric specialization of the inputs, the Killing equations, the derivative estimates and the exceptional-set argument are on paper.

The [independent calculation](../../../ym/experiments/shifted_staples.py) evaluates the bracket by differentiating in the original three link variables, then transporting the resulting velocities to the three partial products. It computes the rank for the face measurement separately and checks which faces are common to each pair of rotations in section 4. In the [recorded run](../../../ym/data/shifted-staples.txt) the largest absolute velocity error was below $2\times10^{-9}$. The $Sp(2)$ realization tests a coincidence of two weights, $(48,72,72)$. The proof uses the isolated first weight in that case.

