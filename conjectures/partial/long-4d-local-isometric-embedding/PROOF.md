# The algebraic certificate for local isometric embedding of four-manifolds

[Long](https://arxiv.org/abs/2611.10598) proves that every smooth Riemannian $4$-manifold embeds locally isometrically in $\mathbb R^{10}$; [Appendix A, Theorem A.1, pp. 7–8](https://arxiv.org/pdf/2611.10598#page=7) states the algebraic certificate on which the proof rests. Only this certificate is formalized here. The analytic step, a solver for a system of real principal type that builds the embedding from the certificate, is not.

Conventions. Quadratic forms on $\mathbb R^4$ with coordinates $x,y,z,w$ are written in the monomials $xx,xy,xz,xw,yy,yz,yw,zz,zw,ww$, each coefficient multiplying its monomial once, so a mixed coefficient is twice the off-diagonal matrix entry. Let $S_0$ be the integer $10\times10$ matrix `seed`, $B$ the $6\times10$ matrix `basis` and $M$ the $6\times6$ matrix `metric`. The four quadrics are
```math
q_0=x(x-y-w),\quad q_1=y(y-z-w),\quad q_2=z(z-x-w),\quad q_3=w^2-2w(x+y+z)+8(xy+yz+zx).
```
A symmetric form on the six-dimensional support has $21$ coefficients; an algebraic curvature tensor in dimension four has $20$ independent coordinates (the upper triangle on the pairs $01,02,03,12,13,23$, omitting $03|12$, which the first Bianchi identity determines). The Gauss map $G\colon\mathbb R^{21}\to\mathbb R^{20}$ sends a form $S$ to the curvature of the second fundamental form with Gram matrix $B^{\mathsf T}SB$, using differences of products as in Long's convention. Let $J(x)$ be the Jacobian matrix of $(q_0,\dots,q_3)$ and $p=\det J$, which is $16$ times Long's characteristic quartic.

**Theorem.**

1. $S_0=B^{\mathsf T}MB$, and $S_0$ has the flat symmetry $S_0(ij,kl)=S_0(ik,jl)$.
2. $S_0$ is positive semidefinite of rank $6$. Its kernel is exactly the span of the coefficient vectors of $q_0,\dots,q_3$, which are linearly independent.
3. $G$ is onto, and its kernel is the line through $M$.
4. The complex gradient of $p$ vanishes only at $0\in\mathbb C^4$, so the quartic surface $p=0$ in $\mathbb{CP}^3$ is smooth.

**Theorem (extensions).**

5. For every $R\in\mathbb R^{20}$ there are a positive definite $6\times6$ matrix $S$ and a $6\times10$ matrix $H$ with $H^{\mathsf T}H=B^{\mathsf T}SB$ of rank $6$, $G(S)=R$, and kernel of $H^{\mathsf T}H$ equal to the span of the four quadrics. So every algebraic curvature tensor is the curvature of a second fundamental form in codimension six with the same annihilating quadrics.
6. There is $c_0>0$ with $`c_0\|\xi\|^3\le\|\nabla p(\xi)\|`$ for all real $\xi\in\mathbb R^4$.
7. For every $m\ge0$ and $n=4+m$, a lifted Gram matrix on quadratic forms in $x,y,z,w,u_0,\dots,u_{m-1}$, obtained by pulling back $S_0$ along coordinate substitutions, has the flat symmetry, is positive semidefinite of rank $n(n-1)/2=s_n-n$, and its kernel is the span of the $n$ independent quadrics $q_0,\dots,q_3$ and $u_a^2-wu_a$. The determinant of the lifted Jacobian is $\det J(x,y,z,w)\prod_a(2u_a-w)$.

## Proof

**Step 1. Exact matrix identities.** The following integer identities are checked by evaluation in the kernel: $S_0=B^{\mathsf T}MB$; the flat symmetry; an explicit right inverse of $B$; an explicit left inverse showing $q_0,\dots,q_3$ independent; $S_0Q^{\mathsf T}=0$ for the quadric matrix $Q$; an explicit $21\times20$ matrix $R'$ with $`GR'=1221\,I`$; and $GM=0$. (`certify`, `factor`, `flat`, `restrict`, `independent`, `annihilate`, `gauss_right`, `gauss_zero`)

**Step 2. Positivity.** The quadratic form of $M-I$ is a sum of six nonnegative rational multiples of squares, so $M$ is positive definite. (`pd`)

**Step 3. Rank and kernels.** Since $B$ has a right inverse and $M$ is positive definite, $S_0$ is positive semidefinite with kernel equal to the kernel of $B$, of dimension $4$. It contains the four independent quadric vectors, so they span it, and the rank is $6$. The map $G$ has a right inverse, so it is onto; its kernel then has dimension $21-20=1$ and contains $M$. (`real_factor`, `rank_six`, `q_inj`, `nullspace`, `onto`, `line`, `gram`)

**Step 4. The quartic and its partials.** Expanding the determinant gives $p$ as an explicit quartic. Its four partial derivatives are computed over $\mathbb C$ by expanding along coordinate lines. (`det`, `directional`, `partial0`, `partial1`, `partial2`, `partial3`)

**Step 5. Macaulay witnesses.** There are integer polynomials $u_0,\dots,u_3$ of degree six with $`\sum_iu_i\,\partial_ip=c\,x^9`$ for a nonzero integer $c$, and another set giving a nonzero multiple of $w^9$. A Horner evaluator is proved correct and then checks these identities. The partials are permuted by the cyclic substitution $x\to y\to z\to x$, which covers $y^9$ and $z^9$. So at a common zero of the partials $x=y=z=w=0$. $\qquad\blacksquare$ (`Horner.add_eq`, `Horner.mul_eq`, `Horner.eliminate`, `Horner.cert0`, `Horner.cert1`, `Critical.cycle`, `Critical.first`, `Critical.last`, `regular`, `certificate`)

**Step 6. Extensions.** For part 5, take $W$ with $G(W)=R$ from Step 3 and $S=tM+W$ with $t$ larger than the sum of the absolute entries of $W$; then $S$ is positive definite, $G(S)=R$ since $GM=0$, and $H=AB$ for a factorization $S=A^{\mathsf T}A$. (`every_curvature_realized_by_long_sff`) For part 6, $\nabla p$ is homogeneous of degree $3$, nonzero on the real unit sphere by part 4, and the sphere is compact. (`real_principal_type_sphere_lower_bound`) Part 7 follows by pulling back the seed along the substitutions and a block-triangular determinant. (`higher_dim_gram_certificate`, `liftedJacobian_det`)

Computation. The script [reproduce.py](experiments/reproduce.py) rebuilds $S_0$ with exact SymPy arithmetic as $E^{\mathsf T}DE$, where $E$ evaluates the ten monomials at eight lattice points and $D=\mathop{\mathrm{diag}}(792,396,396,12,396,12,12,-11)$; this is $132$ times Long's signed sum. It also recomputes the Macaulay witnesses from a $220\times336$ coefficient matrix. It is optional: Lean checks the witnesses independently.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/LocalEmbedding/Statement.lean) | The matrices, the Gauss map, the certificate and regularity statements |
| [Check.lean](lean/LocalEmbedding/Check.lean) | Exact integer matrix products by evaluation |
| [Tables.lean](lean/LocalEmbedding/Tables.lean) | The integer identities of Step 1 |
| [Positive.lean](lean/LocalEmbedding/Positive.lean) | Positive definiteness of $M$ |
| [Gram.lean](lean/LocalEmbedding/Gram.lean) | Rank and kernels |
| [Horner.lean](lean/LocalEmbedding/Horner.lean) | A verified polynomial evaluator |
| [Macaulay.lean](lean/LocalEmbedding/Macaulay.lean) | The Macaulay witnesses for $x^9$ and $w^9$ |
| [Quartic.lean](lean/LocalEmbedding/Quartic.lean) | The quartic as a Jacobian determinant |
| [Partials.lean](lean/LocalEmbedding/Partials.lean) | Its four partial derivatives |
| [Proof.lean](lean/LocalEmbedding/Proof.lean) | Regularity and the certificate |
| [Extensions.lean](lean/LocalEmbedding/Extensions.lean) | Curvature realization, the gradient bound, higher-dimensional lifts |
| [Audit.lean](lean/LocalEmbedding/Audit.lean) | The statements in full, with axiom reports |
