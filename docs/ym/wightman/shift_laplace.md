# Interacting remainder and the shared-wall minimum

[Logarithmic coefficient](shift_logarithm.md) · [Wilson filling](../wilson_filling.md) · [First two integrations](../wilson_second.md)

We use the same cube and notation as the [determinant calculation](shift_logarithm.md). Here the coupling and the side can both increase. We prove
$$
\left|\frac{A_R''(0)-\Gamma_R''(0)}{R^4}-\beta\right|
       \le C R^{12}/\beta,\qquad \beta\ge R^{12}
\tag{1}
$$
in the applied flux direction. Constants refer to a fixed group and representation. All assertions on growing boxes are for sufficiently large $R$.

For arbitrary infinitesimal boundary data $h_\partial$ let
$$
q(h_\partial)=\min_{h|_\partial=h_\partial}\sum_p c_p|(dh)_p|^2
$$
with the oriented linear curl. We will also use
$$
|D^2 A_R(0)[h_\partial,h_\partial]-\beta q(h_\partial)|
       \le C R^4 q(h_\partial).
\tag{2}
$$
Boundary logs are taken at identity. Gauge directions are in the kernel of both forms. The weaker relative bound (2) is needed only for readjusting the walls.

## 1. Tree and norms

Gauge away all free direction-4 links except the last one in each column. The removed links are a forest rooted on the bottom wall. Interior vertex transformations leave the boundary fixed and product Haar disintegrates with no extra density, by successively translating a tree link at each vertex. Arbitrary prescribed values on this tree work. Write $X$ for the remaining free link coordinates, extended by zero on the tree and all fixed links. Put
$$
|X|_L^2=\sum_p c_p |(dX)_p|^2,\qquad L_0=d^*c\,d
$$
on the free coordinates in this gauge. Then
$$
\|X_{\rm horizontal}\|_2\le C R |X|_L,\qquad
\|X\|_2\le C R^{3/2}|X|_L,\qquad
\|X\|_\infty\le C\sqrt R\, |X|_L .
\tag{3}
$$
Each horizontal edge is the sum of vertical face differences from the bottom. For the last vertical links $W$ the differences along the three spatial directions are controlled by the top plaquettes and the horizontal links just below the top. Squaring and summing gives $\|\nabla W\|_2^2\le C R |X|_L^2$ with zero values on the spatial sides. The Dirichlet inverse in three dimensions has operator norm at most $C R^2$ and diagonal at most $C$, by the normalized sine basis and $R^{-3}\sum_k R^2/|k|^2\le C$. Evaluation at a point therefore costs at most $C\|\nabla W\|_2$. This proves (3). The first two estimates extend to groups at identity walls, replacing $|X_e|$ by $\|U_e-I\|$ and $|X|_L$ by $\sqrt{2S(U)}$. Indeed the vertical sums use the triangle inequality for products, and the difference between neighboring last links is bounded by the top face deficit in chord norm plus the chord of the horizontal link below it.

## 2. Background derivatives

For the uniform flux take $h_2(x)=x_1 H$, $h_\mu=0$ otherwise. For (2) normalize $q=1$ and choose a minimizing extension $h$. By an additive gauge change at **all** vertices we may assume $\|h\|_2\le C R$. To verify this choose the representative perpendicular to all gradients in the unweighted full cube complex. The unweighted Hodge Laplacian on edges is the tensor sum of the vertex path Laplacians in the transverse directions and the edge path Laplacian in the longitudinal direction. This follows by cancellation of the mixed differences. The longitudinal factor is the incidence matrix times its transpose and has bottom eigenvalue $4\sin^2(\pi/(2(R+1)))$. The unweighted curl norm is at most twice the weighted norm. Gauge transformations at boundary vertices preserve the integrated action when also acting on the boundary. Since its first differential at identity vanishes by simultaneous conjugation, the Hessian is unchanged by the gauge choice.

Use $U_e=\exp(X_e)\exp(t h_e)$, with the background also prescribed on the removed tree. Set
$$
S(t,X)=S(t,0)+\langle b(t),X\rangle
             +\tfrac12\langle X,L(t)X\rangle+P(t,X).
$$
Here $L(0)=L_0$. For uniform flux $b(t)=0$. In the general case $b(0)=b'(0)=0$ by the linear stationary equations. The $b''(0)$ term integrates to zero against any conjugation-invariant cutoff and the identity-background law, since there is no nonzero invariant Lie vector. Only the second derivative at zero is used below.

Let $T=L_0^{-1/2}$ and $M(t)=T L(t)T$. In the two cases respectively the following bounds hold for $j=1,2$,
$$
\|M^{(j)}(0)\|_{\rm op}\le C R^{j a},
\qquad a=5/2\ \text{for the applied flux},\qquad
a=2\ \text{for the normalized general data}.
\tag{4}
$$
For the applied flux, write the action as a squared norm of face differences. Differentiating the linearized face operator costs at most $C R\|X\|_2$ in norm by bounded incidence. The term pairing the derivative of the face value with its second link variation is supported on direction-$12$ faces, and costs $C\|X_{\rm horizontal}\|_2^2$. This gives the first bound by (3). The second follows from $C R^2\|X\|_2^2$.

For general data we have more precisely
$$
\|M'(0)\|_{\rm HS}^2\le C R^4,\qquad
\|M''(0)\|_{\rm op}+|\operatorname{tr} M''(0)|\le C R^3 .
\tag{5}
$$
Each row block of $T$ has norm at most $C\sqrt R$ by (3). For the first derivative of the linearized face operator composed with $T$ the squared Hilbert–Schmidt norm costs at most $C R\sum |h_e|^2\le C R^3$. Its partner, the original face derivative composed with $T$, is an isometry in the weighted norm. The remaining first variation is $T^*WT$ with each face contributing boundedly many blocks of norm at most $C |(dh)_p|$ to $W$. Thus $\|WT\|_{\rm HS}^2\le C R$ and $\|T\|_{\rm op}^2\le C R^3$. In the second variation the blocks per face cost at most $C\sum_{e\in p}|h_e|^2$ before applying $T$. Multiplication by the row blocks costs $C R$ in the sum of trace norms, proving (5). In particular $|\Gamma_R''(0)|\le C R^4$ in this case, where $\Gamma_R=\frac12\log\det L(t)$.

## 3. Uniform control of the integral

We give details because a fixed-dimensional stationary phase remainder would not give (1). Write $m$ for the number of real free coordinates, $m\le C R^4$. Factor from the integral
$$
e^{-\beta S(t,0)}\,j(0)(2\pi/\beta)^{m/2}(\det L(t))^{-1/2}
$$
where $j$ is the product Haar density in exponential coordinates. We show that the remaining factor $I(t)$ satisfies
$$
\left|\partial_t^j(I-1)(0)\right|
 \le C R^{ja} R^{11}/\beta,\qquad j=0,1,2 .
\tag{6}
$$
For general data ignore the linear term in the cutoff integral only through second order as justified in §2.

### Localization

Use a smooth cutoff equal to one for $\|X\|_2\le c R^{-3/2}$ and zero for $\|X\|_2\ge 2c R^{-3/2}$, with $c$ small. Use the globally defined relative group coordinates $U_e\exp(-t h_e)$ outside the chart, with the tree still removed. At zero the integrand outside the smaller ball has $S\ge c' R^{-6}$ by the group bound after (3) and local equivalence of logs to chords. Its contribution and first two derivatives after factoring are bounded by a polynomial in $\beta,R$ times $\exp(CR^4\log\beta-c'\beta/R^6)$, negligible for (6). The determinant at zero has the required upper bound by bounded row sums of $L_0$, and derivatives use (4). On the support of the cutoff at zero, Taylor expansion of the face differences gives $S(0,X)\ge c''|X|_L^2$, since the remainder in their norm is at most $C\|X\|_\infty\|X\|_2$.

For the cutoff integral set
$$
X=\beta^{-1/2}T M(t)^{-1/2}Y .
$$
The quadratic term becomes standard Gaussian and the determinant is exactly the one factored above. Put
$$
Z_j=R^{-ja}\partial_t^j(T M(t)^{-1/2})|_{t=0},\qquad
z_e=\sum_{j=0}^2 |(Z_jY)_e|.
$$
Each $Z_j$ has operator norm at most $C R^{3/2}$ and row norms at most $C\sqrt R$, by (3), (4) and the matrix power series at identity.

Write $w=(\beta/R^{12})^{1/8}\ge1$ and let $\mathcal B$ be the ball $|Y|\le K R^2 w$ for a fixed sufficiently large $K$. Its image has $\|X\|_2\le C K R^{-5/2}w^{-3}$, so the cutoff is identically one there near $t=0$ for large $R$. On the rest of the cutoff integral the bound $S(0,X)\ge c'' |X|_L^2$ gives a Gaussian tail. Indeed the differentiated integrands against $(2\pi)^{-m/2}dY$ at zero are bounded by a fixed polynomial in $R,\beta,|Y|$ times $e^{-c''|Y|^2}$, by (3), (4), the chain rule, and the bound $|\log(j(X)/j(0))|\le C\|X\|_2^2$. After integration this costs a polynomial times $\exp(CR^4-cK^2 R^4 w^2)$. The factor $w^2$ makes this negligible even relative to $\beta^{-1}$ for arbitrarily large $\beta$. The same bound handles the Gaussian outside $\mathcal B$.

### Cubic cancellation and exponential control

On $\mathcal B$ the log of the correction to the Gaussian density is
$$
U=-\beta P(t,X)+\log(j(X)/j(0))=V+W,\qquad
V=-\beta P_{[3]}(t,X)
$$
where $[3]$ denotes the homogeneous cubic in the free logs. For $0\le j\le 2$ at zero,
$$
R^{-ja}|\partial_t^j V|\le B=C\beta^{-1/2}\sum_e z_e^3,\qquad
R^{-ja}|\partial_t^j W|\le A=C\beta^{-1}\sum_e(z_e^4+z_e^2).
$$
Indeed the action is a sum of smooth functions on four edges of bounded incidence. Each explicit background differentiation on a face costs at most $C R$ since $\max |h_e|\le C R$ in either case. Apply the integral form of Taylor's formula with the differentiated inputs $X$, using the smallness of the undifferentiated logs. Haar has no linear term. For every fixed finite $p\ge1$ the Gaussian moments satisfy
$$
\|B\|_p\le C_p R^{11/2}/\sqrt\beta,\qquad
\|A\|_p\le C_p R^6/\beta
$$
by the row bounds and the triangle inequality in $L^p$.

We justify using these moments under the exponential. Put $T_*=\max_e z_e/\sqrt R$ and $S_*=\sum_e z_e^2/R^3$. Under standard Gaussian measure
$$
\Pr(T_*>u)\le C R^4 e^{-c u^2},\qquad
\mathbb E e^{c S_*}\le e^{C R^2}.
$$
For the second bound dominate $S_*$ by the quadratic form $3R^{-3}\sum Z_j^* Z_j$ whose norm is bounded and trace is $O(R^2)$. Diagonalization gives the claimed estimate for small $c$. Now
$$
A+B\le C\left(R^{7/2} T_*/\sqrt\beta+
                   (R^4 T_*^2+R^3)/\beta\right)S_* .
$$
Throughout $\mathcal B$ the coefficient of $S_*$ is $O_K(R^{-1/2})$, since $T_*\le C K R^2w$. On $S_*>K_1 R^2$ this gives
$\mathbb E[{\bf1}_{\mathcal B}{\bf1}_{S_*>K_1 R^2}e^{4(A+B)}]\le e^{(C-cK_1/2)R^2}$
for large $R$. Fix $K_1$ large. On the complementary set use
$A+B\le C_{K_1}(R^{-1/2}T_*+R^{-6}T_*^2+R^{-7})$.
Split at $T_*=R^{1/4}$ and integrate the first tail bound above the split, where the factor $R^4$ is absorbed by the decay. Thus
$$
\mathbb E[{\bf1}_{\mathcal B}e^{4(A+B)}]\le C .
$$

At zero each scaled derivative through order two of $e^U-1-V$ is bounded by $C e^{2(A+B)}(A+B^2)$, by the integral exponential remainder and the chain rule. Cauchy–Schwarz bounds its integral by $C R^{11}/\beta$. The differentiated cubic itself has zero integral on the centered ball by oddness. Together with the tails this proves (6).

The second log derivative of $I$ is therefore $O(R^{2a+11}/\beta)$ since $I(0)$ stays bounded below. For applied flux divide by $R^4$ to get (1). For general data $R^{15}/\beta\le R^3$, so (5) gives (2). All bounds are homogeneous on returning to an arbitrary direction.

## 4. Minimizing the shared walls

Divide the $2R$ cube into sixteen $R$ cubes. Given outer walls $y$, let
$$
B_{2R}(y)=\min_z\sum_{j=1}^{16}A_R(y_j(y,z))
$$
where $z$ ranges over the union of shared interior wall links and $y_j$ are the restrictions. The fixed half and quarter weights give exact addition of the actions. At $y=I$ the minimum is uniquely flat modulo gauge for $\beta/R^{12}$ sufficiently large. Indeed [the all-boundary estimate (1)](../wilson_filling.md) bounds each cost above its flat value from below by a strictly positive multiple of its classical filling energy. Zero energy in every cell gives a flat extension to the simply connected large cube, so the common wall values are a gauge transform of identity fixing the exterior. Pin a forest on the wall graph rooted at the exterior. In this slice the sum of the $q_j$ is strictly positive on nonzero interior wall directions with zero exterior, by the same linear curl argument. By (2) the minimizing slice point is nondegenerate. Compactness and the implicit function theorem give a smooth minimizing branch near identity.

The Hessian of the minimum is the minimum of the Hessian over the interior infinitesimal data. Write $q_*=\sum q_j$ and write that Hessian before minimization as
$$
\beta q_*+P_*,\qquad |P_*(u,v)|\le C R^4\sqrt{q_*(u)q_*(v)}.
$$
This follows by (2) and polarization in the quotient by gradients. Let $u$ be the large applied field restricted to every wall. It minimizes $q_*$ with its prescribed exterior since the full field is harmonic. Thus $q_*(u)=(2R)^4$ and $q_*(u,v)=0$ for every interior variation $v$. Its restriction to each cell agrees up to gauge with the smaller applied field, since an additive constant in the direction-2 potential is removed by a commuting vertex transformation. Hence the Hessian on $u$ is $16 R^4 b_R$. Adding $v$ can decrease the value by at most
$$
\sup_{s\ge0}\left(2 C R^4\sqrt{q_*(u)}\,s-(\beta-C R^4)s^2\right)
     \le C' R^8 q_*(u)/\beta .
$$
We conclude
$$
\frac{B_{2R}''(0)}{(2R)^4}=b_R+O(R^8/\beta),\qquad
\frac{(B_{2R}-A_{2R})''(0)}{(2R)^4}
  =\sigma\log 2+o_R(1)+O(R^{12}/\beta).
$$
Here primes follow the large applied field and the second estimate uses the [logarithmic calculation](shift_logarithm.md) at both sides. The same proof allows any integer subdivision, with the readjustment term controlled by the small side and the interacting remainder by the large side.

