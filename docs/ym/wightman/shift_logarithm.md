# The logarithmic decrease in a growing Wilson box

[Fluctuating walls](shift_walls.md) · [Improved remainder](shift_saddle.md) · [Tree remainder](shift_laplace.md) · [Independent axial and spectral checks](../../../ym/experiments/shifted_logarithm.py) · [Output](../../../ym/data/shifted-logarithm.txt) · [First cells](../wilson_second.md) · [Continuum target](shift_edge.md)

This is a paper calculation. In the constant flux directions, the stiffness decrease in the [first two integrations](../wilson_second.md) extends to arbitrarily many doublings as the bare coupling increases. The coefficient is the one in the [published running law](thermal_calibration.md#3-what-the-actual-running-estimate-buys). The boundary response approach goes back to the Schrödinger functional. See [Lüscher, Narayanan, Weisz and Wolff](https://arxiv.org/abs/hep-lat/9207009). Here we use walls on all eight sides of a cube, and keep an explicit relation between box size and bare coupling.

## 1. Statement

Use a compact connected simple matrix group with faithful unitary realization, normalized real trace $\tau$ and scalar product $-\tau(XY)$ on its Lie algebra. Use the integer cube $[0,R]^4$, with every link lying in a wall held fixed. Each elementary face has weight $2^{-k}$ where $k$ counts the boundary hyperplanes containing the whole face. This divides the Wilson action exactly when tiling a torus by such boxes. Write
$$
S(U)=\sum_p c_p(1-\tau(U_p)),\qquad
A_R(y)=-\log\int e^{-\beta S(U)}\,dU_{\rm interior}
$$
using product Haar probability and prescribed wall data $y$. Constants independent of $y$ drop out. Fix a unit Lie algebra vector $H$. Restrict the following configuration to the walls,
$$
U_2(x)=\exp(t x_1 H),\qquad U_\mu(x)=1\quad(\mu\ne2).
$$
Every $(1,2)$ face then has holonomy $\exp(tH)$ and every other face is flat in the displayed extension. All first variations in free links vanish since the opposite contributions cancel. Put
$$
b_R(\beta)=R^{-4}\left.\frac{d^2}{dt^2} A_R(y(t))\right|_{t=0},\quad
\sigma=\frac{11 C_A}{24\pi^2},\qquad
C_A=\sum_a\|[H,X_a]\|^2
$$
for an orthonormal Lie basis $X_a$. The sum of the weights of the $(1,2)$ faces is $R^4$, so the bare contribution is exactly $\beta$. The result is
$$
\boxed{\quad b_R(\beta)=\beta-\sigma\log R+c_G+o_R(1)
                  +O_G(R^{12}/\beta),\qquad \beta\ge R^{12} .\quad}
\tag{1}
$$
The constant depends on the group and realization. The small error $o_R(1)$ is independent of $\beta$. In particular
$$
b_R(\beta)-b_{2R}(\beta)\longrightarrow \sigma\log2
\qquad(R\to\infty,\ \beta/R^{12}\to\infty).
\tag{2}
$$
The same limit holds if the first term is replaced by the stiffness per unit four-volume of the sixteen already integrated $R$-cells after **minimizing over the shared walls**. This subtraction isolates the effect of actually integrating those walls. The [interacting estimate](shift_laplace.md) proves both uses of finite $\beta$.

The proof below computes the determinant term up to a **convergent** remainder. A bounded error without convergence would not determine the sign of one doubling.

The [Coulomb calculation](shift_saddle.md) improves the error in (1) to $O_G(R^4/\beta)$ for $\beta\ge C R^4$. The [subdivision result](shift_walls.md) also obtains the coefficient on fluctuating walls for all constant infinitesimal curvatures when $R^4/\beta\to0$. With the elementary tree estimate alone, on a logarithmic cutoff trajectory one can, for example, use every sufficiently large dyadic $R$ up to $(\log D)^{1/13}$, for sufficiently large mesh denominator $D$. These boxes still shrink in physical units. The statement concerns the specified curvature directions at flat walls. It does not give a closed recursion for a full effective action.

## 2. From the tree determinant to the gauge determinant

Let $\mathcal E_\mu$ be the links in direction $\mu$ with all transverse coordinates in $1,\ldots,R-1$, and $\mathcal V$ the interior vertices. A link is free precisely on $\mathcal E=\bigcup_\mu\mathcal E_\mu$. Use left translations to identify each tangent space with the Lie algebra. Write $L(t)$ for the free Hessian of $S$ at the displayed extension and $D(t)$ for the infinitesimal gauge map
$$
(D(t)v)_\mu(x)=v(x)-\operatorname{Ad}_{U_\mu(x)}v(x+\hat\mu)
$$
with zero vertex values on the boundary. Since the background is stationary, $L D=0$. Let $J$ be coordinate inclusion on the links left after pinning a rooted forest, one tree edge per interior vertex. Then $[J,D]$ has absolute determinant one by triangular elimination from the roots. Set
$$
Q=L+DD^*,\qquad M_0=D^*D .
$$
A Schur complement in the basis $[J,D]$ gives
$$
\Gamma_R(t):=\tfrac12\log\det(J^* L J)
   =\tfrac12\log\det Q-\log\det M_0 .
\tag{3}
$$
Indeed the lower diagonal block is $(D^*D)^2$, and the Schur complement is $J^*LJ$. At zero the pinned Hessian is positive by the linear curl equations, so all these determinants are positive near zero.

### Mixed boundary conditions

Write $K=\operatorname{ad}H$ and $U_\mu(x)=\exp(t a_\mu(x)H)$. Change the free-link frame from the initial vertex to the midpoint by multiplying the input by $\exp(t a_\mu(x)K/2)$. This orthogonal change has determinant one. At zero $Q$ is the direct sum of four scalar difference Laplacians tensored with identity in color. In direction $\mu$ the link grid has $R$ midpoints with reflecting endpoints (Neumann), and in each transverse direction $R-1$ interior sites with zero endpoints (Dirichlet). The vertex Laplacian uses four Dirichlet axes. Write $G_\mu$ for the scalar inverse at zero.

For $j=0,1,\dots,4$ let $M_j(t)$ be the magnetic Laplacian on that same grid, with positive direction-2 transports
$$
\exp(t\, x_1^{\rm grid} K)
$$
and other transports identity. Here the coordinate takes the midpoint value on a midpoint axis. Along a Neumann axis the endpoint diagonal is one instead of two. $M_0$ agrees with the vertex operator above. Write $\mathcal L_j(t)=\log\det M_j(t)$ in all colors.

### The first and second derivatives

Use the ordered word around a face and the signs $\epsilon_i$ of its link occurrences. A left infinitesimal rotation of a positive link is inserted before its occurrence, or after the inverse occurrence with a minus sign. Let $s_i$ be the accumulated signed background coefficient at that insertion, $f$ the total face coefficient, and $d=s_j-s_i$ for $i<j$. Before the midpoint frame change the mixed Hessian between color inputs $X,Y$ is
$$
-\epsilon_i\epsilon_j\tau(e^{tfH}X e^{tdH}Y e^{-tdH})
=\epsilon_i\epsilon_j\langle X,C_f(t)e^{tdK}Y\rangle ,
\quad \langle X,C_f(t)Y\rangle=-\tau(e^{tfH}XY).
$$
Thus $C_f(t)=e^{-tfK/2}+O(t^2)$, since $\tau(HXY)=\tau([H,X]Y)/2$. The error and its second derivative at zero are independent of $d$. For $f=0$ there is no error.

In each link grid the longitudinal neighbors arise from $DD^*$, and the transverse neighbors from opposite sides of a face. To first order these give $M_\mu(t)$. For example, on a $(1,2)$ face the four insertion prefixes are $0,0,x_1+1,1$. Between the two direction-1 links the effective phase is $x_1+1/2$. Between the direction-2 links the phase $1/2$ in reversed order is removed by the midpoint frames. The diagonal counts six transverse faces and the number of interior endpoints.

For turns the two operators cancel exactly on faces with $f=0$. On a $(1,2)$ face each of the four adjacent pairs gives $-K/2$ at first order in the block with row direction 1 and column direction 2. Indeed the four phases for the Hessian with the opposite gauge contribution removed differ by a half, with the sign reversed at opposite orientations. Explicitly, in word positions $(1,2),(1,4),(3,2),(3,4)$ the signs $\epsilon_i\epsilon_j$ are $+,-,-,+$ and the differences of Hessian and gauge phases are $-1/2,1/2,1/2,-1/2$. Each shared vertex of two such free links is interior. Consequently the only extra first derivative is
$$
Q'_{12}(0)=-B_{12}\otimes K/2,\qquad
Q'_{21}(0)=Q'_{12}(0)^* .
$$
Here $B_{12}$ sums the four neighboring direction-2 edges at the ends of a direction-1 edge, omitting unavailable edges.

The color trace of the second derivative of the same-link term is $-b_\pi f^2$ per face, where $b_\pi=\sum_a\tau(H^2X_a^2)$. For an opposite pair in a $(1,2)$ face the color trace excess over the magnetic transport is $b_\pi-C_A/4$. This follows by subtracting $(e^{-tfK/2})''$ from $C_f''$ and multiplying by the opposite signs. The off-diagonal direction blocks of $Q''$ drop out of the trace with $Q(0)^{-1}$. These rules give the exact identity
$$
\begin{split}
\Gamma_R''(0)={}&\tfrac12\sum_{\mu=1}^4\mathcal L_\mu''(0)-\mathcal L_0''(0)
-\tfrac{C_A}{4}\operatorname{tr}(G_1 B_{12}G_2 B_{12}^*)+J_R ,\\
J_R={}&-b_\pi(\operatorname{tr}G_1+\operatorname{tr}G_2)
+(b_\pi-C_A/4)\!\!\!\sum_{(\mu,\nu)=(1,2),(2,1)}
\ \sum_{x,x+\hat\nu\in\mathcal E_\mu} G_\mu(x,x+\hat\nu).
\end{split}
\tag{4}
$$
The two cross blocks contribute equally to the negative trace square. The factor $1/2$ from (3) cancels their multiplicity. There is no cross trace between a diagonal and a turning first derivative.

## 3. Scalar spectra and sums

For a single axis use the orthonormal Dirichlet sines $\sqrt{2/R}\sin(\pi k x/R)$ for $1\le k<R$ and integer $0<x<R$, or the Neumann cosines $\sqrt{2/R}\cos(\pi k x/R)$ for $0\le k<R$ at $x=1/2,3/2,\dots,R-1/2$, with the constant mode divided by $\sqrt2$. Both eigenvalue lists are
$$
\lambda_k=4\sin^2(\pi k/(2R)).
$$
For a four-index $a$, set $\ell_a=R^2\sum_\mu\lambda_{a_\mu}$. Then $\ell_a\asymp |a|^2$. No grid has a full zero mode.

We will use
$$
\begin{split}
\sum_a\ell_a^{-2}&=\frac{1}{8\pi^2}\log R+c_1+o(1),\\
8\sum_a\frac{(R\sin(\pi a_1/R))^2(R\sin(\pi a_2/R))^2}{\ell_a^4}
  &=\frac{1}{24\pi^2}\log R+c_2+o(1).
\end{split}
\tag{5}
$$
The constants may depend on the grid. For the all-positive indices subtract the homogeneous summands $1/(\pi^4|a|^4)$ and $8a_1^2 a_2^2/(\pi^4|a|^8)$ respectively. The differences are $R^{-4}$ times functions of $a/R$ continuous off zero and bounded by $C|a/R|^{-2}$, so their sums converge by Riemann integration and the shell count. On the coordinate face added by a Neumann direction the bound $C|a|^{-4}$ is summable in three dimensions. For the homogeneous sums compare each unit lattice cell to its integral. The errors are bounded by $C|a|^{-5}$ outside a fixed neighborhood of zero and have a convergent sum. One can use the cells centered at the positive indices. The omitted strips at the coordinate planes give convergent integrals away from the origin. Radial integration in the positive orthant gives the log coefficient from $|S^3|/16=\pi^2/8$ and the spherical average $\mathbb E(\omega_1^2\omega_2^2)=1/24$.

The contact term $J_R/R^4$ converges. The traces have integrable singularity $O(|a/R|^{-2})$ after averaging, and the shifted sum in (4) just inserts $\cos(\pi a_\nu/R)$ since $\nu$ is a Dirichlet direction.

## 4. The turning term

In the bases just given, let $W$ be the matrix of $B_{12}$. It is a tensor product of the one-dimensional endpoint sum from vertices to midpoints, its transpose, and two identities. For the one-dimensional matrix $U$, the physical formula is $(Uf)_x=f_x+f_{x+1}$ with zero endpoints. The corresponding change of bases gives
$$
|U_{ik}|\le C/(1+|i-k|),
$$
by expanding the sine-cosine product into two geometric sums. Indeed the distance of $i+k$ from $0,2R$ is at least $|i-k|$. Each fixed entry has a limit by Riemann sums. In the site bases $U^*U=4-L_D$ and $UU^*=4-L_N-2P_{\rm ends}$, where $L_D,L_N$ are the one-dimensional Laplacians and $P_{\rm ends}$ selects the first and last midpoint. The end correction has diagonal $O(1/R)$ in the cosine basis.

Use the identity
$$
R^{-4}\operatorname{tr}(G_1 B_{12}G_2 B_{12}^*)
=\tfrac12\sum_{a,k}|W_{ak}|^2
  \left(\ell_a^{-2}+\ell_k^{-2}-(\ell_a^{-1}-\ell_k^{-1})^2\right).
$$
In the first two sums, replace the row and column squared norms by 16. The end correction costs $O(\log R/R)$ and the other differences contain a factor $\lambda_i$ and have convergent Riemann sums as in §3. For the last sum assign each pair to the smaller Euclidean index norm, say $|a|\le |k|$. Then
$$
|\ell_a^{-1}-\ell_k^{-1}|
\le C|a|^{-2}\min(1,|a-k|/|a|).
$$
This follows from the derivative of the sine square for nearby indices and comparability for the rest. The sum against $|W_{ak}|^2$ of the squared minimum is at most $C/|a|$, by the one-dimensional bounds and $\sum_m(1+|m|)^{-2}\min(1,m^2/r^2)\le C/r$. Thus the tail is summable in four dimensions. For fixed smaller index, summability of the same matrix bound gives convergence of the inner sum. We have proved
$$
R^{-4}\operatorname{tr}(G_1 B_{12}G_2 B_{12}^*)
  =\frac{16}{8\pi^2}\log R+c_3+o(1).
\tag{6}
$$

## 5. The orbital term

For each of the five grids put $D_\alpha$ equal to the forward shift minus the backward shift on axis $\alpha$, omitting missing entries at the ends. Work in the one-dimensional eigenbases and write $d^\alpha_{ij}=R(D_\alpha)_{ij}$. The exact positive expression for the magnetic determinant derivative on **one** grid is
$$
\boxed{\quad
\frac{\mathcal L''(0)}{C_A R^4}
=\frac12\sum_{i,j,k,l,p,q}
\frac{|d^1_{ij}|^2 |d^2_{kl}|^2}
{\ell_{ikpq}\ell_{jkpq}\ell_{ilpq}\ell_{jlpq}} .
\quad}
\tag{7}
$$
Here $i,j$ are modes on axis one, $k,l$ on axis two. Other indices are on their respective axes.

For the proof use $X$ for multiplication by the first coordinate in this grid and $C_2$ for the forward plus backward shift. In unscaled units $M'=-X D_2\otimes K$, $M''=-X^2 C_2\otimes K^2$. For fixed $p,q$ put $g_{ik}=R^2/\ell_{ikpq}$. A constant magnetic potential on axis two is removed by a site rotation, including with Neumann ends. Differentiating this constant-potential identity twice gives
$$
\sum_k g_{ik}(C_2)_{kk}=\sum_{kl}g_{ik}g_{il}|(D_2)_{kl}|^2 .
$$
Thus the trace of $M^{-1}M''$ divided by $C_A$ uses $g_{ik}g_{il}|X_{ij}|^2 |(D_2)_{kl}|^2$. The trace square subtracts the same expression with $g_{ik}g_{jl}$. Symmetrizing in $i,j$ gives half the product $(g_{ik}-g_{jk})(g_{il}-g_{jl})$. Use $|(\lambda_i-\lambda_j)X_{ij}|=|(D_1)_{ij}|$, the commutator with coordinate multiplication. This proves (7).

### A convergent comparison with the second sum in (5)

The following estimates include the end rows of the Neumann grid. Denote by $d^0_{ij}$ the same scaled difference with **input index $i$** and output $j$, using reflected ghost samples at the two Neumann ends. In a Dirichlet direction use the original zero samples. Transposition changes no squared entry for $d$. Differentiating the sine or cosine in the centered difference and summing the products gives
$$
\begin{split}
|d^0_{ij}|&\le C i/(1+|i-j|),\qquad |d_{ji}-d^0_{ij}|\le C,\\
\sum_j |d^0_{ij}|^2&=4R^2\sin^2(\pi i/R)
\begin{cases}
1-2/R,&\text{Dirichlet},\\
1,&\text{Neumann}.
\end{cases}
\end{split}
$$
The second bound in the first line is from two end entries, each a product of two normalized samples times $R$. For fixed indices all these entries have limits, by the trigonometric expressions and Riemann sums.

In (7) replace the numerator entries by $d^0_{ij},d^0_{kl}$, and all four denominators by $\ell_{ikpq}$. We show the difference has a finite limit. Put
$$
a=\min(i,j),\quad b=\min(k,l),\quad m=|i-j|,\quad n=|k-l|,\qquad
r=|(a,b,p,q)|.
$$
There is bounded multiplicity for these indices. In the original expression the denominator is at least
$$
 c r^8 (1+m^2/r^2)(1+n^2/r^2)
$$
by sorting the four corners, and the two entries are bounded by $C(1+a/(1+m))$ and $C(1+b/(1+n))$. For $m+n>r/2$ one difference exceeds $r/4$. Summing the corresponding squared entry divided by $1+m^2/r^2$ over $m>r/4$ costs $O(r)$, while summing without the restriction costs $O(r^2)$. This gives a summable $O(r^{-5})$ tail after both sums. For the replacement expression on the same region use $r_0=|(i,k,p,q)|\le r+m+n$. Then $m+n>r_0/3$ and the bounds on $d^0$ alone give the same summable estimate with $r_0$. Convergence for fixed smaller indices follows from the displayed summable bounds in the two differences.

When $m+n\le r/2$, replacing the reciprocal denominator product costs at most $C(m+n)/r^9$. Summing against the squared entries gives $O(\log(2r)/r^5)$, since the first moment of $(1+m)^{-2}$ up to $r$ costs $O(\log(2r))$. Replacing one squared entry at a time costs at most $C(1+a/(1+m))$ or the corresponding bound in $n$. After summation this again costs $O(\log(2r)/r^5)$. These bounds are summable over the four remaining indices. Thus all differences converge by dominated convergence. The replacement sum is the second sum of (5) with factors $1-2/R$ for Dirichlet differences. Those factors cost $o(1)$. We conclude on every grid that
$$
\mathcal L''(0)/R^4=C_A\left(\frac{1}{24\pi^2}\log R+c_4+o(1)\right).
\tag{8}
$$

## 6. Combining the terms

There are four half magnetic determinants and one subtracted vertex determinant. Equations (4), (6), and (8) therefore give
$$
R^{-4}\Gamma_R''(0)
=C_A\left(\frac{1}{24\pi^2}-\frac{4}{8\pi^2}\right)\log R
    +c_G+o(1)
=-\sigma\log R+c_G+o(1).
$$
The [remaining estimate](shift_laplace.md) justifies using this result under the actual interacting Haar integral and comparing consecutive integrations.

### Reproduction

```sh
VECLIB_MAXIMUM_THREADS=1 uv run python -B ym/experiments/shifted_logarithm.py
```

The [calculation](../../../ym/data/shifted-logarithm.txt) uses unit quaternions, $C_A=8$, $b_\pi=3$. For $R=2,3,4$ the code independently differentiates the literal group products in an axial tree, using three symmetric finite differences of the half log determinant. It compares with the mode formula (4), and also checks (7) against the unsubtracted trace terms through side 8. For larger $R$ only the mode sum is used. The numerical slopes are checks of sign, normalization and approach to the limit. The limit in (2) follows from convergence of the three remainders.
