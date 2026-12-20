# Can a lower band hide from the plaquette calculation?

16 December 2026 · [Finite-volume coefficient](plaquette-motion.md) · [Vacuum curvature](hamiltonian.md) · [Wilson time limit](wilson-time-limit.md)

**Paper argument for review.** For the same SU(2) Hamiltonian at fixed spatial spacing, the following derivation gives a remainder independent of the side $N\ge5$ of the periodic cubic spatial lattice,

$$
\boxed{\displaystyle
\frac{\Delta_{\rm phys}(N,b)}{\kappa}
=3-\frac{71}{420}b^2+O(|b|^4),\qquad b\to0.} \tag{1}
$$

There are constants $C<\infty$ and $b_0>0$ independent of $N$ in (1). We give no numerical value for them. The explicit interval for the coarser [curvature bound](hamiltonian.md) does not serve as a numerical error estimate for this expansion.

A fixed-volume perturbation calculation alone leaves two questions. Could the number of unmeasured soft modes grow with volume? Could errors in many local trial vectors add coherently? The first two sections bound the dimension of the low band. The next two construct a uniformly controlled map into that band. This approach uses no volume-independent Taylor radius for the vacuum vector itself.

## 1. Follow the gradient of a gauge-invariant function

Set $\ell=\log\Psi_b$, $d\rho=e^{2\ell}dU$, $A=-\Delta-2\nabla\ell\cdot\nabla$ and $A_0=-\Delta$. We work in $L^2(\rho)$ with
$Q(f)=\langle f,Af\rangle_\rho=\int|\nabla f|^2d\rho$.
The [curvature estimate, §§1–3](hamiltonian.md) gives, uniformly at sufficiently small $|b|$,

$$
\max_e\|\nabla_e\ell\|_\infty+\|\nabla^2\ell\|_{\infty,\mathrm{op}}=O(|b|),
\qquad \operatorname{Var}_\rho f\le C Q(f). \tag{2}
$$

The Poincaré estimate here holds on the entire product, including noninvariant functions. Conditional on the exterior of any block of at most $m$ links, its density relative to product Haar is $1+O_m(|b|)$ uniformly in the exterior. Indeed the oscillation of $2\ell$ on this block is at most $4\pi m\max_e\|\nabla_e\ell\|_\infty$.

For smooth invariant $f$ let $h_e$ be the three components $X_{e,a}f$ in the unit left-invariant frame of link $e$. On a bi-invariant product we have the pointwise identity

$$
\sum_e|\nabla h_e|^2=\|\nabla^2 f\|^2+\tfrac12|\nabla f|^2 .
$$

The raw second derivatives split orthogonally into the symmetric covariant Hessian and half the commutator. On each SU(2) link the three generator brackets give the third unit generator up to sign, so the sum of squared skew entries is $|\nabla_e f|^2/2$. Integrating the Bochner formula therefore yields

$$
\|Af\|_\rho^2\ge\sum_e\|\nabla h_e\|_\rho^2-O(|b|)Q(f). \tag{3}
$$

For each link $e$, take $S_e$ to consist of every link incident to a vertex within graph distance four of either endpoint of $e$. Block sizes and overlaps are bounded independently of $N$. With exterior links fixed, decompose in Haar matrix coefficients on $S_e$. Any term surviving differentiation on $e$ carries nontrivial spin on that link. Before differentiation the support obeys Gauss law at every interior vertex. Differentiation preserves the representation labels. Starting from the occupied link one must complete a cycle or continue to the boundary. Reaching the boundary needs at least five occupied links, while a four-link cycle can only be an elementary plaquette.

Thus the local electric energies carried by $h_e$ are at least three. At exactly three every spin is $1/2$ on a plaquette through $e$. At all four vertices the intertwiner before differentiation is unique. The next possible energy is at least $15/4$. The same facts follow first for finite spin sums and then by smooth approximation. With $\phi_p=2P_p$ and $dU_S$ probability Haar on a block, the local low part and its remainder are

$$
c_{e,p}=\int f\phi_p\,dU_{S_e},\qquad
h_e=\sum_{p\ni e}c_{e,p}\nabla_e\phi_p+r_e. \tag{4}
$$

Here $\nabla_e\phi_p$ denotes the three frame components. The coefficients depend only on the exterior of $S_e$. The four low vectors are Haar orthogonal with squared norms $3/4$. Indeed the local projection commutes with the derivative, and integrating the link Laplacian by parts gives
$(3/4)c_{e,p}=\int h_e\cdot\nabla_e\phi_p\,dU_{S_e}$.

Haar spectral separation on the block gives a lower bound of $3\|h_e\|^2+(3/4)\|r_e\|^2$ for the integrated block gradient. Change both sides to conditional $\rho$ using (2), and retain the exterior gradient without alteration. For small enough $|b|$, summing (3) gives

$$
\|Af\|_\rho^2\ge(3-C|b|)Q(f)+\tfrac12\sum_e\|r_e\|_\rho^2
                         +\sum_e\|\nabla_{S_e^c}h_e\|_\rho^2 . \tag{5}
$$

## 2. One scalar condition per plaquette suffices

The coefficients in (4) are functions of many links. Counting them as four independent numbers per plaquette would lose the band dimension. Put $D_p=\bigcup_{e\in p}S_e$. Impose just the following linear condition for each $p$,

$$
m_p(f):=\int d\rho(U)\int f\,\phi_p\,dU_{D_p}=0. \tag{6}
$$

The inner integral replaces the entire block by Haar and holds the exterior fixed. For every $e\in p$ the same functional is the $\rho$ expectation of the Haar block average of $c_{e,p}$ over $D_p$, by Fubini. Hence (2) and (6) imply
$|\mathbb E_\rho c_{e,p}|\le C|b|\|c_{e,p}\|_\rho$.
For sufficiently small $|b|$ the squared mean is absorbed, and Poincaré on the full product gives

$$
\|c_{e,p}\|_\rho^2\le C\|\nabla c_{e,p}\|_\rho^2
\le C'\|\nabla_{S_e^c}h_e\|_\rho^2 .
$$

The last step differentiates the gradient formula after (4) only in exterior links, followed by Haar Cauchy–Schwarz and (2). All block sizes are fixed. By (4), $Q(f)$ is consequently bounded by a volume-independent multiple of the two remainder sums in (5). For some $\delta>0$ independent of size,

$$
\|Af\|_\rho^2\ge(3+2\delta)Q(f)
\quad\text{if all }m_p(f)=0
$$

after reducing $b_0$ if necessary. Let $M=3N^3$ be the number of faces. If more than $M$ physical excited eigenvectors had eigenvalues at most $3+\delta$, a nonzero combination would satisfy all $M$ conditions. Its ratio $\|Af\|^2/Q(f)$ would be at most $3+\delta$, a contradiction. This proves an upper dimension bound without any hypothesis about the multiplicity of the interacting first excitation.

## 3. Approximate the drift locally, with uniform errors

For $j=1,2,3$ define centered functions by
$$
U_1=W/3,\quad
A_0 U_2=|\nabla U_1|^2-\mathbb E_0|\nabla U_1|^2,\quad
A_0 U_3=2\nabla U_1\cdot\nabla U_2-\mathbb E_0[2\nabla U_1\cdot\nabla U_2],
$$
where $\mathbb E_0$ denotes product Haar. Each $U_j$ is a sum of translates of bounded finite-range polynomials. A gradient contraction joins only overlapping supports. The Haar inverse on a centered local polynomial preserves its support, by diagonalizing the finitely many link representations in that polynomial. All bounds below concern derivatives, so the extensive constants do not enter.

Write $v_j=\ell-\sum_{i=1}^j b^i U_i$, $v_0=\ell$. We claim
$$
\max_e\|\nabla_e v_j\|_\infty+\|\nabla^2v_j\|_{\infty,\mathrm{op}}
\le C_j |b|^{j+1}. \tag{7}
$$

For a left-invariant unit $X$, differentiate the equations above and use the exact vacuum equation as in the [curvature estimate](hamiltonian.md). The product rule for a Killing field gives, for $1\le j\le3$,

$$
A(Xv_j)=2\sum_{i=1}^j b^i\langle\nabla v_{j-i},\nabla XU_i\rangle .
$$

For each $U_i$, $\|\nabla XU_i\|_\infty$ is bounded independently of size, and
$|\nabla^2(XU_i)(Y,Z)|\le C_i\max_e |Z_e|$ for unit $Y$. To see this, bound each term's ordered derivatives by a constant times the product of the sums of component lengths on its support. Use bounded support size for $Z$ and Cauchy–Schwarz with bounded overlap for $X,Y$. Symmetrizing the last two derivatives gives the Hessian. Thus the gradient of the right side is $O(|b|^{j+1})$ by induction from (2). The maximum-principle estimate (3) of the curvature note bounds $\|\nabla Xv_j\|_\infty$ by the same order. Geodesic left-invariant extensions and the one-link bracket identity then give (7).

## 4. Correct all plaquette directions simultaneously

Let $A_i f=-2\nabla U_i\cdot\nabla f$ for $i=1,2,3$ and $\Pi$ the full Haar projection onto the physical first band. Regard $F_0$ as the matrix of columns $\phi_p$. Define the successive corrections with no Haar component in this band,

$$
\begin{aligned}
(A_0-3)F_1&=-A_1F_0,\\
(A_0-3)F_2&=-A_1F_1-A_2F_0+F_0D,\\
(A_0-3)F_3&=-A_1F_2-A_2F_1-A_3F_0+F_1D .
\end{aligned} \tag{8}
$$

Here $F_0D=\Pi(A_1F_1+A_2F_0)$. The first and third right sides have zero first-band projection. For the first use the three-face parity test. For the third, projection would require five elementary face factors, counted with multiplicity, whose boundaries cancel modulo two. Inverses, link derivatives and contractions preserve link-center parities. Constant subtractions have the zero parity of the terms they replace. To rule out such a five-face product, project the closed mod-two chain onto each coordinate two-torus. Only faces parallel to that torus survive as two-cells. The image is closed, hence empty or the whole torus. Since $5<N^2$ it is empty, so the number of faces in every orientation must be even. This is impossible for five. Terms from $F_1D$ also have zero projection because $\Pi F_1=0$.

At any fixed $N$, multiplication by the vacuum conjugates $A$ into $H/\kappa-E_0/\kappa$. Its Taylor coefficients on smooth functions through order three agree with the construction above, by (7). Multiplying the order-two trial equation by the vacuum and projecting onto the Haar band therefore gives the [same second-order matrix](plaquette-motion.md) as ordinary degenerate perturbation theory,

$$
D=\tfrac7{60}I-\tfrac1{84}(12I+\mathrm{Adj}),\qquad
d_{\min}=-71/420 .
$$

Indeed the perpendicular first-order correction is uniquely determined there. Any freedom in its band component has zero effect because the first-order band matrix vanishes and the leading eigenvalue is scalar. This identifies the matrix in the original $\phi_p$ basis. Its norm is uniformly bounded by the adjacency degree.

The inverses in (8) on the complement of the band preserve finite representation supports. Thus each column of $F=F_0+bF_1+b^2F_2+b^3F_3$ is local, with bounds and overlap independent of size. Work now in $L^2(\rho)$. Center its columns under $\rho$ and call the resulting map $S$. We have

$$
\boxed{\|AS-S(3I+b^2D)\|_{\ell^2\to L^2(\rho)}\le C |b|^4 .} \tag{9}
$$

For detail, first use the uncentered $F$. All unmatched polynomial terms are of order at least four and have bounded overlap. The remaining term on coefficients $d$ is $-2\nabla v_3\cdot\nabla(Fd)$. The pointwise gradient norm of $Fd$ is at most $C\|d\|_2$ by finite overlap. Differentiating the remainder gives one term bounded by the Hessian operator norm in (7). The other uses $\nabla^2(Fd)\nabla v_3$, bounded by $C\|d\|_2\max_e|\nabla_e v_3|$ by the same support argument. Hence the gradient of the residual is bounded by $C|b|^4\|d\|_2$. Centering the residual gives exactly the left side of (9) applied to $d$, because $A$ kills constants and has zero $\rho$ mean. Now apply the full product Poincaré inequality in (2). The centering is important for excluding a sum of extensive constants.

## 5. Control the inverse cost and the spectral edge

The Dirichlet Gram matrix is local and
$$
\|\nabla(Sd)\|_\rho^2=(3+O(|b|))\|d\|_2^2
$$
uniformly. At zero this is Haar orthogonality. For small $b$, only overlapping columns have gradient cross terms. Each such entry changes by $O(|b|)$ by (2), with bounded row degree. Poincaré gives $\|S\|\le C$ and then (9) gives $\|AS\|\le C'$. Cauchy–Schwarz in $\langle Sd,ASd\rangle$ proves $\|Sd\|\ge c\|d\|_2$ with $c>0$ uniform.

Let $P$ project in the centered physical space onto eigenvalues at most $3+\delta$. On its complement $A-3\ge\delta$. Projecting (9) and absorbing $b^2\|D\|\|(1-P)S\|$ gives $\|(1-P)S\|\le C|b|^4$. Thus $PS$ is bounded below. By §2 its range equals the entire low band, of dimension exactly $M$. The inverse is uniformly bounded.

Conjugating $A$ on this range by $PS$ gives $3I+b^2D$ plus a matrix of norm $O(|b|^4)$. Each eigenvalue must be within that error of the spectrum of the unperturbed symmetric matrix, by its resolvent norm. This yields the lower edge estimate. For the upper estimate apply (9) to the normalized constant coefficient vector and use the bounded-below trial map in the original self-adjoint space. Together these prove (1).

In a [subsequential infinite-volume vacuum](wilson-time-limit.md) the lower bound passes to the limit. For the upper bound take normalized coefficients constant on all plaquettes of a finite spatial cube and zero outside. The adjacency defect from the boundary has norm tending to zero as that cube grows. The corrected trial for each fixed cube has bounded support. Equation (9) and the uniform lower norm give a Rayleigh upper bound $3+b^2 d_{\min}+O(|b|^4)+o_{\rm cube}(1)$ before taking the volume limit. Jensen's lower bound on its normalized time correlation passes this upper bound on the gap to the limiting vacuum. Then grow the cube. All these statements retain fixed spatial spacing.

For this last passage the uncentered local columns in (8) stabilize once the torus contains their supports with no wraparound. Their means converge in the chosen subsequence. The Wilson time-limit convention is $\kappa=2$, $b=c/2\ge0$. For other positive $\kappa$ use a time rescaling. Negative $b$ can be treated directly by the Hamiltonian word construction without a claim about a negative-coupling Wilson measure.

The estimate controls an interacting band and the modes outside it for small magnetic coefficient. It gives no radius extending to weak bare coupling, and no spectral approximation uniform in the spatial continuum limit.
