# How much can the plaquette interaction lower the gap?

16 December 2026 · [Trace and vacuum motion](anomaly.md) · [Earlier band calculation](../ym/bending/plaquette_motion.md) · [Independent uniform argument](../ym/bending/uniform_band.md) · [Scalar Lean results](../../quantum/lean/Gromov/Quantum/Anomaly.lean)

**Paper derivation for review.** On each even periodic cubic spatial lattice of side $N\ge6$ use continuous time and

$$
H/\kappa=T-bW,\qquad
T=-\sum_e\Delta_e,\qquad W=\sum_p P_p,\qquad P_p=\tfrac12\operatorname{Tr}U_p.
$$

Each unoriented face occurs once, the group is $SU(2)$ and the electric Casimir is $j(j+1)$. Write $\lambda$ for the lowest excitation energy divided by $\kappa$ in the full Gauss-invariant space. All constants below are independent of $N$. The estimates pertain to fixed spatial spacing.

| Magnetic coefficient | Conclusion |
|---|---|
| $0\le b<3/16$ | $\lambda\ge3\sqrt{1-16b/3}$ |
| $0\le b\le1/10$ | $\lambda\ge2.322$ |
| $0<b\le1/210$ | $\lambda<3$ and $\left\lvert\lambda-3+71b^2/420\right\rvert\le7220b^4$ |

The electric rotor already has a gap at $b=0$. These bounds quantify the effect of quantum rearrangement. Section 5 gives a second route through the deformation of the vacuum itself. We use the Fourier method of the [three-color calculation](../ym/bending/three.md), with different coefficients, a two-band estimate and an explicit error on the collective shift.

## 1. Gauge invariance gives a local estimate

Orient every edge from the even to the odd sublattice. Let $M=3N^3$ denote both the number of links and the number of faces. Use Peter–Weyl coefficients in the convention

$$
f(U)=\sum_\nu\operatorname{Tr}(A_\nu\pi_\nu(U)),\qquad
\pi_\nu=\bigotimes_e\pi_{n_e/2},\qquad n_e\in\mathbb N_0 .
$$

Write $\ell_\nu=\sum_e n_e$ and $D_\nu=\sum_e n_e(n_e+2)/4$ for the electric energy of a block. Then $D_\nu\ge3\ell_\nu/4$. The norm $\|A\|_1$ is the sum of singular values. Put

$$
\|f\|_{\mathcal F}=\sum_\nu\|A_\nu\|_1,\qquad
N_e(f)=\sum_\nu n_e\|A_\nu\|_1,\qquad
\mathcal N(f)=M^{-1}\sum_e N_e(f).
$$

Deleting labels has norm at most one. For spatially symmetric functions $N_e=\mathcal N$ at every link. A lattice symmetry permutes links and either preserves all orientations or reverses them all. Simultaneous inversion acts by a full transpose and unitary identifications with the dual representations, preserving the nuclear norm.

**The first two electric energies.** In an invariant block a vertex with exactly one nontrivial incident link is impossible. A nonempty support therefore contains a cycle. On this lattice the shortest cycle has four edges and bounds a face. Five edges cannot support a new such graph. The lattice is bipartite, and a square has no diagonal or parallel edge. A vertex of degree two forces matching spins. Thus energy three occurs exactly on the fundamental face loops $\phi_p=2P_p$, with unique invariant contractions at each vertex. Every other nonconstant physical block has energy at least $9/2$. Let $\Pi$ delete the Haar constant. On the centered physical space let $P$ keep the first band and $Q=I-P$.

**Product estimate.** For gauge-invariant functions define $\Gamma(f,h)=\nabla f\cdot\nabla h$, extended bilinearly. We claim

$$
\|\Gamma(f,h)\|_{\mathcal F}\le\frac38\sum_e N_e(f)N_e(h). \tag{8}
$$

To prove it, first take a single pair of Fourier blocks and use singular value decompositions. The even vertex group acts on the left and the odd vertex group on the right. Gauge invariance therefore puts each of the two unit singular vectors for a nonzero singular value in its respective invariant subspace. At any one link its reduced density matrix is scalar by Schur's lemma. It is the identity divided by the link dimension.

Tensor two rank-one coefficients. On a shared link of input spins $j,k$, the product rule $2\Gamma(f,h)=(Tf)h+f(Th)-T(fh)$ gives the multiplier

$$
\gamma_J=\tfrac12\big(j(j+1)+k(k+1)-J(J+1)\big)
$$

on output spin $J$ for that link's contribution. Each link tensor product is multiplicity free. With left and right unit product vectors $v,w$, projecting onto all output labels $\sigma$ gives a nuclear norm $\|P_\sigma v\|\|P_\sigma w\|$, bounded by half the sum of their squares. Summing with weights $|\gamma_J|$ uses only each vector's marginal on that link. The two input factors are independent in this tensor product. For either vector the output marginal is $(2J+1)/((2j+1)(2k+1))$. No independence between different links is used.

The resulting average is the normalized trace of the absolute angular momentum contraction. Realize spins $j=n/2$, $k=m/2$ on symmetric powers of spinors. The contraction is the restriction of a sum of $nm$ pair contractions to the two symmetric spaces. In its eigenbasis bound each absolute diagonal entry by the sum of the diagonal entries of the absolute pair operators. The normalized symmetric-space projector has spinor marginal $I/2$ in either factor, so each pair sees $I/4$. Its multipliers are $3/4,-1/4$ with weights $1/4,3/4$, giving $3/8$. Thus the bound is $3nm/8$. Summing over singular values, labels and links proves (8) for finite sums. Absolute convergence gives the extension.

For a face, $\phi_p$ contracts two unnormalized singlets of norm $\sqrt2$ on each side, so its coefficient has norm four. Hence $\|P_p\|_{\mathcal F}=2$. As the labels of distinct faces differ,

$$
\mathcal N(T^{-1}W)=8/3,\qquad
\mathcal N(T^{-1}\Pi\Gamma(f,h))\le\tfrac12\mathcal N(f)\mathcal N(h) \tag{9}
$$

when $f$ is spatially symmetric. The second estimate follows from (8) and $\ell_\nu/D_\nu\le4/3$. Inverses of $T$ are always taken on Haar-centered functions.

## 2. Construct the logarithm of the vacuum

Write $u=\log\psi_b$ modulo an additive constant. The eigenvalue equation with the constant removed becomes

$$
u=b T^{-1}W+T^{-1}\Pi\Gamma(u,u),\qquad
\alpha=\tfrac83 b,\qquad U=1-\sqrt{1-16b/3}=\alpha+\tfrac12U^2 . \tag{10}
$$

For $0\le b<3/16$ the right side is a contraction with constant at most $U<1$ on the closed ball of radius $U$ in $\mathcal N$ on symmetric invariant functions modulo constants. At any fixed finite $M$ this is a complete weighted sum of matrix spaces. Equivalently, recursively expand in $b$ starting at order one. Each coefficient of $\mathcal N$ in the sense $\mathcal N(u_k)$ is bounded by the corresponding nonnegative coefficient of $U(b)$. Consequently

$$
N_e(u)\le U,\qquad N_e(u-bT^{-1}W)\le U-\alpha=U^2/2.
$$

For regularity, at fixed $M$ the convergent norm controls first derivatives and the Fourier norm after centering. Equation (8) shows that $Tu$ has absolutely summable coefficients. Second derivatives converge since a link generator has operator norm at most $n_e/2$ and $D_\nu$ controls every product $n_e n_{e'}/4$. The positive function $e^u$ is therefore a classical eigenfunction. Elliptic regularity makes it smooth, and positivity on the compact connected product identifies the normalized ground state uniquely. Neither term of the extensive vacuum energy entered the bounds.

## 3. Control every physical direction

After dividing any excited eigenfunction by $\psi_b$, subtract its Haar mean and call the result $f$. Ground state conjugation gives $\Pi(T-2\Gamma(u,\cdot))f=E f$, where $E$ is its dimensionless excitation energy. Set $y=Tf\ne0$. Then

$$
y=E T^{-1}y+B(b)y,\qquad B(b)y=2\Pi\Gamma(u,T^{-1}y). \tag{11}
$$

All these smooth functions have finite Fourier norm at fixed $M$ by rapid Fourier decay. By (8) the induced operator norm on centered invariant coefficients satisfies

$$
\|B(b)\|\le2\cdot\tfrac38 U\cdot\tfrac43=U,\qquad
\|B(b)-bB_1\|\le U-\alpha .
$$

In fact $\|B_k\|\le[b^k]U(b)$ coefficient by coefficient. Thus $1\le E/3+U$, giving the first bound of the table.

**Cancellation.** Multiply the link in coordinate direction $i$ starting at $x$ by the central sign $(-1)^{\sum_{j<i} x_j}$, independently of the link's assigned orientation. This is periodic for even $N$ and flips every face. Its pullback $J$ commutes with $T,\Pi,P,Q$ and preserves the gradient contraction. Since $J W=-W$, $J B(b)J=B(-b)$, and $J$ acts as $-I$ on the first band. In particular $P B_1 P=0$.

Let $A=\|Py\|_{\mathcal F}$, $C=\|Qy\|_{\mathcal F}$, $p=\|PBy\|_{\mathcal F}$ and $q=\|QBy\|_{\mathcal F}$. The projections partition the coefficient norm exactly. Equation (11) gives

$$
(1-E/3)A\le p,\quad (1-2E/9)C\le q,\quad
p+q\le U(A+C),\quad p\le(U-\alpha)A+UC.
$$

Compare the bounds on $p+tq=t(p+q)+(1-t)p$ for $0<t\le1$. As $A+C>0$, we obtain

$$
x\le1-U+(1-t)\alpha,\quad U\le t(1-2x/3)
\quad\Longrightarrow\quad E\ge3x . \tag{12}
$$

Taking $t=3U$ when $0<U\le1/3$ gives $E\ge3(1-7U^2/2)$. In particular the loss in this estimate is quadratic at zero. For $b\le1/10$ we have $U\le0.317$. Using $U-\alpha=U^2/2$, choose $t=0.656$, $x=0.774$ in (12), giving $E\ge2.322$.

The optimized bound for $b>0$ uses $r=1-U$ and

$$
x_*=\tfrac12\left(r+\alpha+\tfrac32-
\sqrt{(r+\alpha-\tfrac32)^2+6\alpha U}\right),\qquad
t_*=U/(1-2x_*/3).
$$

Indeed the quadratic $(r+\alpha-x)(1-2x/3)-\alpha U$ is positive at $r$ and negative at $3r/2$. Its smaller root gives an admissible weight and saturates both constraints. At $b=0.1$ this gives $E\ge2.32493$ after rounding down.

## 4. Certify the sign of the collective shift

There is a way to control the error on the [known second-order coefficient](../ym/bending/plaquette_motion.md) using just the Fourier norm above. Restrict temporarily to $0\le z\le3$ and $0\le b\le1/210$. In the high band $\|(I_Q-zT_Q^{-1})^{-1}\|\le3$ and $U<1/3$. Eliminate $Qy$ in (11). The remaining finite matrix is

$$
\begin{aligned}
(1-z/3) Py &= Z(b,z)Py,\\
Z(b,z)&=PBP+PBQ(I_Q-z T_Q^{-1}-QBQ)^{-1}QBP .
\end{aligned} \tag{13}
$$

The high equation is invertible, so $Py$ must be nonzero. Conversely a nonzero solution gives $y$ in the Fourier space by back substitution. Then $f=T^{-1}y$ has two derivatives as in section 2, and subtracting the $\rho_b$ mean restores the full weighted eigenvalue equation. For $z>0$ this is a physical excitation.

**A uniform majorant.** Conjugating by $J$ gives $Z(-b,z)=Z(b,z)$ because both ends lie in the odd band. Expanding the inverse as a geometric series yields the coefficient bounds

$$
\|Z_k(z)\|\le[b^k]h(b),\qquad h(b)=U-\alpha+\frac{U^2}{1/3-U}.
$$

Here $\|\,\cdot\,\|$ on the first band is the ordinary column-sum norm since all $\phi_p$ have the same Fourier norm and occupy disjoint labels. The coefficients of $h$ are nonnegative. They give $h_2=224/9$ and $h_4=183808/81$. At $s=1/16$, $U(s)=1-\sqrt{2/3}<0.184$ and $h(s)<1/4$. Thus

$$
\|Z(b,z)-b^2 Z_2(z)\|\le R(b):=
\tfrac{183808}{81}b^4+2^{22}b^6\le2400 b^4 . \tag{14}
$$

Indeed the tail starts at order six and is bounded by $(b/s)^6 h(s)$. Only the term with two $B_1$ factors in $Z_2$ depends on $z$. The free high resolvent identity gives

$$
\|Z_2(z)-Z_2(3)\|\le(8/3)^2\cdot 3^2\cdot(2/9)(3-z)
=\tfrac{128}{9}(3-z). \tag{15}
$$

**Identify the matrix at three.** Let $D$ be the ordinary second-order perturbation of the first band of $T-bW$ after subtracting the vacuum energy. Then $Z_2(3)=-D/3$. One direct verification is to fix $Py=v$, solve the high equation at $z=3$ and put $g=f-\langle f\rangle_{\rho_b}$. The residual $(T-bW-e_0-3)(\psi_b g)$ equals
$-\psi_b(Zv-\langle Zv\rangle_{\rho_b})$. It starts at order two, and $\psi_0 g_0=v/3$. The perpendicular first-order correction is therefore the one in ordinary perturbation theory. Any first-band first-order freedom drops out because $PWP=0$. Projecting its second-order residual onto $P$ yields $Dv/3=-Z_2(3)v$.

For clarity, the short computation of $D$ uses independent link-center signs. A nonzero term with four face factors requires matching pairs since four distinct faces cannot close. The isolated face contributes $1/12+(1/3-1/5)/4=7/60$ from the vacuum subtraction and the intermediate singlet and adjoint. A disjoint face at energy six cancels against the vacuum contribution. A neighbor shares one edge. The two spins there couple to zero or one with weights $1/4,3/4$ by Haar orthogonality. The resulting energies are $9/2,13/2$. Relative to the disjoint cancellation this contributes

$$
\tfrac1{12}+\tfrac14\left(\frac{1/4}{3-9/2}+\frac{3/4}{3-13/2}\right)=-\tfrac1{84}
$$

both on the diagonal and between the two neighbors. In the off-diagonal entry the $1/12$ comes from propagation through the vacuum. There are twelve neighbors per face. With $A_{\rm adj}$ the adjacency matrix,

$$
D=\tfrac7{60}I-\tfrac{12I+A_{\rm adj}}{84},\qquad
Z_2(3)=\tfrac{11}{1260}I+\tfrac1{252}A_{\rm adj}.
$$

Every entry in the latter matrix is nonnegative. Both its column norm and its eigenvalue on the constant vector are $d=71/1260$.

**The lower and upper estimates meet.** Spatial symmetry makes the constant vector an eigenvector of $Z(b,z)$ for every real $z$ under consideration, with continuous real eigenvalue $j(b,z)$. Indeed the spatial action is transitive on faces and the half-trace is unchanged by orientation reversal. For $0<b\le1/210$ we have

$$
j(b,3)\ge db^2-R(b)>0,\qquad |j(b,0)|\le h(b)<1 .
$$

Thus $1-z/3-j(b,z)$ has a zero $z_0\in(0,3)$. This proves that the true gap $\lambda$ is below three without assuming which branch minimizes it. Write $\delta=3-\lambda\ge\delta_0=3-z_0>0$. Use (13)–(15) first in norm at $\lambda$ and then on the constant vector at $z_0$. With $a_2=128/9$ we obtain

$$
\delta/3\le db^2+a_2 b^2\delta+R(b),\qquad
db^2\le\delta_0/3+a_2 b^2\delta_0+R(b)
\le\delta/3+a_2 b^2\delta+R(b).
$$

Since $1/3-a_2 b^2>0$, these imply

$$
\boxed{\left|\lambda-3+\tfrac{71}{420}b^2\right|\le7220 b^4,\qquad
0<3-\lambda,\qquad 0<b\le1/210.} \tag{16}
$$

The fourth-order constant comes from $(2400+(71/420)a_2)/(1/3-a_2/210^2)<7220$. The small interval reflects the norm estimates. There is no predicted transition at either numerical endpoint.

## 5. Bound the motion of the vacuum

Return to $0\le b<3/16$. In the [transport equation](anomaly.md#3-derive-a-response-from-the-field-itself), set the Haar constant of $w$ to zero. Then

$$
w=T^{-1}\Pi\big(2\dot u+2\Gamma(u,w)\big),\qquad w(0)=2W/9.
$$

Here $\Pi$ removes any choice of constant in $\dot u$. The solution of the projected equation gives the full equation (5) with the normalized $\dot u$ because both sides have zero $\rho_b$ mean. The coefficient norm of the inverse electric operator on centered invariant functions is bounded by $1/3$ also in $\mathcal N$. By (9), the recursion for $w$ is bounded coefficient by coefficient by

$$
\frac{(2/3)U'}{1-U}=\frac{16/9}{1-16b/3}.
$$

For the order $k$ coefficient $w_k$, every label has $\ell_\nu\le4(k+1)$. Indeed $W$ has degree four, products add at most their degrees, $T^{-1}$ and $\Pi$ preserve the bound and differentiation in $b$ shifts the index by one. Along a unit product geodesic with initial tangent $X$ the second derivative in that block costs at most

$$
\left(\sum_e n_e|X_e|/2\right)^2
\le \frac{\ell_\nu}4 \sum_e n_e |X_e|^2.
$$

All link norms coincide by symmetry. Summation gives $\|\nabla^2 w_k\|_{\infty,\rm op}\le(k+1)\mathcal N(w_k)$. In particular

$$
\|\nabla^2 w_b\|_{\infty,\rm op}\le\frac{16/9}{(1-16b/3)^2},\qquad
\boxed{\lambda\ge3\exp\!\left[-\frac23\left(\frac1{1-16b/3}-1\right)\right].} \tag{17}
$$

For the last inequality, along the flow the derivative of the squared length of a transported tangent $V$ is $2\nabla^2 w_b(V,V)$. Integrate the upper bound and apply (7). This less precise estimate shows how to derive a floor by transporting every permissible deformation, using only vacuum data.

## 6. A local signal survives at fixed spacing

Each link derivative satisfies $\|\nabla_e u\|_\infty\le U/2$ by the generator bound. The link diameter is $2\pi$. Conditional on all other links, the density of a single link relative to Haar is at least $e^{-2\pi U}$ by the oscillation of $2u$. Conditional Haar variance of $P_p$ on one of its links is $1/4$. The variational formula for variance and total variance give $\operatorname{Var}_{\rho_b}P_p\ge e^{-2\pi U}/4$. Since $|\nabla P_p|^2\le1$, the centered unit vector $v=(P_p-\langle P_p\rangle_{\rho_b})\psi_b/\sqrt{\operatorname{Var}_{\rho_b}P_p}$ satisfies

$$
e^{-4\kappa\tau e^{2\pi U}}\le
\langle v,e^{-\tau(H-E_0)}v\rangle\le e^{-\kappa\tau\lambda_{\rm floor}},
$$

by Jensen's inequality and any applicable lower bound above. Both estimates hold for arbitrarily large even boxes. This preserves a nonzero local correlation at fixed time in any corresponding subsequential limit. Existence of a relativistic spatial continuum theory with a finite nonzero mass scale is a separate problem.
