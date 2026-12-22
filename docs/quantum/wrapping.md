# Isolating the thermal defect with two separated slabs

[Two-box criterion](thermal.md) · [Wilson transfer](wilson_slabs.md) · [Deterministic checks](../../quantum/experiments/wrapping.py)

**Paper derivation for review.** On a finite four-dimensional $SU(2)$ Wilson torus, the thermal defect can be bounded using a connected response on **one** torus. Keep every temporal coupling at its full value $\beta>0$. Vary spatial couplings in two opposite slabs together. The starting error can be bounded uniformly in the surrounding fields, even when $\beta$ grows. The remaining estimate concerns correlations across a positive physical separation. We do not have that estimate at isotropic weak coupling.

Use the half trace $P$ and weight $\exp(\beta\sum P)$ with probability Haar measure. Put $t=2b$, $N=3t$, $m=3N^3$ and $1\le w<b$. Here $m$ counts both the spatial links and the spatial plaquettes in one slice. Choose two slabs of $w$ transfer steps beginning at times $0,b$ on the $N^3\times t$ torus. Let $W_i$ be the sum of spatial plaquette half traces in slab $i$, counting a half at each endpoint and one in every interior slice. Thus $|W_i|\le mw$. Change the action exponent by
$$
(s-\beta)W_1+(r-\beta)W_2,\qquad 0\le s,r\le\beta .
$$
Write $Z(s,r)$ for this integral, with the geometry fixed throughout. Define
$$
C(s)=\operatorname{Cov}_{s,s}(W_1,W_2),\qquad
\mathcal L=\int_0^\beta\sqrt{C(s)}\,ds .
$$

The following constants bound the initial angular error.
$$
q=\left(\frac{2\beta}{2\beta+3}\right)^w,\qquad
u=\frac{1+q}{(1-q)^3}-1,\qquad
H=\frac{m\,36^3u^4}{1-36u},\qquad
\delta=\arcsin(e^H-1).
$$
Use them when $36u<1$ and $H<\log 2$. With $X=\log Z(\beta,\beta)-t\log\lambda_0$ for the physical top transfer eigenvalue, and $\Psi$ the [thermal defect](thermal.md), we obtain
$$
\boxed{\quad C(s)\ge0,\qquad
 X\le -2\log\cos(\delta+\mathcal L),\qquad
 \Psi\le -4\log\cos(\delta+\mathcal L)\quad} \tag{1}
$$
provided the angle is below $\pi/2$. Thus $\delta+\mathcal L\le 0.0316$ suffices for $X\le10^{-3}$, which already starts the recursion. The smaller threshold $0.0223$ gives $\Psi\le10^{-3}$.

## 1. Why the sign holds on the diagonal

Let $T_s$ be the **gauge-projected** transfer with temporal coefficient $\beta$ and spatial coefficient $s$. In the [Wilson kernel](wilson_slabs.md#transfer-and-the-two-step-bridge) the spatial factors are $\exp[s(V(x)+V(y))/2]$, with $V$ the spatial half-trace sum. Projection averages one argument over spatial gauge transformations. The temporal dot-product kernel is positive by its tensor expansion and commutes with the projection. Thus $T_s$ is positive self-adjoint and has a positive continuous kernel on the full product of spatial link variables. One can equivalently restrict to its invariant subspace.

Put $A=T_\beta^{b-w}$ and $B_s=A^{1/2}T_s^w A^{1/2}$. The split weights at the slab interfaces give exactly
$$
 Z(s,r)=\operatorname{Tr}(A T_s^w A T_r^w)
       =\langle B_s,B_r\rangle_{\rm HS}.
$$
All products here involve Hilbert–Schmidt kernels on a compact space. The $B_s$ are differentiable in Hilbert–Schmidt norm by bounded differentiation under the integrals. For the unit vector $v_s=B_s/\|B_s\|_{\rm HS}$,
$$
 \|v_s'\|^2
 =\frac{\langle B_s',B_s'\rangle}{\|B_s\|^2}
   -\frac{\langle B_s',B_s\rangle^2}{\|B_s\|^4}
 =\left.\partial_s\partial_r\log Z(s,r)\right|_{r=s}
 = C(s).
$$
The distance in angle between the two unit endpoints is at most the length $\mathcal L$. This identity removes the same-slab variance, including its contact terms. It requires the full signed sum over the two distinct slabs.

Section 2 shows that $v_0$ lies within angle $\delta$ of a positive rank-one projector $J$. At the other endpoint $B_\beta=T_\beta^b$. Consequently
$$
\cos(\delta+\mathcal L)
 \le\langle J,v_\beta\rangle
 \le \frac{\lambda_0^b}{\sqrt{Z(\beta,\beta)}}=e^{-X/2}.
$$
The upper bound is the Rayleigh inequality on the unit vector defining $J$. This proves (1) since $\Psi\le2X$ by the positive spectral expansion. All scalar normalizations on each factor $T_s$ cancel in the normalized path.

**Finite alternative.** For any partition $0=s_0<\cdots<s_k=\beta$ let $d=s_{j+1}-s_j$ and compute at $(s_j,s_j)$
$$
 R_j=\frac{\operatorname{Cov}(e^{dW_1},e^{dW_2})}{(\mathbb E e^{dW_1})^2}.
$$
Then $1+R_j=Z(s_j,s_j)Z(s_{j+1},s_{j+1})/Z(s_j,s_{j+1})^2\ge1$. The exact angle between successive unit vectors is $\arctan\sqrt{R_j}$. The sum of these angles can replace $\mathcal L$ in (1), with no quadrature assumption. The exponential readings can be costly to estimate for large steps.

## 2. A uniform estimate when only spatial interactions are switched off

Write $P$ here for the gauge projection. At $s=0$, $T_0^w$ up to a scalar is $P$ times a product of independent $w$-step link convolutions. This follows by commutation and $P^2=P$. The [single-strand calculation](wilson_slabs.md#a-bound-by-changing-one-whole-temporal-strand) gives the normalized kernel on $S^3$
$$
r_w(g)=1+h(g),\qquad
\|h\|_\infty\le\sum_{n\ge1}(n+1)^2 q^n=u,\qquad
\int h=0 .
$$
Indeed the spin $n/2$ multiplier is $(I_{n+1}(\beta)/I_1(\beta))^w\le q^n$. The projected kernel between arbitrary fields $x,y$ is
$$
 K_0(x,y)=\int\prod_{e=(i,j)}
       [1+h(x_e^{-1}g_i y_e g_j^{-1})]\prod_i dg_i .
$$
Expansion by active edges has a useful cancellation. Any active vertex of degree one kills the term by Haar averaging. Each nonempty connected component therefore contains a cycle and has at least four edges on our spatial tori. For $k$ edges the number of connected possibilities is at most $m36^{k-1}$. To see this, choose a first edge with its fixed orientation. Traverse a circuit using both directions of every edge once. Such a circuit exists by traversing the doubled graph. There are at most six choices at each of the $2k-2$ intermediate steps and the final edge is determined by the return to the start. The traversal determines the support.

Thus the sum of absolute weights of possible individual components is at most $H$. Bounding the sum over compatible nonempty families by the exponential series gives
$$
 \sup_{x,y}|K_0(x,y)-1|\le e^H-1=:\eta. \tag{2}
$$
The fourth power in $H$ uses the physical projection. A bound on the auxiliary trace in temporal gauge alone would miss this cancellation.

To pass (2) through an arbitrarily interacting exterior, put $D=K_0-|1\rangle\langle1|$ and $F=A^{1/2}|1\rangle\langle1|A^{1/2}$. Since $A$ has nonnegative kernel,
$$
 \|A^{1/2}D A^{1/2}\|_{\rm HS}^2
   =\operatorname{Tr}(A D A D)
   \le \eta^2\langle 1,A1\rangle^2=\eta^2\|F\|_{\rm HS}^2 .
$$
This uses positivity of the kernel of $A$ only. No pointwise sign of its square root is needed. The distance from $F$ to the ray through $B_0$ is at most $\eta\|F\|$. Both have positive pairing, giving $\angle(v_0,J)\le\arcsin\eta$ for $J=F/\|F\|$.

With $w=\lfloor t/4\rfloor$ the endpoint error decays faster than any power of $t$ if $\beta\log t=o(t)$. In fact $-\log q\ge 3w/(2\beta+3)$ and $m=81t^3$. For example at $t=256$, $\beta=\log t$, one obtains $\delta<4\cdot10^{-11}$. This example tests the endpoint alone. Every intermediate slab in the integral still has the full temporal coupling.

## 3. What scale of response would suffice?

For $w=\lfloor t/4\rfloor$, define the signed pair average $c(s)=C(s)/(mw)^2$. It averages the connected spatial plaquette correlations with the endpoint weights above. The two supports are at least $t/4$ time steps apart. For illustration, the following **unproved** estimate would suffice whenever $\delta\le0.002$,
$$
 c(s)\le \frac{10^{-6}}{t^8(1+\beta-s)^4}
       \qquad(0\le s\le\beta). \tag{3}
$$
Indeed $mw\le(81/4)t^4$, so $\mathcal L\le0.02025$. Equation (3) displays the four-volume factors and a possible integrable envelope. Only the integral of the square root is required. With $at$ fixed, $t^{-8}$ is the square of a four-dimensional volume element up to fixed physical factors. No assertion about a plaquette scaling dimension is implicit here.

The reduction leaves an inhomogeneous Wilson problem. Homogeneous infinite-volume susceptibility estimates do not automatically apply to these slabs. Bounding $C(s)$ by the variance of a single slab reintroduces the contact contributions. Bounding each pair in absolute value could discard cancellations in the sum.

## 4. A sign trap in a doubled-replica interpolation

For a real symmetric positive transfer matrix $K$ with positive entries, set $D=K\otimes K$. Let $Q$ swap the two factors, and form the **entrywise** interpolation $S_z=D^{1-z}(DQ)^z$. With $A=D^{b-1}$, the integral $F(z,r)=\operatorname{Tr}(A S_z A S_r)$ has $F(0,0)=F(1,1)=(\operatorname{Tr}K^{2b})^2$ and $F(0,1)=\operatorname{Tr}K^{4b}$. The mixed derivative of its log integrates over the unit square to $2\Psi$ for this model.

Even a ferromagnetic two-state chain can have a **negative** mixed derivative away from the diagonal. Take
$$
 K=\begin{pmatrix}1&1/32\\1/32&1\end{pmatrix},\qquad b=13 .
$$
At $(z,r)=(1/10,9/10)$ the derivative divided by $(10\log2)^2$ is between $-0.021$ and $-0.020$. At $(1/10,1/10)$ it is between $0.091$ and $0.093$. The [script](../../quantum/experiments/wrapping.py) uses rational arithmetic after dividing out the two score factors. Thus general transfer positivity does not license a pointwise off-diagonal sign. The diagonal length and the finite angles in §1 need no such claim.

## 5. A second test using only the homogeneous torus

There is a different price for avoiding the intermediate slab actions. It involves conditional covariances on the original torus. Denote the joint density of the two opposite spatial slices by
$$
 p(x,y)=\frac{T_\beta^b(x,y)^2}{Z(\beta,\beta)}
$$
with respect to product Haar. Its square root is a kernel of Hilbert–Schmidt norm one. The fourth powers of its singular values sum to $e^{-\Psi}$. For the marginal densities $p_X,p_Y$ and the mutual information $I=\int p\log[p/(p_Xp_Y)]$ the top singular value satisfies
$$
 \sigma_1\ge\int\sqrt{p\,p_Xp_Y}
 =\mathbb E_p\sqrt{p_Xp_Y/p}\ge e^{-I/2}
$$
by Jensen. Keeping just that singular value gives $\Psi\le 2I$ and $X\le I$.

Independently diffuse each endpoint by the product unit-three-sphere heat kernel, with generators $\Delta_x,\Delta_y$ and times $u,v$. Let $p_{u,v}$ be the resulting density and $I(u,v)$ its mutual information. Put
$$
 D(u,v)=\mathbb E_{p_{u,v}}\|\nabla_y\nabla_x\log p_{u,v}\|_{\rm HS}^2 .
$$
For $0<h<U$ with $U\ge1$ we have
$$
 \boxed{\quad X\le I(0,0)\le
 36m\beta h+2\int_h^U\!\int_h^U D(u,v)\,du\,dv+
 1.2\cdot10^8 m e^{-24U}.\quad} \tag{4}
$$
In particular one can discard both extremes of the diffusion interval at a prescribed error, with the upper limit growing only logarithmically in $m$. The central integral on the entire quadrant, with factor two, equals $I(0,0)$.

**Derivation.** All densities here are positive and smooth on a finite product of spheres. Differentiate entropy and integrate by parts in $x$ to get
$$
 \partial_u I=-\int p_{u,v}|\nabla_x\log p_{u,v}|^2+
              \int (p_{u,v})_X|\nabla_x\log(p_{u,v})_X|^2 .
$$
For $f=p_{u,v}$ and $g=\nabla_x f$ both solve the heat equation in $y$. Integration by parts gives
$\partial_v\int |g|^2/f=-2\int f|\nabla_y(g/f)|^2$.
The marginal term is independent of $v$, giving $\partial_u\partial_v I=2D$. Integrate over $[h,U]^2$ and discard $-I(U,U)$ in the rearrangement.

To bound the cost below $h$, the marginal score is the conditional mean of the joint score, so $-\partial_u I$ is nonnegative and at most the $x$ Fisher information. This information is bounded by the original full lattice score on the $x$ slice. Indeed, realize the heat diffusion by independent left multiplications of the raw links. At fixed multipliers, differentiating the path density in the observed links differentiates the original density through an isometry. Marginalizing averages these scores conditionally, so Jensen applies. For each raw link the integrated squared score is the expectation of the negative Laplacian of the log density by integration by parts. Each of six incident half traces is a degree-one harmonic in this link, with Laplacian $-3$ times itself. The resulting upper bound is $18m\beta$ for either slice.

The same representation identifies each $3\times3$ link block in $D$. Given the observed endpoints, average over the full lattice and heat multipliers under their conditional law. For the two selected links use the gradients of the sums of their incident plaquette exponents, transported to the observed tangent spaces by the multipliers. The block is exactly their conditional cross covariance, since the two links have no common plaquette for $b\ge2$. The square comes **after** conditioning and subtracting the product of means.

For the upper tail, $I(U,v)$ is at most the expected relative entropy of the diffused $x$ channel given the raw gauge orbit, relative to Haar. Indeed $p$ is invariant under gauge transformations of $x$ alone. The conditional density at fixed raw orbit is the product heat kernel averaged over that orbit. Convexity of relative entropy bounds the conditional entropy relative to Haar given the observed $y$ by the orbit bound. Subtracting the marginal relative entropy only decreases it. Jensen bounds each orbit entropy by the log squared $L^2$ norm of its density. Heat convolution and gauge averaging express this squared norm as the **projected heat kernel at time $2U$ on the diagonal**.

In the estimate of §2 the one-link bound for this kernel is
$$
 u_*=\sum_{n\ge1}(n+1)^2e^{-2n(n+2)U}\le 5e^{-6U}
$$
using the degree-$n$ spherical harmonics on $S^3$, with eigenvalue $-n(n+2)$ and multiplicity $(n+1)^2$. Equivalently these are restrictions of harmonic homogeneous polynomials in four variables, with eigenvalue from the radial Laplacian and dimension $\binom{n+3}3-\binom{n+1}3$. The spectral projection kernel is bounded by its constant diagonal by Cauchy–Schwarz. The preceding inequality follows by replacing $n(n+2)$ by $3n$ and summing. Therefore $I(U,v)$ and $I(u,U)$ are each at most
$m36^3u_*^4/(1-36u_*)\le6\cdot10^7 m e^{-24U}$.
This proves (4). It uses the gauge-invariant trace throughout.

### A scaling check with a massive free field

For an independent check use the real scalar field with action $\frac12\sum_x[(\mu/t)^2\phi_x^2+\sum_i(\phi_{x+e_i}-\phi_x)^2]$ on the same torus, $\mu>0$. Each real orthogonal spatial mode has
$$
 \omega_k=2\operatorname{arsinh}\!\left(\tfrac12\sqrt{(\mu/t)^2+4\sum_{j=1}^3\sin^2(\pi k_j/N)}\right).
$$
Its periodic covariance at separation $l$ is proportional to $e^{-\omega_k l}+e^{-\omega_k(t-l)}$, by solving the two-term difference equation away from zero. The opposite slices therefore have correlation $\rho_k=\operatorname{sech}(t\omega_k/2)$. The eigenvalues of the time quadratic form are $2\cosh\omega_k-2\cos(2\pi l/t)$. Their product is $e^{t\omega_k}(1-e^{-t\omega_k})^2$ by the factorization of $z^t-1$. The mutual information and thermal defect agree exactly,
$$
 I=\sum_k -\tfrac12\log(1-\rho_k^2)
 =\sum_k\log\frac{1+e^{-t\omega_k}}{1-e^{-t\omega_k}}=\Psi .
$$
For one mode of variance $a$ the ordinary Euclidean heat flows give
$D(u,v)=a^2\rho_k^2/[(a+2u)(a+2v)-a^2\rho_k^2]^2$.
Double integration with factor two gives the stated information. This check uses Euclidean diffusion only in the scalar model.

For $\mu\le t$ put $\alpha=2\operatorname{arsinh}(\sqrt{13}/2)/\sqrt{13}$, $c=\alpha/\sqrt2$, $d=4\alpha/(3\sqrt6)$. On centered spatial frequencies, concavity of $\operatorname{arsinh}$ and $\sin(\pi|k_j|/N)\ge2|k_j|/N$ give $t\omega_k\ge c\mu+d\sum_j|k_j|$. Expanding the log and summing geometric series over $\mathbb Z^3$ yields
$$
 2I\le \frac{4e^{-c\mu}}{1-e^{-2c\mu}}\coth^3(d/2)<10^{-3}
 \qquad(25\le\mu\le t).
$$
Thus the information criterion can stay small through spatial refinement at fixed positive physical mass and duration. The scalar calculation supplies no estimate of the Wilson conditional covariances in (4).
