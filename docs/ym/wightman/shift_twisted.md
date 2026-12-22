# Determinant estimates for the sheared torus

[Charts](shift_torus.md) · [Quartic integral](shift_zero.md) · [Thermal result](shift_thermal.md)

Use the notation of the charts, in particular $\Gamma_H$ from [(4)](shift_torus.md#3-volume-and-normal-integration). The scalar Laplacian with phases $\alpha$ around the four generators has eigenvalues $\lambda(p)=\sum_\mu4\sin^2(p_\mu/2)$ at $p\cdot v_j=\alpha_j\bmod 2\pi$. Denote the scalar operator by $\Delta_\alpha$, omit an actual zero eigenvalue with a prime, and set
$$
      c_*=\int_{[-\pi,\pi]^4}\log\lambda(p)\,\frac{d^4p}{(2\pi)^4},
      \qquad \theta=s/L .
$$
Subscripts $L,s$ are added when comparing two lattices. The case $\alpha=0$ is scalar periodic, whereas $\Delta_H$ acts on Lie-algebra-valued functions.

## 1. Scalar determinant and the shape factor

For each spatial momentum $p=(2\pi n+\alpha_{\rm sp})/L$ represented in a Brillouin cube, write
$$
            \cosh w(p)=1+\sum_{j=1}^3(1-\cos p_j).
$$
The temporal product at this momentum is
$$
       2(\cosh Lw(p)-\cos(\alpha_4+s p_1)).
$$
Indeed factor $2(\cosh w-\cos q)=e^w|1-e^{-w+iq}|^2$ and multiply around the $L$ roots. At a zero of the product the primed value is $L^2$, by extracting the vanishing factor. In particular with $\alpha=0$ the shape difference is **exactly**
$$
 \Xi_{L,s}:=\log\frac{\det'\Delta_{L,s,0}}{\det'\Delta_{L,0,0}}
  =\sum_{n\ne0}\log\left(1+
     \frac{1-\cos(2\pi n_1\theta)}{\cosh(Lw(2\pi n/L))-1}\right).
                                                               \tag{1}
$$
This sum uses one centered representative per residue. Define $\Xi(\theta)$ by summing over all nonzero $n\in\mathbb Z^3$ with $Lw$ replaced by $2\pi|n|$. Then uniformly for $|\theta|\le1/2$,
$$
  \Xi_{L,s}=\Xi(\theta)+O(\theta^2/L^2),\quad
  \Xi(\theta)\asymp\theta^2 .
$$
The lower bound uses $(1,0,0)$ and the upper bound uses $1-\cos(2\pi n_1\theta)\le C |n|^2\theta^2$. Both dispersion laws dominate $c|n|$ and their difference in the cube is $O(|n|^3/L^2)$. All resulting errors are exponentially summable.

For each fixed character, uniformly in the shear,
$$
 \log\det'\Delta_\alpha
 =c_* V+2\,{\bf1}_{\alpha=0}\log L+\mathcal B_\theta(\alpha)+O_\alpha(L^{-2}),
                                                               \tag{2}
$$
where
$$
 \begin{split}
 \mathcal B_\theta(\alpha)
   &=-\frac1{\pi^2}\sum_{\ell\in\mathbb Z^3\setminus\{0\}}
           \frac{\cos(\ell\cdot\alpha_{\rm sp})}{|\ell|^4}\\
   &\quad +\sum_{n\in\mathbb Z^3}^{*}
        \log\left|1-e^{-|x|+i(\alpha_4+\theta x_1)}\right|^2,\qquad
                  x=2\pi n+\alpha_{\rm sp}.
 \end{split}
$$
Use phases in $[-\pi,\pi)$ and omit $n=0$ in the second sum just for the trivial character. At $x=0,\alpha_4\ne0$ the term is included. This formula is uniform away from the zero of the character torus. The second sum follows from the temporal product as in (1). For the first, the average of the temporal logarithm is $w(p)$. Its spatial Fourier coefficients for $\ell\ne0$ are
$$
      \widehat w(\ell)=-\frac1{\pi^2|\ell|^4}+O(|\ell|^{-6}).
$$
Indeed subtract a smooth radial cutoff times $|p|$ at the origin. The remainder on rings $|p|\sim r$ has derivatives through any fixed order $j$ bounded by $C_j r^{3-j}$ by the formula for $w$. Integration by parts on the rings gives the error. The leading term follows from the radial Fourier integral $(2\pi^2|\ell|)^{-1}\int_0^\infty r^2\chi(r)\sin(r|\ell|)\,dr$ by integration by parts. The Fourier series converges absolutely. Sampling on the spatial grid and multiplying by $L$ gives (2). In the adjoint case add (2) over the characters with multiplicities, so
$$
       \det'\Delta_H\asymp_H e^{d c_* V}L^{2k}.
$$

## 2. Turning on the constants

Put $Q(A)=\frac12\sum_{\mu<\nu}\|[A_\mu,A_\nu]\|^2$ on $\mathfrak k^4$. On a sufficiently small fixed ball,
$$
 \Gamma_H(A)=P_1(A)+P_2(A)+P_3(A)+P_4(A)+O_H(|A|^5),          \tag{3}
$$
with homogeneous polynomials of the indicated degrees. The coefficients up to degree three are bounded by $C_H$, those of degree four by $C_H(1+\log L)$. On **commuting** tuples the degree-four term is bounded by $C_H|A|^4$. Consequently
$$
 |\Gamma_H(A)|\le C_H |A|+C_H(1+\log L)|A|^3 Q(A)^{1/4}.       \tag{4}
$$
For this last step use the distance bound of the [quartic calculation](shift_zero.md). If $H$ is central then $P_1=P_3=0$ by inversion of all four axes. In this case with $C_A I=-\sum_b\operatorname{ad}_{E_b}^2$ for an orthonormal Lie basis,
$$
  P_2(A)=\frac{C_A}{2L^2}\sum_{\mu,\nu}\langle A_\mu,A_\nu\rangle
                \sum_{p\ne0}\partial_\mu\partial_\nu\log\lambda(p)
             +\frac{C_A}{24 L^2}\sum_\mu\|A_\mu\|^2 .          \tag{5}
$$
The grid in this formula is the sheared, trivial-character one. The final summand is the same at every shear.

### Proof of (3)

We give the cancellations since estimating a determinant ratio just by its dimension would not justify (4). Complexify and split each twisted Fourier mode by the simultaneous eigenspaces of $\operatorname{Ad}H_i$. The four constants $b=A/L$ commute with all $H_i$. The Fourier symbols for the Hessian, the infinitesimal gauge map and the translated volume map preserve this splitting. In particular the log link-volume term may be counted as the sum of the log determinants of the exponential differential in left or right frames at the individual modes. Each character has its corresponding momentum grid. At $p=0$ only the volume map on $\mathfrak k^4$ is counted, with analytic norm bounded independently of $L$.

At nonzero momentum let $\gamma_\chi(p,b)$ denote the contribution to $\Gamma_H$ in character space $\chi$, using continuous momenta temporarily. For $r$ the distance to the origin and $|b|\le c r$ it is analytic in $b$, and
$$
       |\partial_p^i\partial_b^j\gamma_\chi(p,b)|\le C_{i,j} r^{-i-j}
                                                               \tag{6}
$$
for fixed orders. Here the normal Hessian is restricted to the three transverse directions per color, divided by $\lambda(p)$. The gauge operator is $\delta D(b)/\lambda(p)$. To see (6) write the plaquette difference as $I-U_p$. At constant $b$ its value is $O(|b|^2)$ and its first derivative at frequency $p$ has size $O(r+|b|)$ by the cancellation at $(0,0)$. Thus the full Hessian symbol vanishes to order two jointly at zero. The same holds for $\delta D(b)$ and the projector numerator $d_0\delta$. All these symbols are analytic before division. On rescaled rings the transverse projection is smooth with bounded derivatives, and the normalized operators are close to identity on their respective spaces for small $c$. One may use the identity on the complementary longitudinal space when taking the transverse determinant. These facts give (6) by the convergent matrix logarithm. Conjugate modes give the real determinant. By (1) of the chart argument and choice of chart radii all nonzero sampled modes obey this restriction.

The coefficients of degree $j$ in $A$ therefore come with $L^{-j}$. Degree five remainders sum to $O_H(|A|^5)$, by the bound on the number of frequencies in each ring. For $1\le j<4$, the sum of each Taylor coefficient on one character grid equals its normalized integral times $V$, up to $O_H(L^j)$ *before* multiplication by $L^{-j}$. Indeed a smooth ring at radius $r\gtrsim 1/L$ has quadrature error at most $C_N V r^{4-j}(1+Lr)^{-N}$ by Fourier sampling. Frequencies of the error lie in the period lattice, whose shortest nonzero vector is at least $cL$ and whose rescaled basis and inverse are bounded. The innermost region is bounded directly including any omitted zero. Degree four costs $O_H(L^4\log(2L))$ before scaling.

It remains to show that the full integrals for $j<4$ vanish. Summing the character spaces **before integration** restores the ordinary color trace, without any twists. In those symbols, reflection of an axis negates the corresponding $b_\mu$ and reflects the momentum. Edge reversal in log coordinates is negation followed by a shift of the base point, an isometry preserving the slice after the reflection. The gauge columns and Haar volume transform by the same change of variables. Thus odd degrees integrate to zero, as do the mixed quadratic terms. It suffices to check a single nonzero component of $b$, which is a flat background.

For any commuting $b$ the nonzero mode contribution can be computed without a determinant expansion. Diagonalize the commuting $\operatorname{ad}_{b_\mu}$ in each character space, with eigenvalues $i t_\mu$. In translated group coordinates the infinitesimal gauge column is the vector of covariant differences and the flat Hessian is the covariant curl square with the shifted momentum $p+t$ (or $p-t$ with the other convention). The column has length $\sqrt{\lambda(p+t)}$ and the three physical eigenvalues are $\lambda(p+t)$. Multiplication by the Haar Jacobian in log coordinates cancels the determinant of returning to translated coordinates. More explicitly, form the matrix of the gauge column and the three reference transverse columns in translated coordinates. Project the latter off the gauge column. Their volume occurs once in this change of variables and once in the square root of the transverse Hessian, since the Hessian kills the gauge column. Dividing by the same ratio at zero leaves precisely
$$
                \log\lambda(p+t)-\log\lambda(p)                \tag{7}
$$
in $\Gamma_H$ for this color and mode. This argument uses vanishing of the first derivative of the action at a flat background. The integral of the quadratic derivative in (7) vanishes by periodicity and the $O(r^{-1})$ bound on the first derivative at a small inner sphere. This proves the claimed lower-degree bounds.

On a commuting tuple, the fourth Taylor derivative in (7) has bounded sum after scaling. To see the logarithmic cancellation, the integral of each fourth partial derivative of $\log\lambda$ outside radius $1/L$ is $O(1)$ by the divergence theorem and the $O(r^{-3})$ bound on third derivatives. Smooth the inner cutoff on an annulus of comparable radius at cost $O(1)$. The ring quadrature estimate at $j=4$ has summable error after scaling. The omitted nonzero modes in the inner region also cost $O_H(1)$. This proves (3). For (5), at a central tuple the quadratic term is invariant under simultaneous conjugation by $G$. On a simple compact Lie algebra invariant bilinear forms are multiples of the metric, so it suffices to evaluate on four multiples of one generator. Sum (7) using $-\operatorname{tr}(\operatorname{ad}_u\operatorname{ad}_v)=C_A\langle u,v\rangle$. At zero frequency the remaining term is $-\sum_\mu\log j(A_\mu/L)$, with the displayed second-order coefficient by expansion of $(1-e^{-\operatorname{ad}_b})/\operatorname{ad}_b$. This proves (5).

## 3. Sign of the first shape correction

Write $\Delta_p$ for the ordinary Euclidean Laplacian **in momentum**. Define
$$
   J_{L,s}=L^{-2}\left(\sum_{p\ne0}^{(s)}-\sum_{p\ne0}^{(0)}\right)
                                \Delta_p\log\lambda(p).
$$
Then
$$
\begin{split}
 J_{L,s}&=-\mathcal J(\theta)+O(L^{-2}),\\
 \mathcal J(\theta)&=\sum_{n\in\mathbb Z^3\setminus\{0\}}
   \frac{2\sinh u}{u}
     \left(\frac1{\cosh u-1}
            -\frac1{\cosh u-\cos(2\pi n_1\theta)}\right),
       \qquad u=2\pi|n| .                                      \tag{8}
\end{split}
$$
In particular $\mathcal J(\theta)>0$ for nonintegral $\theta$, and is comparable to $\theta^2$ on the chosen interval.

For the proof subtract $4/\lambda$ from $\Delta_p\log\lambda$. The remainder has derivatives of order $j$ bounded by $C_j r^{-j}$ near zero since $\lambda=|p|^2+O(|p|^4)$ in four dimensions. The ring estimate of section 2 at degree zero shows that the two sums of this remainder differ by $O(1)$. For the subtracted part, the spatial zero modes cancel. For the other spatial momenta differentiate the temporal product to get the sum of the reciprocals,
$$
     \frac{L}{2\sinh w}\,\frac{\sinh(Lw)}{\cosh(Lw)-\cos(s p_1)} .
$$
Multiply by $4/L^2$, subtract at $s=0$, and use the same summable dispersion error as for (1). This proves (8).

One also obtains the absolute limit
$$
     \lim_{L\to\infty} L^{-2}\sum_{p\ne0}^{(0)}\Delta_p\log\lambda(p)
          =4\int_0^\infty\left(
            \sum_{n\in\mathbb Z^4} e^{-4\pi^2|n|^2 t}-1
                          -(4\pi t)^{-2}\right)\,dt.            \tag{9}
$$
Indeed the normalized continuum integral of $\Delta_p\log\lambda$ on the Brillouin torus is zero. Replace the singularity by the periodic sum of
$4 e^{-|p|^2}/|p|^2$ over $2\pi\mathbb Z^4$ translates. The bounded remainder has the degree-zero ring estimate just used. The smooth terms from translates at the omitted origin contribute $O(L^{-2})$. Integrating the heat representation of the singularity and rescaling gives the right-hand integral with lower endpoint $1/L^2$. The small-$t$ end is integrable by Gaussian Poisson summation and the large-$t$ end directly.

