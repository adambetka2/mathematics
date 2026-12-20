# The signed Wilson force on a vacuum cut

20 December 2026 · [Gauge tensor search](gtg-search.md) · [Spin geometry](gtg-star.md) · [Local Wilson law](gtg-decoupling.md)

**Paper calculation for review.** On the fundamental $SU(2)$ transfer one can calculate the leading cost of an all-raising color tensor, the interference with all the other spin choices, and the surviving full local force. These conclusions concern arbitrary superpositions in an upper spectral band, uniformly in its dimension. They use the weak-coupling law at **fixed lattice distance**. This law does not give a rate at fixed physical distance.

## 1. Three tests on a spatial square

Use the notation of [the corner identity](gtg-star.md#2-four-commuting-corner-operators). Work on the electric cut $B=C^{1/2}D^2 C^{1/2}$ at $4\mid L$, $L/(\log\beta)^4\to\infty$, $\beta\to\infty$. Write $E$ for the physical spectral projection onto $[\eta\lambda_0,\lambda_0]$, with $0<\eta\le1$ tending to one. For a spatial square $p$ use the force without the action coefficient,
$$
 F_p=-\sum_{e\in p}\nabla_e\tau(U_p)\cdot\nabla_e,\qquad
 R_p=\sum_n P_{n+1_p}F_p P_n,\qquad H_p=F_p-R_p .
$$
Here $P_n$ includes every multiplicity of the entire spin profile $n$. The orthogonal sum defining $R_p$ converges on every vector with finite link kinetic energies by the upper bound in the corner identity. The physical band at each finite cutoff consists of smooth vectors by the convolution formula.

For every unit vector $f\in E\mathcal H$, including the vacuum, uniformly in $p$ and $f$,
$$
\begin{split}
 \beta^{-1}\|R_p f\|^2&\longrightarrow c_\star>0,\\
 \beta^{-1}\|H_p f\|^2&\longrightarrow c_\star,\qquad
 \beta^{-1}\langle R_p f,H_p f\rangle\longrightarrow -c_\star,\\
 \langle f,F_p f\rangle&\longrightarrow -6,\qquad
 \|F_p f\|^2\longrightarrow 48+12t(\tfrac12+t).                \tag{1}
\end{split}
$$
Numerically $c_\star\simeq0.870$, $t\simeq0.78444$ and the last squared norm is about $60.09$. In particular the other channels cancel the entire order-$\beta$ squared cost of the raised component. Even the surviving term of order one is the same on the vacuum and every vector of bounded physical energy. Polarization gives operator-norm versions after compression on both sides, for instance $\|E(F_p^*F_p-\langle\Omega,F_p^*F_p\Omega\rangle)E\|=o(1)$. No rate in the mesh follows from this.

## 2. Local calculus at the electric cut

Orient the four links around the loop, inverting coordinates where necessary. Use unit quaternion generators $i\sigma_a$ with Pauli matrices $\sigma_a$. In a local tree frame let $Q$ be the vector part of $\sqrt\beta U_p$, and let $P_e$ denote $-i/\sqrt\beta$ times differentiation by left multiplication on the oriented link. When indices are paired at different vertices, carry them to the same loop base by the preceding links. All differentiations of these unscaled transports have an extra factor $\beta^{-1/2}$. The outgoing momentum at the other end uses right multiplication by the inverse and the opposite sign in the flat limit.

Here is the limiting moment rule. Let $X,Y$ be the adjacent spatial configurations in temporal gauge in the vacuum law of [the local Wilson calculation](gtg-decoupling.md#4-every-local-curvature-limit-is-the-same-gaussian). In the same spatial tree frame at both times let $x_e,y_e$ denote the limits of their logarithms scaled by $\sqrt\beta$. Write $z_e=y_e-x_e$ and $q_x=\sum_e x_e,\ q_y=\sum_e y_e$. These sums are the spatial curls at the two times. Write $M$ for the single-color covariance of $z$ and $\Sigma=I-M$. Different colors are independent. In the limit the symmetrically ordered moments of $Q,(P_e)_e$ in $f$ are those of independent real centered Gaussian arrays with
$$
 \operatorname{Cov}(P_e^a,P_j^b)=\delta_{ab}\Sigma_{ej},\qquad
 \operatorname{Cov}(Q^a,Q^b)=\delta_{ab}(\tfrac12+t),\qquad
 t=\tfrac14 {\bf1}^{T}\Sigma{\bf1}.                               \tag{2}
$$
For other orders use $[Q^a,P_e^b]=i\delta_{ab}$ in the limit. The moment statement is for gauge-invariant contractions, or gauge averages when free indices occur. The same proof applies to a fixed coplanar forest, using tree paths to identify frames. Fixed closed paths are used for position variables. It makes no claim that an open ungauged link concentrates at identity.

### The square-root convolution packet

For clarity the normalization and tail control for the unbounded tests are given here. Write $\chi_X=C_J^{1/2}|X\rangle$ on the four links $J$ with Haar normalized to one. It is a tensor product of unit vectors. In exponential coordinates $g=\exp(i\sigma\cdot u/\sqrt\beta)$ with the square root of the Haar density absorbed, the one-link packet based at identity converges to
$$
                    \phi(u)=(2/\pi)^{3/4} e^{-|u|^2}.
$$
The convergence holds with any fixed number of scaled invariant derivatives and powers of $\sqrt\beta |g-I|$ in $L^2$. The assertion is local in a fixed identity chart, with the weighted norms outside it tending to zero. At bounded scaled centers the limit is the corresponding translate. There is no assumption that the square-root kernel has positive pointwise values.

To verify this, write $\theta$ for the quaternion angle. The central packet has series
$$
 \sum_{j\ge1} j\, a_j\,\frac{\sin(j\theta)}{\sin\theta},
 \qquad a_j=\sqrt{2 e^{-\beta} I_j(\beta)/\beta}.
$$
For any fixed $N$, on $1\le j\le\sqrt\beta\log\beta$, $v=j/\sqrt\beta$,
$$
 a_j=(2/\pi)^{1/4}\beta^{-3/4}e^{-v^2/4}
       \left[1+\sum_{s=1}^{N-1}\beta^{-s}p_s(v)
                  +O_N(\beta^{-N}(1+\log\beta)^{C_N})\right],       \tag{3}
$$
with even polynomials. Indeed in the integral of $e^{\beta(\cos\theta-1)-ij\theta}$ shift the contour by $-ij/\beta$. The vertical edges cancel by periodicity. At real coordinate $w/\sqrt\beta$ the quadratic exponent is $-(w^2+v^2)/2$. The residual series starts at $(w-iv)^4/(24\beta)$ and can be expanded uniformly up to $|w|\le(\log\beta)^2$. Outside this range the real exponent is at most $-v^2/2+O(v^4/\beta)-c w^2$ by the cosine bound. Integrate and take the positive square root to obtain (3). Above the range the [Bessel tail](gtg-star.md#5-the-local-spin-law-forces-a-large-response) beats every power of $\beta$, also with any fixed powers of $j$.

The character has sup norm at most $j$ and its $k$th invariant derivatives are $O_k(j^{k+1})$ by the spin matrices. Thus the series error with any prescribed polynomial weights and derivatives tends to zero by choosing $N$ large enough. Extend each polynomial Gaussian series to signed integer $j$ and apply the Fourier series of the periodized Gaussian. The leading numerator is a constant times $\beta^{3/4}\theta e^{-\beta\theta^2}$ plus its images, by differentiation. The higher terms have the same form times scaled polynomials and $\beta^{-s}$. Near zero divide by $\sin\theta$ using smooth $\theta/\sin\theta$. Near $\pi$ the odd image sum vanishes at $\pi$, so division there and any fixed number of derivatives cost only powers of $\beta$ multiplying an exponentially small bound. In local radial charts these divisions give even smooth profiles at both poles. Normalizing the limiting $L^2$ norm gives $\phi$. Group translations preserve the estimates relative to the center of the packet.

### Why the rule holds on the whole band

Set $S=DC^{1/2}/\sqrt{\lambda_0}$ and choose $a=S(S^*S)^{-1}f$ on the band. Then $S^*a=f$ exactly, $1\le\|a\|\le\eta^{-1/2}$, and $a_0=a/\|a\|$ is in the corresponding band of $DCD$. Use the stationary tilted law of [§2](gtg-decoupling.md#2-a-stationary-law-for-the-modulus-of-a-low-vector) for $a_0$, writing $u=a_0/\psi$ for the ratio to the positive Perron vector. For an ordered word $O$ as above the exact identity is
$$
 \langle f,Of\rangle=\|a\|^2
       \mathbb E_{\nu P}\!\left[
         \overline{u(X)}u(Y)e^{W_J}\langle\chi_X,O\chi_Y\rangle\right],
       \qquad W_J=\sum_{e\in J}\beta s(X_e^{-1}Y_e).                  \tag{4}
$$
Here the packet arguments are restricted to $J$. This follows by composing kernels, or by differentiating the smooth packet expansion at each finite cutoff. The projection onto gauge invariants can be omitted between invariant states. For a local tree frame, gauge-transform the integration variables and packet centers together. The derivatives in $O$ are applied before this choice of frame, so there is no derivative of a gauge-fixing rule.

By the weighted packet estimates, the matrix element is bounded by a fixed polynomial in the scaled chords of $X,Y$ in that frame. Each of these is bounded by a finite sum of square roots of incident or spanning-surface face energies using the chord triangle inequality. The [one-face exponential moment and excess deletion moment](gtg-decoupling.md#5-a-deletion-moment-beyond-the-critical-exponent) therefore make the whole factor after $\overline u u$ uniformly integrable under the modulus-tilted pair law, by Hölder. Truncate it at a fixed size. Replacing $\overline u(X)u(Y)$ by $|u(X)u(Y)|$ now costs $o(1)$ by the relative phase estimate in [§6](gtg-decoupling.md#6-from-a-classical-local-limit-to-arbitrary-quantum-tests). Remove the truncation after taking the limit. The common curvature law on the two slices and convergence of the packets on bounded scaled centers give the following expression for the limiting expectation,
$$
          \mathbb E\,
          \frac{\langle\phi_x,O_{\rm lin}\phi_y\rangle}
               {\langle\phi_x,\phi_y\rangle},
     \qquad \phi_x(w)=\prod_e\phi(w_e-x_e).
$$
Here $Q_{\rm lin}=\sum w_e$, $P_{e,\rm lin}=-i\partial_{w_e}$, and the denominator is $e^{-|z|^2/2}$. Every fixed scaled derivative of the omitted nonlinear terms tends to zero on bounded scaled charts. Uniformity follows by applying the same argument to every sequence of band states and translates.

For Weyl order the generating function of the inner quotient, for tests $a',b$ of position and momentum respectively, is
$$
       \exp\left(i a'\cdot(q_x+q_y)/2
             -4|a'|^2/8-|b|^2/2+b\cdot z\right).
$$
This is obtained by translating the ket by $b$ and evaluating the position phase at the midpoint. Its Taylor coefficients suffice. Time reversal gives zero cross covariance between $q_x+q_y$ and $z$. The variance of each color of $q_x$ and of $q_y$ is $1/2$ by the curl projection. Since $q_y-q_x=\sum z_e$, the variance of the average is $1/2-{\bf1}^T M{\bf1}/4$. The packet adds one and the momentum variance is $I-M$, proving (2).


## 3. The four electric legs

For $d_j=e^{ik_j}-1$, $j=0,1,2,3$ with time first, write $D=(d_1,d_2,d_3)$, $\Lambda=|d_0|^2+|D|^2$. The orthogonal projection onto the closure of curls has symbol $(d\wedge)(d\wedge)^*/\Lambda$. Its complement, restricted to temporal faces, has entries
$$
      (|D|^2\delta_{ij}-d_i\overline{d_j})/\Lambda .
$$
Use the inverse transform at equal times with phase $e^{ik\cdot(x-y)}$ and the four oriented edges $+1(0),+2(e_1),-1(e_2),-2(0)$, indicating reversed edges by a minus on the forward coordinate. The single-color $\Sigma$ is circulant with first row
$$
   (\tfrac12,b,c,b),\quad
   b=\int\frac{(1-\cos k_1)(1-\cos k_2)}{\Lambda}
                          \frac{d^4k}{(2\pi)^4},\quad
   c=\tfrac12-4b,\qquad t=\tfrac12+2b+c .
$$
For the diagonal use axis symmetry. For the adjacent entry take the real part of $-e^{-ik_1}d_1\bar d_2$ against the even denominator. For the opposite entry use the diagonal times $-\cos k_2$ and $\sum_j(1-\cos k_j)=\Lambda/2$. Integrals run over the Brillouin torus. This matrix is positive definite since a test supported on directions 1 and 2 cannot lie along $D$ almost everywhere unless it vanishes. The one-dimensional quadrature is
$$
          b=\int_0^\infty e^{-8s}I_0(2s)^2
                    (I_0(2s)-I_1(2s))^2\,ds .
$$

Write $X_i$ for the three-color centered Gaussian vectors with this covariance per color, independent between colors. The commuting degree Casimirs and four corner dot products, divided by $\beta$ with generators $2J$, converge jointly in distribution to $|X_i|^2$ and $-X_i\cdot X_{i+1}$. The negative sign is from the two outgoing orientations at each turn. Indeed their polynomial moments converge by §2 and the limiting quadratic variables have a finite exponential moment near zero. Tightness and uniform integrability at each order follow by using higher moments. In particular $n_i/\sqrt\beta\Rightarrow |X_i|$ and the zero-radius sets have measure zero. The [exact squared corner formula](gtg-star.md#2-four-commuting-corner-operators) now gives
$$
 \boxed{c_\star=\tfrac14\mathbb E
     \left[\big(\textstyle\sum_i|X_i|\big)^2
         \prod_{i=1}^{4}\left(\frac{1+\widehat X_i\cdot\widehat X_{i+1}}{2}\right)
     \right] .}                                                   \tag{5}
$$
Cyclic indices are understood. Each angular factor is strictly positive almost surely. The same moment result supplies the tree-frame hypotheses for the [coherent mean](gtg-interference.md) by normal ordering the unscaled link matrices.

## 4. The surviving force

In the coordinates of §2 the vector field $F_p$ tends to $\sum_a Q^a\sum_e\partial_{w_e^a}$ since $\tau=1-|Q|^2/(2\beta)+O(\beta^{-2}|Q|^4)$ near identity. This can also be seen by cyclically starting the trace at each differentiated link. Its left derivative in direction $i\sigma_a$ equals minus the corresponding vector part of the cyclic product. The coefficients in $F_p$ are therefore exactly the transported $Q$ after moving $1/\sqrt\beta$ to the derivative. This justifies applying §2 to both $F_p$ and $F_p^*F_p$.

Put $P=\sum_e P_e$, $V=1/2+t$. The limiting operator is $iQ\cdot P$, with $[Q^a,P^b]=4i\delta_{ab}$. In each color $\langle QP\rangle=2i$, $\langle PQ\rangle=-2i$, $\langle Q^2\rangle=V$ and $\langle P^2\rangle=4t$ with the color subscript suppressed. Wick expansion in the indicated order gives
$$
 \sum_{a,b}\langle P^a Q^a Q^b P^b\rangle
       = 4\cdot 3^2+4\cdot3+3(4t)V .
$$
The three terms correspond to the pairings $12|34$, $13|24$ and $14|23$. The mean is $-6$. As a sign check the exact Haar identity is $F_p+F_p^*=-12\tau(U_p)$. Finally $\|F_p f\|/\sqrt\beta\to0$ and $H_p=F_p-R_p$ imply both interference claims in (1). The centered squared norm tends to $12+12tV$, so the force has nonzero fluctuations even when its compression is asymptotically scalar.

[The script](../../../ym/experiments/gtg_star.py) tests the finite spin identities, evaluates $b$ and compares with a direct lattice Fourier sum, and estimates (5) with scrambled Sobol points. [Output](../../../ym/data/gtg-star.txt) gives the spread between independent scrambles. The numerical estimates are checks of Gaussian integrals, without certified error bounds. They are independent of any measurement of Wilson decay.

## 5. What the cancellation rules out

The direct route of paying a positive amount of transfer energy per raised plaquette fails already on the ground state. Subtracting its scalar cost cancels the leading term uniformly on the whole band. Adding the missing spin channels before squaring eliminates the apparent large cost even on individual vectors. A sum over a growing region could still detect a collective excitation. Neither the $o(1)$ in (1) nor a fixed number of local insertions bounds a sum over $D_N^3$ sites, a propagation through $D_N$ layers, or the relative late-time stress response. In particular a passage from these fixed-support limits to the [physical test](../status.md) would require a new estimate.

