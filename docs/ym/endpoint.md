# A finite interval for the signed vacuum Hessian

This is a paper proof at fixed Hamiltonian cutoff. The [Lean file](../../ym/lean/ym_mass_gap/vacuum/endpoint.lean) checks the scalar comparison, a differentiated ground-state identity, the cost of the time cutoff and the implication for an arbitrary filtered probe under the stated heat-flow hypotheses. The geometric and diffusion constructions below are on paper. The signed inequality inside the interval remains open.

## 1. Estimate

Use the [Hamiltonian convention](bending/hamiltonian.md) on any finite even periodic cubic lattice of side at least four. Orient each spatial link from its even endpoint to its odd endpoint. Reversing a link by inversion preserves the metric and Haar measure. Take SU(2) with the radius-two metric and electric units
$$
 V=b\sum_p(1-\tfrac12\operatorname{Tr}U_p),\quad b\ge0,\qquad
 (-\Delta+V)\psi=E_0\psi,\qquad \ell=\log\psi,\quad d\rho=\psi^2dU.
$$
Here $\psi$ is the normalized strictly positive ground state. Its uniqueness gives gauge invariance. Write $P_s$ for the ground-state diffusion with generator $\mathcal L=\Delta+2\nabla\ell\cdot\nabla$. The physical generator of Euclidean time translations is $-\kappa\mathcal L$.

Let $L_v$ rotate all links by $U_e\mapsto e^{s v_e}U_e$ and $R_w$ by $U_e\mapsto U_e e^{s w_e}$, with constant arrays $v,w$ in the Lie algebra. The signs in this definition matter. For $r>0$, $R\ge0$ and $T=r+R$ the following bound is uniform over the spatial volume, the base point $x$ and all unit arrays in the product metric.
$$
 \boxed{\displaystyle
 |P_T(L_v R_w\ell)(x)|
 \le B_r e^{-R/3},\qquad B_r=2\sqrt{2b}+\frac{1}{2r}.} \tag{1}
$$
This controls a mixed tensor tested in operator norm. A bound on individual entries followed by summation would lose the volume. The mixed tensor has one color at an even vertex and one at an odd vertex, including when both differentiations act on the same link.

For a real smooth probe $f$ freeze $v_e=(\nabla_e f(x))x_e^{-1}$ and $w_e=x_e^{-1}v_e x_e$ at the starting configuration. We use matrix notation for tangent vectors. Thus $L_v(x)=R_w(x)=\nabla f(x)$. The two flows commute and
$$
 L_v R_w\ell(x)=\nabla^2\ell_x(\nabla f,\nabla f).
$$
Indeed $e^{s v_e}x_e e^{t w_e}=e^{(s+t)v_e}x_e$ is a geodesic in the sum of the parameters. Freeze the coefficients **before** differentiating. The equality need only hold at the starting point.

Set $Q=\int |\nabla f|^2d\rho$ and $K=\int(\|\nabla^2 f\|^2+|\nabla f|^2/2)d\rho$. Define $W_T(f,x)$ by the finite conditional covariance in §4. Then
$$
 \boxed{\displaystyle
 \left|\int(\mathcal L f)^2d\rho-
 \left(K-2\int W_T(f,x)d\rho(x)\right)\right|
 \le 2 B_r e^{-R/3} Q .} \tag{2}
$$
This applies with no localization, polynomial degree, fourth moment or eigenvector restriction on $f$. In particular use the very same cooled state as in the [vacuum balance](vacuum.md).

## 2. Positive time bounds the entire Hessian in one direction

Take $X=(L_v\pm R_w)/2$ for arbitrary unit arrays. These are Killing fields and $|X|\le1$ everywhere. Put $c=\sqrt{2b}$. Then $X^2V\le 4b=2c^2$. To see this, assign $d_e=(|v_e|+|w_e|)/2$. Each derivative on a factor inserts a matrix of operator norm at most half the corresponding Lie algebra length. The absolute second derivative per face is bounded by $(\sum_{e\in p}d_e)^2/4$. Sum using four links per face, four faces per link and $\sum d_e^2\le1$. This argument includes the accelerations of the mixed flow.

The log ground-state equation and the isometry of the flow give, with $h=X^2\ell$,
$$
 \mathcal L h=X^2 V-2|\nabla X\ell|^2\le 2c^2-2h^2 .
$$
At a minimum $\mathcal Lh\ge0$, so $h\ge-c$. For $z(s)=P_s h(x)$ positivity and Jensen give $z'\le 2(c^2-z^2)$. The function
$$
 e^{4cs}\left[s^2(z(s)-c)-s/2\right]
$$
starts at zero and has derivative at most $-e^{4cs}[(2s(z-c)-1)^2/2+2cs]$. Consequently $-c\le P_r h\le c+1/(2r)$ irrespective of the initial maximum. Subtract the two polarizations, using $[L_v,R_w]=0$, to obtain (1) at $R=0$.

## 3. Where non-Abelian geometry enters

For each even vertex $z$ and orthonormal Lie basis index $a$ let $G_{za}$ be the sum of the six left generators at that vertex. Write $D=\sum_{z,a} G_{za}^2/6$. The even stars are disjoint, and the second order part $\Delta-D$ is a sum of squares. In each six-tuple subtract the average generator from each entry and sum the squares. The operator $\mathcal L-D$ generates a Markov diffusion $P'_s$ on the compact product, possibly degenerate. Its coefficients are smooth. Both $\Delta$ and the vacuum drift commute with the gauge action.

For $M=L_v R_w\ell$ the right derivative is invariant under the even action, while each left index transforms in one adjoint representation at its even endpoint. The adjoint Casimir is 2. Linearity, including superpositions across all links, gives
$$
 DM=-M/3,\qquad DP_s M=-P_s M/3.
$$
Thus $P'_s P_{T-s} M(x)$ has derivative $P'_s P_{T-s} M(x)/3$ for $0<s<R$. This proves $P_T M=e^{-R/3}P'_R P_r M$. Apply §2 and Markov contraction. There is no assumed mixing in the gauge-invariant sector. For a bi-invariant compact simple group with adjoint Casimir $C_A$ and degree six the same argument gives $C_A/6$ in the exponent, with $2c^2$ replaced by an upper bound on the same polarized derivatives of its potential. In an Abelian adjoint representation the exponent vanishes.

The rate in (1) is for discarding a term in the response. It is not a physical mass. For example, changing the intermediate generator by a gauge Casimir can change charged evolution without changing singlet evolution.

## 4. A finite path formula with the vacuum subtraction intact

At fixed $x$, let $X_s$ denote the ground-state diffusion started at $x$. Keep the arrays frozen as in §1. For $Y=L_v$ and $Z=R_w$ define
$$
 A_Y=-\int_0^T YV(X_s)\,ds+(Y\ell)(X_T),\qquad
 A_Z=-\int_0^T ZV(X_s)\,ds+(Z\ell)(X_T).
$$
The window in (2) is
$$
 W_T(f,x)=-\int_0^T P_s(YZV)(x)\,ds
                  +\operatorname{Cov}_x(A_Y,A_Z). \tag{3}
$$
In particular this is a **cross** covariance. Replacing it by a sum of unsigned squared norms loses the relative orientation of the two ends of each link.

To prove (3), take Brownian motion of generator $\Delta$ from $x$ and weight its paths by
$e^{E_0T-\int_0^T V(X_s)ds}\psi(X_T)/\psi(x)$.
This gives the ground-state law. In the unnormalized expectation for $\psi(x)$, changing the starting point by the commuting flows of $Y,Z$ can be implemented by the same two isometries on the entire Brownian path. Differentiate its logarithm twice. All insertions are bounded at fixed volume and finite time. This gives
$$
 YZ\ell(x)=W_T(f,x)+P_T(YZ\ell)(x). \tag{4}
$$
Use (1), homogeneity and the integrated Bochner identity to obtain (2).

The terminal scores in (3) admit an exact single-step substitution. Let $K_d(y,z)$ be the positive kernel of $e^{-d(-\Delta+V)}$ with $d>0$ fixed. From $X_T=y$ take **two independent continuations** $U,W$ of duration $d$ with the ground transition. Replace $Y\ell(y)$ in $A_Y$ by $Y_y\log K_d(y,U)$ and $Z\ell(y)$ in $A_Z$ by $Z_y\log K_d(y,W)$. Differentiating $\int K_d(y,z)\psi(z)dz=e^{-dE_0}\psi(y)$ shows that the conditional means agree. Independence preserves the product too. The covariance still subtracts the product of means conditional on $x$, which can be evaluated on independent paths from $x$. This removes derivatives of the vacuum from the measurement, although the sampling law is the actual ground process. A single shared continuation would add an unwanted conditional covariance.

## 5. A second version with forces alone

One can avoid even the kernel derivatives. This version has an explicit size dependence. Let $n$ be the number of spatial links. Use
$$
 D_* = \tfrac1{12}\sum_{z\text{ even or odd},a}G_{za}^2,\qquad
 \mathcal L_* = \mathcal L-D_*,\qquad \lambda=1/6 .
$$
Here the odd stars use the gauge action at the right endpoints. The diffusion matrix is positive semidefinite by averaging the two disjoint-star subtractions in §3. Write $P^*_s$ for this Markov semigroup and $\mathbb E_x^*$ for its path law. It agrees with the original evolution on invariant functions. Separately $Y\ell$ and $Z\ell$ have $D_*$ eigenvalue $-\lambda$, and their product and $YZ\ell$ have eigenvalue $-2\lambda$. This uses the disjoint color labels, even on a single link.

Define $F_Y=-YV$, $F_Z=-ZV$ and $J_Y=\int_0^\infty e^{-\lambda s}F_Y(X_s)ds$, similarly for $J_Z$, now under $\mathbb E_x^*$. Then
$$
 \boxed{\displaystyle
 YZ\ell(x)=-\int_0^\infty e^{-2\lambda s}P^*_s(YZV)(x)ds+
           \operatorname{Cov}_x^*(J_Y,J_Z).} \tag{5}
$$
Indeed $(-\mathcal L_*+\lambda)Y\ell=F_Y$. Put $B=YZ\ell+Y\ell\,Z\ell$. The [product correction](../../ym/lean/ym_mass_gap/vacuum/endpoint.lean) cancels both quadratic derivative terms and gives
$$
 (-\mathcal L_*+2\lambda) B=-YZV+F_Y Z\ell+F_Z Y\ell .
$$
For each positive shift use the damped semigroup inverse, obtained by integrating the derivative of the damped evolution. The boundary at infinity vanishes by boundedness at fixed cutoff. Thus $Y\ell(x)=\mathbb E_x^*J_Y$. Split the product integral for $\mathbb E_x^*(J_Y J_Z)$ by time order and apply the Markov property. The two triangles give precisely the last two terms of the inverse for $B$. Subtraction gives (5). In particular no inverse in the neutral channel was used.

For unit directions, $|YV|,|ZV|\le 2b\sqrt n$ and $|YZV|\le4b$ by incidence and Cauchy–Schwarz. Cutting all integrals in (5) at $T$ has absolute error at most
$$
 \frac{2b}{\lambda}e^{-2\lambda T}
 +\frac{8b^2 n}{\lambda^2}e^{-\lambda T}.
$$
For the covariance subtract one tail at a time and use $|\operatorname{Cov}(U,W)|\le\|U\|_\infty\|W\|_\infty$. The factor $n$ belongs to this simpler approximation only. It is absent from (1)–(4).

## 6. What remains at the physical scale

For $\epsilon>0$ choose $r=1$ and $R=\max(0,3\log(2\kappa B_1/\epsilon))$. Then the physical error in (2), divided by $Q>0$ and multiplied by $\kappa$, is at most $\epsilon$. The duration $(1+R+d)/\kappa$ tends to zero if $\kappa\to\infty$ and $\log(1+b)=o(\kappa)$ for fixed $d,\epsilon$. No limit in the cooling time of the **probe** is interchanged with this internal interval.

For any $\delta>0$ it suffices to show, on the required filtered probes,
$$
 2\int \operatorname{Cov}_x(A_Y,A_Z)d\rho(x)
 \le K+2\int\!\int_0^T P_s(YZV)(x)ds\,d\rho(x)
       -\frac{\delta+\epsilon}{\kappa}Q. \tag{6}
$$
The [probe implication](../../ym/lean/ym_mass_gap/vacuum/endpoint.lean) gives $B_n+\kappa_n M_n/2+V_n\ge\delta M_n$ with the original normalization. Equation (6) is the missing signed estimate. Neither the finite time support of the measurement nor the suppression of the terminal Hessian proves it. A realization of the Hamiltonian cutoffs on the intended continuum probes is needed as well. The Wilson transfer at nonzero temporal spacing has a different generator.

## 7. Scope of the formal check

The Lean structure `Window` takes the contact identity and the time derivatives of scalar heat readings as hypotheses. In the proof above, for unit directions use $F(s)=(P'_s P_{T-s}YZ\ell)(x)$, $p(u)=(P'_R P_u ((Y+Z)/2)^2\ell)(x)$ and $m(u)=(P'_R P_u ((Y-Z)/2)^2\ell)(x)$. Jensen still applies to the composed Markov average. If the gradient vanishes take all readings zero. The compact Lie group heat construction, realizability of those inputs, and the path formulas are not formalized by the scalar comparison. The abstract core in Lean requires positivity at all algebra evaluations and a representative of the window in its observable algebra. On a smooth finite product the mixed window is a smooth quadratic field by (4).
