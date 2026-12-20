# An exact Wilson time difference and the full local force spectrum

20 December 2026 · [Gauge tensor search](gtg-search.md) · [Electric moments](gtg-electric.md) · [Finite odd stress](stress-odd-finite.md)

**Paper results for review.** For the fundamental $SU(2)$ transfer, the skew part of the force on a square is within $O(\beta^{-1/2})$ on the whole upper band of an explicit local operator that is an exact time difference. The latter has a uniform bound of order mesh between any two states of bounded physical energy. Its vacuum correlation can be evaluated at every fixed lattice separation in the weak limit. The limit loses roughly 98.5 percent at the first link and nevertheless has weight at arbitrarily small *lattice* energies. These orders of limits do not decide the physical gap.

## 1. An exact identity at finite cutoff

Let $K=DCD$, $B=C^{1/2}D^2C^{1/2}$ and $\Omega=C^{1/2}D\psi/\sqrt{\lambda_0}$ be the electric vacuum corresponding to the ordinary vacuum $\psi$. Write $W=\beta(1-\tau(U_p))$ on a spatial square and $\Delta$ for the sum of the **positive** link Laplacians there. Define
$$
 G=F_p+6\tau(U_p)=\tfrac12[\Delta,\tau(U_p)],\qquad
 G_{\rm d}= C^{1/2}W C^{-1/2}- C^{-1/2}W C^{1/2}.                 \tag{1}
$$
Both operators are skew-symmetric on polynomial vectors. For $G_{\rm d}$ only the square's four electric factors are needed, since the others cancel. Define by profile blocks on polynomials and then by convergence of the indicated sums. In the fundamental case no electric coefficient is zero.

If $K a_i=\lambda_i a_i$, put $f_i=C^{1/2}D a_i/\sqrt{\lambda_i}$. These give orthonormal eigenbases on the physical space, since the positive convolution is injective and $D$ is invertible at fixed finite volume. Then
$$
 \boxed{\quad\langle f_i,G_{\rm d} f_j\rangle
   = \frac{\lambda_i-\lambda_j}{\sqrt{\lambda_i\lambda_j}}\,
                        \langle a_i,W a_j\rangle.\quad}               \tag{2}
$$
Indeed $C^{1/2}G_{\rm d} C^{1/2}=CW-WC$ and $D$ commutes with $W$. The potentially unbounded inverses on individual vectors are justified below via their profile blocks. Alternatively use the identity initially as a quadratic form on the range of $C^{1/2}$. The block estimates then give a vector on each finite band.

Let $E_\eta$ project onto the upper relative band $[\eta,1]$ of $B/\lambda_0$, $\eta\ge1/2$. For the corresponding band $P_\eta$ of $K/\lambda_0$, the local bound $\|W P_\eta\|\le C$ follows by writing $a=(K/\lambda_0)b$ with $\|b\|\le 1/\eta$ for a unit vector $a$ there. Pointwise $W(X)K(X,Y)$ is at most a constant times the transfer with half coefficient on this spatial face at both ends. Its top norm is at most a constant times $\lambda_0$ by [the single column estimate](gtg-decoupling.md#3-sharp-one-face-control-at-every-location). Kernel domination and gauge invariance of $|b|$ give the assertion. Consequently (2), applied as the commutator of the compressed transfer and $P_\eta W P_\eta$ between two inverse square roots, gives
$$
         \|E_\eta G_{\rm d} E_\eta\|\le C(1-\eta).                    \tag{3}
$$
Subtract $(1+\eta)I/2$ from the normalized transfer in the commutator. This avoids any factor depending on the number of levels. At $\eta=e^{-E_*/D_N}$ for fixed physical $E_*$ this is $O(E_*/D_N)$ along the physical tuning. We use $4\mid L$, $L/(\log\beta)^4\to\infty$ throughout the uniform estimates.

## 2. Comparing the local tensors

On a profile change $n\mapsto n'$ of the square with $n'_e=n_e\pm1$ write
$$
    \delta=\sum_e((n'_e+1)^2-(n_e+1)^2),\qquad
    d=\tfrac12\sum_e\log(h_{n'_e}/h_{n_e}),
    \qquad h_n=2 e^{-\beta} I_{n+1}(\beta)/\beta .
$$
Relative to the corresponding matrix block of multiplication by $\tau$, the two multipliers in (1) are $\delta/2$ and $-2\beta\sinh d$. There are at most sixteen choices, and for each choice different input profiles have orthogonal output. Uniformly in $\eta\ge1/2$,
$$
          \boxed{\quad \|(G-G_{\rm d}) E_\eta\|\le C/\sqrt\beta .\quad}        \tag{4}
$$
To prove it set $s=\max_e (n_e+1)/\sqrt\beta$. For $s\le(\log\beta)/2$ use [the packet expansion (3)](gtg-electric.md#the-square-root-convolution-packet) for the adjacent Bessel indices. The leading log difference is $-\delta/(4\beta)$. The first correction is a polynomial in the scaled index times $\beta^{-1}$ and its difference has an extra $\beta^{-1/2}$. Expand through the second correction so the remainder is smaller. Therefore
$$
   d=-\delta/(4\beta)+O(\beta^{-3/2}(1+s)^C),\quad
   \delta/2+2\beta\sinh d=O(\beta^{-1/2}(1+s)^{C'}).
$$
For the complement the recurrence $I_{j-1}/I_j=2j/\beta+I_{j+1}/I_j$ and $0<I_{j+1}/I_j<1$ bound both multipliers by a polynomial in $\beta$ and $s$ for $\beta\ge1$. The [one-link operator bound and tails](gtg-star.md#5-the-local-spin-law-forces-a-large-response) control all moments of $s$ and give a tail beating every power of $\beta$ above $(\log\beta)/2$. Since $\|\tau\|\le1$, squaring and summing within each choice proves (4). These estimates also justify the profile definition of $G_{\rm d}$ on the band. In particular (3) and (4) yield $\|E_\eta G E_\eta\|\le C(1-\eta+\beta^{-1/2})$. The larger error cannot be neglected in a physical rescaling of this last bound.

## 3. Spectral measurement by a second difference

Write $T=B/\lambda_0$, $w=(W-\langle\psi,W\psi\rangle)\psi$ and $A_r=\langle w,(K/\lambda_0)^r w\rangle$ for $r\ge0$. At each cutoff, for $r\ge1$,
$$
 \boxed{\ \langle G_{\rm d}\Omega,T^r G_{\rm d}\Omega\rangle
                = A_{r-1}+A_{r+1}-2A_r .\ }                         \tag{5}
$$
This is (2) with one vacuum index. In the positive transfer variable $x=\lambda_i/\lambda_0$ the spectral weight is multiplied by $(1-x)^2/x$. Even when $x$ is very close to one the identity is exact. The $W$ involved here is a **bare spatial action**, with no asserted identification with the normalized stress token. Equation (5) transfers to $G$ with absolute error $O(\beta^{-1/2})$ uniformly in $r$, by (4), contractivity and [the bounded norm on the vacuum](gtg-electric.md#4-the-surviving-force).

For fixed integer $r\ge0$, the adjacent and separated ordinary vacuum slices have the [limiting curvature law](gtg-decoupling.md#4-every-local-curvature-limit-is-the-same-gaussian), with all required moments. Put $\lambda=\sum_{i=1}^3 |e^{ik_i}-1|^2$, $\omega=2\operatorname{arsinh}(\sqrt\lambda/2)$. Integrating the fourth Fourier variable of the curl covariance gives for one color of a spatial face in directions 1 and 2
$$
 a_r=\int_{[-\pi,\pi]^3}
  \frac{|e^{ik_1}-1|^2+|e^{ik_2}-1|^2}{\sqrt{\lambda(4+\lambda)}}\,
           e^{-r\omega}\frac{d^3k}{(2\pi)^3}.
$$
By Wick contraction $A_r\to3a_r^2/2$. Use the integral definition also at $r=-1$ as an analytic continuation. Then the weak limit of the force moments is
$$
 C_r:=\lim_{\beta\to\infty}\langle G\Omega,T^r G\Omega\rangle
      =\tfrac32(a_{r-1}^2+a_{r+1}^2-2a_r^2),\qquad r\ge0.               \tag{6}
$$
For $r=0$ this requires a check. Indeed $a_0=1/2$, $a_1=2t-3/2$ by the variance of the difference of the two spatial curls in [the electric calculation](gtg-electric.md#2-local-calculus-at-the-electric-cut), and $a_{-1}-a_1=4$ by $2\sinh\omega=\sqrt{\lambda(4+\lambda)}$. Thus (6) at zero is $12+12t(1/2+t)$, exactly the centered result there. Use $\|(\tau-1)\Omega\|\to0$ from the local packet calculation. Numerical values are $C_0\simeq24.09073$, $C_1\simeq0.36096$ and $C_1/C_0\simeq0.01498$.

## 4. Checking the edge rather than the first drop

Let $\alpha$ be the image under $k\mapsto\omega$ of the measure defining $a_0$. Positivity and polynomial density on $0\le x\le1$ identify the weak limit of the spectral measures of $G\Omega$ as the image under $x=e^{-u}$ of
$$
          d\mu(u)=\tfrac32 (2\cosh u-2)\,d(\alpha*\alpha)(u).
$$
No mass is hidden at $x=0$ since the zeroth moments agree. At small $\omega$, $\alpha$ has density $\omega^3/(6\pi^2)(1+O(\omega^2))$ by polar integration. In particular
$$
     \mu([0,\epsilon])\sim\frac{108}{10!\,\pi^4}\epsilon^{10},
     \qquad C_r\sim\frac{108}{\pi^4 r^{10}},\qquad
            \log(C_r/C_{r+1})\sim10/r .                              \tag{7}
$$
For the last two assertions integrate the small-energy density against $e^{-ru}$ and $(1-e^{-u})e^{-ru}$. Equation (7) concerns the **iterated limit** with $\beta$ first. It also implies convergence of the actual correlations to zero for any diverging link separation, in absolute units, by positivity and monotonicity. It does not give a relative approximation at that separation.

At every cutoff (5) supplies a stronger absolute estimate. For $r\ge2$,
$$
 \langle G_{\rm d}\Omega,T^r G_{\rm d}\Omega\rangle
 \le \frac{4}{(r+1)^2} A_0 ,
$$
by maximizing $x^{r-1}(1-x)^2$. In fact it is $o(r^{-2})$ jointly as $\beta,r\to\infty$. The spectral measures of $w$ converge weakly to the image of $3(\alpha*\alpha)/2$, by all the moments above. This measure has no atom at one. Split near one, using the displayed bound there and exponential suppression on the remaining compact interval. At $r\sim sD_N$ this is $o(D_N^{-2})$ for each fixed $s>0$. It is a bound on a bare time difference whose physical normalization matters.

The falsified inference is that a large constant early loss and an accurate local time derivative suffice for a physical gap. The interval $u=O(D_N^{-1})$ collapses to a point in (7). Resolving it requires a relative estimate for a correctly normalized insertion or the thermal purity. [The independent checks](../../../ym/experiments/gtg_force.py) compare noncommuting finite matrices, Bessel multipliers and the three-dimensional momentum integrals. [Output](../../../ym/data/gtg-force.txt) uses Gaussian quadrature, without a measured Wilson spectrum.

