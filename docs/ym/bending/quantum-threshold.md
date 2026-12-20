# A sharp threshold for successive quantum measurements

16 December 2026 · [Quantum framework](../../../quantum/readme.md) · [Stress and quantum rigidity](quantum-rigidity.md) · [Finite tests and their limits](quantum-tests.md) · [Total charge argument](prior-art.md)

Take the energy-density deformation of the main note and repeat one fixed Euclidean time step. Each new vector can partly be predicted from earlier ones. Orthogonally remove everything already measured and record the length still left, starting each step from the last **normalized** new direction.

**Result.** In the specified continuum stress model the limiting residual is exactly $e^{-\tau\Gamma}/4$, where $\tau>0$ is the physical time step and $\Gamma$ is the detector threshold. A gapless detector saturates $1/4$. A gapped detector falls strictly below it. The threshold is specific to this procedure and normalization. It follows from classical orthogonal polynomial theory once we establish the support and positivity of this particular measurement.

The calculation is an exact characterization. The open problem is to derive a strict deficit from Yang–Mills dynamics independently of knowing the spectrum.

## 1. Enlarge the space of readings

Assume the continuum hypotheses and point stress representation (6) in [the main derivation](quantum-rigidity.md). Choose $T,\tau>0$ in physical units. Put

$$
y=\frac{e^{-TH/2}T^E_{44}(0)\Omega}{\sqrt{D(T)}},\qquad
Q=e^{-\tau H},\qquad \mathcal K_n=\operatorname{span}(y,Qy,\ldots,Q^n y).
$$

$Q$ is a positive Euclidean transfer operator. The vectors remain in the physical space orthogonal to the vacuum. These steps need no additional laboratory pulses or new fields.

Start at $u_0=y$. Given the orthonormal basis $u_0,\dots,u_n$ constructed so far, let $\ell_n h=(\langle u_j,h\rangle)_{j=0}^n$ and $R_n c=\sum_j c_j u_j$. Then $P_n=I-R_n\ell_n$ is exactly the projection onto the directions invisible to the accumulated readings. Define

$$
b_{n+1}=\|P_n Q u_n\|,\qquad
u_{n+1}=P_n Q u_n/b_{n+1},\qquad a_n=\langle u_n,Q u_n\rangle.
$$

This is the Lanczos recursion. Since $Q$ is self-adjoint and $Q u_j\in\mathcal K_{j+1}$, the only nonzero entries can be

$$
Q u_n=b_n u_{n-1}+a_n u_n+b_{n+1}u_{n+1},\qquad b_0=0.
$$

The residual $b_{n+1}$ is the largest transition amplitude $|\langle h,Q u_n\rangle|$ among unit physical directions invisible to all previous readings. The cost of forcing a unit response to this new reading while preserving the previous ones is $1/b_{n+1}$ in tangent norm.

The raw correlations determine the calculation. Define $G_n$ with indices $0\le i,j\le n$ by

$$
(G_n)_{ij}=\frac{D(T+(i+j)\tau)}{D(T)},\qquad
b_n^2=\frac{\det G_n\,\det G_{n-2}}{(\det G_{n-1})^2}\quad(n\ge1),
\qquad \det G_{-1}=1 .
$$

Indeed Gram–Schmidt makes $\det G_n/\det G_{n-1}$ the squared norm of the residual of $Q^n y$. Its norm is $b_1\cdots b_n$ by the recursion. The determinant identity is exact and can be very poorly conditioned in floating point.

## 2. Why a continuum interval appears even for one massive particle

For this point source the positive energy density from the spatial momentum integral is

$$
w(E)=2\pi\int_{[0,E]}(E^2-\mu^2)^{5/2}d\nu(\mu).
$$

For every $E>\Gamma$ it is positive, since the nonzero mass measure has support below $E$. It is increasing and locally finite. In the variable $z=e^{-\tau E}$ the spectral probability of $Q$ in $y$ therefore has support the entire interval $[0,r]$ with $r=e^{-\tau\Gamma}$, and density

$$
d\sigma(z)=\frac{z^{T/\tau-1}}{\tau D(T)}
             w(-\log z/\tau)\,dz,\qquad 0<z<r .
$$

The density is bounded below by a positive constant on every closed interior interval. This is the essential use of the relativistic point measurement. It excludes termination at any finite $n$, since no nonzero polynomial vanishes on an interval. A zero-spatial-momentum projection onto a single sharp mass would instead terminate immediately. A finite-dimensional quantum system can also terminate even when the continuum limit does not.

## 3. An elementary proof for mean residuals

Write $B_n=b_1\cdots b_n$. In the cyclic spectral representation,

$$
B_n=\inf_{\deg p<n}\|z^n-p(z)\|_{L^2(\sigma)} .
$$

The monic rescaled Chebyshev polynomial on $[0,r]$ has sup norm $2(r/4)^n$ for $n\ge1$. This upper bounds $B_n$. On any interior interval of length $L$ where the density exceeds $c>0$, the monic polynomial of smallest unweighted squared integral is the rescaled Legendre polynomial, by orthogonality. Its leading coefficient before making it monic is $\binom{2n}{n}/L^n$, and its squared norm is $L/(2n+1)$. Thus

$$
\sqrt{\frac{cL}{2n+1}}\frac{L^n}{\binom{2n}{n}}\le B_n\le 2(r/4)^n .
$$

Take $n$th roots and then let $L$ increase to $r$. This proves $B_n^{1/n}\to r/4$ independently of how little weight there is near the edge.

For the arithmetic mean, use $s_\pm=\sum_{j=0}^n(\pm1)^j u_j$. On the cyclic subspace $0\le Q\le rI$. Therefore

$$
4\sum_{j=1}^n b_j
=\langle s_+,Qs_+\rangle-\langle s_-,Qs_-\rangle\le(n+1)r .
$$

The geometric mean bounds the arithmetic mean from below. Both converge to $r/4$. In fact $z_j=4b_j/r$ lies in $(0,2]$ by $\|Q-rI/2\|\le r/2$ on the cyclic subspace. The inequality $z-1-\log z\ge(z-1)^2/8$ on that interval shows that the mean square deviation from $r/4$ tends to zero as well.

This already gives the exact threshold in terms of **average** quantum flexibility,

$$
\boxed{\displaystyle
\bar b=\lim_{n\to\infty}\frac1n\sum_{j=1}^n b_j,\qquad
\Gamma=-\frac{\log(4\bar b)}{\tau}.}
$$

## 4. A stronger pointwise statement

The [Denisov–Rakhmanov theorem, as stated by Simon, Theorem 1.4.2](https://assets.press.princeton.edu/chapters/s9377.pdf#page=19) gives the individual limits. On the cyclic subspace rescale to $4Q/r-2I$. Its Jacobi matrix has essential spectrum $[-2,2]$, with absolutely continuous density positive almost everywhere there by §2. The theorem gives off-diagonals tending to one and diagonals tending to zero in this normalization. Undo the rescaling,

$$
\boxed{\displaystyle b_n\longrightarrow r/4,\qquad a_n\longrightarrow r/2.}
$$

Consequently, a fixed deficit $b_{n_j}\le 1/4-\epsilon$ with $0<\epsilon<1/4$ along **any unbounded sequence** of orders gives, under the additional [total translation charge hypotheses](prior-art.md),

$$
\boxed{\displaystyle
m\ge \frac{\Gamma}{2}\ge-\frac{\log(1-4\epsilon)}{2\tau}>0.}
$$

The elementary mean proof works independently of the quoted theorem when a deficit is established for averages. Neither proof supplies a convergence rate.

## 5. The inverse test reduces to a prescribed sequence from one source

The [quantum framework, §5](../../../quantum/readme.md) asks for uniform approximate solutions of the transfer equation on the vacuum complement. Write $\Delta=I-Q$. Here the total-charge argument lets us reduce the sufficiency test to one particular sequence. This does not require the stress to be cyclic for the entire field theory.

Put $h_n=s_+/\sqrt{n+1}$ with $s_+$ from §3. Since

$$
0\le \langle h_n,(rI-Q)h_n\rangle
\le r-\frac4{n+1}\sum_{j=1}^n b_j\longrightarrow0,
$$

and $(rI-Q)^2\le r(rI-Q)$ on the cyclic subspace, we get $\|\Delta h_n\|\to1-r$. This uses the elementary mean proof alone. There is also a simpler sequence $h_n=Q^n y/\|Q^n y\|$ with the same limit, by spectral concentration at the endpoint $r$.

Choose **either** sequence. Suppose that for fixed $0\le\varepsilon<1$ and $0<d<1$ there are corrections $z_n$ along unbounded orders with

$$
\|h_n-\Delta z_n\|\le\varepsilon,\qquad
d\|z_n\|\le1-\varepsilon. \tag{R}
$$

The corrections can vary with $n$ and need not belong to the stress subspace. By duality,

$$
1\le\varepsilon+\|\Delta h_n\|\|z_n\|
\le\varepsilon+\|\Delta h_n\|(1-\varepsilon)/d .
$$

Therefore $1-r\ge d$. Conversely if $1-r\ge d$, the inverse of $\Delta$ **on the cyclic subspace** exists with norm at most $1/d$, and $z_n=(1-\varepsilon)\Delta^{-1}h_n$ works at every order. Thus the optimal $d$ for this family is exactly $1-4\bar b$ (zero meaning no positive price works).

Under the [additional charge assumptions](prior-art.md), the resulting bound on the entire vacuum sector is

$$
\boxed{\displaystyle
m\ge-\frac{\log(1-d)}{2\tau},\qquad
\|(\Delta|_{\Omega^\perp})^{-1}\|\le\frac1{1-\sqrt{1-d}}.}
$$

Indeed $e^{-m\tau}\le e^{-\Gamma\tau/2}=\sqrt r$. The factor of two comes from the translation argument alone. The transfer inverse on the measured subspace is an exact equivalence with a detector gap. Verifying (R) without assuming that inverse remains the dynamical task.

**Why one unchanging state is insufficient.** For Maxwell, $w(E)$ is proportional to $E^7$. At each fixed $T>0$ the centered stress vector $y$ has a finite exact repair, since

$$
\|\Delta^{-1}y\|^2
=\frac{\int_0^\infty E^7 e^{-TE}(1-e^{-\tau E})^{-2}\,dE}
{\int_0^\infty E^7 e^{-TE}\,dE}<\infty .
$$

The integrand at zero behaves as $E^5/\tau^2$. At increasing preparation time $T$ the norm grows as $T/(\sqrt{42}\,\tau)$ by scaling $u=TE$. A fixed source has a repair at each finite time, but the cost cannot stay bounded.

### Can all test insertions be confined to a fixed time interval?

Yes at the level of linear span, with a possible large cost in the source coefficients. For any fixed open interval $I\subset(0,\infty)$ the closed linear span of $e^{-sH}y$, $s\in I$, equals the entire cyclic subspace of $Q$ generated by $y$. Each vector lies there by the functional calculus for $Q^{s/\tau}$. If a vector is orthogonal to them, $\langle v,e^{-sH}y\rangle$ is analytic for $\operatorname{Re}s>0$ and zero throughout that half-plane by the identity theorem. It vanishes at all positive integer multiples of $\tau$ and at zero by continuity. This proves density.

Consequently, a uniform bound of the form (R) for **all normalized finite combinations** of just these stress insertions in $I$ suffices. The dual estimate $\|\Delta h\|\ge d$ passes to the closure. Even a sequence of normalized combinations converging in distance to the chosen $h_n$ suffices. This concerns a fixed interval of Euclidean preparation times. It does not impose spatial locality on the repairs.

**The coefficient cost necessarily diverges for a bounded interval.** Both sequences $h_n$ converge weakly to zero. Indeed $\|(rI-Q)h_n\|\to0$ and $rI-Q$ has dense range on the cyclic subspace since §2 excludes an atom at $r$. The normalized vectors $y_{T+2s}$ for $s$ in the closure of a bounded $I$ form a compact set. Thus $\sup_{s\in I}|\langle h_n,y_{T+2s}\rangle|\to0$. If $\|\sum c_j y_{T+2s_j}-h_n\|\le\alpha<1$, then

$$
\sum_j|c_j|\ge\frac{1-\alpha}{\sup_{s\in I}|\langle h_n,y_{T+2s}\rangle|}.
$$

For Maxwell and the direct sequence $h_n=y_{T+2n\tau}$ the overlap is $[2\sqrt{T_n S}/(T_n+S)]^8$, with $T_n=T+2n\tau$, $S=T+2s$. Hence the cost grows at least as a constant times $n^4$ for fixed accuracy. In the terminology of the quantum framework, the infinite family gives exact observability on the cyclic space while the finite-accuracy price of reproducing these directions diverges.

## 6. What the calculation asks of quantum rigidity

The rank grows by one at every step in both cases. Counting new directions cannot distinguish a massless continuum from a massive one. Their **normalized amplitudes** distinguish them asymptotically. In this precise sense, greater cost of accessing new directions measures the mass threshold.

For an independent dynamical estimate one can seek explicit approximants $p_n$ of degree below $n$ satisfying

$$
\|Q^n y-p_n(Q)y\|\le C\big((1-\delta)/4\big)^n
$$

for fixed $0<\delta<1$ and unbounded $n$. This implies $m\ge-\log(1-\delta)/(2\tau)$ with the same charge hypotheses. Choosing a Chebyshev polynomial on a shortened spectral interval would already assume the desired information. A useful construction must instead get its improvement from a feature of the gauge dynamics.

**Order of limits.** At fixed $n$, use the infinite-volume continuum physical correlations at $T,T+\tau,\ldots,T+2n\tau$, or control their approximation with uniform errors. Only then take $n$ large. Finite-volume recurrences, finite state-space termination and finite numerical precision can all fake a small residual. The [matched examples](quantum-tests.md) can reproduce any prescribed finite collection of these Gram entries, including the leading short-distance anomaly, while having different limiting residuals.

### A numerical check with a misleading first step

Take $T=\tau=1$ and the scalar correlation models $D(t)=r^t t^{-8}$. The first is the Maxwell time dependence, the second is an artificial shift of the energy measure by $-\log(0.76)$. These test the recursion independently of any interacting field theory. Form $G_{ij}=r^{i+j}/(1+i+j)^8$ up to $i,j=48$. With 140 decimal digits of working precision, Cholesky factorization $G=LL^\top$ gives $b_n=L_{nn}/L_{n-1,n-1}$.

| Model | $b_1$ | $b_4$ | $b_{12}$ | $b_{24}$ | $b_{48}$ | Exact limit |
|---|---:|---:|---:|---:|---:|---:|
| Maxwell, $r=1$ | 0.011711 | 0.169386 | 0.234626 | 0.245514 | 0.248783 | 0.250000 |
| Shifted, $r=0.76$ | 0.008901 | 0.128733 | 0.178316 | 0.186590 | 0.189075 | 0.190000 |

The first residual in the gapless example is much smaller than the limiting residual of the gapped one. Even the forty-eighth order would give a spurious positive gap if mistaken for the limit. The second row is exactly $0.76$ times the first before rounding, since multiplying the transfer operator by a scalar preserves the orthonormal directions.
