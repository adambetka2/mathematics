# Correcting a Wilson bridge over a finite physical time

**Paper derivation for review.** On finite spatial tori, uniformly in their size, the four-dimensional $SU(2)$ Wilson transfer operator satisfies the following estimate. Write $\beta_t>0,\ \beta_s\ge0$ for the coefficients of the **half trace** on temporal and spatial faces. For an integer $b\ge1$ assume

$$
q=\left(\frac{2\beta_t}{2\beta_t+3}\right)^b\le 1/100,
\qquad b\beta_s\le 1/100 .
$$

Then the largest nonvacuum eigenvalue relative to the Perron eigenvalue satisfies

$$
\boxed{\quad \lambda_{\rm exc}/\lambda_0
\le \exp[-b^{-1}\operatorname{arcosh}(500/437)] .\quad} \tag{1}
$$

The block may grow linearly with $\beta_t$. For example take $\beta_t=1/a_t$, $\beta_s=c a_t$ in fixed units and $b=\lceil\log(100)/\log(1+3/(2\beta_t))\rceil$. If $0\le c<3/(200\log100)$, both tests hold for small $a_t$ and the lower limit of the rate in these units is at least $3\operatorname{arcosh}(500/437)/(2\log100)$. This is a highly anisotropic strong spatial coupling regime. Spatial refinement, identification of a continuous-time generator, survival and the isotropic weak-coupling problem remain open here.

The proof below controls actual finite Wilson integrals. It does not assume a coarse Wilson action or a comparison of transfer spectra. The [existing time blocking calculation](../ym/lattice.md) instead tracks selected plaquette readings and effective couplings. A second test below uses local divergence equations and averages over the two adjacent boundaries. It is a possible replacement for the estimates by absolute values used to get (1).

## Transfer and the two-step bridge

Use a finite three-dimensional spatial torus with side lengths at least three, and spatial link configuration space $X=(S^3)^E$ with product normalized Haar measure. Represent $SU(2)$ by unit quaternions, $p(U)=\operatorname{Re}\operatorname{tr}(U)/2$. For the spatial plaquette sum $V$ put

$$
K(x,y)=\exp\!\left[\tfrac{\beta_s}2(V(x)+V(y))
             +\beta_t\sum_{e\in E} x_e\cdot y_e\right].
$$

Setting temporal links to the identity along an open time interval gives this kernel. Integrating a layer of temporal links averages one argument over spatial gauge transformations. Thus the physical kernel is $K P=P K$, for $P$ the orthogonal average over the slice gauge group. All factors are gauge equivariant. The ring with unprojected $K$ used below is an auxiliary trace, distinct from the periodic Wilson trace with its remaining holonomy integral. See [Lüscher on the transfer matrix](https://luscher.web.cern.ch/luscher/lectures/LesHouches88.pdf#page=8).

$K$ is positive semidefinite by the tensor-power expansion of the dot-product exponential. It has a strictly positive smooth kernel on a compact space. The top eigenfunction can be taken strictly positive by replacing it with its modulus and applying $K$. Strict positivity rules out a sign-changing eigenfunction at the top and gives simplicity. Gauge equivariance then makes it invariant. A bound on the full orthogonal complement passes to the gauge-invariant sector.

Write $K_b$ for the kernel of $K^b$. All times in the following ring are separated by $b$ steps. Given two neighbor configurations $x,y$, the central slice has law

$$
\nu_{x,y}(dz)=K_b(x,z) K_b(z,y)\,dz/K_{2b}(x,y).
$$

On an even ring with density proportional to the product of successive $K_b$'s, conditioning on either parity makes the other slices independent bridges. Let $C$ denote conditional expectation from odd functions to even functions, and $C^*$ its reverse.

**Transfer lemma.** Suppose for every sufficiently long even ring both maps contract a seminorm by a factor $0<c<1$. The seminorm may depend on the ring but must be finite on smooth functions and vanish only on constants. Then
$$
m_{\rm lat}:=-\log(\lambda_{\rm exc}/\lambda_0)
\ \ge\ b^{-1}\operatorname{arcosh}(1/c). \tag{2}
$$

Indeed $C,C^*$ are compact integral operators with smooth kernels on each finite ring because all densities are smooth and strictly positive. Every nonzero singular value on the centered space has smooth singular vectors. Applying the seminorm twice bounds that value by $c$. Thus every centered odd-even correlation coefficient is bounded by $c$.

To read off a transfer eigenvalue $\lambda>0$ below $\lambda_0$, take $f=\psi_\lambda/\psi_0$ with real orthonormal eigenfunctions. At fixed spatial size, send the ring length to infinity for a fixed finite window. The normalized powers of $K_b$ converge to the Perron projector in trace norm, since the kernel is Hilbert–Schmidt and the squared eigenvalues are summable. The limiting process has stationary law $\psi_0^2 dx$, centered $f$ of variance one and autocorrelation $\rho^{|j|}$ for $\rho=(\lambda/\lambda_0)^b$. Now sum $f$ over $N$ even and $N$ odd consecutive positions of their respective parity, and send $N$ to infinity. Dividing by $N$, each variance tends to $(1+\rho^2)/(1-\rho^2)$ and the covariance to $2\rho/(1-\rho^2)$. Hence $2\rho/(1+\rho^2)\le c$, proving (2). The order of these limits requires no uniform rate of approach to equilibrium.

## A bound by changing one whole temporal strand

For a smooth function $g$ of the midpoint let $\delta_e g$ be its maximum oscillation when only link $e$ changes. Measure size by $\sum_e\delta_e g$, also summing over slices on a ring. If changing each endpoint link $j$ has effect at most $\sum_e B_{ej}\delta_e g$ on the bridge mean with a common nonnegative matrix of row sums at most $\kappa$, the same estimate holds in product bridges by conditioning on the others. Each midpoint has two ends. Summing yields $c=2\kappa$ in (2).

**Free strand.** With spatial coupling zero, a single link runs a random walk with Haar density proportional to $\exp(\beta_t p)$. Its $b$-step density $r_b$ satisfies

$$
|r_b-1|\le S(q):=\sum_{n\ge1}(n+1)^2 q^n
=\frac{1+q}{(1-q)^3}-1 .
$$

Here is the bound in detail. The character of dimension $n+1$ at angle $\theta$ is $\sin((n+1)\theta)/\sin\theta$. Integrating against the class measure $2\sin^2\theta\,d\theta/\pi$ gives the normalized Fourier multiplier $I_{n+1}(\beta_t)/I_1(\beta_t)$ by the cosine integral and Bessel recurrence. Its $b$-th power multiplies $(n+1)\chi_n$ in the convolution density. For integer $j\ge1$ the successive ratio $I_{j+1}(u)/I_j(u)$ is the mean of $t$ under density proportional to $e^{ut}(1-t^2)^{j-1/2}$ on $[-1,1]$ by differentiating the integral for $u^{-j}I_j(u)$. Increasing $j$ reweights by $1-t^2$ while the conditional mean given $|t|$ is $|t|\tanh(u|t|)$, so the ratios decrease. For the first ratio $m$, integrating the derivative of $e^{ut}(1-t^2)^{3/2}$ gives $3m=u E(1-t^2)\le 2u(1-m)$. This proves the claimed summable majorant.

Use total variation $\sup_A|\mu(A)-\mu'(A)|$. A log-density difference of oscillation at most $d$ gives TV at most $\tanh(d/4)$ by bounding the likelihood ratio between $l,h$, maximizing $(1-l)(h-1)/(h-l)$ subject to $h/l\le e^d$. For a free midpoint with one end changed only one $r_b$ factor changes, so TV is at most $S(q)$ when $S(q)<1$.

**Interacting strands.** In the pinned interval of length $2b$, group the $N=2b-1$ internal links above each spatial edge into one variable. Its conditional law is the free bridge tilted by at most four spatial plaquettes per internal time. Thus the midpoint marginal differs from the free one in TV by at most $\tanh(2N\beta_s)$. At fixed other strands, changing an end of this strand changes its midpoint law by at most
$$
\alpha=S(q)+2\tanh(2N\beta_s).
$$

Let $m_{ij}$ count spatial faces shared by distinct edges, zero on the diagonal. Changing strand $j$ changes the conditional of strand $i$ in TV by at most $C_{ij}=N\beta_s m_{ij}$ since the log difference has oscillation at most $4N\beta_s m_{ij}$. The row sums are at most $\delta=12N\beta_s$. Fix $\delta<1$ and write $D=(I-C)^{-1}$.

Compare two pinned laws differing only in the left endpoint of edge $j$. For any function $F$ of the strands the mean difference is at most $\sum_i D_{ij}\delta_i F$, using full-strand oscillations here. To see this, start a pair of random-scan Gibbs chains in their respective stationary laws. Update the same uniformly chosen strand by maximal coupling. The mismatch vector $p$ satisfies $p'\le(1-1/|E|)p+(Cp+e_j)/|E|$. Iteration gives $\limsup p\le D e_j$, and telescoping gives the bound.

A direct application loses the full unit contribution from strand $j$. First integrate that strand conditionally, writing $P_j$ for this operation. The change of $P_jg$ at fixed other strands costs at most $\alpha\delta_jg$. For the remaining change of measure, $\delta_j P_jg=0$ and $\delta_i P_jg\le\delta_i g+C_{ji}\delta_jg$ for $i\ne j$. Thus
$$
|\Delta_j \nu g|
\le \alpha\delta_j g+\sum_{i\ne j}D_{ij}\delta_i g
       +(CD)_{jj}\delta_jg .
$$
Since $CD=D-I$, take $B=\alpha I+D-I$ and
$$
\kappa\le S(q)+2\tanh(2N\beta_s)+\delta/(1-\delta).
$$
The assumptions of (1) give $S(q)<0.041$, the tilt contribution at most $0.08$ and $\delta\le0.24$. Hence $\kappa<0.437$, proving (1). The comparison controls all generated interactions inside the time slab, at a cost that grows with its thickness.

## A local right inverse with two adjacent bridges averaged

There is a second, sufficient test with no small-coupling assumption. It concerns a fixed span of four blocks in time, retaining the whole spatial slice. It can use either $K$ or the gauge-projected kernel. Work in the product round metric. Seek measurable tangent maps $U_L(x,z,y):T_xX\to T_zX$ and $U_R:T_yX\to T_zX$ solving, for every smooth $g$ and tangent $v$,
$$
\partial_{x,v}\nu_{x,y}g
=\operatorname{Cov}_{\nu_{x,y}}(g,\partial_{x,v}\log K_b(x,z))
=\int\langle \nabla g(z),U_L(x,z,y)v\rangle\,d\nu_{x,y},
$$
and similarly on the right. These are weighted divergence equations for specific centered scores. At fixed size the weighted Poisson equation on a compact connected manifold gives a gradient solution. The size of the correction matters.

Given $z_-,z,z_+$, independently draw $x\sim\nu_{z_-,z}$ and $y\sim\nu_{z,z_+}$. A sufficient estimate is
$$
M=\sup_{z_-,z,z_+}\left\|E_{x,y}
 [U_L U_L^*+U_R U_R^*](x,z,y)\right\|_{\rm op}<1/2. \tag{3}
$$
In (2) take $c=\sqrt{2M}$ or any slightly larger number below one. Indeed differentiate $Cg$ at each even slice. The two adjacent odd slices contribute the conditional mean of two transposed maps applied to the respective gradients of $g$. Jensen and $|a+b|^2\le2(|a|^2+|b|^2)$ bound the integrated squared gradient by twice the sum of the two squared terms for each odd slice. Now condition on **all odd slices**. The even slices immediately beside it have exactly the independent laws in (3). The bound is $2M\,E|\nabla g|^2$. The reverse direction is identical. This proves contraction in the gradient seminorm, with no global Poincaré constant assumed.

As a check, for a stationary scalar Gaussian chain of one-block correlation $\rho$, the conditional midpoint mean is $\rho(x+y)/(1+\rho^2)$ with constant variance. Both maps are multiplication by $\rho/(1+\rho^2)$. The resulting $c=2\rho/(1+\rho^2)$ gives the exact decay rate. This calculation checks the constants independently of compactness.

**A weak-coupling obstruction.** A different test would require
$\int |U_L v|^2\,d\nu_{x,y}\le\kappa^2|v|^2$ at every pair of endpoints with $\kappa<1/2$, and the analogous right inequality. It gives $c=2\kappa$ by conditional Cauchy–Schwarz for each midpoint and adding the two contributions at each end. It interchanges where we average and where we take suprema compared with (3). At $b=1$ in the unprojected temporal gauge choose $y=-x$ on every link. The temporal fields cancel. Under the residual three-dimensional gauge-invariant law every single link has Haar marginal. For a unit tangent at one link take $g(z)=v\cdot z_e$. The left derivative of its mean is $\beta_t/4$ while $E|\nabla g|^2=3/4$. Thus $\kappa\ge\beta_t/\sqrt{12}$, defeating this route for $\beta_t\ge\sqrt3$, regardless of $\beta_s$ or volume. This uses a gauge-dependent test and exceptional endpoints. It does not rule out (3), a wider slab, or a projected estimate.

## Why thicker slabs alone fail at isotropic weak coupling

There is a stronger obstruction for **full-strand TV comparison** than the divergent upper estimate above. At $\beta_s=\beta_t=\beta$, every $b\ge1$ admits pinned endpoints for which each of four distinct entries in one row of the *optimal worst-case single-strand influence matrix* is at least

$$
\boxed{1-\big(2000\,e^{-29\beta/100}\big)^{2b-1}.} \tag{4}
$$

In particular the row sum exceeds two for $\beta\ge30$ at **every** thickness. This is a conservative threshold. The test concerns full internal paths in temporal gauge. It does not bound the best influence of a midpoint after integrating other strands.

**Construction.** Pin the chosen edge to $+1$ and $-1$ at the two ends of the interval. Use one of the four opposite parallel strands in the incident spatial faces as the changed variable. At each internal time set all transverse links to the identity. The other three parallel links can be assigned three unit quaternions on a circle summing to zero. This works independently at all times. Each spatial face contributes the dot product of the chosen link with its opposite. Changing the fourth parallel strand from $+1$ to $-1$ throughout therefore gives two actual single-strand conditional laws

$$
d\mu_\pm= Z_\pm^{-1}\exp\left[\beta\sum_{s=0}^{N} z_s\cdot z_{s+1}
                   \ \pm\beta\sum_{s=1}^N \operatorname{Re} z_s\right]\prod_{s=1}^N dz_s,
\qquad z_0=1,\quad z_{N+1}=-1,\quad N=2b-1 .
$$

The four comparisons can have different surrounding configurations with the same pins, as required for entrywise suprema. All these configurations belong to the support of the finite positive density. Continuity also gives the same lower bounds on essential suprema.

Reverse the strand and negate each link. This exchanges the laws and gives $Z_+=Z_-$. With $Z_0$ denoting the partition integral omitting the field term, the affinity $\int\sqrt{d\mu_+d\mu_-}$ is exactly $Z_0/Z_+$. Since the smaller density is bounded by the geometric mean, $\mathrm{TV}(\mu_+,\mu_-)\ge1-Z_0/Z_+$.

The cap $\operatorname{Re} z\ge0.99$ has Haar measure at least $1/2000$ by integrating $2\sqrt{1-t^2}/\pi$ and using $1+t\ge1.99$. Inside the cap each link is within Euclidean distance $\sqrt{0.02}$ of the identity, so two cap links have dot product at least $0.96$. Restricting all internal links to this cap gives, for $N\ge3$,

$$
\frac{Z_+}{Z_0}\ \ge\ 2000^{-N}
 \exp\{\beta[0.99N+0.96(N-1)+0.99-1-(N+1)]\}
 \ \ge\ 2000^{-N} e^{0.29\beta N}.
$$

For $N=1$ the temporal terms cancel identically, giving the stronger exponent $0.99\beta$. This proves (4). The mechanism is the ability of a single surrounding strand to select between two opposed fields even when the interval is long. A different gauge, integration of whole spatial patches, or averaging before the norm changes the test.

## Scope and prior work

The current task for isotropic weak coupling is to estimate (3) or an alternative at $b$ comparable to a fixed physical time in lattice units. The small parameter $b\beta_s$ of (1) then diverges. No multiplication of successful short-distance estimates repairs this loss. The proof here is on paper. The [script](../../quantum/experiments/wilson_slabs.py) checks constants and solvable controls, with no Monte Carlo or continuum inference.

[Shen, Zhu and Zhu](https://arxiv.org/abs/2204.12737) prove strong-coupling functional inequalities and decay. [Eriksson, §4 and Eq. 27](https://airr.science/papers/ARR-2026-2PP2F51Q8488RAMM/versions/v1/ARR-2026-2PP2F51Q8488RAMM-v1.pdf#page=17) reports a one-link axial-gauge estimate up to isotropic $\beta_W=\sqrt3/7$ in the half-trace convention. That preprint is unreviewed. Its isotropic interval is much larger than the one given by (1). The purpose of (1) is the independent treatment of arbitrarily long temporal strands at positive spatial coupling. We make no priority claim.
