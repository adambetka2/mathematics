# A local resampling test at physical scale

[Gaussian bridge](gaussian-bridge.md) · [Refinement](refinement.md) · [Conditional links](heat-bath.md)

**Paper result.** On the stationary $SU(2)$ Wilson cylinder, a source which barely changes in a block of $n$ physical transfer steps must also barely change under $O(n^2)$ rounds of the local resampling rule below. The constant is independent of coupling, spatial size, support and angular degree. Showing that the resampling actually changes every surviving centered source by a fixed fraction is open.

## One link

A link conditioned on all other links has probability density proportional to $e^{k\cos\theta}$ on $S^3$, with polar axis along its staple field and $k$ the length of that field. In the isotropic model $k\le6\beta$. The weighted gradient Poincaré gap satisfies
$$
 \lambda(k)\ge\max(3,k+1/2).
$$

To see this, separate the spherical harmonics of $S^2$ in polar coordinates. Put $\rho_d=\sin^d\theta\,e^{k\cos\theta}$. For a nonconstant angular mode its energy dominates
$$
 \int_0^\pi \left[v'^2+(2\csc^2\theta+b k\cos\theta)v^2\right]\rho_2\,d\theta
$$
with $b=0$, since the first positive eigenvalue on $S^2$ is two. For the first nonconstant radial eigenfunction $u$, differentiate $-u''-(2\cot\theta-k\sin\theta)u'=\lambda u$. The same form with $b=1$ on $v=u'$ equals $\lambda\int v^2\rho_2$. Smooth eigenfunctions exist by compact ellipticity. In both cases $v$ vanishes at the poles.

In an integrated quadratic form with weight $\rho_d$, completing the derivative square to $(v'-c k\sin\theta\,v)^2$ adds to the remaining potential
$$
 c(1-c)k^2\sin^2\theta-(d+1)c k\cos\theta .
$$
For the radial case $b=1$ take $c=1/3$. The cosine term cancels, and the reciprocal and direct sine squares together give at least $4k/3$. For the other bound substitute $v=\sin\theta\,w$ first. Integration by parts gives the form with weight $\rho_4$ and potential $3+(1+b)k\cos\theta$. Take $c=(1+b)/5$ to leave at least three. All boundary terms vanish by smoothness.

The angular estimate sharpens by an exact identity,
$$
 \int (v'^2+2\csc^2\theta\,v^2)\rho_2\,d\theta
 =\int\left[(v'-\csc\theta\,v)^2+
 \left(k+\frac1{1+\cos\theta}\right)v^2\right]\rho_2\,d\theta .
$$
Indeed $(\rho_2\csc\theta)'/\rho_2=\cos\theta/\sin^2\theta-k$. This gives $k+1/2$. In the radial case $\max(3,4k/3)\ge k+1/2$ as well.

## Parallel local changes

Take even spatial periods at least four and infinite time, or an even periodic time lattice of length at least four. A link's color is its orientation and the parity of the sum of its starting coordinates. No plaquette meets a color twice. Choose one of the eight colors uniformly. Within any fixed update region resample each link of that color independently from its conditional law with probability
$$
 p_e=\min\left(1,\frac{\max(3,k_e+1/2)}{3\max(1,\beta)}\right).
$$
Otherwise leave it in place. The update region can be the full lattice. Each decision uses only the exterior of its color. Write $Q$ for the Markov operator of one such round in the **unfixed** Wilson path measure. On the cylinder this means reinstating the temporal links and gauge frames. Gauge-invariant observations have the temporal-gauge correlations.

Conditional on the exterior the update is a product of positive contractions $(1-p_e)I+p_e P_e$, where $P_e$ averages the link. Thus $0\le Q\le I$ in operator order. Bounding the loss of the product by the sum of the losses, then using the one-link estimate, gives
$$
 \langle Y,(I-Q)Y\rangle\le
 \frac{1}{24\max(1,\beta)}\sum_e\mathbb E|\nabla_eY|^2 .
$$
Cylinder tests involve finitely many derivatives. The choice of update probability cancels the variable one-link bound even when staples nearly cancel.

## A consequence for every physical source

Work on the stationary cylinder. Take centered gauge-invariant $f$ of norm one, $L=f(X_0)$ and $r_n=\langle f,T^n f\rangle$. Put $U=Y/n$ for the lifted sum of [Section 3](gaussian-bridge.md#3-one-physical-block-no-temporal-multiplicity-assumption), returned to unfixed coordinates. Each summand has norm at most one. Hence $\|U\|\le1$, $\langle L,U\rangle=r_n$ and $\|L-U\|^2\le2(1-r_n)$. The spatial and temporal derivative count there gives
$$
 \langle U,(I-Q)U\rangle
 \le\frac{8\sum_i\mathcal E(g_i)}{24\max(1,\beta)n^2}
 \le\frac{1-\|T^n f\|^2}{6n^2}.
$$
By $0\le I-Q^N\le I$ and $I-Q^N\le N(I-Q)$, use the triangle inequality for its square root on $L=(L-U)+U$. This yields
$$
 \boxed{\quad 1-\langle L,Q^N L\rangle
 \le 2\left(1+\sqrt{N/6}/n\right)^2(1-r_n).\quad}
$$
This compares resampling time with Euclidean transfer time. The updates can be confined to a prescribed physical region. The source $L$ itself can depend on an entire spatial slice.

In particular suppose $an\to\tau>0$, $N\le D n^2$ and the left side stays at least $\eta>0$ for the normalized representatives of a dense centered domain with the required physical norm and correlation limits. Then the one-block theorem gives a lower rate
$$
 -\tau^{-1}\log\left(1-\frac{\eta}{2(1+\sqrt{D/6})^2}\right).
$$
A lower bound on decorrelation of a bare insertion before propagation would not justify this step. Nothing here proves $\eta>0$ uniformly, constructs the continuum, or compares a periodic source directly with the stationary one.

## Two-sided lifts and a local correction with a measured price

There is a stronger comparison which also permits **independent trial corrections at individual links**. Work on the stationary cylinder, take $n\ge1$ and drop the normalization of $f$. Write
$$
 L=f(X_0),\qquad g=T^n f,\qquad b=\|g\|^2,\qquad w=\|T^n g\|^2 .
$$
Use the preceding $n$-bond average with **input $g$** on the future side of zero. Call this $u$, its reflected copy $v$ and their average $V$. Both conditional means given $X_0$ are $T^n g$. The two sides are conditionally independent and $T$ is symmetric. Hence
$$
 \langle L,u\rangle=\langle L,v\rangle=b,\qquad
 \langle u,v\rangle=w,\qquad
 \|V\|^2\le(b+w)/2 .
$$
In the combined average there are $2n$ bonds with weight $1/(2n)$. Each spatial slice still occurs at most twice, including the central slice. Thus the bound for all squared gradients is $8\cdot 2\cdot(\beta/2)(b-w)/(2n)^2=2\beta(b-w)/n^2$. Writing $D_j(Y)=\langle Y,(I-Q^j)Y\rangle$ gives
$$
 \|L-V\|^2+(b-w)/2\le\|L\|^2-b,\qquad D_1(V)\le (b-w)/(12n^2).
$$
For $N>0$ take $a_*=N/(6n^2)$. The quadratic form inequality
$$
 a_* D_N(L)\le(1+a_*)\big(a_*\|L-V\|^2+D_N(V)\big)
$$
follows by expanding $D_N(a_*(L-V)-V)\ge0$ and using $D_N(L-V)\le\|L-V\|^2$. Since $D_N(V)\le N D_1(V)$, we obtain
$$
 \boxed{D_N(L)\le\big(1+N/(6n^2)\big)\big(\|f\|^2-\|T^n f\|^2\big).}
$$
This compares local resampling with the physical correlation at **$2n$**. With $an\to\tau$ and $N\le D n^2$, a fractional resampling loss of $\eta$ on matched representatives therefore gives a limiting lower rate $-\log(1-\eta/(1+D/6))/(2\tau)$ under the same density and convergence hypotheses.

### Direct local trials

Choose finitely many links in space and time. On each choose a real square-integrable trial $z_e$ with $P_e z_e=0$. One can take $z_e=h_e-P_e h_e$ with local $h_e$, adding just its staple neighborhood. The trials may overlap, use different time slices, and depend on the source. Set $Z=\sum_e z_e$. The one-link bound and the combined gradient estimate give
$$
 \sum_e\mathbb E[p_e(V-P_e V)^2]
 \le\frac{2(b-w)}{3n^2}.
$$
Since $\mathbb E[z_e P_e V]=0$, weighted Cauchy–Schwarz bounds $|\langle Z,V\rangle|^2$ by this quantity times $\sum_e\mathbb E[z_e^2/p_e]$. Write $b=\langle L-Z,V\rangle+\langle Z,V\rangle$. Bound twice the first term by $\|L-Z\|^2+\|V\|^2$ and twice the second by $(b-w)/2$ plus the price below. This proves
$$
 \boxed{\quad\|T^n f\|^2\le
 \left\|f(X_0)-\sum_e z_e\right\|^2+
 \frac{4}{3n^2}\sum_e\mathbb E\frac{z_e^2}{p_e}.\quad}
$$
Each trial leaves every reading off its own link unchanged to first order. Together the trials may approximate a prescribed state. Their cost adds without an independence assumption. All cross terms in the **error** must be retained. No evaluation of the auxiliary lifts is needed to test a proposed correction.

For example, one can take a list $z_{ei}$ per link and fit coefficients $c_{ei}$. Form the Gram matrix of these trials plus the block diagonal penalty with entries $4\mathbb E[z_{ei}z_{ej}/p_e]/(3n^2)$ within each link. Write $M$ for the resulting matrix and $s_{ei}=\langle L,z_{ei}\rangle$. The optimal certified decrease is $s^\top M^\dagger s$, by completing the square on the complement of the null space. A null combination vanishes in the path norm, hence is orthogonal to $s$. For normalized sources a common decrease $\delta\in(0,1)$ at $an\to\tau>0$ implies mass at least $-\log(1-\delta)/(2\tau)$ with matched norms and propagated norms on a dense domain. No such common decrease is proved here.

The [support and cost theorem](correction-radius.md) converts a gain from arbitrary link trials to a gain in a bounded physical neighborhood of the source. It also proves a necessary price in every time slab.

## Verification

The [Lean module](../../quantum/lean/gromov/quantum/local_sweep.lean) checks positivity and loss of repeated updates, the reflected norm calculation, the two-sided comparison, and the final correction inequality from the stated Hilbert space inputs. The sphere estimates, Wilson lift identities, link counting, and application to the Gibbs measure are paper proofs. The [statement audit](../../quantum/lean/gromov/quantum/local_sweep/statement_audit.lean) gives the exact hypotheses. Run the module verification from the math directory with `./verify.sh local-sweep`.
