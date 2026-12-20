# A local compensation through the entire spatial interpolation

[Slab angle](slab-angle.md) · [Thermal test](thermal.md) · [Wilson strands](wilson-slabs.md) · [Checks](../../quantum/experiments/slab_interior.py)

**Paper derivation for review.** There is a choice of one quarter of the spatial links such that every spatial face contains exactly one chosen link. Conditional on the remaining links, the chosen ones form independent one-dimensional chains in arbitrary linear fields. This gives two estimates for the four-dimensional $SU(2)$ Wilson action.

* On the original [five-band path](slab-angle.md#3-five-bands-with-vanishing-time-moments), one can replace the score in the opposite-slab covariance by explicit local functions of the remaining links. The error in the integrated angle can be made smaller than any fixed inverse power of the time period, including at the intermediate couplings.
* Subtracting these local log partition functions from the action controls the angle along the **whole modified path**, and allows removal of the chosen temporal bonds across its middle. The remaining problem is a seam interaction between the two histories of the remaining spatial links. Its extra terms are log inner products of one-link boundary distributions. Dropping these terms without estimating their effect would leave the comparison with the rank-one endpoint unproved.

The estimates use $t$ lattice steps in time with $at$ fixed and $\limsup\beta/\log t<2/3$. This is a sufficient scaling range for the error analysis. No identification of a continuum trajectory or estimate of its physical mass is assumed. The residual seam bound below is still too large for the thermal test.

## 1. Conditional chains and a uniform bound through three steps

Use the unit sphere of quaternions, half trace and probability Haar. First consider a single chain with factors $e^{\beta q_j\cdot q_{j+1}}$ and arbitrary fields $e^{h_j\cdot q_j}$, $q_j\in S^3$. For a strictly positive kernel $K$ define
$$
 \mathcal D(K)=\sup_{x,x',y,y'}
 \log\frac{K(x,y)K(x',y')}{K(x,y')K(x',y)} .
$$
Endpoint factors cancel. Given any common positive terminal weight, the transition obtained by weighting and normalizing the rows of $K$ has total variation contraction at most $\tanh(\mathcal D(K)/4)$. Indeed the oscillation of the log likelihood ratio of two normalized rows is bounded by the diameter. For a likelihood ratio between $l$ and $H$ with mean one, total variation is at most $(1-l)(H-1)/(H-l)$. Maximizing over $H/l\le e^{\mathcal D}$ gives the claim. Total variation here is $\sup_A|\mu(A)-\nu(A)|$.

A single step gives $\tanh\beta$. The following three-step estimate improves the large-$\beta$ exponent. For $\beta\ge1/2$ and **any** two internal fields let
$$
 K(x,y)=\int e^{\beta(x\cdot u+u\cdot v+v\cdot y)+h\cdot u+k\cdot v}\,du\,dv .
$$
Then
$$
 \boxed{\mathcal D(K)\le 3\beta+2+\log 4.} \tag{1}
$$
This estimate concerns varying the endpoints at fixed fields. Changing the fields along a long strand can still have a large effect, as in [the full-strand obstruction](wilson-slabs.md#why-thicker-slabs-alone-fail-at-isotropic-weak-coupling).

**Two copies.** In the product of two kernels write the pair at position $i=0,1,2,3$ as $p_i+q_i,p_i-q_i$. Thus $q_i\perp p_i$ and $|q_i|^2=1-|p_i|^2$. Condition the two copies of internal product Haar on $p_1,p_2$. The remaining directions of $q_1,q_2$ are independent uniform two-spheres in $p_i^\perp$, by rotation invariance. Null degeneracies can be discarded. Swapping the final endpoints flips just $q_3$. The field factors and all terms involving only the $p_i$ are identical. The two remaining exponents are $2\beta S_\pm$, with
$$
 S_\pm=q_0\cdot q_1+q_1\cdot q_2\ \pm q_2\cdot q_3 .
$$
At fixed $p_i$ and endpoints, $\max S_-\ge\frac12\max S_+$. To see this take maximizing $q_1,q_2$ for the plus sign. Pick a unit $w_1$ orthogonal to $p_1,q_1,p_2$, possible in four real dimensions. Pick a unit $w_2$ in $p_2^\perp\cap q_2^\perp$ maximizing $w_1\cdot w_2$. Projecting $w_1$ onto this space gives
$|q_1||q_2|\, w_1\cdot w_2\ge |q_1\cdot q_2|$.
In $S_-$ use
$$
 q'_1=\tfrac12q_1+\sigma\tfrac{\sqrt3}{2}|q_1|w_1,\qquad
 q'_2=-\tfrac12q_2+\sigma\tfrac{\sqrt3}{2}|q_2|w_2
$$
with a common random sign $\sigma$. Each endpoint term averages to half the original plus term, and the middle one averages to at least half the original. This proves the comparison.

Put $M=\max S_+$. To avoid a growing prefactor, bound only half of the plus exponent by its maximum. The middle term is at most one, and integrating the two endpoint terms over their independent two-spheres gives
$$
 \mathbb E e^{2\beta S_+}
 \le e^{\beta M+\beta}(\sinh(\beta)/\beta)^2
 \le e^{\beta M+3\beta}/(4\beta^2).
$$
Indeed each projected endpoint field has length at most one and a coordinate on the unit two-sphere is uniform on $[-1,1]$. For the minus integral restrict each direction to a spherical cap of probability $a=1/(4\beta)$ around its maximizing direction. The cap mean is $1-a$ times that direction. By independence the two endpoint terms in the conditional mean of $S_-$ each lose at most $a$, and the middle term loses at most $2a$. Jensen therefore gives
$$
 \mathbb E e^{2\beta S_-}\ge a^2 e^{2\beta(M/2-4a)}
 =e^{\beta M-2}/(16\beta^2).
$$
The ratio is at most $4e^{3\beta+2}$ conditionally on the $p_i$. Integration proves (1).

Put
$$
 \rho=\min\{\tanh^3\beta,\ \tanh[(3\beta+2+\log 4)/4]\}
$$
for $\beta\ge1/2$, and use $\rho=\tanh^3\beta$ otherwise. On a collar of $h$ consecutive full-strength temporal bonds, changing one exterior endpoint affects the distribution beyond the collar by at most $\rho^{\lfloor h/3\rfloor}$ in total variation, keeping the other endpoint fixed. Group into triples, absorb all weights ahead into the terminal weight of each transition and multiply the contraction bounds. The single-step argument also works within a triple. Reversal gives the other endpoint. Replacing both pins by free integration costs at most twice this bound, also for the joint law of the whole intervening segment. The estimate is independent of every field and of the interactions **inside** that segment.

## 2. A spatial packing that hits every plaquette

Take the spatial periods even. A positive link starting at $(x,y,z)$ belongs to the set $I$ according to this table.

| Direction | Condition |
|---|---|
| $x$ | $y,z$ even |
| $y$ | $x$ even, $z$ odd |
| $z$ | $x,y$ odd |

For example, an $xy$ face at even $z$ has exactly one selected $x$ link, and at odd $z$ exactly one selected $y$ link. For $xz$ use parity of $y$ and for $yz$ use parity of $x$. Each face is hit once. Hence $|I|=m/4$ with $m$ the number of positive spatial links.

Work in temporal gauge on an open half-period. One may restore temporal links by parallel transport, and the physical operator averages endpoint gauges as in [the Wilson transfer](wilson-slabs.md#transfer-and-the-two-step-bridge). No choice of temporal frame enters the final readings. Keep the unselected links, called spectators below, fixed. For $e\in I$ let $H_{e,j}$ be the sum of the four unit-quaternion transports along the other three edges of each incident spatial face, ordered with the same endpoints as $e$. In particular
$$
 V_j=\sum_{e\in I}H_{e,j}\cdot q_{e,j},\qquad |H_{e,j}|\le4 ,
$$
where $V_j$ is the spatial half-trace sum and $q_{e,j}$ is the selected link. This identity is exact without any small-field restriction.

## 3. The compensated path and the original signed covariance

Use $t=2b$ with $b$ odd, spatial period $3t$, $m=81t^3$, and a central temporal bond from $c=(b-1)/2$ to $c+1$ in the first half. Repeat the same construction in the opposite half. Choose a symmetric profile $d_j=d_{b-j}$ supported in a central interval $J$ containing $c,c+1$, and put $D=\sum_{j\in J}|d_j|$. The five bands with even width $\ell$ give $D=8\ell/3$. Enlarge $J$ on both ends by $h$ steps to an interval $J^+$ strictly inside the half-period.

For $0\le r\le\beta$ change the spatial coefficient to $\beta-rd_j$. Optionally, also change the temporal coefficient on the selected central bonds to $\beta-\alpha r$, with $\alpha=0$ or $1$. Write $W$ for the **negative** derivative of the action exponent in one half,
$$
 W=\sum_j d_j V_j+\alpha\sum_{e\in I}q_{e,c}\cdot q_{e,c+1}.
$$
All other temporal coefficients stay equal to $\beta$.

For each selected link use the free chain integral
$$
 M_e(r)=\int\exp\!\left[
 \sum_{j,j+1\in J^+}(\beta-\alpha r\,\mathbf1_{j=c})q_j\cdot q_{j+1}
 +\sum_{j\in J^+}(\beta-rd_j)H_{e,j}\cdot q_j
 \right]\prod_{j\in J^+}dq_j .
$$
This is a function only of spectator paths in a one-plaquette neighborhood, with temporal transports included. It is gauge invariant by changing the integration variables. Define the local compensation and effective reading by
$$
 \Gamma_r=\sum_{e\in I}\log\frac{M_e(r)}{M_e(0)},\qquad
 U_r=-\partial_r\Gamma_r,\qquad
 \epsilon_h=m(4D+\alpha)\rho^{\lfloor h/3\rfloor}.
$$
Two different conclusions hold.

1. In the original varying law, let $C_r$ be the covariance of the two opposite copies of $W$, and $\widehat C_r$ the covariance of the two copies of $U_r$ in **that same law**. Then
$$
 \boxed{\left|\sqrt{C_r}-\sqrt{\widehat C_r}\right|\le\epsilon_h
 \quad(0\le r\le\beta).} \tag{2}
$$
In particular this applies to the actual five-band law with $\alpha=0$.
2. In each half add $-\Gamma_r$ to the already modified exponent. Let $v_r$ denote its half-period kernel divided by its Hilbert–Schmidt norm. Then
$$
 \boxed{\int_0^\beta\|v'_r\|_{\rm HS}\,dr\le\beta\epsilon_h .} \tag{3}
$$
This includes $\alpha=1$ all the way to deletion of the selected central bonds.

**Proof.** Condition on the spectator histories and the selected links outside $J^+$. The interior is a product of the above chains with an additional endpoint weight at either end of each. This remains true after adding the compensations, since they depend only on spectators. The free conditional mean of the selected summand of $W$ is $-\partial_r\log M_e(r)$, including the derivative of the temporal coefficient. Its absolute integrand is bounded by $4D+\alpha$. The collars and §1 bound the change in this conditional mean by $4(4D+\alpha)\rho^{\lfloor h/3\rfloor}$. Summing gives
$$
 |\mathbb E[W-U_r\mid\text{exterior}]|\le\epsilon_h . \tag{4}
$$
This is uniform in the exterior and in $r$. It applies in particular inside the integral defining the half-period kernel with specified boundary fields.

For a half kernel $B$ and a reflection-symmetric reading $Y$ inside it, let $B[Y]$ denote the unnormalized inserted kernel. The two halves are adjoints and the covariance of opposite copies is
$$
 \frac{\|\operatorname{proj}_{B^\perp}B[Y]\|_{\rm HS}^2}{\|B\|_{\rm HS}^2}.
$$
This is the [Gram calculation](wrapping.md#1-why-the-sign-holds-on-the-diagonal). By (4), $|B[W-U_r]|\le\epsilon_h B$ pointwise, also after the endpoint gauge averages. The triangle inequality in the orthogonal complement proves (2). In the compensated law $B'_r=-B_r[W-U_r]$, proving (3). The subtraction in (4) includes the complete nonlinear conditional partition function, so it accounts for repeated insertions on the same selected chain at every order.

**Physical width.** Given any fixed $p>0$, it suffices to take
$$
 h=3\left\lceil
 \frac{\log(1+\beta m(4D+\alpha)t^p)}{1-\rho}
 \right\rceil
$$
to get $\beta\epsilon_h\le t^{-p}$. By (1), $(1-\rho)^{-1}\le 1/2+e\,e^{3\beta/2}$ for $\beta\ge1/2$. Thus if $D$ grows at most polynomially, $\limsup\beta/\log t<2/3$, and $|J|=o(t)$, the collars eventually fit and $ah\to0$ for bounded $at$. For the illustrative choice $\beta=(11/(3\pi^2))\log t$, one can take $h=O(t^{11/(2\pi^2)}\log t)$. This comparison does not fix a bare coupling by a physical renormalization condition.

## 4. The residual interaction after the compensated path

Take $\alpha=1$. At $r=\beta$ the selected central bonds are absent and $M_e(\beta)$ factors into left and right integrals. There is still a coupling from $M_e(0)$ in the compensator. It can be isolated explicitly.

Cut the single central bond in $M_e(0)$. Normalize the two free arms separately and let $p_e^L,p_e^R$ be their endpoint probability laws on $S^3$. The right arm is read in reverse. For spectator histories $\xi,\zeta$ on the two sides, put
$$
 k(u,v)=e^{-\beta(1-u\cdot v)},\quad
 J(p,q)=\iint k(u,v)\,dp(u)dq(v),\qquad
 K(p,q)=\frac{J(p,q)}{\sqrt{J(p,p)J(q,q)}} .
$$
With the endpoints transported to a common frame, the only nonfactorized term of the corrected kernel is
$$
 \boxed{\quad e^{-D_*(\xi,\zeta)}
   =\prod_{e\notin I} k(\xi_{e,c},\zeta_{e,c+1})
     \prod_{e\in I} K(p_e^L,p_e^R).\quad} \tag{5}
$$
Indeed $\log M_e(0)$ is the sum of the two cut-arm log integrals, the constant $\beta$ and $\log J(p_e^L,p_e^R)$. The two diagonal normalizers in $K$ can be absorbed into the separate arms. All the remaining face weights also belong to individual arms. Equation (5) depends on no selected link variables. The $m/4$ new factors see histories of range at most $|J^+|$ in time and one plaquette in space.

The kernel $k$ is positive semidefinite by its tensor expansion. Hence $K$ is an inner product of two unit vectors, positive as a number and at most one. Since $e^{-2\beta}\le k\le1$, we have $0\le D_*\le2m\beta$. Release the seam by replacing (5) with $e^{-uD_*}$ from $u=1$ down to zero. At zero the arms separate and the physical half kernel is a positive rank-one operator. The eigenvalue test of [Wrapping §1](wrapping.md#1-why-the-sign-holds-on-the-diagonal) now uses the angle bound
$$
 \Theta=\beta\epsilon_h+
 \int_0^1\sqrt{\operatorname{Cov}_{u}(D_{*,1},D_{*,2})}\,du .
$$
The two insertions in this covariance belong to opposite halves. For $\Theta<\pi/2$ the test gives $X\le-2\log\cos\Theta$. There is no need to assume positive definiteness of fractional powers of (5). The two half integrals themselves give the requisite Gram form.

### A bound on the release cost

Write $z_\beta=\int k(1,v)\,dv$. The release integral is bounded by
$$
 \boxed{\quad
 \sqrt{\frac{m\beta}{1+\beta}}+
 \sqrt{\tfrac m2\log(1/z_\beta)\log(1+\beta)} .\quad} \tag{6}
$$
To prove this, the unit-vector representation of $k$ has a common direction with coefficient $\sqrt{z_\beta}$, obtained by normalizing the Haar mean vector. The feature for $p$ in $K$ is the normalized $p$-mean of the same unit vectors. Its coefficient in the common direction is at least $\sqrt{z_\beta}$ since the norm before normalization is at most one. Tensoring across all links gives a common coefficient at least $z_\beta^{m/2}$.

Let $B(u)$ be the physical half kernel on the release path. At $u=1$ it is a Gram kernel of the arm integrals of these tensor vectors, including endpoint gauge averaging. At $u=0$ it is the outer product of the same positive arm masses. For any nonnegative boundary vector, the quadratic form of $B(1)$ is at least $z_\beta^m$ times that of $B(0)$ by projecting the feature onto the common direction. Test on the unit vector defining the rank-one ray of $B(0)$ to get $\|B(1)\|_{\rm HS}\ge z_\beta^m\|B(0)\|_{\rm HS}$.

For $F(u)=\log(\|B(u)\|_{\rm HS}^2/\|B(0)\|_{\rm HS}^2)$ put $C_u=\operatorname{Cov}_u(D_{*,1},D_{*,2})\ge0$. Differentiation gives
$$
 -4m\beta\le F'\le0,\qquad
 F''=2\operatorname{Var}_u(D_{*,1})+2C_u\ge4C_u .
$$
Consequently $\int_0^1 C_u\,du\le m\beta$ and $\int_0^1uC_u\,du\le(F'(1)-F(1))/4\le(m/2)\log(1/z_\beta)$. Use ordinary Cauchy–Schwarz up to $1/(1+\beta)$ and weighted Cauchy–Schwarz thereafter. This gives (6). The Haar cap of angular radius $(1+\beta)^{-1/2}$ shows $z_\beta\ge c(1+\beta)^{-3/2}$ with an absolute constant $c>0$.

The bound (6) is of order $\sqrt m\log(2+\beta)$. It improves the direct oscillation estimate at large coupling but still grows with the spatial volume. The small error in (3) does **not** make this release cheap. Equation (2) also leaves the covariance of the effective readings $U_r$ uncontrolled. Either problem would need a further estimate of the collective spectator response. This is precisely where a long-lived mode can survive the conditional subtraction.
