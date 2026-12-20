# A transfer bound with two fluctuating boundaries

[Electric energy and time loss](overlap-energy.md) · [One Wilson layer](layer.md) · [Global displacement from flat](layer-orbit.md) · [Lean audit](../../ym/lean/ym_mass_gap/overlap/audit.lean)

## 1. Statement

Use the SU(2) Wilson transfer in four dimensions, at temporal coupling $b>0$. Allow arbitrary spatial couplings and a finite spatial box with periodic boundaries. Let $K$ denote the gauge-projected symmetric one-step kernel including the split spatial potential. For nonzero finite positive boundary measures define
$$
 \mathcal C(\mu,\nu)=
 \frac{K(\mu,\nu)}{\sqrt{K(\mu,\mu)K(\nu,\nu)}},
 \qquad K(\mu,\nu)=\iint K(A,C)\,d\mu(A)d\nu(C).
$$
This includes point masses, restrictions to sets, and positive boundary wavefunctions. Both measures can be supported on rough fields.

Take any closed path using $\ell$ distinct spatial links once each in either orientation. Its angle $\theta$ is the arccosine of the real part of its holonomy, in $[0,\pi]$. Set $h=\ell/b$. Suppose on the first boundary $|\theta-\theta_0|\le\rho$ and on the second $\theta\ge\theta_0+d$ or throughout $\theta\le\theta_0-d$, where $128\rho\le d$ and $0<d\le\pi$. Then the following **paper estimate** holds:
$$
 \boxed{\quad \mathcal C(\mu,\nu)\le
 4^{-\lfloor d^2/(128^2 h)\rfloor}.\quad} \tag{1}
$$
For several such tests on disjoint link sets the exponents add, with separate lengths, widths and directions of separation. There is no independence assumption on the boundary measures. For point masses an additional bound in §3 sees arbitrarily small differences of half traces.

Write $T$ for the physical transfer divided by its top eigenvalue. For arbitrary gauge-invariant sets $U,W$ separated in this angle by $r>0$, any integer $n\ge1$ and an absolute $c>0$,
$$
 \boxed{\quad \|\mathbf1_U T^n\mathbf1_W\|_{2\to2}
 \le \exp[-c b r^2/(n\ell)].\quad} \tag{2}
$$
This second normalization is by the operator norm of the one-step transfer. Formula (2) also holds after the ground-state transformation. It is an upper bound on how quickly the angle can move. A positive mass requires sufficiently rapid loss of memory, so the direction of this estimate matters.

## 2. A polynomial test that keeps both diagonal factors

Represent all positive spatial links by real coordinates $X\in\mathbb R^{4M}$ for $M$ links. The electric kernel before gauge projection is a constant times $k(X,Y)=\exp(b X\cdot Y)$. Absorb the positive split spatial factor into each measure, then gauge average the measures independently. The group acts orthogonally on link coordinates and all loop restrictions are invariant. The normalized quantity in (1) is unchanged. For point masses the new measures are gauge orbit probabilities times the spatial factors.

Use independent complex standard Gaussian coordinates $z$ with density $\pi^{-1}e^{-|z|^2}$ each, and take the real part of the complex $L^2$ inner product. Define
$$
 u_X(z)=e^{\sqrt b X\cdot z},\qquad w_X(z)=P(z/\sqrt b)u_X(z)
$$
for a polynomial $P$ with real coefficients. For its holomorphic extension the dot products are bilinear. One has
$$
 \langle u_X,u_Y\rangle=k(X,Y),\qquad
 \langle w_X,u_Y\rangle=k(X,Y)P(Y),\qquad
 \langle w_X,w_Y\rangle=k(X,Y)
 \sum_\alpha\frac{\partial^\alpha P(Y)\partial^\alpha P(X)}
                       {b^{|\alpha|}\alpha!}. \tag{3}
$$
To verify this, $\mathbb E\bar z^i z^j=\mathbf1_{i=j}j!$ in one coordinate by polar integration. Thus the exponential pairing is $k$. Apply $P(\partial_X/b)$ and $P(\partial_Y/b)$ to the pairing and use the product rule. Differentiation under the finite-dimensional Gaussian integral is allowed by a polynomial times an exponential of a linear norm on compact parameter sets. The diagonal sum equals
$$
 B_P(X)=\mathbb E|P(X+z/\sqrt b)|^2.
$$
It follows that the last pairing divided by $k$ is at most $\sqrt{B_P(X)B_P(Y)}$ by Cauchy–Schwarz.

If $P\ge A>0$ on the second support and $B_P\le B$ on the first, (3), integrated in both arguments, gives
$$
 A K(\mu,\nu)\le\left\langle\int w_X d\mu,\int u_Y d\nu\right\rangle
 \le\sqrt{B K(\mu,\mu)K(\nu,\nu)}
$$
in the electric representation with constants dropped. Thus $\mathcal C\le\sqrt B/A$. This is where positivity of the two measures is needed. The same inequality for signed amplitudes would not follow from the pointwise kernel comparisons. For a product of tests on disjoint sets the $B_P$ factors by independence of the *auxiliary Gaussian coordinates*. This is why the exponents add.

## 3. Correct the radial directions before taking powers

Write $F(X)$ for the real part of the ordered quaternion product around the loop, using quaternion conjugation for inverse links. This is multilinear on real ambient space. Let $p=\cos\theta_0$ and use the extension
$$
 G_p(X)=F(X)-\frac p2\sum_{e\text{ in loop}}(X_e\cdot X_e-1).
$$
On unit links $G_p=F$. Each block of the ambient derivative of $F$ has norm one and pairs with its link to $F$. Thus the linear part of $G_p(X+z/\sqrt b)-G_p(X)$ has squared Gaussian norm $h(1-2pF(X)+p^2)$. At $F=p$ this is $h\sin^2\theta_0$. Keeping the uncorrected extension would lose the improvement near a center element.

In degree $r\ge2$, picking a subset of $r$ links in $F$ gives a coefficient tensor of squared norm $4^{r-1}$. Indeed fix unit coordinate basis quaternions at $r-1$ of the varied places. The remaining real linear functional has norm one, and summing its squares over its four basis vectors gives one. Different subsets are orthogonal by the Gaussian moment identity. The same-link radial correction in degree two is orthogonal to all distinct-link terms. Its squared norm is $2\ell p^2/b^2$. Therefore at $F(X)=p$,
$$
 V_p:=B_{G_p-p}(X)
 = h(1-p^2)+\frac{(1+4/b)^\ell-1-4\ell/b}{4}
 +\frac{2\ell p^2}{b^2}. \tag{4}
$$
If the second trace is $p'$ use $P=1+(p'-p)(G_p-p)/V_p$. Then
$$
 \mathcal C^2\le\left(1+\frac{(p'-p)^2}{V_p}\right)^{-1}.
$$
The roles can also be reversed. The bound holds whenever the two traces are constant on the respective supports. Products again work on disjoint links.

For a homogeneous holomorphic polynomial $H$ of degree $r$, $\|H\|_{2n}\le n^{r/2}\|H\|_2$ for positive integers $n$. Indeed write its coefficient as a symmetric tensor $a$. The squared Gaussian norm is $r!\|a\|^2$ by the same moment identity. The tensor of $H^n$ is the symmetrization of $a^{\otimes n}$. Its norm is at most $\|a\|^n$, and $(rn)!/(r!)^n\le n^{rn}$ by the multinomial theorem.

Put $u=\sqrt{nh}$. For $u\le1/4$ the terms of $F$ of degree at least two together cost at most
$$
 \tfrac12\sum_{r=2}^\ell (2u)^r\le4u^2
$$
in $L^{2n}$ by $\binom\ell r\le\ell^r$. The radial term costs at most $2u^2$. The linear part costs $u\sqrt{1-2pF+p^2}\le u(\sin\theta_0+\rho)$ because the square root is the distance from $e^{i\theta}$ to $p$ in the complex plane. Also $|F-p|\le\rho\sin\theta_0+\rho^2/2$. Consequently
$$
 \|G_p(X+z/\sqrt b)-p\|_{2n}
 \le\rho\sin\theta_0+\rho^2/2+u(\sin\theta_0+\rho)+6u^2.
$$
If $128u,128\rho\le d$, this is at most $d(\sin\theta_0+d)/64$. On the other support $|F-p|\ge d(\sin\theta_0+d)/16$ by the cosine difference identity. In detail the half-difference sine has absolute value at least $d/4$. The midpoint sine is at least both $d/4$ and $\sin\theta_0/2$. Take $P=[\pm(G_p-p)]^n$ with the sign giving positive base on the second support. The test in §2 proves (1) with $n=\lfloor d^2/(128^2h)\rfloor$. For $n=0$ use Cauchy–Schwarz directly.

## 4. A common amplitude and a signed identity

For a fixed polynomial $G$ equal on the slice to a real gauge-invariant observable $F$, let a common positive measure on each end give the two-slice probability law proportional to $k(X,Y)d\mu(X)d\mu(Y)$ after the same conventions as in §2. Put $P=\int F(X)u_Xd\mu$, $Q=\int G(z/\sqrt b)u_Xd\mu$, and $Z=\|\int u_X d\mu\|^2$. Then (3) gives
$$
 \mathbb E(F(X)-F(Y))^2+\frac{\|Q-P\|^2}{Z}
 =\mathbb E\sum_{|\alpha|>0}
 \frac{\partial^\alpha G(X)\partial^\alpha G(Y)}{b^{|\alpha|}\alpha!}. \tag{5}
$$
Indeed $\langle Q,P\rangle/Z=\mathbb E F(Y)^2$, while $\|P\|^2/Z=\mathbb E F(X)F(Y)$. The right side is at most $\mathbb E[B_G(X)-F(X)^2]$ by symmetry. For the loop choose $p=\mathbb E F$ in the radial correction. The resulting bound is exactly (4) at that $p$, since the first-order cost is affine in $F(X)$. This works even if the boundary measure is the unknown ground-state amplitude times its split spatial potential. In that case the first term of (5) is twice the one-step Dirichlet form. The nonnegative square exhibits the part of the derivative budget unavailable to temporal motion.

## 5. All times without a constant raised to the number of steps

Here are details of the operator estimate (2). The transfer is positive semidefinite by (3), including the gauge averaging. In the rest of the argument work with its normalized action $0\le T\le1$ on the real physical Hilbert space. Its kernel is pointwise positive. Divide $[0,\pi]$ into bins $I_j$ of width $\sigma=\sqrt h$ with a possibly shorter last bin. The restricted operators $T_{ij}=\mathbf1_{I_i}T\mathbf1_{I_j}$ satisfy
$$
 \|T_{ij}\|\le C_0\exp[-c_0(i-j)^2].
$$
Indeed for $|i-j|\ge130$ center the first test at the midpoint of the nominal bin and take $d=(|i-j|-1)\sigma$. If the last bin is shortened use its actual midpoint. Both widths are at most $\sigma$, so (1) applies. Test the positive kernel against the absolute values of two unit functions on the corresponding bins. Their two diagonal forms are at most one by contraction. For smaller differences increase the absolute prefactor. There is no sum over spatial positions.

For $t\in\mathbb R$ use the similarity transform $S_t=e^{t\theta}T e^{-t\theta}$ and let $z=|t|\sigma$. On the $ij$ block the absolute kernel is bounded by $e^{z(|i-j|+1)}$ times that of $T$. When $z\ge1$, the row and column sums of these weighted block norms are at most $e^{Cz^2}$ for an absolute $C$, by completing the square and absorbing the fixed sum into $C$. Cauchy–Schwarz on the bin indices gives $\|S_t\|\le e^{Cz^2}$.

For $z\le1$ decompose $S_t=T+B_t+R_t$ with $B_t=t[\theta,T]$ real skew-adjoint. The same sums give $\|B_t\|\le M z$, $\|R_t\|\le M z^2$, since the scalar remainder is at most $z^2(|i-j|+1)^2e^{|i-j|+1}/2$. For real unit vectors $u,v$ and $l=\|u-v\|$,
$$
 \langle u,Tv\rangle\le\|u+v\|^2/4=1-l^2/4,
 \qquad \langle u,B_tv\rangle\le M z l .
$$
Use positivity of $T$ on $u-v$ for the first bound and $\langle v,B_tv\rangle=0$ for the second. Completing the square gives $\langle u,S_t v\rangle\le e^{(M^2+M)z^2}$. Changing the sign of one vector handles the absolute value. Thus for **all** $t$ one has $\|S_t\|\le e^{Ct^2h}$ with no prefactor. Real positive integral kernels have the same norm on complex functions by taking absolute values.

If the angle on $U$ is above that on $W$ by $r$, undo the similarity on $S_t^n$ to get $\|\mathbf1_U T^n\mathbf1_W\|\le e^{Cnht^2-tr}$ for $t>0$. Optimize at $t=r/(2Cnh)$. For unordered separated sets in the angle line, replace $\theta$ in the similarity by the distance from $\theta$ to the set of angles attained on $W$. Every block estimate survives since this function is 1-Lipschitz. This proves (2). For the two time slices in a stationary vacuum path, with marginal $\pi_0$, it implies
$$
 \Pr(X_0\in W,X_n\in U)
 \le e^{-cbr^2/(n\ell)}\sqrt{\pi_0(U)\pi_0(W)} .
$$

## 6. What remains on physical scales

The coefficient in (2) is $b/(n\ell)$. For time $n\sim t/a$ and a fixed physical loop with $\ell\sim R/a$ this tends to zero if $b a^2\to0$. For fixed elementary loops it also tends to zero if $ba\to0$. The argument therefore does not produce exponential clustering at a fixed physical rate. It does give a necessary short-time constraint for arbitrary loop tests, with the original magnetic weights, including tests concentrated in rare sectors. A future use of many loops must preserve the information in their joint laws. Bounding each normalized overlap separately and multiplying for dependent supports is unjustified.

Run `uv run python ym/experiments/overlap.py` for [the numerical checks](../../ym/data/overlap.txt). The isolated-loop transfer is evaluated by SU(2) characters. Each of six settings checks (4) on all pairs of 240 angles, a linear polynomial test on two positive interval measures and (5)'s upper bound on the mean squared change for four different weights. The program checks consequences of (5), without computing its nonnegative square. At temporal coupling 60 and length four the two interval measures had overlap 0.01766 against the linear bound 0.32020. These are isolated-loop quadratures. They do not measure a four-dimensional vacuum gap.

Run `./verify.sh ym-overlap` for the [integrated feature comparison](../../ym/lean/ym_mass_gap/overlap/feature.lean), [polynomial comparison](../../ym/lean/ym_mass_gap/overlap/angle.lean), [trigonometric, time and innovation estimates](../../ym/lean/ym_mass_gap/overlap.lean). Together with the [energy comparisons](overlap-energy.md), the 16 audited theorem roots use the stated intermediate assumptions. Constructing the Gaussian features from the Wilson integral, evaluating their moments, the block norm argument and the full physical specialization are on paper.
