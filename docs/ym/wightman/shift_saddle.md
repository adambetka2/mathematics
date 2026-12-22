# Integrating the Wilson cube up to the small-total-energy scale

[Gauge coordinates](shift_gauge.md) · [Magnetic determinant](shift_magnetic.md) · [Fluctuating walls](shift_walls.md)

Use the norms, weights and chart of the [Coulomb calculation](shift_gauge.md). Write $A_R(y)$ for the negative log of the unnormalized integral with prescribed tangential links $\exp y$, using Haar probability and action $\beta S$. This strengthens the [tree estimate](shift_laplace.md). There are fixed $c,C>0$ such that on $\|y\|_\partial\le c$, for $\beta\ge C R^4$,
$$
 A_R(y)=c_{\beta,R}+\beta E(y)+\Gamma_R(y)+\mathcal R_R(y),\qquad
 \|D^k\mathcal R_R(y)\|\le C_k R^4/\beta .
 \tag{1}
$$
This holds for every fixed $k\ge0$, with inputs in $\|\cdot\|_\partial$. Constants are independent of side, data and coupling. The determinant $\Gamma_R$ is the half log determinant on a rooted forest at the **true classical minimizer** in translated frames. It includes the gauge Jacobian in a non-tree chart. Constants independent of $y$ may be assigned to $c_{\beta,R}$. We give the proof because using the absolute sum of the cubic errors on the different faces would lose powers of $R$.

## 1. Localization and change of variables

Use $a=a_*(y)$ for the classical minimizer. Pick a smooth cutoff of $S$ equal to one below a small fixed level and zero above twice the level. Shrink the boundary ball so that the minimum is well below the first level. By [the elementary triangular integration bound (3a)](../wilson_filling.md#2-integrating-the-large-fields) the probability of exceeding the first level is at most $\exp(C'R^4-c'\beta)$. Indeed factor half the exponent and compare the integrals at $\beta/2$ and $\beta$. The number of independent interior links is the same in both powers. This probability bound also controls removal of the complementary integral in the log and all its fixed derivatives. In the original Haar integral each differentiation in unit boundary directions costs at most a polynomial in $R,\beta$ by bounded incidence, and derivatives of the cutoff remain supported above the first level. The ratio rule proves the assertion. For $\beta\ge CR^4$ with $C$ sufficiently large these errors are exponentially small in $\beta$.

The retained integral lies in the single relative Coulomb slice by [the prescribed-wall result](shift_gauge.md#4-prescribed-walls-and-uniqueness). Work in a fixed small ball there with the cutoff vanishing near its rim. This is possible by (7) of that calculation, taking the cutoff levels small enough. Let $T$ embed Euclidean coordinates isometrically into $\mathcal V$ in the curl norm, $m=\dim\mathcal V\le C'R^4$, and put
$$
 M=T^*s''(a)T,\qquad Z=T M^{-1/2}.
$$
Thus $M(0)=I$ at zero walls. It has a uniformly bounded analytic inverse square root on a fixed small complex ball by (8) of the gauge calculation. In the integral set $X=\beta^{-1/2} ZY$ for standard normal $Y\in\mathbb R^m$. Take out the factor
$$
 \mathrm{const}_{\beta,R}\ e^{-\beta E(y)}\frac{e^{J(a)}}{\sqrt{\det M}} .
$$
Here $J$ is the log Jacobian (9) in the gauge calculation. This proves the claimed identification $\Gamma_R=\frac12\log\det M-J(a)$ up to a constant: in a rooted tree slice the volume density in translated frames at the minimizer is constant. The change between slices preserves the quotient Haar integral, and the Hessians transform by congruence by stationarity. Equivalently compare the fixed-$R$ leading Gaussian factors in the two coordinates.

On $|Y|\le\kappa\sqrt\beta$, for a sufficiently small fixed $\kappa$, the cutoff is one and the correction to standard Gaussian measure is $e^{U}$, where
$$
 U=-\beta\big(s(a+X)-s(a)-\tfrac12s''(a)[X,X]\big)+J(a+X)-J(a).
 \tag{2}
$$
The linear action term vanishes. For the rest of the cutoff integral use strict convexity in the slice to bound the action excess below by $c_1|Y|^2/\beta$. The log Jacobian on the chart is $O(R^2)$ by (10) of the gauge calculation. The differentiated integrands against $(2\pi)^{-m/2}dY$ have a polynomial prefactor in $R,\beta,|Y|$ times $\exp(C'R^2-c_1 |Y|^2)$. This follows by the chain rule, since all fixed parameter derivatives of $a,Z$ into $H$ are bounded, and the cutoff is zero in a neighborhood of the chart boundary. The integrated error there, including the missing Gaussian tail, costs $\exp(C''R^4-c_2\kappa^2\beta)$ times a polynomial. Increase $C$ in (1) after fixing $\kappa$.

## 2. Operators and a cubic moment bound

The estimates below hold also after any fixed number of boundary derivatives on a smaller ball. We explain this using analytic extension for the cubic. All transposes in that extension are bilinear. The start of the argument is
$$
 \|T\|_{2\to H}\le C',\qquad
 \|T\|_{2\to 2}\le C'R,\qquad
 \max_e\|T_e\|\le C',\qquad
 \|M-I\|_{\rm HS}\le C'R\|a\|_H.
 \tag{3}
$$
The first three follow from the chart estimates, including $H\to\ell^4\to\ell^\infty$. For the fourth, for any $h$ one has
$$
 \|T^*s'''(a)[h]T\|_{\rm HS}\le C'R\|h\|_H,\qquad
 |\operatorname{tr}(T^*s'''(a)[h]T)|\le C'R^2\|a\|_H\|h\|_H .
 \tag{4}
$$
Write $s=\frac12\langle P,P\rangle$ using the weighted face differences. In the first derivative of the Hessian, the factor $P''(a)[h,T]$ has Hilbert–Schmidt norm bounded by $C'\|h\|_2$ by the row bound and locality. Its partner $P'(a)T$ has bounded operator norm. A term with $P'(a)h$ contracted against $P''(a)$ gives a local matrix with blocks bounded per face by $C'|(P'(a)h)_p|$. A term with $P(a)$ against $P'''(a)[h]$ costs $C'|P(a)_p|\sum_{e\in p}|h_e|$ per face. Both arrays of block bounds have $\ell^2$ norm at most $C'\|h\|_H$. Apply the row bound on $T$ on one side and its $\ell^2$ operator bound on the other. This gives the first estimate. For the trace use vanishing at zero by conjugation invariance, then integrate the fourth derivative on $a,h$. Its local matrix blocks cost $C'\sum_{e,f\in p}|a_e||h_f|$ and the row bounds on both sides give the second estimate. Integrating the first estimate gives (3). In particular $M^{-1}-I$ has Hilbert–Schmidt norm at most $C'R$.

We also need the following entrywise estimate for every bounded matrix $B$ on $\mathbb R^m$ or its complexification,
$$
 \sum_{e,f}|(T B T^*)_{ef}|^3\le C' R^4\|B\|_{\rm op}^3 .
 \tag{5}
$$
Block or scalar entries give the same estimate up to the fixed color dimension. To see it use the relative one-form Laplacian $Q_0$ with one Neumann and three Dirichlet axes as in the [mode calculation](shift_logarithm.md). Since $\delta_0T=0$, $Q_0^{1/2}T$ is isometric. Split $T$ into frequency bands $T_i$ with $\sqrt{\lambda}$ comparable to $2^{-i}$ for $0\le i\le O(\log R)$, absorbing the bounded high frequencies in band zero. The squared row norm of $T_i$ is at most $C'2^{-2i}$ by counting at most $C'R^4 2^{-4i}$ normalized sine-cosine modes with pointwise norm $O(R^{-2})$. Its operator norm is $O(2^i)$. For $\|B\|_{\rm op}\le1$ the entries of $T_i B T_j^*$ are at most $C'2^{-i-j}$ and its squared Hilbert–Schmidt norm is at most $C'R^4 2^{-2|i-j|}$ by the smaller rank bound. Multiply and take cube roots. The bounds are summable over $i,j$ in the entrywise $\ell^3$ norm. This proves (5).

With $Y$ real standard Gaussian set $F=s'''(a)[ZY,ZY,ZY]$. We claim
$$
 \|F\|_{L^p}\le C_p R^2\quad(1\le p<\infty).
 \tag{6}
$$
For $p=2$ split the Gaussian cubic into its linear contraction and Wick-ordered cubic. The variance of the latter is bounded by $C'\sum_{e,f}|(Z\overline Z^{\,*})_{ef}|^3$ with the star here denoting transpose. Indeed only pairings across the two triples survive. Each triple uses edges of one face, and the product of the three covariance entries is bounded by the mean of their cubes in absolute value. Bounded incidence gives the claimed sum. Apply (5). For the linear contraction its norm is bounded by three times the supremum for unit $u$ of
$$
 \left|\operatorname{tr}\big(T^*s'''(a)[Zu]T\, M^{-1}\big)\right|.
$$
Use (4) for the identity part of $M^{-1}$ and (3)–(4) with Hilbert–Schmidt Cauchy–Schwarz for the remaining part. Both cost $O(R^2)$. This proves (6) by the fixed-degree Gaussian moment inequality. One elementary proof of that inequality at even powers expands the Wick products. Every paired index then occurs in exactly two distinct tensors. Successive Cauchy–Schwarz in each index bounds the contraction by the product of their Euclidean tensor norms, which are precisely the individual chaos $L^2$ norms up to factorials. Higher even powers bound the intermediate powers.

All these estimates hold uniformly on a small complex parameter ball by the same norm arguments with absolute values. Cauchy's formula on complex lines and polarization now give (6) for the fixed derivatives as well.


## 3. Controlling the exponential

On the inner ball split $U=V+W$ with
$$
 V=-\frac{F}{6\sqrt\beta}+\frac{DJ(a)[ZY]}{\sqrt\beta}.
$$
Each parameter derivative of $V$ is odd in $Y$. Put $\rho=R^2/\sqrt\beta$. For every fixed finite $p$ and derivative order $k$, in any unit input directions,
$$
 \|D^k V\|_{L^p}\le C_{p,k}\rho,\qquad
 \|{\bf1}_{|Y|\le\kappa\sqrt\beta}D^k W\|_{L^p}\le C_{p,k}\rho^2 .
 \tag{7}
$$
The cubic bound is (6). The linear Gaussian coefficient before division by $\sqrt\beta$ has norm at most $C'R^2$ by (10) of the gauge calculation, $\|a\|_2\le C'R$ and $\|Z\|_{2\to2}\le C'R$, also for its fixed derivatives. For the action remainder apply Taylor's integral formula. The local fourth-order terms with their derivatives are bounded by $C_k\beta^{-1}\sum_e z_e^4$, where $z_e$ is the sum of the norms at $e$ of $ZY$ and its finitely many differentiated arrays in the selected directions. Factors arising from further derivatives of the coefficient at $a+\theta X$ are bounded in sup norm on the ball by (8) of the gauge calculation and the bounded maps into $H$. For the log density use its second-order integral remainder and (10) there to obtain $C_k\beta^{-1}\sum_e z_e^2$. All these $z_e$ have bounded fixed moments since the differentiated row norms are bounded. This proves (7).

We give the exponential argument to ensure that the small Gaussian moments control the original positive density. We use the standard [Gaussian logarithmic Sobolev inequality](https://www.math.ucla.edu/~wgangbo/Cedric-Villani.pdf#page=295) in the form
$\operatorname{Ent}(e^f)\le\frac12\mathbb E(e^f|\nabla f|^2)$.
For completeness, evolve the positive function $e^f$ under Gaussian averaging $P_s h(x)=\mathbb E h(e^{-s}x+\sqrt{1-e^{-2s}}Y)$. Differentiation and Gaussian integration by parts express its entropy as the integral from zero to infinity of $\mathbb E|\nabla P_s h|^2/(P_s h)$. Use $\nabla P_s h=e^{-s} P_s\nabla h$ and Cauchy–Schwarz. This also gives the subgaussian upper tail for Lipschitz functions by applying the inequality to real multiples of the function and integrating the log moment derivative.

Multiply the cubic part of $V$ by a smooth even radial cutoff equal to one on the inner ball and zero at radius $2\kappa\sqrt\beta$. Call the result with the original linear part $\widetilde V$. It is centered and
$$
 \|\nabla^2\widetilde V\|_{\rm op}\le C'\kappa,\qquad
 \mathbb E|\nabla\widetilde V|^2\le C'\rho^2 .
$$
For the first bound use $\|Z\|_{2\to H}\le C'$ in the cubic and differentiate the cutoff as well. The gradient second moment before cutoff is at most three times the second moment by decomposing into linear and degree-three Gaussian chaoses. The cutoff derivative contributes at most $C'/(\kappa^2\beta)$ times the cubic second moment.

Here is the useful small-Hessian consequence. With $G=|\nabla\widetilde V|^2$ one has $|\nabla G|^2\le C'\kappa^2 G$. For a fixed $b>16$, choosing $\kappa$ small gives
$$
 \log\mathbb E e^{bG}\le 2 b\,\mathbb E G .
$$
Indeed $H(t)=\log\mathbb E e^{tG}$ obeys $tH'-H\le C'\kappa^2t^2 H'$ by the entropy inequality. Integrate the resulting bound $H(t)\le t\mathbb E G/(1-C'\kappa^2t)$. For the probability $\nu_s$ tilted by $e^{s\widetilde V}$ and $|s|\le4$, its relative entropy $I_s$ with respect to the Gaussian satisfies
$$
 I_s\le\tfrac12s^2\nu_s G,\qquad
 b\nu_s G\le I_s+\log\mathbb E e^{bG}
$$
by the same inequality and Jensen. Thus $I_s\le C's^2\rho^2$. Integrating the derivative of $s^{-1}\log\mathbb E e^{s\widetilde V}$ from zero gives a uniform bound at $s=\pm4$.

For $W$ itself we have
$$
 |W|\le C'\beta^{-1}(\|ZY\|_4^4+\|ZY\|_2^2).
$$
The squared Euclidean norm term has bounded exponential moments at any fixed multiple of $\beta^{-1}$ for $C$ in (1) large, by $\|Z\|_{2\to2}\le C'R$ and $\operatorname{tr}Z^*Z\le C'R^4$. The norm $\|ZY\|_4$ is uniformly Lipschitz and has mean at most $C'R$ by the rows. Below twice that bound its fourth power divided by $\beta$ is bounded. Above it the Gaussian tail is $\le e^{-c_3 u^2}$ at norm $u$. On the ball $u\le C'\kappa\sqrt\beta$, hence the required exponential integral of the fourth power is bounded by taking $\kappa$ small. Cauchy–Schwarz, first between these two terms and then with $\widetilde V$, yields
$$
 \mathbb E[{\bf1}_{|Y|\le\kappa\sqrt\beta} e^{2|U|}]\le C'.
$$

Finally use $e^U-1-V=W+U^2\int_0^1(1-s)e^{sU}ds$. Its inner integral in Gaussian measure and each fixed parameter derivative cost $C_k\rho^2$ by (7), the exponential bound and Hölder. The integral of each derivative of $V$ is zero by symmetry. Combining with the tails, the factor remaining after the extraction in section 1 is $1+O_{C^k}(\rho^2)$. It is bounded below for $C$ in (1) large, so taking the log proves (1).

In particular, at zero in the flux direction $h_2=x_1H/R^2$ the $H$ norm is bounded independently of $R$. Thus the [coefficient calculation](shift_logarithm.md) gives
$$
 b_R(\beta)=\beta-\sigma\log R+c_G+o_R(1)+O_G(R^4/\beta),
 \qquad\beta\ge C R^4 .
$$
This strengthens the flat-wall range without using any inequality on a larger torus.

