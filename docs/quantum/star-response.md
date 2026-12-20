# Which link variations can survive a Wilson step?

[Electric response](zero-response.md) · [Local deformations](transport.md) · [Two-link conditionals](heat-bath.md) · [Checks](../../quantum/experiments/star_response.py)

**Paper estimates for review.** Write $P$ for the unprojected temporal-gauge Wilson transition. Taking the derivative **after** propagation gives $D P f$. A bound on $P D f$ does not give a bound on this quantity. Here we allow a test of $D P f$ to see the star of links being differentiated, with arbitrary angular dependence. For the other stars we quantify how many have to be used jointly.

On a spatial torus with $N$ links the squared response accessible to a sequential test is bounded by a constant times $\beta^2(1+\log N)^2$ times the one-step norm loss at isotropic $\beta\ge1$. The order of the test may adapt to the links already seen. A second bound applies to the **full** derivative and pays for the actual number of stars involved in conditional fluctuations, defined below. There is also a volume-independent estimate for the contribution coming from the newly sampled links in the next slice.

On a finite physical box with $N=O(a^{-3})$, $\beta=O(\log(1/a))$ and a norm ratio bounded away from zero over a fixed physical preparation time in the sense of §5, any electric gradient bounded away from zero must have a collective component. Its mean number of jointly involved stars grows at least on the scale $1/[a\log^4(1/a)]$. Large angular frequencies on individual links alone cannot do this. We have no uniform bound on the collective component.

## 1. Conditional stars

Use the [finite spatial torus and infinite-time chain](zero-response.md#1-the-setting-and-the-normalization) with even sides at least four, temporal coupling $t>0$ and spatial couplings between zero and $s$. All norms are ordinary stationary $L^2$, summing the squares of all vector components. Put
$$
 \Delta(f)=\|f\|^2-\|P f\|^2,\qquad
 g=P f,\qquad K=(1+t)(1+4s+3t).
$$
A real $f\in L^2(\nu)$ suffices. For physical conclusions take $f$ gauge invariant. There is no momentum restriction, and in particular no spatial difference factor. All comparisons are at fixed cutoff before taking limits.

Call a spatial vertex black if its coordinate sum is even. Each spatial link belongs to exactly one black star, consisting of the six incident links. Orient them outward by inversion if necessary, an isometry of the link sphere. The black vertices have four colors given by the three coordinate parities. Each color has $n=N/24$ stars. No spatial plaquette meets two stars of the same color. Its two black vertices have different parity triples.

Write $Z=X_{-1}, X=X_0, Y=X_1$. For a color $C$ let $\mathcal B_C$ consist of $Z,Y$ and the links of $X$ outside the chosen stars. Given $\mathcal B_C$ the stars in $C$ have independent conditional distributions. The conditional action at the middle layer is
$$
 S(X)=V(X)-t\,X\cdot(Y+Z).
$$
Each star may have internal interactions. For each of its six links use the three orthonormal left rotations of the unit quaternion, writing $D_{i\alpha}$ for these 18 derivatives at star $i$. With all other links fixed the dependence of $S$ on one link on its rotation circle is a constant plus a sinusoid of amplitude at most $4s+2t$.

For a fixed color decompose
$$
 g(X)=\sum_{A\subseteq C} g_{C,A}.
$$
Each term averages the stars outside $A$ and centers the stars in $A$, using this conditional product law. In particular $g_{C,\varnothing}=\mathbb E[g(X)\mid\mathcal B_C]$. Orthogonality gives
$$
 \sum_{A\ne\varnothing}\|g_{C,A}\|^2
 =\mathbb E\operatorname{Var}(g(X)\mid\mathcal B_C)
 \le\Delta(g)\le\Delta(f). \tag{1}
$$
Indeed $Pg(Z)$ is an available predictor of $g(X)$, and the losses decrease by self-adjointness and contraction. Define
$$
 I_r=\sum_C\sum_{1\le |A|\le r}|A|\|g_{C,A}\|^2,\qquad
 I_n=\sum_i\mathbb E\operatorname{Var}\big(g(X)\mid Z,Y,X_{\text{outside star }i}\big).
$$
The second formula is the first with $r=n$, by summing the components that involve each star. In particular $I_r\le4r\Delta(f)$. Counting a joint fluctuation once for **each** participating star is deliberate.

## 2. Response including the current star

For $1\le r\le n$ define $E_r$ by projecting every $D_{i\alpha}g$, $i\in C$, onto the closed span of tests using $\mathcal B_C$, the whole star $i$ and at most $r-1$ other stars of $C$ at a time. Sum the squared norms of these projections over all colors, stars and directions. The tests may use arbitrary square-integrable functions on the allowed inputs and linear combinations over arbitrary subsets. No angular degree cutoff is imposed. Equivalently,
$$
 E_r=\sum_C\sum_{i\in C}\sum_{\alpha=1}^{18}
       \sum_{\substack{A\ni i\\ |A|\le r}}\|D_{i\alpha}g_{C,A}\|^2 .
$$
Only terms containing $i$ differentiate. Terms with different remaining centered sets $A\setminus\{i\}$ stay orthogonal because the integration laws of the other stars are independent of star $i$ given the exterior. In particular $E_n=\|D P f\|^2$.

For any $I_r\le H\le4n\Delta(f)$,
$$
 \boxed{ E_r\le 2592\,\mathrm e\,K\,H
       \left(1+\tfrac12\log\frac{4n\Delta(f)}{H}\right)^2 .} \tag{2}
$$
Use zero when $H=0$. One can take $H=I_n$ for the full gradient, or $H=4r\Delta(f)$ to get
$$
 E_r\le 10368\,\mathrm e\,K\,r\Delta(f)
       \left(1+\tfrac12\log(n/r)\right)^2 . \tag{3}
$$
Here $\mathrm e$ is the base of natural logarithms. The constants are conservative.

**Martingale form.** Given the exterior reveal the stars of each color in any order. The choice of the next unseen star may depend on the observations so far. Let $\mathcal F_{C,j}$ contain the exterior and the first $j$ stars, with $i_j$ the star chosen at step $j$. Then
$$
 \boxed{\sum_{C,j,\alpha}
 \left\|\mathbb E[D_{i_j\alpha}P f(X)\mid\mathcal F_{C,j}]\right\|^2
 \le 10368\,\mathrm e\,K\,\Delta(f)
       \left(1+\tfrac12\log n\right)^2 .} \tag{4}
$$
The index on the conditioning is $j$, including the current star. The earlier [predictable estimate](zero-response.md#2-a-spatially-integrated-bound-with-one-layer-of-prediction) uses only the preceding links and has a smaller constant. With a uniformly random independent order, the left side of (4) averaged over the order is exactly the sum defining $E_n$ with an extra weight $1/|A|$. The star $i$ has to come last among the members of $A$.

## 3. Proof and control of the angular tail

Fix one of the directions $D=D_{i\alpha}$. At fixed exterior use the symmetric nonnegative operator on its circle
$$
 L=-D^2+(DS)D .
$$
Integration by parts in the middle link gives $\langle h,Lh\rangle=\|Dh\|^2$ for functions smooth in this variable. No derivatives of other variables are taken.

**One-link analyticity.** For every positive integer $p$,
$$
 |L^p g(X)|\le (144p^2 K)^p\sqrt{\operatorname{Var}_{P(X,\cdot)} f}. \tag{5}
$$
To verify this let $X(z)$ follow the rotation with complex angle $z$. Along this circle change only the single temporal bond of the input transition. The factor multiplying its conditional density before renormalization is
$$
 w(z,y)=\exp\!\big(t\,(X_e(z)-X_e(0))\cdot y_e\big)
$$
using the complex bilinear extension of the dot product. For $|z|\le \rho=1/[8(1+t)]$ the change of the rotated vector has complex Euclidean norm at most $e^{|z|}-1\le2|z|$, by the exponential of its norm-one generator. Hence $|w-1|\le e^{1/4}-1<1/3$. The denominator $\mathbb E_{P(X,\cdot)}w$ stays away from zero. The holomorphic continuation of $g(X(z))-g(X)$ on this disk is
$$
 \frac{\mathbb E_{P(X,\cdot)}[(w-1)(f-g(X))]}{\mathbb E_{P(X,\cdot)} w}.
$$
Its absolute value is at most the conditional standard deviation in (5). This uses only bounded changes of one factor, even if $f$ depends on the entire slice.

On the same disk $|DS|\le 2(4s+2t)$. Apply $L$ successively with disk radii decreasing by $\rho/p$ at each step. The two Cauchy derivative estimates cost at most
$$
 2(p/\rho)^2+2(4s+2t)(p/\rho)\le144p^2 K
$$
per step. The constant $g(X)$ subtracted at the center is killed by the first application. This proves (5).

**From one link to many.** At star $i$ set $h_i=\sum_{A\ni i,\, |A|\le r}g_{C,A}$. The function $L^p h_i$ is the projection of $L^p g$ obtained by retaining at most $r-1$ centered other stars. Indeed $L$ kills terms independent of $i$, and its coefficients depend only on $i$ and the exterior. Thus $\|L^p h_i\|^2\le(144p^2K)^{2p}\Delta(f)$. The direction is still fixed in this statement. For $p\ge1$, integration by parts and interpolation give
$$
 \|D h_i\|^2\le
 \big(\|h_i\|^2\big)^{1-1/(2p)}
 \big(\|L^p h_i\|^2\big)^{1/(2p)} .
$$
For example the moments $\langle h_i,L^k h_i\rangle$ are log-convex by Cauchy–Schwarz, using the derivative inner product for the even middle indices. Sum over directions and stars by Hölder. The sum of $\|h_i\|^2$ including directions is $18 I_r$ and there are $72n$ directions. We obtain
$$
 E_r\le 2592 p^2 K\, H^{1-1/(2p)}(4n\Delta(f))^{1/(2p)} .
$$
Choose $p=\max(1,\lceil\tfrac12\log(4n\Delta(f)/H)\rceil)$ for (2).

For (4) use the martingale difference $h_j=\mathbb E[g\mid\mathcal F_{C,j}]-\mathbb E[g\mid\mathcal F_{C,j-1}]$. At each history, before seeing $i_j$, integrate over the independent unseen stars other than $i_j$. Differentiation passes through that fixed integral and kills the preceding conditional mean. The same holds for $L^p$. There is no differentiation of the rule choosing the next star. Jensen bounds the sum of the $L^p$ norms squared by the corresponding sum for $g$ since each star is used once per realization. The martingale difference norms squared sum to at most $\Delta(f)$ per color by (1). The same interpolation with $H=4\Delta(f)$ proves (4).

**Large angular frequencies.** The individual weighted circle operators also give a tail estimate with all the other links retained. Disintegrate over the remaining variables and the rotation orbits, using the positive smooth density proportional to $e^{-S}$ on each circle. For its periodic operator $L$ let $P_{>R}(L)$ project onto eigenvalues above $R$. These projections can equivalently be defined by the spectral calculus of the direct integral. On each circle multiplication by $e^{-S/2}$ identifies $L$ with a self-adjoint periodic Schrödinger operator with smooth bounded potential. Thus there is no compactness assumption on the space of the other variables. Equation (5) gives, summing over the same $72n$ directions,
$$
 \sum_{i,\alpha}\|D_{i\alpha} P_{>R}(L_{i\alpha})g\|^2
 \le 72n\,\Delta(f)\,R\left(\frac{144p^2K}{R}\right)^{2p} . \tag{6}
$$
Indeed $\lambda\mathbf1_{\lambda>R}\le R^{1-2p}\lambda^{2p}$. Taking $R=576p^2K$ gives a factor $16^{-p}$ after $R$. The projections here act separately in each derivative term. No simultaneous diagonalization of noncommuting rotations is used.

## 4. A volume-independent bound from the next slice

A different decomposition locates the required collective response among conditional expectations of **local** insertions. Let $W=X_2$ and set
$$
 B_{i,e}(X,Y)=\operatorname{Im}(Y_e\overline X_e),\qquad
 D_i g(X)=t\,\operatorname{Cov}(f(Y),B_i\mid X).
$$
Here $B_i$ collects all six outgoing links of star $i$ and $D_i$ collects their 18 derivatives. The formula follows by differentiating the normalized transition. In particular $|B_i|^2\le6$. For a color $C$ now condition on $\mathcal H_C=(X,W,Y_{\text{outside }C})$. Put
$$
 b_i=\mathbb E[B_i\mid\mathcal H_C],\qquad h_C=\mathbb E[f(Y)\mid\mathcal H_C].
$$
The field $b_i$ depends just on the touching spatial links outside the star and the two neighboring temporal slices at the six links. It can be evaluated by a six-link integral. Define
$$
 A_i=t\,\mathbb E[\operatorname{Cov}(f(Y),B_i\mid\mathcal H_C)\mid X],
 \qquad R_i=t\,\operatorname{Cov}(h_C,b_i\mid X).
$$
The law of total covariance gives $D_i g=A_i+R_i$. We claim
$$
 \boxed{\quad\|A\|^2\le24t^2\Delta(f).\quad} \tag{7}
$$
Under the conditional product law in $Y_C$, the covariance with $B_i$ sees only the centered component of $f$ depending on star $i$ alone. The conditional squared norm is bounded by six times the squared norm of this component by Cauchy–Schwarz. For each color these components are orthogonal. Their squared norms sum to at most the conditional variance of $f$, whose expectation is at most $\Delta(f)$ since $X$ is known. Apply Jensen and sum over the four colors. This proves (7) for arbitrary spatial and angular dependence of $f$.

**Integrating the independent gauge rotations.** For physical $f$ the same covariance can be evaluated without its unobservable gauge angles. Condition further on the star orbits under the separate gauge rotations at the black vertices, writing $Y_e=u_i y_e$ for links of $i$ in chosen representatives. The spatial action and $f$ are unchanged. Haar invariance, or fixing one incident link per star, gives independent angular densities proportional to
$$
 \exp\big[t\operatorname{Re}(u_i H_i)\big],\qquad
 H_i=\sum_{e\in i} y_e(\overline X_e+\overline W_e).
$$
If $m(h)$ is the mean real coordinate of a unit quaternion tilted by $e^{h q_0}$, then the angular mean of $u_i$ is $m(t|H_i|)\overline H_i/|H_i|$, interpreted as zero at $H_i=0$. Rotational symmetry about the field axis proves the formula. Thus throughout this conditional covariance calculation one can replace $B_{i,e}$ by
$$
 \operatorname{Im}\!\left(m(t|H_i|)\frac{\overline H_i}{|H_i|} y_e\overline X_e\right).
$$
This operation leaves the shape of the six links modulo common rotation. Gauge symmetry alone gives no independence of those shapes after averaging the exterior.

**What an exterior would have to transmit.** At fixed input $x$ define the ordinary covariance matrix of the conditional means $b_C=(b_i)_{i\in C}$ and its largest eigenvalue
$$
 \kappa_C(x)=\|\operatorname{Cov}(b_C\mid X=x)\|_{\rm op}.
$$
By conditional Cauchy–Schwarz in every unit output direction,
$$
 \boxed{\quad
 (\|D P f\|-\sqrt{24}\,t\sqrt{\Delta(f)})_+^2
 \le \|R\|^2
 \le t^2\mathbb E\sum_C\kappa_C(X)\operatorname{Var}(h_C\mid X).
 \quad} \tag{8}
$$
Each variance on the right is bounded by $v_f(X)=\operatorname{Var}(f(Y)\mid X)$ with mean $\Delta(f)$. For example, a uniform bound $\kappa_C\le L$ would give $\|D P f\|\le t(\sqrt{24}+2\sqrt L)\sqrt{\Delta(f)}$. This is a sufficient condition involving conditional covariances of a fixed local field independent of the test $f$. It has not been proved. Bounding each diagonal block's trace by six only gives $\kappa_C\le6n$, and taking the operator norm after averaging over $x$ would not justify (8).

## 5. Consequences after normalization

Use the physical block regime of [ZeroResponse §1](zero-response.md#1-the-setting-and-the-normalization). For a nonzero state $x$ set $f=P^m x/\|P^m x\|$. Suppose the spacing tends to zero with $am\to\tau>0$ and $\|P^m x\|/\|x\|\ge\delta>0$. This comparison can begin after an earlier preparation. Log convexity gives $\Delta(f)\le2\log(1/\delta)/m=O(a)$. Take $s=t=\beta\ge1$ with $\beta=O(\log(1/a))$ and $N=O(a^{-3})$. These size assumptions are explicit, with no identification of a physical continuum limit.

* By (3) and (4) the sequential squared response tends to zero, as does $E_r$ whenever $r=o(1/[a\log^4(1/a)])$. A field component may use the entire exterior of its color and arbitrary dependence on the star being differentiated.
* Take $p=\lceil\log(2n)\rceil$ and $R=576p^2K$ in (6). The summed tail is $O(a\log^4(1/a))$. Also
  $$
   \|Dg\|^2\le18 R I_n+72n\,\Delta(f)\,R\,16^{-p}.
  $$
  For the low eigenvalues in a given direction subtract the mean over the whole star, since that mean is constant on the rotation circle. Its remaining squared norm summed over stars is $I_n$, with 18 directions per star. Thus if $\|Dg\|$ stays bounded below, then
  $$
    \frac{I_n}{\Delta(f)}\ \ge\ \frac{c}{a\log^4(1/a)} .
  $$
  By (1) the mean number of stars per nonempty component, weighted by $\|g_{C,A}\|^2$ across the four colors, is at least $I_n/(4\Delta(f))$. Neither a large number of separate one-star terms nor large angular frequencies on a single link can explain this bound.
* Under the same nonvanishing hypothesis (8) requires
  $$
   \frac{\mathbb E[v_f(X)\sum_C\kappa_C(X)]}{\Delta(f)}
   \ \ge\ \frac{c'}{a\log^2(1/a)} .
  $$
  This test concerns the next slice, whereas $I_n$ uses variations in the input slice. Both large responses would be required at once. The weighting matters because the norm loss could concentrate on unusual inputs.

  In particular, even if one zeroes the covariance blocks between stars at periodic sup distance at most $d$, the weighted mean of the sum of the remaining operator norms must still diverge at least this fast whenever $d^3=o(1/[a\log^2(1/a)])$. Each removed block has norm at most six by Cauchy–Schwarz. The removed matrix has operator norm at most $6(2d+1)^3$ by the row sum bound on block norms. The residual matrices need not be positive. These are correlations of finitely supported insertions in the conditional law given $X$, with no assertion about their signs in an unconditional Wilson state.

The estimates remain valid if $g=P f$ is normalized once more, with squared bounds divided by $\|g\|^2=1-O(a)$. The constants in the last lower estimates may depend on the assumed lower electric norm and the displayed scaling parameters. If the total gradient itself tends to zero, neither divergence is forced. We have no general estimate excluding that possibility, no dimension-independent bound on the full gradient, and no spectral gap conclusion.

## Checks

Run [star_response.py](../../quantum/experiments/star_response.py) with NumPy. It checks the periodic star partition, the sum of individual conditional variances, random-order derivative weights and the two terms in the conditional covariance bound. The last test uses independent conditional signs sharing a common exterior variable to show why the exterior covariance can have an eigenvalue proportional to the number of blocks. This is a control for the conditional argument alone. It does not model a Wilson vacuum.
