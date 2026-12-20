# How much angular information does the Wilson stress prediction need?

20 December 2026 · [Full target](../status.md) · [Odd response](stress-innovation.md) · [Physical score](stress-physical-score.md)

**Paper result.** On the actual Wilson torus, for a bounded insertion $M$ independent of the $n$ observed links as a function of the link coordinates, put $f=\mathbb E[M\mid\text{observed links}]$. Let $P_d$ be orthogonal projection in the actual marginal onto representations with square root of the Casimir at most $d$ on **each** link. All joint coefficients are allowed. With $B=1+\beta$, for $0<\epsilon<1$,
$$
 \boxed{\qquad d\ge C B\big(B+\log(n/\epsilon)\big)
 \quad\Longrightarrow\quad
 \|f-P_d f\|_2\le\epsilon\|M\|_\infty .\qquad}                       \tag{1}
$$
The constant depends only on the compact matrix group, its representation and metric. In the fundamental quaternion convention harmonic degree $l$ has Casimir $l(l+2)$. For a compact group with finitely many components the cutoff includes all component representations. The result uses one link at a time even when the observed links interact with one another.

On the published physical refinement this gives $d=O(\log^2 D_N)$, for both the two-pin predictor and the best physical time-odd stress response. It bounds the contribution from higher angular modes directly, including arbitrary coherent combinations. It places no restriction on the number of links combined or the number of independent coefficients. It does not show that the full prediction loses a fixed fraction in one physical step.

## 1. A weighted contraction on a single link

Write $w$ for the marginal density relative to product Haar. Fix one link, all other observations and a unit Lie algebra element $a$. Let $U_s f(y)=f(e^{sa}y)$ on that link. For $\delta=c/B$ with a sufficiently small fixed $c$, the following properties hold.

1. For $|v|\le 2\delta$, $w(e^{iv a}y)$ continued in the rotation parameter has positive real part, and modulus comparable to $w(y)$. The ratio of the maximum to minimum of $w$ on the real group for that link is at most $e^{C B}$.
2. The same continuation of $f$ exists and has modulus at most $C\|M\|_\infty$.

Indeed in the joint density at most six Wilson factors vary. Each exponent changes by at most $C\beta |v|$ from the real point by expanding the matrix exponential and continuing the character and its dual separately. For small $c$ the product stays in a sector of angle less than $\pi/4$ about the positive ray and has comparable modulus. Integrating out any other variables preserves these bounds. The numerator of $f$ has the same absolute bound times $\|M\|_\infty$ since the mark avoids the link. Moving between arbitrary real link values costs at most $12\beta$ in log density.

On finite matrix coefficients define the positive Haar multiplier
$$
 C_\delta = \int_{|a|=1}\frac{U_{i\delta}+U_{-i\delta}}2\,da
$$
with normalized uniform directions and a bi-invariant metric. **It also has nonnegative real quadratic form in the weighted space.** For example
$$
 \int w(y)\overline{g(y)}g(e^{i\delta a}y)dy
    =\int w(e^{-i\delta a/2}y)|g(e^{i\delta a/2}y)|^2dy .       \tag{2}
$$
Translate the whole integrand by a real amount along the same subgroup. Its integral is unchanged by Haar invariance. Continue this identity to $-i\delta/2$, using $\overline{g(e^{\bar z a}y)}$ for the conjugate factor. This proves (2) with no periodicity assumption on $a$. The opposite sign gives the same real-part bound.

The multiplier is scalar $c_\pi$ on each irreducible by conjugation invariance. For $r=\dim G>0$ and $\lambda_\pi$ the Casimir,
$$
 c_\pi\ge \cosh(\delta\sqrt{\lambda_\pi/r}).
$$
Indeed the mean squared eigenvalue of $-i\,d\pi(a)$, averaging directions and normalized trace, is $\lambda_\pi/r$. Use convexity of $x\mapsto\cosh(\delta\sqrt x)$ on $x\ge0$. If $r=0$ every mode already has zero Casimir.

For $0<\eta<1$ take $T=(1+\eta C_\delta)^{-1}$. On polynomials (2) gives $\|Tg\|_{2,w}\le\|g\|_{2,w}$ by applying the form inequality to $Tg$. Density extends this to all inputs. For our analytic $f$ the continuation formula for $C_\delta f$ agrees with the multiplier: pair $U_s f$ against any Haar coefficient for real $s$, then continue in $s$. Thus
$$
 \|Tf-f\|_{2,w}\le\eta\|C_\delta f\|_{2,w}\le C\eta\|M\|_\infty .
$$
Let $T_d$ keep only the stated Casimir range of $T$, using the Haar decomposition on this link. The omitted part has operator norm on $L^2(w)$ at most
$$
    C e^{C B}\eta^{-1} e^{-c' d/B}.                            \tag{3}
$$
This uses the ratio bound for **one** link and the Haar multiplier norm on its tail. It holds conditionally on all other observed variables, so also jointly. Choose $d$ making (3) at most $\eta$. Then $\|T_d\|_{2,w}\le1+\eta$ and $\|T_d f-f\|_{2,w}\le C\eta\|M\|_\infty$.

## 2. Simultaneous approximation

Take the product of these truncated multipliers over all observed links. They act on distinct variables and preserve the cutoffs of the other factors. In the telescoping expansion of the product minus the identity, apply each single-link difference to the **original** $f$. Preceding factors cost at most $(1+\eta)^n$. Taking $\eta=\epsilon/(C_0 n)$ gives (1) by (3) and optimality of the weighted orthogonal projection. The only exponential norm comparison was on one group. An ordinary product of sharp Haar projections without the contraction argument would have a cost exponential in the number of links.

The multipliers are central on each link, commute with inversion and use the same cutoff on permuted links. They preserve gauge invariance of the observed functions when the variables form complete slices. Projection preserves symmetry whenever the marginal has that symmetry. The proof also gives the following variant. If the weight has property 1 and $|f(e^{iv a}y)|\le C L(y)$ with $\|L\|_{2,w}\le L_0$ uniformly for every single-link continuation, the right side of (1) can be replaced by $\epsilon L_0$ after adjusting $C$. This follows by the same norm estimate on $C_\delta f$.

## 3. Application to the stress difference on the physical torus

Let $D=D_N$ count links per unit, $R$ be the period in physical units, $n=6(RD)^3$ for the two spatial slices, $\beta=O(\log D)$, and $M$ the actual separated stress difference. Use the fixed grade-four lift and [native insertion bound](gtg-information.md#1-growth-of-the-actual-insertion), $\|M\|_\infty\le D^{4+o(1)}$. This last quantitative bound uses the interior of the published construction. For another lift (1) holds with its own norm. At fixed separation on the ordered filter the stencil avoids the observed links eventually.

For any fixed $p>0$, choose $d=C_p(1+\log D)(1+\log D+\log R)$ and use (1) with $\epsilon=D^{-p-5}$. For the antipodal pins with $F=\mathbb E[M\mid X_0,X_T]$ one obtains eventually
$$
 0\le \|F\|^2-\|P_dF\|^2\le D^{-2p}.                              \tag{4}
$$
For the two ends of the [odd slab](stress-innovation.md#2-which-trial-to-estimate), let $L$ be the conditional mean of $M$ given those ends. Reflection $J$ interchanges them, the joint law is invariant, and the best time-odd response is $Q=2\|(1-J)L/2\|^2$. The best response $Q_d$ using only gauge-invariant odd polynomials in the two ends with the prescribed per-link cutoff satisfies
$$
                   0\le Q-Q_d\le 2D^{-2p}.                         \tag{5}
$$
Indeed $P_d$ commutes with the reflection and gauge projection, and the loss of squared norm is the squared projection error. Apply this separately to both adjoint orientations in [the finite odd estimate](stress-odd-finite.md). For each fixed period the cutoff is $O_p(\log^2 D)$, with the onset allowed to depend on the period. The unselected continuum $D_n$ is positive at each fixed separation, so (4) and (5) remain valid as vanishing errors after division by the corresponding reflected norm.

This estimate controls arbitrary angular dependence at a cost that grows with the mesh. The [signed Wilson band estimate](shift-band.md) gives a useful scale comparison at much smaller degree and for a different quadratic form. The cutoffs cannot simply be identified.

## 4. Sharper degree for the physical score calculation

Keep the notation $K_x,R_z,h,s_*,L_d$ of [the physical-score calculation](stress-physical-score.md#6-optimizing-the-test-on-the-full-physical-slice). In fundamental $SU(2)$ one may replace the sufficient degree there by
$$
       d\ge C_m\beta\left(\beta+\log\frac{n}{\delta s_*}\right)
       \quad\Longrightarrow\quad L_d\ge(1-\delta)(I_1-I_2).       \tag{6}
$$
Here $n$ counts one slice and $d$ is harmonic degree per link. The estimate is simultaneous in horizontal directions. To see the improvement, fix $z$ and use the unnormalized weight
$$
    w=\frac{K_x}{R_z\int K_x R_z}.
$$
Each factor or reciprocal satisfies property 1 with smaller $c$ by the same sector argument. Its weighted norm obeys $\|g\|_{2,w}=\|g/R_z\|_{2,\mathrm{cond}}$, using the true conditional law at $z$. In particular $\|R_z\|_{2,w}=1$. Apply the variant of (1) to $g_*=R_z h$ and to $R_z$. For the former the envelope is $C\beta\sqrt n\,|b| R_z$, by the log-kernel derivative estimate in the physical-score proof. For the latter use $C R_z$. Obtain polynomials $g,r$ with
$$
  \|g-g_*\|_{2,w}\le\epsilon\beta\sqrt n\,|b|,\qquad
  \|r-R_z\|_{2,w}\le\epsilon .
$$
Center by subtracting $r\,\rho_x[g]/\rho_x[r]$ from $g$. Indeed $\rho_x[g]/\rho_x[R_z]=\mathbb E[g/R_z\mid x,z]$ has magnitude at most $\epsilon\beta\sqrt n\,|b|$ and the analogous ratio for $r$ is within $\epsilon$ of one. For $\epsilon<1/2$ this centered polynomial divided by $R_z$ approximates $h$ in the true conditional norm to within $4\epsilon\beta\sqrt n\,|b|$. It belongs to the test space since the numerator has zero $\rho_x$ mean. Averaging over $z$ and using the lower bound (6) of that note gives (6) here by taking $\epsilon=c_m\sqrt\delta\, e^{-5k\beta}s_*^2/(\beta\sqrt n)$ with sufficiently small $c_m$.

This controls the cost of representing the response, not the size of the residual information after many physical steps. In particular (5) is an upper bound on the missed part of the best odd response. It supplies no positive uniform lower bound on $Q$.

## 5. A lower bound in the direction of the stress prediction

For fundamental $SU(2)$ the fourth-moment factor in the [frame estimate](stress-physical-score.md#4-how-often-do-the-frames-nearly-fail) can be removed for the actual predictor. This matters because the predictor can favor configurations where frames are nearly singular. Use $m\ge7$ auxiliary plaquettes, $k$ the fixed patch size bound there, and $n$ links on the near pin. Keep $F=\mathbb E[M\mid X,W]$ real and put
$$
 b=\nabla_X F,\quad N=\mathbb E\sum_e |b_e|^2,\quad
 L=B\left[B+\log_+\left(\frac{B\sqrt n\|M\|_\infty}{\sqrt N}\right)\right].
$$
Here $N$ is an **averaged** norm. For $N>0$ and $\beta\ge1$,
$$
 \boxed{\qquad
 \mathbb E[I_1(b)-I_2(b)]\ge c_m e^{-10k\beta} L^{-4}\,N .
 \qquad}                                                        \tag{7}
$$
This is a loss of physical Fisher information about changing the pin, with a specific direction determined by the remote mark. The loss of the norm of the mark itself is a different quantity, as in (1) of the physical-score note.

**Weighted inverse moments for polynomials.** For a vector polynomial $p$ of degree at most $d$ per link on the $m$ selected links defining one frame, arbitrary elsewhere, one has
$$
     \mathbb E\,s_i^{-4}|p|^2\le C_m(B+d)^4\mathbb E |p|^2.         \tag{8}
$$
First, on one quaternion with tilt $e^{h u\cdot q}$, $0\le h\le6\beta$, and a fixed unit vector $a$,
$$
 \int_{|a\cdot q|\le z}|p|^2 e^{h u\cdot q}dq
 \le C(B+d) z\int |p|^2 e^{h u\cdot q}dq.
$$
Replace the square root of the weight by a polynomial of degree $O(B)$ within fixed multiplicative constants. Use the Taylor sum for $e^{h(1+u\cdot q)/2}$ through degree $\lceil 2h+2\rceil$, times $e^{-h/2}$. The missing Poisson probability is at most $1/2$ by Markov's inequality. For Haar, set $q=xa+\sqrt{1-x^2}\,v$, $v\perp a$ a unit vector. Pair $v$ and $-v$. For a polynomial of degree $l$ their mean square is $|p_0(x)|^2+(1-x^2)|p_1(x)|^2$, with degrees at most $l$. On $|x|\le1/4$ the square of a degree-$l$ polynomial costs at most $C(l+1)$ times its integral square on $[-3/4,3/4]$. Expand in the second-kind Chebyshev polynomials on that interval, bounded uniformly on the inner interval and orthogonal for the scaled semicircle weight. The Haar density and extra $1-x^2$ are bounded below on the integration interval. Integrate over $v$ to finish the one-link estimate.

Use now the maximum-area pair in §4 of the physical-score note. Fix the two columns for each candidate pair. Apply the weighted one-link estimate successively to the other $m-2$ columns for the slab about that pair's plane. With remaining variables fixed they are independent tilts, and the plane no longer changes during the integrations. Sum over pairs to obtain
$$
 \mathbb E[|p|^2\mathbf1_{s_i\le z}]
  \le C_m\min(1,[(B+d)z]^{m-2})\,\mathbb E|p|^2 .
$$
Integration proves (8) since $m-2>4$.

**Application without a cutoff assumption on the prediction.** For an edge $e$ and either endpoint $i$, approximate $b_e$ as a function of just that frame's $m$ selected links. Each component has a separate complex rotation strip of width $c/B$ and bound $C B\|M\|_\infty$, uniformly in the remaining coordinates. Indeed differentiate the finite conditional quotient once. The derivative of the Wilson exponent on the real group costs $C\beta$ and has the same bound up to constants after a small imaginary rotation, including when both rotations use the same link. The mark avoids all pin links.

On this fixed-size set Haar truncation through degree $d$ on each group gives a polynomial $p_{e,i}$ with
$$
 \|b_e-p_{e,i}\|_\infty\le C_m B\|M\|_\infty e^{-c_m d/B},\qquad d\ge C_m B^2 .
$$
For details, on one group the identity for $C_\delta$ gives an $L^2$ bound $C B\|M\|_\infty e^{-c l/B}$ on each degree $l$. Taking a supremum costs $l+1$ by the dimension $(l+1)^2$ of the degree space and homogeneity of its diagonal projection kernel. Sum the tail. Each of the remaining $m-1$ projections has sup norm at most $C(d+1)^{3/2}$ by the same kernel argument. Telescope and absorb these fixed polynomial losses in the exponential for $d\ge C_m B^2$.

Choose $d=\lceil C_m L\rceil$ so the uniform error is at most $\sqrt{N/n}$. Applying (8) to $p_{e,i}$ and (7) of the physical-score note to the error gives
$$
 \sum_{e=ij}\mathbb E\frac{|b_e|^2}{s_i^2s_j^2}
 \le \tfrac12\sum_{e=ij}\mathbb E |b_e|^2(s_i^{-4}+s_j^{-4})
 \le C_m L^4 N .
$$
Cauchy in the pointwise horizontal estimate (6) of that note proves (7). No lower bound on $N$ was needed. If $N=0$ the directional loss vanishes. The dependence on $N$ inside $L$ prevents inferring a fixed rate from this estimate alone.

## 6. Checks and scope

[stress_angular.py](../../../ym/experiments/stress_angular.py) checks (2) against direct complex-angle quadrature on a tilted circle. It also checks the real quadratic form and contraction matrices on circle modes and $SU(2)$ characters for five tilts at three truncations each. For class functions the multiplier on degree $l$ is $\sinh((l+1)\delta)/((l+1)\sinh\delta)$ by the character formula. These finite sections test signs and normalization. The inequalities in all degrees, the many-link product and the application to the stress mark are paper arguments.

The [complementary local calculation](stress-score-loss.md) estimates the size of the physical loss at order $\beta$ for specified directions. Equation (7) here includes an extended, field-dependent stress gradient but has a much worse dependence on the coupling. Neither calculation proves a fixed fractional decrease of the original predicted stress norm.
