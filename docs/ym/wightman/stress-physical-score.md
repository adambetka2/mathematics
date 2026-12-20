# Physical information lost after a Wilson slice

20 December 2026 · [Stress prediction](stress-innovation.md) · [Signed Hessian](shift-signed.md) · [Earlier information estimate](../../quantum/transport.md)

This calculation is on the original periodic Wilson measure, at every positive bare coupling. It concerns a change of **spatial links on the near pin**. There is a loss even after projecting out the relative gauge rotations of adjacent slices. The estimate for loops is independent of the number of unmarked links. For fundamental $SU(2)$, noncommutativity gives control of all directions perpendicular to gauge transformations in a specified norm. The constants deteriorate with the coupling. No positive lower bound in physical units is claimed.

## 1. Which information is being lost?

Write $X,Y,Z$ for the spatial fields at times $0,1,2$ in links, and $W$ for the other pin at time $T\ge4$ on a time circle of length $2T$. Condition on $X,W$. Use the positive half of the Wilson path. Write $[Y],[Z]$ for the spatial gauge orbits, with no relative time links observed. Equivalently use the physical transition kernel between spatial arrays, with each intervening layer of time links integrated. That kernel uses just the nearest pair of slices by plaquette factorization. Throughout the calculation the other pin can also be dropped in a stationary ground-state chain.

For a fixed tangent vector $b$ at $X$, let $S_1$ be the derivative in direction $b$ of the log conditional density of $[Y]$ given $X,W$, and $S_2$ the corresponding score for $[Z]$. Take product Haar pushed forward to orbits as reference. Densities are smooth positive functions of the input links by compactness, including at a configuration with nontrivial stabilizer. No derivative of the choice of $b$ is intended. Write $I_j=\mathbb E[S_j^2\mid X,W]$. By the Markov property,
$$
 S_2=\mathbb E[S_1\mid X,W,[Z]],\qquad
 I_1-I_2=\mathbb E[(S_1-S_2)^2\mid X,W].
$$
In particular this difference measures information accessible on gauge orbits. The lower bound on discarded time-link noise in [the signed calculation](shift-signed.md#1-extracting-the-positive-difference) concerns a different orthogonal component.

For a real stress mark $M$ beyond $Z$ inside the positive half put $F=\mathbb E[M\mid X,W]$, $G_j=\mathbb E[M\mid [X_j],W]$ for $X_1=Y$, $X_2=Z$. These are the actual near-pin predictors. With the near pin varied and the other pin fixed,
$$
 \partial_b F=\mathbb E[S_j(G_j-F)\mid X,W],\qquad
 |\partial_b F|^2\le I_2\,\mathbb E[|G_2-F|^2\mid X,W].       \tag{1}
$$
This follows by differentiating the initial transition of the bridge. It holds for a complex mark as well. A loss from $I_1$ to $I_2$ reduces the upper bound on the transmitted information available for this derivative. The variance in (1) is for moving **toward** the source. Its expectation is $\|G_2\|^2-\|F\|^2$. Both bridge identities hold before the ordered limits.

## 2. A local inverse with zero conditional mean

Use a compact matrix group, normalized real trace $\tau$ of a faithful unitary representation and Wilson factors $e^{-\beta(1-\tau)}$. Let $B$ be a set of $k$ spatial links. Let $\phi$ be any real gauge-invariant polynomial in their entries and conjugates. Denote by $K_B$ convolution on each link with the probability density proportional to $e^{\beta\tau}$.

There is an exact gauge-invariant polynomial $u_\phi=K_B^{-1}\phi$ on this finite coefficient space. Indeed each irreducible appearing in the polynomial on a link is a summand of a tensor word of the given representation and its dual. This word occurs with positive coefficient in the character expansion of the exponential. Each convolution multiplier is its irreducible character coefficient divided by dimension and the normalizer. They are all strictly positive. Centrality gives commutation with left and right translations, including the vertex gauge action. The inverse uses only finitely many multipliers. For fixed words $\|u_\phi\|_\infty$ stays bounded as $\beta\to\infty$ since the one-link laws concentrate at identity by faithfulness. For a simple loop in the fundamental quaternion convention the inverse just multiplies its half trace by $[I_1^{\rm Bes}(\beta)/I_2^{\rm Bes}(\beta)]^k$, with modified Bessel functions.

Keep the temporal links $q$ from $X$ to $Y$ and $q'$ from $Y$ to $Z$ for the calculation. Condition on everything except $Y_B$. Its density is the normalized product
$$
 K_B(X^q_B,y_B)\,R_B(y_B),\qquad X^q_{ij}=q_i^{-1}X_{ij}q_j.
$$
Here $R_B$ is the product of the touching spatial factors at $Y$ and the $k$ outgoing temporal factors involving $q',Z$. There are at most $5k$ factors, so $e^{-10k\beta}\le R_B\le1$. In particular $R_B$ is independent of $X,q$. Define
$$
 H_B=\frac{u_\phi(Y_B)-\phi(X)}{R_B(Y_B)} .
$$
For several uses of a block the corresponding $\phi$ is understood. Then
$$
 \mathbb E[H_B\mid\text{outside }Y_B]=0,\qquad
 \mathbb E[S_1 H_B\mid X,W]=(\partial_b\phi)(X)\,\mathbb E[R_B^{-1}\mid X,W].    \tag{2}
$$
The first identity is the inverse formula and $\phi(X^q)=\phi(X)$. For the second, differentiate $\mathbb E[H_B\mid X,W]=0$ including the explicit $-\phi(X)$ term. The trial is a gauge-invariant observation of $Y$ and its **outgoing** layer, with parameters $X,W$. Its conditional expectation given $X,W,[Y]$ depends on $X$ only through that explicit term in the integrand. This is because the outgoing physical path given $[Y],W$ is independent of $X$. Thus the likelihood derivative is exactly $S_1$. Also $H_B$ is orthogonal to $S_2$ by the first identity. One can project the trial onto $[Y],[Z]$ conditional on the pins without changing either pairing.

For any family of disjoint blocks with no spatial square meeting two different blocks, the $H_B$ are conditionally orthogonal given $X,W$, again by the first identity. Bessel's inequality and $\mathbb E H_B^2\le(\|u_\phi\|_\infty+\|\phi\|_\infty)^2\mathbb E R_B^{-2}$, all conditional on the pins, give
$$
 \boxed{\quad I_1-I_2\ \ge\
 \sum_B
 \frac{(\partial_b\phi_B)^2}{(\|u_{\phi_B}\|_\infty+\|\phi_B\|_\infty)^2}
 \frac{(\mathbb E[R_B^{-1}\mid X,W])^2}{\mathbb E[R_B^{-2}\mid X,W]} .\quad}       \tag{3}
$$
Omit zero polynomials. The last ratio is at least $e^{-10k\beta}$ since $R_B^{-2}\le e^{10k\beta}R_B^{-1}$ and $R_B^{-1}\ge1$. For any finite list of fixed patches and translates, color the conflict graph of the blocks, counting repeated patches as conflicts. Its degree is bounded independently of volume. Sum (3) and divide by the number of colors. In particular with $\beta\ge1$ and $k$ the maximum support size,
$$
 I_1-I_2\ge c\,e^{-10k\beta}\sum_\phi |\partial_b\phi|^2.         \tag{4}
$$
The exact variance ratio in (3) is preferable when available. The exponential is a cost for changing the conditional measure, even though the inverse multiplier itself tends to one.

## 3. Detecting all horizontal directions for fundamental SU(2)

Use the unit quaternion convention and $\beta\ge1$. Here is a particular finite list of real Wilson polynomials for (4). At every site $i$ take $m\ge 7$ elementary plaquettes in planes 12 at bases $i+3l e_3$ for $0\le l<m$, transported to $i$ along the straight axis-3 segment. Use spatial sides at least $3m+3$. Let $A_i$ be the $3\times m$ matrix of the imaginary parts of these based holonomies, and put $s_i=\sqrt{\lambda_{\min}(A_i A_i^\top)}$. For each spatial edge $e=ij$ let
$$
 R_e^{\rm ad}=\operatorname{Ad} X_e,\qquad C_e=A_i^\top R_e^{\rm ad} A_j.
$$
The entries of $C_e$ are gauge invariant. Explicitly the dot product of imaginary parts is the product of two half traces minus the half trace of the product, using transport of the second loop. Distinct entries can use overlapping paths. Use (4) with one patch per entry. The maximum number $k$ of distinct links in any patch is fixed once $m$ is fixed.

Let $b_e=\dot X_e X_e^{-1}$ and $\dot C_e=\partial_b C_e$. Where all $s_i>0$, there are Lie algebra elements $\xi_i$ such that
$$
 8\sum_{e=ij}s_i^2s_j^2|b_e-\xi_i+R_e^{\rm ad}\xi_j|^2
       \le\sum_e\|\dot C_e\|_{\rm HS}^2.                         \tag{5}
$$
In fact let $A_i^+=A_i^\top(A_i A_i^\top)^{-1}$, $L_i=\dot A_i A_i^+$ and $\operatorname{ad}\xi_i=\operatorname{skew}L_i$. The last equation is solvable since the imaginary quaternion bracket is twice the cross product. Suppress the superscript on $R=R_e^{\rm ad}$ temporarily. Direct multiplication gives
$$
 (A_i^+)^\top \dot C_e A_j^+ R^\top=L_i^\top+\dot R R^\top+R L_j R^\top .
$$
Taking the skew part eliminates the two symmetric terms, even though the loop frames themselves vary with $X$. Since $\|\operatorname{ad}v\|_{\rm HS}^2=8|v|^2$ and $\|A_i^+\|_{\rm op}=1/s_i$, this gives (5). The infinitesimal adjoint representation would vanish in an Abelian group.

For $b$ perpendicular to the orbit, write $N=\sum_e|b_e|^2$. Pair the difference in (5) with $b$. The gauge term drops out pointwise. Weighted Cauchy and (4) give
$$
 \boxed{\quad
 I_1-I_2\ge c_m e^{-10k\beta}\,
       \frac{N^2}{\displaystyle\sum_{e=ij}|b_e|^2/(s_i^2s_j^2)} .
 \quad}                                                        \tag{6}
$$
Use zero for the ratio if $N=0$. In particular the loss is strictly positive in every nonzero horizontal direction at a configuration of full frame ranks. The score for a vertical direction vanishes because the observed transition is gauge invariant. These statements concern the kernel of the quadratic form, including directions that depend on the input. They impose no cutoff on the angular or spatial complexity of the direction.

## 4. How often do the frames nearly fail?

With probability on the original Wilson torus,
$$
 \Pr\{s_i\le z/\sqrt\beta\}\le C_m z^{m-2}\quad(0<z<1),\qquad
 \mathbb E\,s_i^{-p}\le C_{m,p}\beta^{p/2}\quad(0<p<m-2).    \tag{7}
$$
For each of the $m$ plaquettes choose one link in direction 1. Condition on everything else. The selected links share no plaquette, hence are independent, and none lies on the transporting paths. Each transported holonomy is an orthogonal image of its selected quaternion, with density proportional to $e^{h u\cdot q}$ on $S^3$, $0\le h\le6\beta$, $|u|=1$.

For any unit four-vector $a$ the density of $a\cdot q$ on $[-1/4,1/4]$ is bounded by $C\sqrt{1+h}$ uniformly in $u$. Indeed writing $b=a\cdot u$ and $r=\sqrt{1-x^2}$, its unnormalized density is proportional to
$$
 r e^{hbx}\,\frac{\sinh(h r\sqrt{1-b^2})}{h r\sqrt{1-b^2}},
$$
with continuous value at zero argument. The normalizer is bounded below by $c e^h/(1+h)^{3/2}$ by a cap about $u$. For $\sqrt{1-b^2}\ge1/2$ use $bx+r\sqrt{1-b^2}\le1$ and the denominator gain $1/(1+h)$. Otherwise the exponent is at most $3h/4$ on this interval. In particular for any unit three-vector $n$ each column has $|n\cdot A_{i,l}|\le d$ with conditional probability at most $C\sqrt\beta d$.

No growing net of directions is required. Select a pair of columns of maximum cross-product norm $B$, nonzero almost surely. If $s_i\le d$, all columns have projection at most $d$ on some common unit normal. Expanding each triple determinant along that normal bounds it by $3d B$. Consequently every other column is within $3d$ of the plane of the selected pair. Sum over the possible pairs, conditioning just on their two values for each test. Independence bounds the probability by $\binom m2(C\sqrt\beta d)^{m-2}$. This proves (7) by integration. This bound is per site and avoids conditioning on a good event throughout the entire volume.

As an example of a volume-independent average bound, suppose $m>10$. Use $\|b_e\|_p=(\mathbb E |b_e|^p)^{1/p}$ on the pins. By (7), Cauchy and Hölder,
$$
 \mathbb E\sum_{e=ij}\frac{|b_e|^2}{s_i^2s_j^2}
       \le C_m\beta^2\sum_e\|b_e\|_4^2.
$$
Combining this with (6) by another Cauchy gives
$$
 \mathbb E(I_1-I_2)\ge c_m\beta^{-2} e^{-10k\beta}
      \frac{(\sum_e\|b_e\|_2^2)^2}{\sum_e\|b_e\|_4^2}.            \tag{8}
$$
There is no independence assumption on $b$ and the plaquettes. In particular one may take $b=\nabla_X F$ for the smooth real stress prediction on the finite torus. This field is horizontal by gauge invariance of the conditional mean. For a complex prediction apply the calculation separately to the two real components.

## 5. Where this reaches the stress loss

Use $b=\nabla_X F$ for a real prediction and denote the right side of (6) by $L_b$. Equations (1) and (6) give the direct finite-box bound
$$
 \|G_2\|^2-\|F\|^2\ \ge\
       \mathbb E\frac{|\nabla_X F|^4}{I_1-L_b}.                   \tag{9}
$$
A zero denominator forces the gradient to vanish by (1), and the ratio is taken as zero there. This is a strict improvement over the denominator $I_1$ wherever the gradient is nonzero and the frame ranks are full. The omitted component is physical and detected by the loop tests in (2). The projection onto gauge orbits occurs **before** its cost is estimated.

There are three limits on the conclusion. The large weak-coupling loss in (4) comes from inverse spatial and outgoing weights. It can overwhelm a physical step under logarithmic tuning. The bound also involves a normalized gradient of the actual predictor, which is not bounded below here in units of its variance. Finally (9) moves just one pin by two links. The [full shift identity](stress-innovation.md#3-what-changing-one-pin-costs) includes the other pin, and one physical unit contains a growing number of links. There is no inference of a uniform positive rate for $A(t)$ from (9).

## 6. Optimizing the test on the full physical slice

There is a way to avoid the inverse-weight loss in (4) **relative to the true information loss**. The resulting statement is quantitative in the angular degree, with a dependence on the number of links. Its proof uses (6) only to specify how accurate the approximation must be.

Write $n$ for the number of spatial links. Fix $X,W$ throughout. On observing $[Z]=z$, the conditional density of $[Y]=y$ against pushed-forward Haar is proportional to
$$
     K_x(y) R_z(y),\quad
 K_x(y)=\int\prod_e e^{-\beta(1-\tau((X^q)_e y_e^{-1}))}\,dq,\quad
 R_z(y)= e^{-V(y)} K_y(z).
$$
Here $V=\beta\sum_{p\text{ spatial}}(1-\tau_p)$ and both time-link layers are now integrated. Write $\rho_x$ for the normalized law with density proportional to $K_x$ alone. The conditional score for $y$ at fixed $z$ is
$$
 h(y,z)=S_1(y)-S_2(z)
       =\partial_b\log K_x(y)-\mathbb E[\partial_b\log K_x([Y])\mid X,W,z] .
$$
For each real gauge-invariant polynomial $g$ on the slice take the test
$$
 T_g=\frac{g(y)-\rho_x[g]}{R_z(y)} .
$$
It is exactly centered given $z$. Its pairing with the score is
$$
 \mathbb E[h T_g\mid X,W,z]
     =\frac{\partial_b\rho_x[g]}{\rho_x[R_z]} .                   \tag{10}
$$
The derivative holds $g$ fixed. The numerator is a finite convolution calculation on the input. Take a basis of gauge-invariant polynomials of degree at most $d$ per link and let $G(z)$ be the conditional Gram matrix of their tests and $l(z)$ the vector (10). Then
$$
 L_d=\mathbb E[l(z)^\top G(z)^+ l(z)\mid X,W]\ \uparrow\ I_1-I_2.    \tag{11}
$$
The expression is the squared projection norm by least squares, with the Moore–Penrose inverse on the range. To see density, take $g_*(y,z)=R_z(y)h(y,z)$. It satisfies $\rho_x[g_*]=0$ and its test equals $h$. Approximate it by polynomials in $y$, averaging over vertex rotations to retain invariance. Coefficients may depend on $z$, as allowed by conditional optimization. For the unconditioned square norm integrate the increasing bounded projection norms. This proof works for a faithful unitary realization on any compact group by polynomial density. It does not impose a new weighting on the Wilson run.

**Finite degree in the quaternion convention.** For the full-rank frames of §3 let $s_*=\min(1,\min_i s_i)$, and take $0<\delta<1$. Then
$$
 d\ge C_m\beta\big[\beta n+\log(1/(\delta s_*))\big]
 \quad\Longrightarrow\quad
 L_d\ge(1-\delta)(I_1-I_2) .                                    \tag{12}
$$
The statement holds simultaneously for all horizontal directions at those pins. To prove it, $e^{-2\beta n}\le K_x(y)\le1$ and $e^{-4\beta n}\le R_z(y)\le1$ since a cubic slice has $n$ spatial faces. The conditional density of $y$ is bounded above by $e^{6\beta n}$. The density of $\rho_x$ is bounded by $e^{2\beta n}$. Thus the map $g\mapsto T_g$ from Haar $L^2$ to conditional $L^2$ has norm at most $2e^{8\beta n}$ by the triangle inequality and Cauchy.

For any one $y_e$ vary it along $y_e\mapsto e^{u a}y_e$, $a$ a unit imaginary quaternion. The function $g_*$ is holomorphic for $|\operatorname{Im}u|<c/\beta$, with bound $C\beta\sqrt n\,|b|$, uniformly in the real part, in other links and in $z$. Indeed each varying exponent is a linear combination of $\cos u,\sin u$ with real coefficients of magnitude at most $\beta$, plus a constant. In $K_x$ only one factor changes. At a fixed real part its complex phase has magnitude less than $\pi/4$ if $c$ is small, and the change in the real part of the exponent is bounded. Thus $|K_x|$ is comparable to the integral at the real part even when that integral is tiny. Differentiating in direction $b$ costs at most $C\beta\sum_e|b_e|$. The four touching spatial factors and one outgoing temporal factor in $R_z$ likewise change by bounded factors. The centering term in $h$ is constant in $y$.

The $L^2$ tail above harmonic degree $d$ in that link is at most $C\beta\sqrt n\,|b|e^{-c' d/\beta}$. In detail, by shifting the circle by $\pm ic/(2\beta)$ and using Parseval, the squared Fourier mass at $|j|>d/2$ is at most $C\beta^2 n |b|^2 e^{-cd/(2\beta)}$. Integrate over the link and average the axis $a$ by conjugation. On the degree-$l$ spherical harmonics of $S^3$, left multiplication has weights $-l,-l+2,\ldots,l$ in each copy of $\operatorname{Sym}^l\mathbb C^2$. By Schur averaging at least a fixed fraction lies at $|j|>d/2$ for every $l>d$. This proves the claimed tail. The Haar projections for different links commute and preserve the gauge-invariant subspace. The error of their product is therefore at most $C\beta n|b|e^{-c'd/\beta}$ in Haar norm. These projections are genuine polynomial truncations in the quaternion entries.

Project $g_*$ this way for every $z$. After division and centering, the squared error in approximating $h$ by these tests is at most $C e^{16\beta n}\beta^2 n^2 |b|^2e^{-2c'd/\beta}$. Meanwhile (6) gives $I_1-I_2\ge c_m e^{-10k\beta}s_*^4 |b|^2$. The orthogonal projection has no larger error than the exhibited tests, proving (12). By (7), with probability at least $1-\eta$ one can take $s_*\ge c_m\beta^{-1/2}(\eta/n)^{1/(m-2)}$ by a union bound. In particular at fixed accuracy and confidence the degree per link grows at most as $O_m(n\beta^2)$. The number of joint coefficients can still be very large.

**Interpretation.** One can replace $L_b$ in (9) by $L_d$. At fixed accuracy this removes the exponential penalty for *representing* the physical loss relative to its optimal value. It gives no lower estimate of the optimal value independent of (6), and no estimate on the transmitted fraction after a full physical unit.

The [weighted angular calculation](stress-angular.md#4-sharper-degree-for-the-physical-score-calculation) improves the sufficient degree to logarithmic dependence on the volume. Its [stress-gradient estimate](stress-angular.md#5-a-lower-bound-in-the-direction-of-the-stress-prediction) also removes the fourth-moment input in (8) for the actual predictor. See [the complementary score calculation](stress-score-loss.md) for a stronger coupling dependence on specified directions.

## 7. Independent checks

Run [stress_physical_score.py](../../../ym/experiments/stress_physical_score.py). The frame check differentiates $A^\top R B$ with independently varying endpoint matrices and edge, verifying the skew identity and (5) on 500 samples. The second check uses a spatial graph consisting of a four-edge cycle with a single plaquette. If $x=\cos\alpha$ is the input half trace, the normalized physical kernel in the future half trace $y$ is
$$
 \sum_{j\ge1}\left(\frac{I_{j+1}^{\rm Bes}(\beta)}{I_1^{\rm Bes}(\beta)}\right)^4
 \chi_{j+1}(x)\chi_{j+1}(y)+1,\qquad
 \chi_l(\cos\theta)=\frac{\sin(l\theta)}{\sin\theta}.
$$
This follows by convolving the four independent central bond densities and averaging the endpoint frame. Multiply by $e^{\beta(y-1)}$ and the outgoing physical kernel at angle $1.6$ to get the bridge density relative to class Haar. The code differentiates the input angle, checks the centered test identity, and calculates conditional projection norms by QR at two quadrature orders. At $\beta=12$, $\alpha=1$ the first mode captures about $8.03\times10^{-7}$, eleven modes exceed $99\%$, and sixteen capture about $0.999995$. These numbers concern the one-cycle bridge. They give no four-dimensional rate.
