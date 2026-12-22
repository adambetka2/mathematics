# A signed GTG test on an entire spatial slice

20 December 2026 · [Direct approach](../rigidity/gtg_direct.md) · [Local mixed derivative](../rigidity/gtg_mixed_action.md) · [Filtered odd trials](stress_filtered_odd.md) · [Checks](../../../ym/experiments/gtg_noisy_pin.py)

**Paper calculation.** The odd force on the original Wilson links admits a simultaneous test with cost at most $18b+\lambda$ per squared coefficient. Here $b$ is the coupling in the exponent and $\lambda$ the precision of an auxiliary observation of the spatial slice. The coefficients can see the entire noisy slice including their own link. They may also use any earlier clean links in a common order. Adjacent active links are allowed. The test uses no inverse of a force covariance. The commutator derivatives give a finite exact frame for this measurement. A lower estimate on the size of the observed signed response in the late state is still required.

## 1. Put the measurement on the original torus

Work on a rectangular four-dimensional periodic box with time length $2T$, half length and spatial sides at least two. Use product probability Haar, a compact matrix group in a faithful unitary representation, $\tau$ normalized real trace, and the metric $|A|^2=-\tau(A^2)$ on its Lie algebra. The density is proportional to $\exp(b\sum_p\tau(P_p))$, using each unoriented elementary face once and $b>0$. Use the [two half densities](stress_link_rotations.md#1-one-trial-and-its-measured-response) $p_+,p_-$ with equal shares of the spatial action at the pins. Write $X$ for the slice at zero and $U$ for the antipodal slice. The halves are reflected independent copies given $X,U$.

Let $M$ be a bounded, possibly complex mark in the open positive half, independent of the pin coordinates as a function. Write $F=\mathbb E[M\mid X,U]$, let $D_e$ differentiate $X_e$ by left multiplication in an orthonormal Lie basis, and form
$$
       S_e=D_e\log p_+-D_e\log p_- .
$$
Only the two temporal plaquettes at $e$ remain. Differentiating the normalized conditional expectation gives
$$
       \mathbb E[S_e M\mid X,U]=D_e F .                              \tag{1}
$$
In fact the derivative of the positive half normalizer is exactly the conditional mean of the negative half score. All derivatives at fixed cutoff can be taken under the integral by compactness.

Add an independent observation per link given $X$, with density
$$
 q_\lambda(y\mid x)=Z_\lambda^{-1}
                  \exp\{\lambda\tau(yx^{-1})\},\qquad \lambda>0.
$$
This operation leaves the original law unchanged on all its variables. In a fixed ordering of the links set
$$
 \mathcal F_e=\sigma(Y_{\rm all},X_{<e}),\qquad
 h_e=\mathbb E[S_eM\mid\mathcal F_e]=\mathbb E[D_eF\mid\mathcal F_e],
 \qquad P_M=\sum_e\mathbb E |h_e|^2 .                               \tag{2}
$$
Using just $Y_{\rm all}$ also works. The noise does not have to come from an RG step. It controls the price of allowing the coefficient to see its own link. It is important to retain color information in the observation. Conditioning an equivariant color vector only on gauge invariant scalars would average it to zero for a simple Lie algebra and an invariant mark.

## 2. Bound all coefficients at once

Use the full augmented density $p\propto p_+p_-\prod_e q_\lambda(Y_e\mid X_e)$ and put $Z_e=D_e\log p$. For bounded complex $\mathcal F_e$-measurable Lie coefficient arrays $v_e$ take $W=\sum_e v_e\cdot S_e$ with bilinear pairing in the chosen real frame. Then
$$
 \mathbb E|W|^2
  \ \le\ \mathbb E\left|\sum_e v_e\cdot Z_e\right|^2
  \ \le\ (18b+\lambda)\,\mathbb E\sum_e|v_e|^2 .                      \tag{3}
$$

For the first inequality condition on $X,U,Y$. The two half sums are independent with the same conditional law. The odd variance is the sum of their variances. The even second moment adds the square of the conditional mean of the full sum, including the observation score.

For the second inequality fix $Y$. First take real coefficients. In a cross term $e<f$ integrate by parts in $X_f$, the later variable. Both coefficients are constant along this integration fiber. The derivative lands only on $Z_e$. In the reversed term the same argument applies, and the derivatives commute across links. For a diagonal term the entire coefficient is constant along its own fiber. Consequently
$$
 \mathbb E\left|\sum_e v_e\cdot Z_e\right|^2
   = \mathbb E\left[\left.\frac{d^2}{dt^2}\right|_{0}
              (-\log p)((\exp(t v_e)X_e)_e,\ldots)\right],           \tag{4}
$$
where the vectors on the right are frozen at the sample. This proof works for arbitrary measurable dependence as above. Sum the real and imaginary versions for complex coefficients.

For a face with pin links $I$ its trace has absolute second derivative at most $(\sum_{e\in I}|v_e|)^2$. For a repeated derivative on one factor use $-v_e^2\ge0$ against a unitary product. For derivatives on different factors use normalized Hilbert–Schmidt Cauchy. Inverses leave the same bounds. Each of four spatial faces per pin link costs at most $4b\sum_{e\in I}|v_e|^2$. Two temporal faces per link involve that pin link alone. Each copy costs at most $\lambda |v_e|^2$, since the normalizer is constant. This gives (3) including the adjacent cross terms.

Now take $v_e=h_e$ in (3). By (2), $\mathbb E[\bar W M]=P_M$. Average $W$ over the auxiliary copies at fixed original field. This preserves the pairing, can only decrease the norm, and gives a genuine odd trial $W_0$ supported in $[-1,1]$ in links, since only its coefficients used the extra variables. For a gauge invariant mark this trial is gauge invariant by equivariance. With zero convention for a null trial,
$$
            \frac{2|\mathbb E[\bar W_0 M]|^2}{\mathbb E|W_0|^2}
                   \ \ge\ \frac{2P_M}{18b+\lambda}.                \tag{5}
$$
No uniform control of the bare mark or its derivatives enters the constant. At a fixed cutoff one can use bounded conditional versions in (2), or approximate in $L^2$ in (3).


## 3. What the commutator detects

For each link choose two spatial plaquettes $P,Q$ on the observed slice at its starting point, with $P$ starting in direction $e$ and $Q$ starting in a different direction. One can use the planes $12$ and $32$ after permuting coordinates. Only the values of $P,Q$ as functions of $Y$ will be used. For right insertions $r,s$ define
$$
 V_{r,s}(P,Q)= (\nabla_1\Delta_2 C)(Pr,Qs),\qquad
 C(p,q)=1-\tau(pqp^{-1}q^{-1}).
$$
Derivatives are left rotations of the indicated group argument. This is the [mixed derivative](../rigidity/gtg_mixed_action.md#1-measurement-and-conventions) with the right insertions held fixed. The following identity is pointwise for every $P,Q$.

For a simple nonabelian Lie algebra, average $V V^{\mathsf T}$ with independent Haar $r,s$. The two shifted arguments are independent Haar. Invariance under simultaneous conjugation makes every eigenspace an ideal, so the average is $\omega I$. Its trace is positive because $\Delta_1\Delta_2 C(1,1)=2d_{\mathfrak g} c_A>0$ would be impossible for identically zero $V$. A finite positive quadrature independent of $P,Q$ suffices. Matrix elements and conjugates give a fixed finite dimensional space of polynomials in the entries of the insertions of degree at most four in each insertion for all products of two components. The Haar moment vector is in the convex hull of the compact evaluation image, hence is a finite convex combination.

For $SU(2)$ one may use the 24 unit quaternions
$$
   \mathcal D=\{(\pm e_i\pm e_j)/\sqrt2:0\le i<j\le3\}
$$
independently in each argument, with uniform weights. Odd monomials vanish by sign symmetry. The coordinate second and fourth moments are $1/4,1/8$ and the mixed square moment is $1/24$, as on the unit three-sphere. Left multiplication by a fixed unit quaternion preserves exactness. To compute the constant write $d(p)=1-\tau(p)^2$ and $H=C-d(p)-d(q)+3/4$. The [Laplacian identities](../rigidity/gtg_mixed_action.md#2-original-wilson-measure-proved-in-lean) give $-\Delta_i H=8H$ for either $i$ and $V=-8\nabla_1 H$ at the shifted pair. The [Haar integral of $H^2$](stress_link_rotations.md#5-a-test-with-a-closed-form-answer) is $7/48$. Thus
$$
     3\omega=64\cdot8\cdot 7/48=224/3,\qquad
     \operatorname{avg}_{r,s\in\mathcal D} V_{r,s}V_{r,s}^{\mathsf T}
            =\tfrac{224}{9} I_3 .
$$
Each vector in the sum is known given $\mathcal F_e$, so in particular
$$
 \boxed{\quad
 P_M=\frac9{224}\sum_e\mathbb E\operatorname{avg}_{r,s\in\mathcal D}
   \left|\mathbb E[(V_{r,s}(P,Q)\cdot S_e)M\mid\mathcal F_e]\right|^2
 \quad}                                                               \tag{6}
$$
for $SU(2)$. Individual insertions use a color frame. The sum is independent of it. The insertions are essential for the pointwise assertion, since the unrotated derivative vanishes at a flat pair.

**What smoothing can lose.** Even the $Y$-only version of (2) vanishes exactly when $\mathbb E[D_eF\mid X]$ vanishes for all $e$. To see this, multiply a zero conditional expectation by the positive density of $Y$. The remaining transform acts on the finite signed measure $d\zeta(x)=\mathbb E[D_e F\mid X=x]\,d\mu_X(x)$ componentwise. Embed the array of unitary matrices into a real Euclidean space by normalized Hilbert–Schmidt coordinates. The kernel up to a constant is $e^{\lambda\langle y,x\rangle}$. Its quadratic integral against $\bar\zeta,\zeta$ is
$$
   \sum_{j\ge0}\frac{\lambda^j}{j!}
          \left\|\int x^{\otimes j}\,d\zeta(x)\right\|^2 .
$$
Continuity, full Haar support and uniform absolute convergence justify this evaluation when the transform vanishes almost everywhere. All polynomial moments vanish, so Stone–Weierstrass gives $\zeta=0$ by faithfulness. The converse follows by conditioning, also for the ordered observations. This is injectivity at fixed cutoff. Small singular values can suppress the measured size, and the original average over $U$ can already cancel signs.

## 4. A precise lower estimate still needed

Use the [paired stress placements](stress_link_rotations.md#4-a-direct-finite-inequality-in-the-physical-stress-channel), now with $H=D_N$ links per physical unit and $L=A,A^*$ the two orientations supported in $[a,b_{\rm end}]$. Write $U_m,U_{m+1}$ for their paired reflected norms squared at the initial position and after $H$ links. For $0\le j<H$ choose an integer $1\le l_j\le T-a-b_{\rm end}-2j-1$ common to the two orientations. Set
$$
             M_{j,L}=\tau_{j+1}L-\tau_{j+1+l_j}L.
$$
Apply (5) at each step, translating the odd slab back by one link as in the [filtered estimate](stress_filtered_odd.md#2-sum-local-responses-without-a-distant-boundary-hypothesis). It gives the finite bound
$$
 \boxed{\quad U_m-U_{m+1}\ \ge\
       \frac{2}{18b+\lambda}\sum_{j=0}^{H-1}\sum_{L=A,A^*} P_{M_{j,L}} .\quad}  \tag{7}
$$
Each summand may use its own ordering. At $\lambda=b$ a bound on the sum by **at least** $c\,b\,U_m$ with one $c>0$ at arbitrarily late $m$, then arbitrarily large refined periods and then arbitrarily fine meshes would suffice. Taking any $0<\eta<\min(1,2c/19)$ would give the selected gap at least $-\log(1-\eta)/4$. The shared constant in this lower estimate is missing. The response is allowed to use the whole spatial slice in view of the [support obstruction](gtg_stress_delocalization.md).

There are three different statements here. Formula (6) loses no color direction in measuring (2). Formula (3) bounds the cost of using *all* the measured directions simultaneously. Neither shows that the normalized late stress prediction has a large enough derivative after the conditional averages in (2).


## 5. Two independent controls

Use the stationary pair of independent $SU(2)$ rotors from the [rotation calculation](stress_link_rotations.md#5-a-test-with-a-closed-form-answer). The step density on each rotor is $q_b$. For this paragraph $H$ again means the centered two-coordinate commutator. Put
$$
      a(b)=1-\frac{4I_2(b)}{b I_1(b)},\qquad \rho=a(b)^2 ,
$$
where $I_j$ are the modified Bessel functions. Use the infinite stationary law and $M=H(X_s)$, $s\ge2$. Its prediction from $X_0$ is $\rho^s H$. The simple $Y$-only version of (2) multiplies the gradient of this prediction by $a(\lambda)^2$, since central convolution commutes with the rotations and the pin marginal is Haar. Also $\int|\nabla H|^2=16\int H^2$. There is no spatial potential so the cost is $2b+\lambda$. The drop from distance $s-1$ to $s$ is $\rho^{2(s-1)}(1-\rho^2)\|H\|^2$. The fraction supplied by (5) is therefore
$$
           \frac{32\rho^2 a(\lambda)^4}{(2b+\lambda)(1-\rho^2)}.       \tag{8}
$$
This compares with the one-step drop for the unfiltered mark on the infinite chain. The odd Cauchy bound here also follows directly by conditioning on the two neighbors. For a transfer eigenfunction of norm one their prediction difference has squared norm $2\rho^{2(s-1)}(1-\rho^2)$ and odd projection divides the difference by two.

As $b\to\infty$, $a(b)=1-4/b+O(b^{-2})$. Any $\lambda\to\infty$ with $\lambda/b\to0$ captures asymptotically the full drop. The leading loss at $\lambda$ of order $\sqrt b$ is $16/\lambda+\lambda/(2b)$, minimized by $\lambda=\sqrt{32b}$. For $\lambda=b$ the fraction tends to $2/3$.

The [numerical control](../../../ym/experiments/gtg_noisy_pin.py) separately uses two **interacting** circles, with angles $x=(x_1,x_2)$, $g(x)=\cos(x_1-x_2)$ and symmetric transfer
$$
 K(x,y)\propto\exp\left(
 b\sum_i\cos(y_i-x_i)+\tfrac b2(g(x)+g(y))\right).
$$
Use period twelve, a difference of $g$ at steps two and four and $\lambda=b$. The cost coefficient becomes $4b+\lambda$. Direct periodic quadrature and matrix multiplication compute the signed pairings, the norm bound for arbitrary ordered coefficients at each observed pair and the drop. At $b=2.4$ the $Y$-only and ordered lower bounds are about $0.00221$ and $0.00332$ of the drop. The change between 16 and 20 nodes per angle is below $10^{-8}$ for these ratios. Thus a bound nearly sharp in (8) can give small fractions in other dynamics. Neither control measures the four-dimensional stress response.

