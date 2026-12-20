# How much energy can signed translates remove?

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [The projected measurement](gtg-smoothed-history.md) · [Bounded angular probes](gtg-window-resampling.md) · [Other time filters](gtg-interference.md#10-normalized-time-antisymmetric-filters-of-the-physical-stress)

**Paper calculation for review.** On the same selected Wilson history as the [smoothed measurement](gtg-smoothed-history.md#1-the-input-and-the-measurement), take a positive time step of length comparable to the measurement radius. Use the mixed commutator on the original fine field, with all the random blocking steps integrated out. For arbitrary signed combinations of $n+1$ successive translates the least fractional loss on moving the combination out by another step obeys
$$
          \boxed{\quad \frac{c}{(n+1)^2}\ \le\ \inf \mathrm{loss}
                            \ \le\ \frac{C}{(n+1)^2},
                  \qquad 0\le n\le c_0\log h .\quad}                \tag{1}
$$
This is a finite-box comparison for sufficiently high weak levels in the ranges of that calculation. The constants can depend on the group, the two bumps and the ratio of the step to the radius. The allowed degree tends to infinity. The time interval covered by (1) still shrinks in physical units as the weak level tends to infinity. A uniform positive energy of every late filtered state does not follow.

## 1. Data and placements

Use the notation $b,B,h,\ell,\epsilon=1/\log h,D_m,D_N$ of the earlier calculation. Center the projected mixed reading by its actual expectation. At step $j$ translate the positive reading outwards by $jL$ current links, with $L=2\lfloor\lambda h/2\rfloor$ and $\lambda>0$ fixed. Use the corresponding translation by $jL D_N/D_m$ on the original links. Set $\lambda_h=L/h$. Pair each translate with a reflected translate at step $i$. Translation invariance makes the pairing a function of $i+j$. Write $G_l$ for this centered pairing multiplied by $b^4$, $l=i+j$. For $P(x)=\sum_{j=0}^n u_jx^j$ with nonzero real or complex coefficient vector $u$, define
$$
        B_a(P)=\sum_{i,j=0}^n \bar u_i u_j G_{i+j+a},\qquad
                  \mathrm{loss}(P)=\frac{B_0(P)-B_2(P)}{B_0(P)} .
$$
Thus the two in $B_2$ moves both marks by one step. The proof below also gives $B_0(P)>0$ for the whole stated range.

Write $J_{1,s},J_{2,s},\bar J_s$ for the [subtractions defined in section 5](gtg-smoothed-history.md#5-isolating-the-interaction-and-averaging-the-entire-history), using a one-color variance $s$ instead of $K(0)$. In the scalar Casimir convention $J_{1,s}(P)=c_A s |P|^2/2$, and likewise in the other slot. Use either $s=K(0)$ as before or $s=S_\epsilon$ defined below. The latter removes the small residual quadratic part due to finite window width. Use the actual $b$ in both the colors and the subtraction.

## 2. Keep the finite width in the moment approximation

Let $w,v$ be the spatial and temporal bumps from the definition of the measurement. Introduce the positive radial density $a(y)$ by integrating the spatial spectral weight in (3) there over spheres. Rotation invariance of $w$ gives
$$
          a(y)=C_w y^{11} |\widehat w(y e_1)|^2,\qquad y>0 ,
$$
where $C_w$ is the positive angular integral of $\omega_1^8(\omega_1^2+\omega_2^2)/(2(2\pi)^3)$ on the unit two-sphere. Put
$$
 \begin{split}
 S_\epsilon&=\int_0^\infty a(y)
      \int v(r)v(r')e^{-\epsilon y |r-r'|}\,dr\,dr'\,dy,\\
 A_\epsilon(y)&=a(y)\left(\int v(r)e^{-\epsilon y r}\,dr\right)^2,\qquad
 K_\epsilon(t)=\int_0^\infty e^{-ty} A_\epsilon(y)\,dy .
 \end{split}
$$
The first line uses two insertions in the *same* window. The second uses opposite reflected windows, including at step zero. For any fixed $a_0>0$, uniformly for integer $0\le l\le h^{a_0}$ one has
$$
 \begin{split}
 G_l={}&\tfrac34 d c_A^2 K_\epsilon(l\lambda_h)^4
         +d c_A^2(S_\epsilon-s)^2 K_\epsilon(l\lambda_h)^2
                  + O(h^{-1/20}).                                  \tag{2}
 \end{split}
$$
Here $d$ is the color dimension. This assertion concerns the projected readings on the original Wilson configuration.

**Error check.** Use the argument of [sections 2–5 of the moment proof](gtg-smoothed-history.md#2-a-local-weak-field-calculation) for just one pair of windows at a time. Truncate each inverse derivative about its own center, using $R=(h+\ell)^{1000}$. Take the common box large enough also for the separation, still a fixed power of $\ell$. The bounds on each symbol and its truncated inverse arrays are unchanged after translating their origin. All tree and transport errors are $B^{-1/2+o(1)}$, which is smaller than every inverse power of $h$. In (8) of that calculation the 32-step remainder against eight fields costs at most
$$
 C(1+\log h)^C\,h^{16}\ell^{96}(C\ell^6/h)^{32}
$$
at a blocked level, and is absent at the bare level. This is $o(h^{-1})$ in the blocked range. The truncation errors are smaller still. The $\ell^2$ error for replacing the tested curl by its zero-order projection in (9) is $O((1+\log h)^C\ell^6/h)$ at a blocked level and negligible at the bare level. Use induction on degree in (9) to bound the lower moments uniformly. No growth in the number of terms in a filter is used in this single-entry estimate.

Keep the exact continuum bump of width $\epsilon$ and the exact phase from $lL$ when estimating the Fourier integral. After rescaling, cut the integral at $|k|\le h^{1/64}$ in space and $|\omega|\le h^{1/16}$ in time. The spatial tails have arbitrary power decay by summation by parts. The omitted time tail costs $O(h^{-1/16})$ by the spatial projector bound $C |k|^2/(|k|^2+\omega^2)$. In the retained rectangle the spatial Fourier weight differs from $(ik_1)^4\widehat w(k)$ by at most $C(1+|k|)^5/h$, using the Riemann sum and the difference symbol. The temporal transform error is at most $C(1+\epsilon|\omega|)/(h\epsilon)$, and the projector error is at most $C(|k|+|\omega|)/h$. These errors, even integrated with the crude volume of the rectangle and the fourth powers of spatial frequency in the weights, are $o(h^{-1/16})$. The exact time-translation phase has modulus one. Integrating out the time frequency gives $S_\epsilon$ on the diagonal and $K_\epsilon(l\lambda_h)$ between the windows. The joint moments through degree eight thus have a Gaussian approximation with error $O(h^{-1/20})$.

The cones on the opposite sides of the plane are disjoint for all these placements. Thus the original projected covariance equals the full history covariance. In the Gaussian calculation the component centered separately in both slots at variance $S_\epsilon$ contributes the first term of (2) by the [color contraction](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_projected_scale.lean#L192). After scalar centering the remaining component is
$$
 \frac{c_A}{2}(S_\epsilon-s)\big(|P|^2+|Q|^2-2d S_\epsilon\big).
$$
It is orthogonal across the two windows to the mixed term, and gives the second term of (2). This proves the claimed approximation. Replacing the whole finite covariance by its limit with zero time width before estimating the errors would lose the displayed power of $h$.


## 3. Sharp polynomial estimate

For $r=2,4$ let $\nu_r$ be the image of the product of $r$ copies of $A_\epsilon(y)\,dy$ under $x=\exp(-\lambda_h\sum y_i)$. Its $l$th moment is $K_\epsilon(l\lambda_h)^r$. Let $\nu$ be the positive weighted sum of these measures with coefficients from (2). The measures $\nu_r$ have bounded total masses. On a fixed interval $I=[1-\delta_0,1]$ near one their densities are between two positive constants times $(1-x)^{12r-1}$, uniformly in the parameters. Indeed $\widehat w(0)=1$ and the temporal factor is bounded above and below near zero. Convolution on the simplex of fixed sum gives the power $12r-1$, and the change to $x$ is regular there. Write
$$
 D(P)=\int|P|^2\,d\nu,\qquad
 N(P)=\int(1-x^2)|P|^2\,d\nu .
$$

For the lower bound first work with either component, with exponent $p=12r-1$. Put $M_I=\max_I|P|$ and $k=n+1$. The polynomial derivative bound $\|P'\|_{\infty,I}\le 4 k^2 M_I/\delta_0$ suffices. One elementary proof at the right endpoint of $[-1,1]$ interpolates at $\cos(j\pi/n)$, $0\le j\le n$. For $n\ge1$ the derivatives of the cardinal polynomials there have signs $(-1)^j$, by the product formula. Their absolute sum is therefore the derivative at one of the Chebyshev polynomial $T_n$, namely $n^2$. Reflect for the other endpoint. At any point of $I$ use the longer of the two subintervals ending there and rescale. The same proof works for complex coefficients; constants are immediate.

There is consequently an interval of length $\delta_0/(8k^2)$ with $|P|\ge M_I/2$. Integrating gives
$$
       \int |P|^2\,d\nu_r \ \ge\ c_r M_I^2 k^{-2(p+1)} .
$$
The part above $1-\eta/k^2$ is at most $C_r M_I^2(\eta/k^2)^{p+1}$. Choose $\eta>0$ small enough for both components. At least half the mass remains where $1-x^2\ge\eta/k^2$. This proves $N(P)\ge c k^{-2}D(P)$ for their positive mixture.

For the upper bound put $m_1=1+\lfloor n/26\rfloor$ and take the polynomial
$$
 P((1+\cos\theta)/2)=
             \left(\frac{\sin(m_1\theta/2)}
                        {m_1\sin(\theta/2)}\right)^{52}.
$$
The square of the ratio is a trigonometric polynomial of degree $m_1-1$, by summing a finite geometric series and taking its absolute square. Hence the proposed polynomial has degree at most $n$. Its square is bounded by $\min(1,(m_1^2(1-x))^{-52})$ and bounded below by a positive constant for $1-x\le c/m_1^2$. Thus the denominator for each component is at least $c_r m_1^{-2(p+1)}$. Its numerator is at most $C_r m_1^{-2(p+2)}$, by integration on $I$ and the total mass bound outside $I$. Here $52>p+2$ for both exponents. The same polynomial works for the mixture, giving $N(P)\le C k^{-2}D(P)$ for this choice.

## 4. Returning to the finite Wilson pairings

Interpolation at $n+1$ equally spaced points in $I$ gives $\sum_j|u_j|\le C^{n+1}M_I$. Indeed the numerator of each Lagrange basis polynomial has coefficient sum at most $2^n$, and the absolute denominator for index $j$ is $(\delta_0/n)^n j!(n-j)!$. Sum and use $n!\ge(n/e)^n$ for $n\ge1$. The claim also holds for a constant. The fourth-degree component has a fixed positive weight, so
$$
                  \left(\sum|u_j|\right)^2
                      \le C^{n+1}(n+1)^{96}D(P).
$$
By (2) the errors in $B_0(P)$ and $B_0(P)-B_2(P)$ relative to the reference denominator are at most $C^{n+1}h^{-1/20}(n+1)^{96}$. For $n\le c_0\log h$ with $c_0$ sufficiently small this is uniformly $o((n+1)^{-2})$. This gives (1) for the actual pairings, including positivity of the denominator. The argument permits taking an infimum over coefficients chosen after seeing all those pairings.

The physical step of one mark is $L/D_m$. Thus the corresponding log loss divided by twice the step has a lower bound of order $D_m/(h(n+1)^2)$. For the optimal filters it has the same upper order for large $n$. The factor two refers to moving both reflected copies. The decrease of the dimensionless loss with $n$ shows why a one-scale estimate cannot be reused without a new argument at late times.


## 5. Cooling a single mark

Take $s=S_\epsilon$ so the second component in (2) vanishes. For a single translate there is a longer interval of quantitative control. In the joint limit
$1\ll l\le h^{1/1000}$,
$$
     \frac{G_l-G_{l+2}}{G_l}=\frac{96+o(1)}{l}.                        \tag{3}
$$
Indeed $A_\epsilon(y)=C_w y^{11}(1+O(y))$ near zero with a uniform error. By rescaling $y$ in the integral, $K_\epsilon(t)\sim C_w\,11!\,t^{-12}$ and $-K'_\epsilon(t)\sim C_w\,12!\,t^{-13}$ uniformly as $t\to\infty$. Thus the leading term of $G_l$ is of order $l^{-48}$ and its two-step difference of order $l^{-49}$ with the claimed ratio. The error $O(h^{-1/20})$ is $o(l^{-49})$ over this interval. In particular a constant amount of loss per doubled separation is consistent with arbitrarily small loss per fixed step in units of the measurement radius. The physical time $lh/D_m$ here still tends to zero.
