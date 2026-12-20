# Can a finite plaquette stencil fix the early doublings?

20 December 2026 · [Direct approach](gtg-direct.md) · [Wilson calculation](gtg-dynamical-wilson-flow.md) · [First crossing](gtg-crossing-budget.md)

**Paper result for review.** Every fixed finite translation filter in the class below leaves a nonzero inverse-power cutoff term. The order can depend on the filter. At a doubling with flow time of order $\log b$ this term alone violates the [necessary bounds](gtg-crossing-budget.md#2-a-restriction-on-actual-measurements) on any prescribed inverse readings. There is also a constructive way out of this obstruction. A sequence of filters with just $O(\log b)$ range removes the Gaussian cutoff terms to better than the scale of the expected running. The interacting comparison error still has to be improved to resolve that running.

## 1. Scope

Use the group, Wilson measure, continuous flow, bare inverse coupling $b$ and window $1/4\le s\le L^{1/16}$ with $L=\lfloor b^{1/32}\rfloor$ of the [Wilson calculation](gtg-dynamical-wilson-flow.md). Form one Lie-algebra mark from a weighted sum of the projected curvatures of translates of a flowed $ij$ plaquette, transported to the base by fixed finite stems of flowed links. The real translation weights $w_a$ have finite support and $\sum_a w_a=1$. Exponentiate the sum. Use a rotated copy in a complementary plane for the other mark, so their linear variances agree. This includes raw and clover and allows signed improvement coefficients. Set
$$
 p(k)=\sum_a w_a e^{ia\cdot k},\qquad \lambda_i=2(1-\cos k_i),\quad
 \lambda=\sum_{i=1}^4\lambda_i,\qquad d\omega=\frac{d^4k}{(2\pi)^4}
$$
on the momentum torus. By the same coupling at finitely many translates and the short-stem estimate in the [clover calculation](gtg-crossing-budget.md#4-clover-averaging-changes-the-sign),
$$
 v_p(s)=s^2\int e^{-2s\lambda}|p(k)|^2
                 \frac{\lambda_i+\lambda_j}{\lambda}\,d\omega,\qquad
 b^2\mathcal C_p(s)=\frac{d c_A}{2}v_p(s)^2+O_p(s^4\sqrt{\log b/L}).       \tag{1}
$$
Here $\mathcal C_p$ is $s^4$ times the expected group commutator price of the two marks. The leading forms of complementary colors are independent at every momentum.

## 2. A nonzero correction at finite order

We prove there exist a finite $q\ge1$ and $a_p\ne0$ such that
$$
              v_p(s)=v_\infty(1+a_p s^{-q}+O_p(s^{-q-1})),
              \qquad v_\infty=\frac1{128\pi^2}.                       \tag{2}
$$

**Existence of a series.** Average $|p|^2$ over independent sign changes of the four $k_i$. The result is a polynomial in the four cosines by the multiple-angle identity. Change variables to $y_\ell=2\sin(k_\ell/2)$. Then $\lambda=|y|^2$ and the Jacobian is $\prod_\ell(1-y_\ell^2/4)^{-1/2}$. The projection factor is a bounded function of direction alone. Outside a small ball the integral is exponentially small. Inside, Taylor expansion in $y_\ell^2$ with Gaussian integration yields the full inverse-power series and the same result after any fixed number of differentiations in $s$. Differentiation adds powers of $|y|^2$ to the integrand before multiplying by $s^2$. The leading term is as displayed by $p(0)=1$ and angular symmetry.

**Why the series cannot be constant.** Write $x=4s$ and
$$
 A(x)=\int_0^\pi e^{-x(1-\cos\theta)}\frac{d\theta}{\pi},\quad
 D(x)=-A'(x),\quad
 T(x)=\int e^{-2s\lambda}|p(k)|^2(\lambda_i+\lambda_j)\,d\omega .
$$
We have $T(4s)=-\tfrac12(d/ds)(v_p(s)/s^2)$. Thus constancy to all orders would make $x^3T(x)$ equal to the **nonzero** constant $64v_\infty$ to all orders. We show this is impossible.

Each integral of $(1-\cos\theta)^j$ against the angular weight is a signed derivative of $A$. Integration by parts gives
$$
       A'=-D,\qquad D'=A/x-(2+1/x)D .                              \tag{3}
$$
Consequently $T$ is a homogeneous polynomial of degree four in $A,D$ with coefficients rational in $x$, since the sign-averaged numerator is a polynomial and there are four angle integrations. The same holds for $(x^3T)'$. If this derivative vanishes to all orders, division by $A^4\sim(2\pi x)^{-2}$ gives a polynomial relation in the formal series $d=D/A$ over $\mathbb R(1/x)$.

In fact that series is transcendental over $\mathbb R(1/x)$. Put $z=1/x$. By (3) and the angular expansion $d=\sum_{n\ge1}d_n z^n$ satisfies
$$
 2d=z+d^2-zd+z^2\partial_z d,\qquad
 d_1=\tfrac12,\qquad
 2d_n=(n-2)d_{n-1}+\sum_{j=1}^{n-1}d_jd_{n-j}\quad(n\ge2).
$$
All coefficients are positive, $d_2=1/8$, and $2d_n\ge(n-1)d_{n-1}$ for $n\ge3$. The radius of convergence is zero. For completeness, if there were a polynomial relation $P(z,d)=0$, choose one of least positive degree in its second variable, clearing denominators. Then $P_y(z,d)$ has finite order $m$ by minimality. Take $N>m$, write $d=f+z^N h$ with $f$ truncated below $N$, and divide $P(z,f+z^N Y)$ by $z^{N+m}$. The result is analytic at $z=0$, since the linear coefficient has exactly that order before division, the higher coefficients have higher order and $P(z,f+z^N h)=0$ forces the constant coefficient to have at least that order. At zero its derivative in $Y$ is nonzero. The analytic implicit function theorem and coefficient uniqueness give a convergent $h$, a contradiction.

Thus every coefficient of the homogeneous polynomial for $(x^3T)'$ would have to vanish identically. This would give $(x^3T)'=0$ **exactly** for $x>0$. But $T$ is bounded at zero, while $x^3T$ tends to $64v_\infty$ at infinity. This proves (2). The argument uses the Wilson action and continuous Wilson flow in (1). Another kinetic symbol needs its own calculation.


## 3. Application to the interacting readings

Take a doubling with $\log b\le s\le4\log b$, for example the first one reaching $\log b$ from any smaller initial flow time on the same dyadic grid. The error in (1) is then $o(s^{-M})$ for **every fixed** $M$. Therefore
$$
 \frac1{\sqrt{\mathcal C_p(s)}}-\frac1{\sqrt{\mathcal C_p(4s)}}
     =\frac{-a_p(1-4^{-q})}{\sqrt{d c_A/2}\ v_\infty}
                \frac b{s^q}(1+o(1)).
$$
The magnitude diverges. A negative change violates descent and a positive change violates the finite upper bound in [`step_band`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean#L196). The conclusion assumes the readings themselves are required on that step before the first crossing, with the original fixed constants. If the prescription starts in the window $s\ge1/4$ and uses these readings at each doubling up to this step then they are all $O_p(b^{-2})$, so the prefix is indeed below every fixed positive threshold for large $b$.

For a concrete example take weight $1/2$ at the origin and $1/16$ at each of its eight neighbors. This gives $p=1-\lambda/16$. Put $M(s)=A(4s)^4$. Symmetry gives
$$
 v_p(s)=\tfrac12s^2\big(M+M'/16+M''/1024\big),\qquad
 M=\frac{1}{64\pi^2s^2}\left(1+\frac1{8s}+\frac3{128s^2}+O(s^{-3})\right).
$$
Hence $q=2,a_p=3/512$. The coefficient of $s^{-2}$ in the scaled commutator ratio is $-45/4096$. Canceling the $s^{-1}$ term only postpones the violation.

## 4. A constructive correction with slowly increasing range

Here is a filter derived from the Wilson dispersion relation alone. Let
$$
 f(t)=(1-t)^{1/4}=1-\sum_{\ell\ge1}c_\ell t^\ell,\quad
 f_m(t)=1-\sum_{\ell=1}^m c_\ell t^\ell,\quad
 p_m(k)=\prod_{a=1}^4 f_m(\lambda_a/4).
$$
The coefficients $c_\ell$ are positive and sum to one by monotone convergence as $t\uparrow1$. Thus $0\le f\le f_m\le1$ and $0\le f_m-f\le t^{m+1}$ on $[0,1]$. The translation coefficients for $\lambda_a/4$ have absolute sum one. It follows that $p_m$ has range at most $4m$ in graph distance and total absolute weight at most $16$, uniformly in $m$. In particular these filters define actual finite transported measurements. The signed coefficients are used in a Lie-algebra sum before exponentiation.

Write $p_\infty$ for the product with $f$. Under $y_a=2\sin(k_a/2)$ the factor $p_\infty^2$ cancels the Jacobian exactly. By exchange symmetry the integral of the projection factor equals half the unweighted integral on the cube. We obtain
$$
 v_{p_\infty}(s)=v_\infty\,\mathrm{erf}(\sqrt{8s})^4 .
$$
If $\max_a\lambda_a/4\le1/2$ the squared filters differ by at most $8\cdot 2^{-m-1}$, and on the rest $\lambda\ge2$. The raw variance stays bounded for $s\ge1$. Consequently
$$
         |v_{p_m}(s)-v_\infty|\le C(2^{-m}+s^2 e^{-4s})
                    \qquad(s\ge1).                                  \tag{4}
$$
For $m=\lceil 3\log_2 b\rceil$ and $s\ge\log b$ this is $O(b^{-3})$. At Gaussian order the effect on the inverse reading is $O(b^{-2})$.

The error estimate in (1) continues to hold uniformly with this choice of $m$, up to $s\le L^{1/16}$. Choose shortest stems and an origin in the central third. The endpoints stay in the central half for large $b$. Each translated error in the coupling is bounded in root mean square by the same sum over the cube divided by the number of origins and then square rooted. Minkowski's inequality costs at most the absolute weight bound $16$. Each stem changes the frame by at most $C m(1+s)L^{7/2}/\sqrt b$ on the good cube, still $o(\sqrt{\log b/L})$. The Taylor estimates, the $L^p$ bounds and the independent complementary colors are therefore preserved.

This corrects the leading dispersion error without using a running coupling or the spectral edge. Its present interacting error in $b^2\mathcal C$ is $O(s^4\sqrt{\log b/L})$, larger than $1/b$. Resolving an order-one inverse decrement now needs a signed estimate of the **difference** of the interacting corrections at the two scales. No sign or mass gap follows from (4). A comparison sequence can instead avoid fitting each raw step, as in the [smoothed history approach](../wightman/gtg-smoothed-history.md).

