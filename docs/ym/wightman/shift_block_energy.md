# The energy and vacuum terms after blocking

[Derivative estimates](shift_block_derivatives.md) · [Real integral](shift_block_chart.md) · [Repair argument](shift_repair.md)

For a small-plaquette field write $\zeta(U)=\max f_p(U)$. After subtracting the value at identity at each step, the actions constructed in the preceding notes satisfy
$$
          H_j(U)\ \ge\ c S(U)-C l^4 e^{-b l}                           \tag{1}
$$
on the entire tube, with fixed $c,b>0$, on tori of side $l$ through $j\le c_0\beta$ steps for some $c_0>0$. Also the constants removed at a step per coarse site agree between tori up to an error $C e^{-b l}$ in the **logarithm of the integral**, where $l$ is the smaller coarse side. This latter fact is needed to compare the thermal geometries. Throughout this proof constants can depend on the fixed block factor and all the fixed small radii. We prove (1) without a global small-action gauge or an assumption of topological triviality.

## 1. Fluctuation pressure

Use the minimum $\alpha_*$ of the extended action $\Phi$ and $U_*$ its fine field. Put
$$
 W(Y)=\beta(\Phi(\alpha_*+Y/\sqrt\beta,V)-\Phi(\alpha_*,V)),\quad
 W_t=(1-t)|Y|^2/2+t W(Y).
$$
All the integrals here are unrestricted finite-dimensional integrals. In the Taylor formula
$$
  W(Y)=\int_0^1(1-u) \sum_{e,f}Y_e^T
           \Phi_{ef}(\alpha_*+uY/\sqrt\beta,V)Y_f\,du
$$
the derivatives are in the internal variables. Group by the block $x$ of $e$, and call the resulting summand minus $\sum_{e\in x}|Y_e|^2/2$ by $R_x$. With $g_x=\int_0^1\mathbb E_t R_x\,dt$, differentiation of the log integral in $t$ gives, before symmetry averaging,
$$
  \int e^{-\beta\Phi}\,d\alpha
     =(2\pi/\beta)^{n/2}
          \exp\left(-\beta\Phi(\alpha_*,V)-\sum_x g_x(V)\right),       \tag{2}
$$
where $n$ is the number of real internal variables. At identity $U_*=I$, $\Phi(\alpha_*,I)=0$ if $H(I)=0$. We claim
$$
 \begin{split}
   |g_x(I)-\widetilde g_x(I)|&\le C e^{-b l},\\
   \sum_x |g_x(V)-g_x(I)|&\le C S(V)+C l^4 e^{-b l} .                 \tag{3}
 \end{split}
$$

Here are details on uniformity in volume and $\beta$. The Hessian of $W_t$ is $(1-t)I+t\Phi_{\alpha\alpha}$ at the displaced point. It has a fixed positive lower bound and exponential rows. Each coordinate has uniformly bounded moments of each fixed order. One proof uses the variance and tail argument in section 5 of the chart note. For the mean, the equation $\mathbb E_t\nabla W_t=0$ and the mean value formula give
$$
 \|\nabla W_t(\mathbb E_tY)\|_\infty\le C
$$
by the row bounds with entrywise suprema and the coordinate variances. The integrated Hessian between zero and the mean has inverse with bounded rows, by conjugation by small exponential weights, so the mean is bounded. All constants here may use an exponent depending on $m$.

Each $R_x$ is gauge equivariant in the sense that it is invariant with its variables rotated in their block frames. Its moment norms are bounded. Its $Y$-gradient at block $z$ is bounded in these norms by $C e^{-b|x-z|}$. In taking up to two $V$-derivatives of $R_x$, include their sites in the diameter of the same exponential. These statements follow by the displayed Taylor formula, (7) of the chart note and the implicit derivative bounds there. At most five derivatives of $\Phi$ occur, including the $Y$-gradient, and the factors $1/\sqrt\beta$ cause no loss. The $V$-derivatives of $W_t$ through order two are corresponding sums over $x$. Use (2) of the [cumulant proof](shift_block_derivatives.md#2-localization-of-cumulants), here with ordinary mobility and a possibly smaller exponent, obtained by exponential conjugation of the Hessian along the derivative flow. Differentiating the normalized expectations for $g_x$ gives first and second derivatives bounded by
$$
            C e^{-b\,\operatorname{diam}\{x,E_1,\ldots,E_s\}},
                    \qquad s=1,2 .
$$
Indeed the connected expectations have at most three factors, and the split into two separated collections in the proof of (5) there applies directly. Summing the additional block labels costs a reduction of the exponent. The estimates hold without changing the differentiating measure to a Taylor approximation.

If coarse fields agree to distance $D$ including on different geometries, the two $g_x$ at the center agree up to $C e^{-bD}$. To check this in the scaled variables, the forces at a common $Y$ are integrals of Hessians along the segments from zero, applied to $Y$. The two minima agree in the inner half up to an exponentially small error. For this use (10) of the chart note with the stationary diffusion replaced by the two minimization equations. On the common ball invert the principal mean Hessian as there, and use the bounded minima. For the Hessians themselves, old second-derivative agreement follows by differences of the old currents on the inner half tube. An exponentially small change of the minimum costs the third derivative bound. All cutoff derivative bounds can now use fixed $\epsilon$. Consequently splicing the common interior of $Y$ into the other variables gives force differences exponentially small in distance to the boundary in fixed moment norms. Importantly, the scaled force comparison uses no $\sqrt\beta$ loss because both unscaled forces vanish at their own minima. Couple the two diffusions for $W_t$ on the common patch as in section 5 of the chart note. The $L^2$ difference at inner-quarter sites is $O(e^{-b D})$. The Taylor formula and Hölder give the same estimate for $\mathbb E_t R_x$. At identity take $D$ proportional to $l$ to obtain the first bound of (3).

For the second bound, put $s_x=\sup_q e^{-\nu\,\mathrm{dist}(x,q)}f_q(V)$ with $\nu>0$ small. In a coordinate tree gauge on a ball of radius the smaller of $l/40$ and $A(1+|\log s_x|)$ the logs at distance $r$ are bounded by $C(1+r)^2 e^{\nu(r+C)} s_x$. For $s_x$ below a fixed small constant the field can be folded and scaled in the tube on which $g_x$ was constructed, using a little margin. More precisely for (1) it is enough to take $V$ on the **half tube** of the chart. The estimates can also be taken on the whole tube by the margin argument just below. Use patch agreement with $A$ sufficiently large and $\nu$ sufficiently small in that order. The error is at most $C s_x^2+C e^{-b l}$. Each $g_x$ has vanishing first derivative at identity by simultaneous conjugation. Its localized second derivative bound gives the same estimate by Taylor, since the exponential absorbs the polynomial growth and the small $e^{\nu r}$. If $s_x=0$ use just the side cutoff. If $s_x$ is above the fixed constant the uniform moment bound suffices. Summing in $x$ proves (3).

For clarity about the margin, one can take (1) throughout the induction just on $\max f\le\epsilon/2$. When a full-tube argument for (3) is desired, at any fixed step the output formula (7) of the chart note makes sense with the **same input tube** on $\max f\le 2\epsilon$ by taking the flat-lift contraction with slack, e.g. $1/16$, and taking the fixed $c_*$ small enough. All evaluations of the preceding $H$ still use at most $\epsilon/2$. Thus the moment, differentiation and patch arguments above also apply on this extra margin. No widening is compounded at subsequent steps.

## 2. A deterministic energy comparison

Use $F_p=\log U_p$ and the analogous logs on the coarse lattice, with their oriented base vertices. We prove for the small fields of the minimizing lift, writing $Q=Q(U)$,
$$
             S(V)\le (1+C\zeta(U)) S(U)
                             + C\sum_E s(V_E^{-1} Q_E).              \tag{4}
$$
The coefficient **one** before the small loss matters. The proof retains the variance in a block average.

Fix $\mu<\nu$. In local gauges the linear curl of the blocked connection is
$$
  (\mathcal A F)_{\mu\nu}(y)=
       m^{-4}\sum_{x\in B_y}\sum_{i,j=0}^{m-1}
                           F_{\mu\nu}(x+i e_\mu+j e_\nu).           \tag{5}
$$
Indeed the line sums enclose an $m$ by $m$ square for each $x$, and the endpoint gradients disappear. For the nonlinear estimate transport every term in (5) to $my$ by short paths. Put $\bar F_y=m^{-2}(\mathcal A F)(y)$, the average with repetitions, and let
$$
              D_F=\sum_{y,\mu<\nu} m^4\operatorname{Var}_{y,\mu\nu}(F)
$$
with this probability average and the same transports. Since a fine face occurs $m^2$ times counted with multiplicity over the blocks, there is the **exact** identity
$$
              \|\mathcal A F\|_2^2=\|F\|_2^2-D_F .
$$
The difference $F(Q)-\mathcal A F$ has norm at most $C\zeta(U)\|F\|_2$. In each bounded window use coordinate tree gauge, the first derivative calculation (5), and Taylor's bound by $C$ times the squared maximum chord on that window. All sums have bounded overlap. The same argument applies when changing one of the short transport paths.

For the adjoint derivative of a two-form only the differences along its **two face directions** enter. In either direction the two averaging windows at consecutive block sites have positive overlap, including a common fine face. Hence the squared difference of averages, after transport by $Q$, is bounded by $C$ times the sum of the two variances plus $C$ times the fourth power of the local maximum chord. To see the transport error compare the two copies of that common face. The discrepancy between the paths acts by an adjoint rotation within $C\max f$ of identity in the local gauge. Sum these inequalities to obtain
$$
               \|d_Q^*F(Q)\|_2^2
                      \le C D_F + C\zeta(U)^2\|F\|_2^2 .             \tag{6}
$$
Here $d_Q$ is the ordinary forward covariant curl with parallel translations back to the starting vertex. In log coordinates $V_E=\exp(w_E)Q_E$ the first-order variation of the plaquette log differs from $d_Q w$ by at most $C|F(Q)_p|\sum_{E\in p}|w_E|$ due to the two possible paths and the log differential. The quadratic remainder is bounded by $C\sum_{E\in p}|w_E|^2$. Expanding the norm square, use (6) on the cross term and spend at most $D_F/2$ by Young's inequality. This gives
$$
       \|F(V)\|_2^2\le (1+C\zeta(U))\|F\|_2^2+C\|w\|_2^2 .
$$
Now $f_p(V)^2\le |F_p(V)|^2$, $|F_p(U)|^2\le(1+C\zeta(U)^2)f_p(U)^2$, and the small relative link logs are controlled in square by the penalty. This proves (4).

## 3. Iteration and constants

Equations (2)–(3) give for the new normalized action
$$
 H^+(V)\ge H(U_*)+\sum_E s(V_E^{-1} Q_E(U_*))
                       -C_1\beta^{-1}\big(S(V)+l^4 e^{-b l}\big).     \tag{7}
$$
The Haar term in (4) of the chart note is nonnegative. Before the symmetry average apply the estimate separately in each orientation. The number of real internal variables and all explicit measure constants in (2) are proportional in logarithm to the number of coarse sites, with common coefficients. The remaining shift or size dependence of the constant per site is bounded by (3). The saddle at identity makes no contribution there.

Here is a direct induction to quantify the small loss in (4). Use the lower coefficient
$$
                 a_j(z)=a_* e^{-A z-B j/\beta},
$$
choosing $a_*<1$ small enough for $a_* C\le1$ in the penalty term of (4). If $u=\zeta(U_*)$ and $z=\zeta(V)$, then $u\le z/4+C e^{-b l}$ by (9) of the chart. Hence
$$
       a_j(u)/(1+C u)\ \ge\ a_j(z)-C' e^{-b l}
$$
by taking $A$ sufficiently large. Choose $B$ such that $a_j(z)-a_{j+1}(z)\ge C_1/\beta$ on the tube as long as $B(j+1)/\beta\le1$, for large $\beta$. This is possible using $a_*e^{-A\epsilon-1}$ as lower coefficient. Now (4) and (7) propagate $H_j(U)\ge a_j(\zeta(U)) S(U)-C_2(ml)^4 e^{-b' ml}$ to the next side $l$. The old extensive error is absorbed since $m^4 e^{-b' (m-1)l}\le1/2$ at large side, and the new errors fit by taking $b'$ small and $C_2$ large. This proves (1). The induction uses only the half tube for coercivity since (9) sends that tube inside itself. In particular it applies at the fixed small $\delta$ in the repair proof.

