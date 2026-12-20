# Thermal Wilson integrals on boxes exponentially large in the inverse coupling

[Mass-gap question](shift-edge.md) · [Level count and arbitrary spatial sides](shift-block-spectrum.md) · [Initial weak calculation](shift-thermal.md) · [Action derivative in the smaller range](shift-heat.md)

**Scope.** This is a paper argument in a weak region. It obtains a signed correction to the physical Wilson partition integral on a sequence of exponentially large boxes. The exponent is a sufficiently small positive constant. Its size, as well as which way the pressure test goes, matters in interpreting this calculation.

## 1. Statement

Use the group, representation, normalized metric, Wilson coefficient $\beta$, shifted tori and functions $\Xi_{L,s},\mathcal J,\mathcal I$ of the [thermal calculation](shift-thermal.md#1-direct-results). There are a fixed odd $m\ge3$, a fixed power of two $n_*$, and $c>0$ depending on the group and realization. Take
$$
     L=m^J r,\qquad s=m^J s',\qquad |s'|\le r/2,\qquad
     n_*\mid r,\quad (\log\beta)^2\le r\le C(\log\beta)^B,\qquad
     \log(3L)\le c\beta.                                             \tag{1}
$$
Here $J\ge0$ is an integer and $C,B$ are fixed with $B\ge2$. For example, take $r$ the next multiple of $n_*$ after $(\log\beta)^2$ and $J=\lfloor c\beta/(2\log m)\rfloor$. There is a common number $b=b(\beta,J)$ for the two shears and the tripled box, with $b/\beta\in[1/2,2]$, $|b-\beta|\le C_m J$. It is defined by the transverse quadratic term at zero momentum of an explicitly integrated action. The [summed drift calculation](shift-block-flux.md) gives
$$
          b=\beta-\sigma J\log m+O_m(1+J/\beta),\qquad
                    \sigma=11 C_A/(24\pi^2).
$$
Thus in (2)–(3) one may replace $b$ by $\beta-\sigma\log L$ at the stated precision.

As $\beta\to\infty$ with $s/L\to\theta\ne0$, for $d$ the real Lie dimension,
$$
 \boxed{\quad
     \log\frac{Z_{L,0}(\beta)}{Z_{L,s}(\beta)}
       = d\,\Xi_{L,s}
          -\begin{cases}
              (\mathcal I(\theta)+o(1))/\log b,&d=3,\\
              (C_A m_2\,\mathcal J(\theta)+o(1))/(8\sqrt b),&d>3 .
            \end{cases}
 \quad}                                                               \tag{2}
$$
In particular the correction to the free lattice cost is strictly negative. For $d=3$ its sign uses the [rank-one integral bound](shift-toron-sign.md#3-proving-the-sign). For the pressure on two ordinary tori with the very same bare coefficient,
$$
 \boxed{\quad
      81\log Z_{L,0}(\beta)-\log Z_{3L,0}(\beta)
          =40d\log b+80\,{\bf1}_{d=3}\log\log b+C'_G+o(1) ,
 \quad}                                                               \tag{3}
$$
with $C'_G$ as in the direct thermal result. Both are statements about the **unrestricted original Haar integrals**.

## 2. Assembly

1. Use [the block kernel](shift-block-fourier.md#1-coarse-prediction) with a large fixed odd factor $m$. Inserting all the noise kernels preserves the integral exactly. The free conditional inverse and a smooth lift with link size $O(1/m)$ and differences $O(1/m^2)$ are proved on the Fourier side. These estimates allow $m$ to be chosen large once.
2. On the small-plaquette part use the [tree chart and convex extension](shift-block-chart.md), with the cutoff noise, domain of integration and constants as in section 6 there. The [derivative estimates](shift-block-derivatives.md#1-statement) allow the same tube and bounds at each step. The [energy comparison](shift-block-energy.md#3-iteration-and-constants) supplies coercivity on the smaller tube and a common vacuum density up to an exponential error in the side of the current coarse box. These assertions are uniform for all the histories being integrated here. Set $b=\beta\eta_J$ using the resulting infinite-lattice flat Hessian. The small accumulated drift gives the stated bound on $b$ for sufficiently small $c$.
3. Choose the fixed small $\delta$ in [the repair argument](shift-repair.md). At each step impose $\max f\le\delta$ on every preceding lattice, and calculate the marginal all the way to $\max f\le2\delta$ on the new lattice. The total log error from (11) in the chart proof is bounded by $C\sum_{j=1}^J (L/m^j)^4 e^{-c_\delta\beta}$. It is exponentially small for (1) with $c$ reduced. Thus the hypotheses of (1) of the repair argument hold. Its conclusion uses the original Wilson reflection positivity, a one-link variation, and a count of the near-constant curvature regions forced by small currents. It permits removal of **all** the restrictions at cost $O(e^{-c'\beta}Z_{L,0})$ in each integral of side $L$. For $3L$ the same comparison is relative to $Z_{3L,0}$. Choose $n_*$ divisible by the tile widths and grouping periods in that calculation, taking the basic tile width to be a power of two.
4. The per-site vacuum terms for two tori at each step agree up to $C e^{-b_0 l}$ where $l$ is the smaller side after that step and $b_0>0$ is fixed. The difference in the two logarithms at the same side, or in the combination $81$ times the smaller log minus the larger, thus costs at most
$$
            C\sum_{k\ge0}(m^k r)^4 e^{-b_0 m^k r}=O(e^{-b_0 r/2}).
$$
All extensive terms cancel. No relative accuracy of order the inverse of the original volume was assumed for an unknown free energy.
5. The remaining Haar integral is on side $r$ or $3r$. Apply [the last-scale estimates](shift-block-shape.md#5-last-integral-and-shape-difference) and (2) there for the telescoped free determinant. These give (2)–(3) above for the restricted original integrals with their constants. Their shifted to unshifted ratio is bounded below by a positive constant, so the absolute error of step 3 also gives an exponentially small log error. This proves the claimed formulas.

## 3. A change of physical size at fixed coupling

For example take two sequences satisfying (1) at a **common** Wilson coefficient $\beta$ with $\log L_i/\beta\to\alpha_i$ and $0\le\alpha_1<\alpha_2\le c$. Write $P(L)=81\log Z_{L,0}-\log Z_{3L,0}$. Then
$$
          P(L_1)-P(L_2)\longrightarrow
               40d\log\frac{1-\sigma\alpha_1}{1-\sigma\alpha_2}>0 .
$$
This compares two actual finite-size pressures after summing a number of steps of order $\beta$. The logarithmic term for $d=3$ drops out of this difference. The [one-step fluctuation estimate](shift-block-loop.md) and [magnetic calculation](shift-block-flux.md) are needed to identify the constant. In particular a bounded error per step in the kinetic coefficient would have been too large.

## 4. How far this goes

The original small-total-action estimate required $L^4=o(\beta)$. Here $\log L$ can be proportional to $\beta$. The scale coefficient has a stringent restriction. In particular we may take $c<1/(2\sigma)$ for $\sigma=11 C_A/(24\pi^2)$ in these conventions. On the [published refinement](shift-running.md#2-inputs-from-the-constructed-history), $\beta/\log D_N\to\sigma$, so these boxes still shrink to zero in physical units. We do not obtain (1) of [the continuum criterion](shift-edge.md). The pressure in (3) diverges and the shifted cost at a fixed nonzero limiting shift fraction stays strictly positive. The physical seam estimate uses growing physical sides and a fixed **physical** shift.

The main losses are explicit. The estimate for the discarded part uses a sum over sites of $e^{-c_\delta\beta}$, which cannot be continued to arbitrary exponential volumes, and the controlled kinetic coefficient is bounded away from zero in units of $\beta$. Near the final physical scale neither conclusion is available from this argument. Using (2) repeatedly as a recursion for the pressure at another scale would be unjustified. The sign of the fixed-box derivative in [the action calculation](shift-heat.md) also does not follow by differentiating (2).


## 5. A separate finite check

[Direct Bloch calculation](../../../ym/experiments/shifted_alias.py) · [Results](../../../ym/data/shifted-alias.txt)

The program builds the fine gradients and the path averages entry by entry on a three-wide block, then uses a literal rooted tree and a dense Schur complement. It compares with the frequency formula using the transverse inverse, on three different gauge-invariant stencils. The discrepancies in the four-direction matrices were below $8\cdot10^{-14}$. The determinant identity (3) of the shape calculation was constant to within $3\cdot10^{-12}$ across the sampled momenta. For the half-period shift on a coarse side of 24, one linear step with factor three changes the fine shape by about $4.4\cdot10^{-10}$. Replacing that step by the unmodified coarse Wilson stencil would give an error about $8.7\cdot10^{-4}$. The sign of the retained part by itself at very small sides is not constrained by positivity of the original integral. These checks cover finite linear algebra only.

