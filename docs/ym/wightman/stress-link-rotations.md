# Finite link rotations detect a signed Wilson stress response

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [All adjacent links](gtg-noisy-pin.md) · [Direct SU(2) bounds](../rigidity/gtg-wilson-interaction.md) · [One physical measurement](../status.md#one-physical-measurement) · [Filtered time-odd estimate](stress-filtered-odd.md)

**Scope.** The [periodic Wilson calculation](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_signed_response.lean#L421) is checked in Lean for real continuous marks and coefficients and fixed rotations. The conditional form, the cost estimate in section 3 and the application to a filtered mark are paper calculations. Change one or two links at a time on the original spatial slice. The responses of the two time halves have different signs. Their difference pairs with a distant mark, while their sum has a conditional mean of zero. The sum controls the variance of the difference by reflection positivity. This gives a sufficient one-unit test with a sum of nonnegative terms, using finite rotations, a chosen order of the links and conditional means on just one spatial slice. No lower bound on the resulting sum relative to the reflected norm at arbitrarily late separations is known here.

## 1. One trial and its measured response

Use the periodic Wilson law on $2T$ time slices and the spatial fields $X=X_0$, $Y=X_T$ at the two reflection planes. Use ordinary expectations on that torus. Denote the two half densities by $p_+,p_-$, so the path density relative to product Haar is $p_+p_-/Z$. Split the spatial action at each pin equally between the halves. All formulas are unchanged by constant normalizations shared by the halves. Reflecting the negative half identifies it with a copy of the positive one. Write
$$
 K(x,y)=\int p_+(x,y,\omega)\,d\omega,\qquad
 F(x,y)=\mathbb E[M\mid X=x,Y=y],\qquad Z=\int K(x,y)^2\,dx\,dy.
$$
The complex mark $M$ is strictly within the positive half and unchanged by the active link rotations. For a finite cutoff take it bounded. Its size may grow when the cutoff is removed.

Choose disjoint sets $I_i$ of spatial links on $X$ with no elementary plaquette touching two distinct sets. Choose an order $1,\ldots,l$. Let $\mathcal F_i$ record the inactive links of $X$ and the links of $I_1,\ldots,I_i$. In particular $\mathcal F_0$ records just the inactive links. This filtration never includes the opposite pin $Y$. Let $T_i$ left-multiply the links of $I_i$ by fixed elements of the gauge group. They may also be chosen measurably using $\mathcal F_{i-1}$, since this preserves Haar in the active fibers and gives the inverse by group inversion. Choices for earlier sets must be unchanged by later moves. Use
$$
 R_i^\pm=\frac{p_\pm(T_i X,\cdot)}{p_\pm(X,\cdot)},\qquad
 \check R_i^\pm=\frac{p_\pm(T_i^{-1}X,\cdot)}{p_\pm(X,\cdot)} .
$$
Only incident plaquettes enter. For a bounded complex $\mathcal F_i$-measurable coefficient $v_i$, define
$$
 \xi_i^\pm=v_i(X) R_i^\pm - v_i(T_i^{-1}X)\check R_i^\pm,\qquad
 Z_i=\xi_i^++\xi_i^-,\qquad W_i=\xi_i^+-\xi_i^- .
$$
For the support and cost statements take the lattice sides and the half-period at least two. Then $W_i$ is odd about time zero and supported in $[-1,1]$ in links, including the spatial boundary links. In particular it may use the whole spatial slice. The two forward ratios interchange under reflection, as do the backward ratios.

Write $D_i=R_i^+-R_i^-$ and $S_i=R_i^++R_i^-$. An exact change of the active variables gives
$$
 \mathbb E[\bar W_i M]=2\mathbb E[\bar v_i D_i M],\qquad
 \mathbb E[Z_i\mid\text{all links outside } I_i]=0.                    \tag{1}
$$
Indeed at $T_i X$ the backward ratios equal $1/R_i^\pm(X)$ and the density changes by $R_i^+R_i^-$. Their sum times this factor is $S_i$ and their difference times this factor is $-D_i$. The mark is unchanged. This argument also shows that $\mathbb E[\bar Z_i M]=0$. A full-density score at the pin would miss the mark.

The first expression in (1) is a signed response to the *predicted* stress. Before conditioning on fewer links,
$$
 \mathbb E[D_i M\mid X=x,Y=y]
   =\frac{K(T_i x,y)}{K(x,y)}
       \bigl(F(T_i x,y)-F(x,y)\bigr).                              \tag{2}
$$
Integrate each half at fixed pins to see the identity. The two terms use the same positive overlap weight. A cancellation between different $y$ is possible after conditioning on $X$. The estimate retains this cancellation and requires no distant-boundary approximation.

There is also a formula with the opposite pin already integrated out. Put $A(x,y)=K(x,y)F(x,y)$ and let $\rho$ be the marginal density of $X$. Use transpose without conjugation, also for a complex mark. Then
$$
 \rho(x)\mathbb E[D_iM\mid X=x]
   = Z^{-1}\big(AK^{\mathrm t}-K A^{\mathrm t}\big)(T_i x,x).
$$
Indeed, the two terms in (2), after multiplication by $K(x,y)^2/Z$, integrate to these two products. Thus the relevant measurement uses the antisymmetric part of the transfer with an insertion. Measuring the norm of the symmetric part cannot certify this test.

## 2. Summing many trials without estimating a covariance matrix

When $i<j$, $Z_i$ is independent of the coordinates in $I_j$ in the sense that it is unchanged if they are varied. This uses the order, the coefficient restriction and the condition on incident plaquettes. Hence $\mathbb E[\bar Z_i Z_j]=0$ by (1). Conditioning on $X,Y$, the two half sums are independent with the same mean. Therefore
$$
 \Big\|\sum_i W_i\Big\|_2^2
   = \sum_i\|Z_i\|_2^2 -
      4\Big\|\mathbb E[\textstyle\sum_i\xi_i^+\mid X,Y]\Big\|_2^2
   \ \le\ \sum_i\|Z_i\|_2^2 .                                      \tag{3}
$$
For each set put
$$
 b_i=\mathbb E[D_i M\mid\mathcal F_i],\qquad
 d_i=\mathbb E\left[S_i^2\left(1+\frac1{R_i^+ R_i^-}\right)
                     \,\middle|\,\mathcal F_i\right].
$$
The denominator is at least four. By $|a-b|^2\le2(|a|^2+|b|^2)$ followed by the same change of variables, $\|Z_i\|_2^2\le 2\mathbb E[|v_i|^2 d_i]$. The backward square produces the reciprocal of the product of the two forward ratios.

Choose $v_i=b_i/d_i$ and set $P_M=\sum_i\mathbb E[|b_i|^2/d_i]$. These coefficients are bounded at each finite cutoff. The trial $W=\sum_i W_i$ satisfies
$$
 \mathbb E[\bar W M]=2 P_M,\qquad \|W\|_2^2\le2P_M,\qquad
 \boxed{\quad\frac{2|\mathbb E[\bar W M]|^2}{\|W\|_2^2}
                   \ \ge\ 4P_M .\quad}                             \tag{4}
$$
Use the zero convention for a null trial. The order can be chosen separately for every mark and spacing. Any smaller coefficient space, including one generated by gauge tensor functions, gives a valid test by replacing $P_M$ with
$|\sum_i\mathbb E[\bar v_i b_i]|^2/\sum_i\mathbb E[|v_i|^2d_i]$.

For example, one can take two private spatial links of a pair of squares, rotate both and use the variation of $C$ in (1) as a coefficient. Include the variables needed by $C$ in $\mathcal F_i$, or condition the coefficient on it. Keeping the separate translates is essential for a spatial difference mark. A pure rotation chosen using an external color frame may be averaged together with its coefficient over the gauge orbit. The pairing with a gauge-invariant mark is preserved and the trial norm can only decrease.

## 3. Uniform control of the cost at the Wilson scale

In four dimensions let each $I_i$ have at most two links. In the chosen faithful unitary representation take generators of operator norm at most one, with rotation parameter $t=1/\sqrt{12(1+\beta)}$. This includes independent color directions on the two links. Then
$$
  \mathbb E[d_i\mid\mathcal F_{i-1}]\le 8e,\qquad
  4P_M\ \ge\ \frac{1}{2e}
      \sum_i\mathbb E\left[\left(\mathbb E[|b_i|\mid\mathcal F_{i-1}]\right)^2\right].
                                                                    \tag{5}
$$
The second assertion follows by conditional Cauchy. It is an alternative bound if one does not want to estimate $d_i$.

To check the first assertion, use the path $T_i^s$ that scales the angles by $s$. For either half,
$$
  \left|\partial_s^2 \log p_\pm(T_i^s x,\cdot)\right|
                      \le 12\beta t^2\le 1 .
$$
Every affected plaquette with $j$ changed factors costs at most $j^2 t^2$ in absolute second derivative of its normalized real trace. This follows by the product rule and unitarity, also for inverse links. Here $j^2\le 2j$. Each spatial link has four spatial plaquettes of half weight and one temporal plaquette in the chosen half. Thus the total weighted incidence for two links is six. The generators stay fixed under variations of the current block.

In particular $p_+(T_i x)^2/p_+(x)\le e\,p_+(T_i^2x)$. Integrate the halves at fixed pins. Against any nonnegative $\mathcal F_{i-1}$-measurable weight $w$ this gives
$$
 \mathbb E[w (R_i^+)^2]\le
  \frac{e}{Z}\int w(x)K(T_i^2x,y)K(x,y)\,dx\,dy\le e\mathbb E w .
$$
The last step is Cauchy and Haar invariance, since $w$ is unchanged. For the ratio $R_i^-/R_i^+$ use $p_+(x)^2/p_+(T_i x)\le e\,p_+(T_i^{-1}x)$. This gives the same bound with $K(T_i^{-1}x,y)K(T_i x,y)$. Interchange halves for the other two terms. Apply $S_i^2\le 2((R_i^+)^2+(R_i^-)^2)$ to obtain (5).


## 4. A direct finite inequality in the physical stress channel

Use [the placement and lag conditions](stress-filtered-odd.md#2-sum-local-responses-without-a-distant-boundary-hypothesis) on the same realizing refinement, with $H=D_N$ links per physical unit. At even reading $2m$ write $L$ for either marked orientation from the [paired estimate](stress-odd-finite.md#statement), supported in $[a,b]$. Let $U(j)$ be the sum of their reflected squares after translating by $j$ links. Thus $U(0)=U_m$ and $U(H)=U_{m+1}$ in that notation.

For each $0\le j<H$ and orientation take $1\le l_j\le T-a-b-2j-1$ and the single mark
$$
 M_{j,L}=\tau_{j+1}L-\tau_{j+1+l_j}L.
$$
The extra link moves the center of the odd trial from $-1$ to zero. On boxes where these stencils fit, use (4) separately for each test. The [filtered time-odd inequality](stress-filtered-odd.md#1-subtract-a-translate-on-the-same-torus) and telescoping give
$$
 \boxed{ \quad
     4\sum_{j=0}^{H-1}\sum_{L}\sum_i
           \mathbb E\frac{|b_{i,j,L}|^2}{d_{i,j,L}}
            \ \le\ U_m-U_{m+1} . \quad}                            \tag{6}
$$
This takes the difference of the two marks **inside** the signed response. Trial parameters, order and active links may vary from term to term in $j,L$. The block sum at one $j,L$ uses one common ordering. The filtered estimate is a paper application of the reflection and spectral calculation, whose scalar part and time sum are checked in [`filtered_odd.lean`](../../../ym/lean/ym_mass_gap/quantum_rigidity/filtered_odd.lean).

A lower bound by $\eta U_m>0$ on the left of (6), for a fixed $0<\eta<1$, at arbitrarily late $m$, then arbitrarily large refined periods and then arbitrarily fine meshes, would give $D_{2m+2}\le(1-\eta)D_{2m}$. The two orientations have the same limiting reading. By log-convexity and the [pinned stress argument](../../../ym/lean/wightman/shift_stress.lean#L153) this gives a selected mass of at least $-\frac14\log(1-\eta)$. One can first take any smaller exponent for the strict finite comparisons.

**What is still needed.** The denominator in (5) is under control and no off-diagonal covariance hypothesis appears. The numerator is a signed response of the actual stress prediction, after averaging out the antipodal slice and the remaining active links. Prove a lower estimate for these responses through a full physical unit. A strength of order $U_m/H$ on average per microscopic layer suffices. Large values of $C$ in the vacuum, a nonzero mixed variance of an uncooled loop, and the step in a noisy block reading each allow cancellation in (2). The bound in (6) is sufficient for the mass gap. Failure of a particular choice of the trials does not imply gaplessness.


## 5. A test with a closed-form answer

Consider an infinite stationary chain of two independent $SU(2)$ rotors. At each step each coordinate is left multiplied by a fresh increment with probability density $e^{b\tau(u)}/Z_b$ relative to Haar. The invariant marginal is product Haar. This model isolates the signed signal of the interaction between two group variables. It has no spatial Wilson potential.

Take the centered two-variable part of the commutator,
$$
 H(p,q)=C(p,q)-d(p)-d(q)+3/4 .
$$
Each one-coordinate Haar integral vanishes. The [single-loop and joint formulas](../rigidity/gtg-wilson-interaction.md#1-a-weighted-lower-bound-directly-from-the-action) give the one-step eigenvalue $\lambda=a(b)^2$, where $a=1-4m(b)/b$. The squared norm is $7/48$. Indeed $\mathbb E d=3/4$, $\mathbb E d^2=5/8$, and $\mathbb E C^2=4(5/8)^2\,8/15=5/6$ by the second and fourth moments of a uniform three-dimensional direction. Subtract the squared mean and the two marginal variances.

For a mark at time $s\ge2$ of the form $H(X_s)-H(X_{s+l})$ put $r=\lambda^s(1-\lambda^l)$. For the unfiltered mark take the last factor to be one. The conditional prediction is $r H$. In this model both half integrals equal one. Take the coordinate order $p,q$. The first signed mean $b_1$ vanishes because one still averages over $q$. The second is exactly
$$
 b_2=r\big(H(p,gq)-H(p,q)\big).
$$
The second coefficient can use both variables. Restricting it to $q$ would erase the whole signal.

Write $c=\tau(g)$ and $R_2=Z_{b\sqrt{5-4c}}/Z_b$. At fixed pin the two forward ratios are independent with mean one. Their second and inverse first moments both equal $R_2$, by integrating the linear exponent in the neighboring unit quaternion. The two coefficient vectors have norms $|2g-1|=|2-g|=\sqrt{5-4c}$. Thus $d_2=4(1+R_2)$. Also
$$
 \|H(p,gq)-H(p,q)\|^2=2(1-\chi)\|H\|^2,
 \qquad \chi=(4c^2-1)/3 .
$$
To see this, average the axis of $g$ by simultaneous conjugation of the two Haar variables. The second moment of this quaternion has diagonal $(c^2,(1-c^2)/3,(1-c^2)/3,(1-c^2)/3)$. For fixed $p$, $H$ is a traceless quadratic in $q$, so averaging carries it to $\chi H$. Explicitly the four quaternions $q,iq,jq,kq$ form an orthonormal basis, and the sum of that quadratic over the basis is zero.

In the convention of section 4 the actual one-step drop for this orientation before the lag subtraction is $\lambda^{2(s-1)}(1-\lambda^2)\|H\|^2$. The offset of one link matters. The fraction certified by the trial is exactly
$$
 \frac{4P_M}{\lambda^{2(s-1)}(1-\lambda^2)\|H\|^2}
 = \frac{2(1-\chi)\lambda^2}{(1+R_2)(1-\lambda^2)}
       (1-\lambda^l)^2 .                                            \tag{7}
$$
Choose $c=1-1/[2(1+b)]$. Then $R_2\le \exp(b(\sqrt{5-4c}-1))\le e$ and $2(1-\chi)\ge2/(1+b)$. For $b\ge32$ the [loss bounds](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L377) give $\lambda^2\ge1/2$ and $(1+b)(1-\lambda^2)\le17$. Hence the unfiltered fraction is at least $1/[17(1+e)]$, uniformly in both $s$ and $b\ge32$. For a finite lag multiply this lower bound by $(1-\lambda^l)^2$. Keeping $l$ fixed in links loses the signal as $b$ grows.

The unfiltered fraction tends to $1/[6(1+e)]$. The loss bounds squeeze $b(1-\lambda^2)$ to 16. The radial tilt concentrates at $\tau=1$ because every fixed cap has positive Haar measure, while $b(\sqrt{5-4c}-1)\to1$. Therefore $R_2\to e$. The nonzero fraction is a check on the measurement. The rotor time scale is of order $b$ links, whereas a physical Wilson unit has $D_N$ links.


## 6. Many independent coordinates

The product calculation also yields a bound independent of the number of rotors, for any square-integrable future mark with prediction $F(X)$. Center $F$ and use the whole list as active coordinates. Set $F_i=\mathbb E[F\mid X_1,\ldots,X_i]$ and $D_i^F=F_i-F_{i-1}$. The formula for $b_i$ is then the difference of $D_i^F$ under left multiplication on coordinate $i$. This uses both product Haar and the identity of the two half integrals.

Set $n=\lceil\pi\sqrt{1+b}\rceil$. Pick a Haar element $h$ and let $g$ be a measurable $n$th root of angle at most $\pi/n$. As before $R_2\le e$. The telescoping sum for $g^n$, Cauchy and Haar invariance give
$$
 n^2\mathbb E_h\|\Delta_{i,g}D_i^F\|^2\ \ge\
 \mathbb E_h\|\Delta_{i,h}D_i^F\|^2=2\|D_i^F\|^2.
$$
After averaging the choices of roots, some fixed list of rotations therefore satisfies
$$
 4P_M\ \ge\ \frac{2}{(1+e)n^2}\sum_i\|D_i^F\|^2
       =\frac{2}{(1+e)n^2}\|F\|^2 .                                \tag{8}
$$
A prediction depending on all coordinates can have every individual one-coordinate projection zero. The order in (8) still recovers it. For the interacting Wilson law the change in the conditional distribution of the unobserved coordinates enters the same difference. A product-chain lower bound here would even give the wrong time scale.

[Deterministic checks](../../../ym/experiments/gtg_signed_response.py) integrate the rotor polynomial with a degree-four exact spherical rule and check the two signs, the opposite-pin formula, the ordered sum and the time placement on small interacting cyclic transfer matrices. Run `uv run python -B ym/experiments/gtg_signed_response.py`. Neither control is a simulation of four-dimensional Yang–Mills.
