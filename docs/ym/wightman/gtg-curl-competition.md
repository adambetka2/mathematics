# Temporal versus spatial plaquette rotations of the momentum density

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [One-link calculation](gtg-temporal-plaquettes.md) · [Transverse charge](stress-transverse.md) · [Full spectral target](../status.md) · [Lean estimates](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean)

**Result on paper for the realized hierarchy.** Use a fixed spatial curl of the momentum density. Translate its insertion by rotating links with the elementary plaquettes in each of the four directions. Condition each change on the two reflection slices of the original Wilson lattice. In physical units the squared time response minus the sum of the three squared spatial responses, divided by the original squared prediction, has a strictly positive continuum limit $G(t)$ for every fixed separation $t>0$. It is a mean of squared invariant masses on the spin-two spectrum. Both a scalar contribution and a possible null stress pole cancel **before** normalization.

For one fixed compact profile, on one realizing refinement, we obtain
$$
 \boxed{\quad
   \limsup_{t\to\infty}(\log t)\big[t^2 G(t)-16\big]\ge10,\qquad
   \lim_{t\to\infty}G(t)=\Gamma_2^2 .
 \quad}                                                               \tag{1}
$$
In particular on arbitrarily late placements one has $G_N(t)>16/t^2$ eventually in the ordered box limit. A lower bound $G_N(t)\ge c>0$ with a common constant at arbitrarily late placements, then arbitrarily large refined periods and then arbitrarily fine meshes, would give a selected mass of at least $\sqrt c/2$ by section 5. The established estimate decays. We give controls in section 6 showing why the distinction is essential.

## 1. One trial from a fixed spatial profile

Use the [same two pins and lift conventions](gtg-temporal-plaquettes.md#1-the-finite-measurement), with $H=D_N$ links per physical unit. Take the two grade-four [Minkowski labels](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L37-L42) $T_{01},T_{02}$, numbering time by zero. Lift each once and use its actual finite OS adjoint. The Wick factors are included in those labels. They are the same for the two components. Use the site placements on the selected refinement, with positive height tending to $t/2$ and spatial positions rounded in the common chart.

Choose a real, nonnegative, radial $C^\infty$ function $\chi$ on three-space, of integral one and compact support. There is no need to change its width with the cutoff or with $t$. In terms of the two microscopic insertions on this time slice set
$$
 B=H^{-3}\sum_y\left[
    (\partial_1\chi)(y/H)\,O_{02}(y)
       -(\partial_2\chi)(y/H)\,O_{01}(y)\right].
$$
The sum is over lattice sites in the chart. The marks can be gauge averaged as in the one-link calculation. For each axis $a=0,1,2,3$ define $\mathcal R_a U$ by
$$
  (\mathcal R_a U)_i(x)=
       U_a(x)U_i(x+\hat a)U_a(x+\hat i)^{-1}
       =P_{ai}(x)U_i(x).
$$
The [identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L68) applies in each direction and gives the corresponding one-link translate. Denote the pin pair by $Y$ and put
$$
 F=\mathbb E[B\mid Y],\qquad F_a=\mathbb E[B(\mathcal R_a U)\mid Y],
 \qquad
 \boxed{\quad G_N(t)= H^2\,\frac{\|F_0-F\|^2-\sum_{i=1}^3\|F_i-F\|^2}
                                   {\|F\|^2} .\quad}                  \tag{2}
$$
Here $F_0$ is the **advanced** prediction in time. In the previous note the subscript counted time steps. All four responses use the same original periodic measure. This expression can also be evaluated entirely as a linear combination of reflected Wilson two-point functions divided by one such quadratic reading, using [finite_reading](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L47). The unconditioned link rotation variance is a different quantity.

## 2. Passing the differences through the limit

At fixed positive separation, reflected correlations of the spatial sums converge to the integrals of the continuum correlations. Indeed the full compact product of spatial supports has the two insertions separated by a fixed positive time gap. Use the two compact uniform bounds `fixedPeriod` and `pointwise` in [the hierarchy calculation](../../../ym/lean/wightman/shift_hierarchy.lean#L95), followed by ordinary Riemann sums. The sum of the absolute coefficients is bounded at fixed profile, uniformly in $H$. This works for all the finitely many position shifts of fixed physical size in [the comparison of microscopic and physical differences](gtg-temporal-plaquettes.md#2-why-microscopic-differences-converge-on-the-selected-run).

For $H(F_i-F)$ with $i$ spatial, reindex the sum, moving the difference onto the sampled coefficients. The resulting coefficients converge uniformly, after factoring out $H^{-3}$, to the negative $i$th derivatives of the original coefficients. The factor $H$ has already been paid before the limit. The squared norm therefore inserts $p_i^2$ into the spectral integral. For $H(F_0-F)$ use the positive transfer estimate (4) of the [one-link note](gtg-temporal-plaquettes.md), with $k=2$. This works for the entire spatial sum viewed as one complex mark, including all cross terms. The squared norm inserts $E^2$. No rate of convergence of the upstream continuum limit has been assumed.

In the notation of [the transverse charge formula (3)](stress-transverse.md#2-a-spatial-translation-that-sees-only-spin-two), put $d\sigma(m)=m^2d\nu_2(m)$ on $m>0$. The spatial Fourier test is proportional to $(-p_2,p_1,0)\widehat\chi(p)$ and is perpendicular to $p$. This annihilates the scalar and null tensors. The continuous positive-time pair permits evaluating the same spectral weights with damping $e^{-tE}$, without asserting that a sharp-time stress vector has finite norm. At fixed $r=|p|$, the spherical average of the squared vector factor is $2r^2|\widehat\chi(r)|^2/3$. The transverse spin-two projector supplies $3r^2/4$. Thus with $\phi(r)=|\widehat\chi(r)|^2$ put
$$
 I_{k,\phi}(t,m)=\int_{\mathbb R^3} r^k\phi(r)e^{-tE}\frac{d^3p}{2E},
 \qquad E=\sqrt{m^2+r^2}.
$$
Writing $I_k$ for $\phi=1$, define
$$
 P_\phi(t)=\int I_{4,\phi}(t,m)d\sigma(m),\qquad
 J_\phi(t)=\int m^2 I_{4,\phi}(t,m)d\sigma(m).
$$
Integrate positive quantities over phases before forming quotients, using [measurability of the transverse measure](stress-transverse.md#5-averaging-the-phases). The spin-two measure is nonempty by [the charge argument](stress-transverse.md#6-which-sector-sees-the-lower-edge). Since $\phi(0)=1$, the ordered limits are
$$
 \|F\|^2\longrightarrow P_\phi/2>0,\quad
 H^2\left(\|F_0-F\|^2-\sum_{i=1}^3\|F_i-F\|^2\right)
        \longrightarrow J_\phi/2>0,\qquad G=J_\phi/P_\phi.           \tag{3}
$$
The last subtraction uses [the mass shell identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L59). The mean is over $m>0$, but the support need not have an empty interval above zero.

Let $\Gamma_2=\inf\operatorname{supp}\sigma$. The energy edge in (3) is also $\Gamma_2$, since $\widehat\chi$ stays nonzero near zero momentum. Sandwich $G$ between $\Gamma_2^2$ and the mean of $E^2$ under the same tilted probability law. The [exponential tilt lemma](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_temporal_plaquettes.lean#L468) gives the second limit of (1). No particle at the edge is needed.


## 3. What the spin projection buys

Temporarily use the unsmeared quantities $P=P_1$, $J=J_1$ with measure $\sigma$, and $L=-P'$, $U=P''$. All are positive at finite $t$. Radial integration by parts on each shell gives
$$
          t^2 J=t^2 U-7t L,\qquad L^2\le P U.                         \tag{4}
$$
The second inequality is Cauchy. The angular transform $\phi$ satisfies $0\le\phi\le1$ and $1-\phi(r)\le D r^2$ with $D=\int |x|^2\chi(x)\,dx$. This follows by integrating $1-\cos(p\cdot x)$ and using $1-\phi\le2(1-\operatorname{Re}\widehat\chi)$. The same radial identity applied with $m^2d\sigma$ gives
$$
 0\le J-J_\phi\le D\int m^2 I_6\,d\sigma=-7D J'/t .
$$
By log-convexity, $-J'/J$ is bounded above at late times by its value at any earlier positive time. Hence for a finite constant $c$ and all sufficiently large $t$,
$$
          G(t)\ge (1-c/t)\,J(t)/P(t),\qquad 0\le c/t\le1/2 .          \tag{5}
$$
This step retains an actual fixed test in (2). There is no shrinking test radius at the end of the argument.

Crucially the spin-two measure here has an additional $m^2$ relative to $\nu_2$. With $I_4(t,m)=t^{-6}I_4(1,tm)$,
$$
 \boxed{\quad t^8 P(t)\to0,\qquad \int_1^\infty t^8 P(t)\frac{dt}t<\infty .\quad}      \tag{6}
$$
Indeed $t^8 P(t)=\int (tm)^2 I_4(1,tm)\,d\nu_2(m)$. The last factor is bounded by $C e^{-tm/2}$ by using $E\ge(m+r)/2$, $1/E\le1/r$ in the scaled integral. For $t\ge4$ use the finite reference measure $e^{-m}d\nu_2(m)$ and the bound $C'(tm/4)^2 e^{-tm/4}$. It tends to zero at each mass, including a zero atom if inserted for this estimate. [Dominated convergence](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L352) gives the limit. The logarithmic integral follows by the same estimate, Tonelli and the substitution $u=tm/4$. Finiteness of the reference measure follows from local finiteness of $\nu_2$ and the polynomial growth discussed in [the phase argument](stress-transverse.md#5-averaging-the-phases).

## 4. A quantitative lower estimate

Use $x=\log t$, a dot for $d/dx$, and write
$$
 h=tL/P,\qquad l=-\log(t^8P),\qquad
 q=t^2G,\qquad \delta=c/t,\qquad w=1-\delta .
$$
The [slope identities](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L81) from (4) and (5) are
$$
 \dot l=h-8,\qquad
 \dot h=h+h^2-t^2 U/P\le h,\qquad
 q\ge w(h^2-6h-\dot h).                                               \tag{7}
$$
The relevant part of $h^2-6h$ is its tangent $16+10(h-8)$ at 8. We need to control the boundary term from $\dot h$ without assuming $h$ bounded. Use the bounded function
$$
 b(h)=5\left(\pi/2+\arctan((h-8)/5)\right),\qquad
 b'(h)=\frac{25}{25+(h-8)^2}.
$$
Then $0\le b\le5\pi$ and $(1-b')\dot h\le(h-8)^2/2$ by $2h\le25+(h-8)^2$. Use $w\ge1/2$ and the square $((h-8)/2-10\delta)^2$ to pay for $10\delta(h-8)$. Since $\dot w=\delta\ge0$, [the resulting pointwise bound](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L149) is
$$
 q\ge 16+10\dot l-\frac{d}{dx}(w b(h))-16\delta-100\delta^2 .
$$
Integrating on any sufficiently late interval $T_0\le T$ gives [the estimate](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L220)
$$
 \boxed{\quad
 \int_{T_0}^T(s^2 G(s)-16)\,\frac{ds}s
    \ge 10\log\frac{T_0^8 P(T_0)}{T^8 P(T)}
                    -5\pi-\frac{41}{2} .\quad}                       \tag{8}
$$
The error uses $\delta(T_0)\le1/2$. By (6), the right side tends to infinity. Thus $G(t)>16/t^2$ on arbitrarily late separations. Strictness carries this result back to eventual inequalities on the realizing Wilson boxes, with $t$ fixed before the period and mesh choices. See [curl_recurs](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L317) and [box_recurs](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L411).

More precisely, if $s^2G(s)-16\le b/\log s$ eventually for any $b<10$, then (8) implies $T^8P(T)\gtrsim(\log T)^{-b/10}$. This contradicts the integral in (6), proving the first assertion of (1). The bound is for real separations. If even integer times are preferred, $G$ is nonincreasing. To see it, at two masses $m_1<m_2$ the ratio of the radial densities in $P_\phi$ is proportional to $E_1 e^{-t(E_2-E_1)}/E_2$, a nondecreasing function of $r$. The conditional mean energy is consequently larger at $m_2$ by covariance of increasing functions and $E_2\ge E_1$. Therefore $G'=-\operatorname{Cov}(m^2,E)\le0$. Rounding down to the preceding even time retains (1), since the factor lost in the squared separation is $1-O(1/t)$.


## 5. From a transverse threshold to the entire selected theory

One can go directly from $\Gamma_2$ to **every** local word, with a single loss of a factor of two. Suppose $0<M<\Gamma_2$. Choose a real compact smooth time profile $f$ of integral one and $0<\lambda<a<b<1-\lambda$. Let $v$ be a compact smooth vector field of divergence zero, equal to $e_2$ on the ball of radius $a$ and zero beyond radius $b$. Take the curl of a cutoff times $(e_2\times x)/2$. Use
$$
          Q_R=\sum_{i=1}^3 T_{0i}(f\otimes v^i(\cdot/R)).
$$
The charge vector has zero mean. In each phase it has norm at most $C R$ for $R\ge1$ by [formula (3) for the transverse charge](stress-transverse.md#2-a-spatial-translation-that-sees-only-spin-two), scaling $p=q/R$, bounding $1/E\le1/r$ and using rapid decrease of $\widehat f$ in $m$. No uniformity of $C$ in the phase is needed here.

For clarity, the condition on the **averaged** measure implies the energy exclusion of $Q_R\Omega$ in **each** phase. Take a smooth compact energy multiplier equal to one on $[0,M]$ with support below $\Gamma_2$. Apply it to the vector by convolving the time profile with the appropriate inverse transform. This gives another Schwartz test by covariance and continuity on the vacuum. The squared norm is continuous in the character by [tensor and characterContinuity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L133-L150), and has average zero by the transverse formula. [Full support](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L125) makes it zero everywhere, including at the selected character. This argument is for each fixed $R$ separately.

Fix a phase. For compact local polynomials $A,B$ put $A_R$ at separation $R e_1$ from $B$. For all sufficiently large $R$, time shifts of $Q_R$ by any $|s|\le\lambda R$ implement $D_2$ on $B$ and commute with $A_R$. Indeed use [the translation law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L65-L87) with a scalar cutoff times $e_2$ and replace the cutoff field by $v$ in rescaled coordinates. The change is spacelike to all letters in $B$ and the whole charge is spacelike to all letters in $A_R$. Using the uniform product norms and the finite Chebyshev filter of [the charge proof](shift-charge.md#2-a-constant-on-a-long-interval), one obtains
$$
       |\langle A_R D_2B\rangle|
             \le C_{A,B}\frac{R}{\cosh(M\lambda R)} .                   \tag{9}
$$
Specifically the commutator is constant on the indicated time interval. The filter has coefficients summing to one, is bounded by one on the spectrum and in the limit has magnitude at most $1/\cosh(M\lambda R)$ there. Apply Cauchy to the resulting charge vector.

Here the derivative is **transverse** to the separation. For $u=(D_2 W)\Omega$ with $W$ a compact word use its diagonal joint spectral measure $\rho_u$ and the bounded analytic function
$$
 Z_R(z)=(1-z^2)\int e^{-R(A_z E+B_z p_1)}d\rho_u,\qquad
 A_z=(h_z+h_z^{-1})/2,\quad B_z=(h_z-h_z^{-1})/2,\quad
 h_z=(1+z)/(1-z).
$$
The cone bound gives $|Z_R|\le2\|u\|^2$ on the disk, with continuous boundary values, zero at the two exceptional points. At any other boundary point $(i A_z,i B_z)$ is a real unit spacelike vector. Undo its boost in the $0,1$ plane. The direction $2$ is unchanged. Up to the prefactor and possible conjugation, the integral is the equal-time diagonal of the derivative of a **fixed** boosted word at separation $R$. In (9) take $B$ that word and $A=(D_2 B)^*$. Thus $e^{\alpha R}|Z_R(z)|\to0$ at every boundary point for each $\alpha<M\lambda$. By [the disk mean argument](shift-charge.md#5-take-the-circle-mean-and-use-positivity), applied to $R^{-1}\log^+(e^{\alpha R}|Z_R|)$ on the circle, the positive center reading $\int e^{-R E}d\rho_u$ has exponential rate at least $\alpha$. It follows that $u$ has no weight in $E<M\lambda$.

Permute the spatial axes and use all translates of compact words. Integration of the [strong translation derivative and density](shift-charge.md#1-the-local-commutator-on-the-published-domain) shows that the range of the projection to $0<E<M\lambda$ is spatially invariant pointwise. It is zero. Indeed a vector supported on $p=0,E>0$ would move under every nonzero small boost to a disjoint momentum set, contradicting strong continuity unless it vanishes. Taking $\lambda\uparrow1/2$ and $M\uparrow\Gamma_2$ proves
$$
 \boxed{\quad \text{every phase has no spectrum in }0<E<\Gamma_2/2 .\quad}        \tag{10}
$$
In particular a common positive lower bound $c$ in (2) along the late placements and ordered refinements described above implies a selected mass of at least $\sqrt c/2$. This uses the reconstruction and its local charges. A claim about a different family of quadratic forms in a GTG bridge additionally requires its identification with these physical forms.

## 6. Sharpness tests of the estimate

Consider shell data $d\nu_2=m^{s-1}dm$ for $s>0$. For $\phi=1$, scaling in (3) gives $P(t)=P(1)t^{-8-s}$. Therefore
$$
        t^2 J(t)/P(t)=(8+s)(2+s).
$$
The same limit for $t^2G(t)$ holds for every fixed test above by dominated convergence in scaled coordinates. In particular with $s=2$ the leading temporal and spatial readings are $110/t^2$ and $70/t^2$ respectively, with excess $40/t^2$. The spectrum extends to zero. Sending $s\downarrow0$ shows that increasing 16 by a fixed positive number cannot follow from these shell assumptions alone.

The logarithmic coefficient 10 also has a test. Restrict $d\nu_2=dm/(m\log^{1+\epsilon}(1/m))$ to $0<m<e^{-1}$ for fixed $\epsilon>0$. In $t^8P$ and $t^{10}J$ put $u=tm$. The common weight after removing $(\log t)^{-1-\epsilon}$ is
$$
 (1-\log u/\log t)^{-1-\epsilon}
 =1+(1+\epsilon)\log u/\log t+O_\epsilon((\log u/\log t)^2)
$$
on $t^{-1/2}\le u\le t^{1/2}$. The tails against $u I_4(1,u)$ or $u^3 I_4(1,u)$ are negligible at this accuracy by boundedness at zero and exponential decay. The spatial test changes the scaled integrals by $O(t^{-2})$ relative to their leading orders, by $1-\phi\le D r^2$ and the same bounds with $I_6$. The ratio of the two Mellin integrals with extra weight $u^s$ is $(8+s)(2+s)$, with derivative 10 at zero. Thus $(\log t)(t^2G(t)-16)\to10(1+\epsilon)$. These are checks on the spectral calculation only. We have no construction of either control as the stress of the selected Yang–Mills theory.

[The numerical checks](../../../ym/experiments/gtg_temporal_plaquettes.py) independently integrate the fixed compact bump in the power cases. The new [Lean file](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean) checks the finite quadratic identity, scalar shell subtraction and conditional estimates including (8), recurrence and passage of strict inequalities to boxes. The stress representation, convergence in (3), charge extension in section 5 and asymptotic tests in section 6 are paper arguments.


## 7. A lower estimate at every late separation

Here one can use the nonlinear charge constraint on top of positivity and shell geometry. This section uses the [spatial fourth moment estimate](gtg-energy.md#4-closing-the-fourth-moment-estimate), including its normalization, as an additional paper input. Write $D$ for the original one-unit spatial difference of energy density in [the project measurement](../status.md#one-physical-measurement), and $H(s)=s^8 D(s)$. There are positive constants, depending on the realized theory and the test, such that for every sufficiently large $t$
$$
 \boxed{\quad
   G(t)\gtrsim t\sqrt{P_\phi(t)}+\frac{H(4t)}{t^4},\qquad
   \frac{H(4t)^2}{t^4 G(t)}\ \longrightarrow\ 0 .
 \quad}                                                               \tag{11}
$$
In particular if there is a null stress pole, **$t^4G(t)\to\infty$**. Both readings in (11) use the original Wilson limit. The curl mark and the energy-density difference have different spectral weights. The ratio on the left of (2) still uses one fixed compact test in a single channel. The growing test in this proof only implements a translation.

**A charge bound with a variable frequency threshold.** Use the spatially averaged, centered energy-density pair $B',B$ of [equations (2) and (11) in the energy estimate](gtg-energy.md#5-a-physical-bound-on-timelike-weight), with centers $R e_1$ and 0, where $R=4t$. For each mass put $u=tm$ and define
$$
 W(t)=\int (1+u^4)e^{-4u}\,d\nu(m),\qquad U(t)=\nu_2((0,1/(4t)]) .
$$
Here $\nu$ includes scalar and null weight, while $U$ is purely timelike. Then $U\to0$, $W$ stays bounded, $U\le eW$, and
$$
        R^{-7} W(t)\lesssim|\langle B' D_1B\rangle|,\qquad
        H(4t)\lesssim W(t).                                           \tag{12}
$$
For the first inequality use the spacelike shell integral for the $00$ pair from the energy estimate. With even product profiles in the four coordinates centered on the axis, the longitudinal and time Laplace factors have magnitude at least one. The transverse Fourier factor squared has a fixed positive lower bound for sufficiently small $R|p_\perp|$. Restrict $1\le R|p_0|\le2$ and $R|p_\perp|$ to this range after exchanging time with axis 1. The derivative cancels the inverse shell energy, the tensor gives $(m^2+p_0^2)^2\gtrsim R^{-4}(1+u^4)$ and the damping is at least $c e^{-Rm}$. The allowed spatial profiles and the auxiliary convolution in the fourth moment bound can be taken to be even nonnegative products, as [explained here](gtg-energy-filter.md#1-the-input-from-the-local-energy-calculation). For the second inequality use $2-2\cos p_1\le p_1^2$ and
$$
 I_6(1,z)=2\pi\int_z^\infty (v^2-z^2)^{7/2} e^{-v}dv
                         \le C(1+z^4)e^{-z}.
$$
The last estimate follows by shifting $v$ by $z$ and integrating a polynomial bound against the exponential.

Let $L=3t/2$ and take the compact charge of section 5 in direction $1$, with the inner and outer radii $7R/16,9R/16$. The supports of the two probes have spatial radii at most $R/32+O(1)$ and bounded time width. All shifts of the fixed time profile by $|s|\le L$ are admissible, since $3/8+1/32<7/16$. Use the [finite Chebyshev filter](shift-charge.md#3-a-finite-frequency-filter) at an arbitrary frequency $\lambda>0$. At energy below $\lambda$ use the bound one on the multiplier. Elsewhere use $1/\cosh(\lambda L)$ in the limit of the filter order, keeping the fixed time bump for the high-mass tail. The spatial scaling of the transverse charge gives the following bound on the squared filtered norm in the limit superior,
$$
       C R^2\left(\sigma((0,\lambda])+
             \cosh(\lambda L)^{-2}\int(1+m)^{-N}\,d\sigma(m)\right).
$$
Take $N$ fixed and large. At fixed $t$ all finite charge combinations implement the same commutator. Apply Cauchy with $\|B'B\Omega\|\lesssim R^{-6}$ before letting the filter order tend to infinity. In the average one applies Cauchy also in the phase and uses the common fourth moment estimate. This proves
$$
 W(t)^2\lesssim t^4\big(\sigma((0,\lambda])+\cosh(\lambda L)^{-2}\big). \tag{13}
$$

**Choose the cutoff from the response itself.** In this section use $q_0=t^2J/P$ for the unsmeared ratio, $S=t^8P$, and $k(u)=I_4(1,u)$. Thus
$$
      S=\int u^2 k(u)\,d\nu_2,\qquad q_0 S=\int u^4 k(u)\,d\nu_2.
$$
For $q_0\le 1/32$ take $\lambda=(1-\log q_0)/t$. The error in (13) is at most $4q_0^3$ up to its fixed coefficient. We claim
$$
   t^2\sigma((0,\lambda])\lesssim S,\qquad S\lesssim q_0 U(t).          \tag{14}
$$
Indeed $c e^{-u}/(1+u)\le k(u)\le C$, the lower bound by integrating a fixed annulus. On $0\le u\le1-\log q_0$ it follows that $(q_0+u^2)k(u)\gtrsim q_0$, using the first term for $u\le1$ and the second for $u>1$. Multiply by $u^2$ and integrate. This proves the first assertion. For the second, integrate
$$
 2 q_0 u^2 k(u)\le u^4 k(u)+C q_0^2\,\mathbf1_{\{u\le 1/4\}} .
$$
Below $1/4$ this follows by completing the square and above $1/4$ use $u^2\ge 2q_0$. This saves a separate logarithmic loss from the time filter. See [the attenuation and band estimates](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L472).

Combining (13) and (14) gives
$$
 W^2\lesssim t^2(S+t^2 q_0^3),\qquad S\lesssim q_0 U\lesssim q_0 W .
$$
It follows by [the quadratic inequality](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L538) that $W\lesssim t^2 q_0$ and $S\lesssim t^2 q_0^2$. These bounds are automatic for $q_0>1/32$ at late times since $W,S$ are bounded. For the sharper limit, let $V_0=W^2/(t^2 q_0)$. For small $q_0$ the two estimates give $V_0\lesssim U+t^2 q_0^2$. Thus either $V_0\lesssim U$ or $V_0^3\lesssim W^4/t^2$. For $q_0>1/32$ use $V_0\le32W^2/t^2$. In every case [the limit is zero](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_curl_competition.lean#L582). Now use (5), $P_\phi\le P$ and (12) to obtain (11). The pole conclusion follows also directly from $W\ge\nu(\{0\})$.

**How much can be inferred from this charge inequality?** As a test of (13) at the thresholds used in (14), let $a_1=2^{-8}$ and $a_{j+1}=2^{(j+1)/2}a_j^2$. Give the full measure a unit atom at zero and give its spin-two component weight $2^{-j}$ at $a_j$. Then $\sigma((0,x])\ge x^4$ for $0<x\le a_1$, since the atom at $a_{j+1}$ alone contributes $a_j^4$ for $a_{j+1}\le x\le a_j$. Thus (13) holds for all large $t$ and every $\lambda\ge1/t$ with a common constant. At
$$
                        t_j=24\log(1/a_j)/a_j
$$
one has $G(t_j)\sim a_{j+1}^2$. Indeed the masses at or above $a_j$ are suppressed in both scaled integrals by $O(e^{-t_j a_j/2})=O(a_j^{12})$ when integrating $k(t_jm)$ against $d\sigma$ and $m^2d\sigma$. At $a_{j+1}$ the weights before the kernel are $a_j^4$ and $2^{j+1}a_j^8$, and the kernel approaches $k(0)$ since $t_j a_{j+1}\to0$. All smaller masses together contribute a vanishing fraction by the recursion. The same estimates hold for the fixed test by positivity and dominated convergence at the dominant atom. Thus $t_j^4G(t_j)\to\infty$ while $t_j^{4-\epsilon}G(t_j)\to0$ for every $\epsilon>0$. [The experiment](../../../ym/experiments/gtg_temporal_plaquettes.py) evaluates the unsmeared ratio in log coordinates. This is a sharpness check for the inequalities used, without a claim that such sparse data realize the full charge law or Wilson dynamics.
