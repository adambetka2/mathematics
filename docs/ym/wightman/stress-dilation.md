# Separating changes of momentum from changes of invariant mass

[Stress shells](stress-invariant.md) · [Earlier projection](../bending/quantum-rigidity.md#remove-the-freedom-within-each-mass-shell) · [Scalar Lean checks](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_dilation.lean) · [Quadrature](../../../ym/experiments/stress_dilation.py)

This paper argument starts with the positive stress shell representation in the first link, including the possible null atom and both spin channels. It gives a positive reconstruction with uniform relative error from spatial differences and an explicit upper bound on the resulting within-shell rigidity. The Wilson estimate controlling redistribution between masses remains open.

## A positive observable

Write $P(u)=\int I_4(u,m)d\nu(m)$ for the connected time-axis reading, with vacuum subtraction in each phase before averaging. Put $F(t)=\int e^{-tm}d\nu(m)$. The following observable needs no phasewise subtraction. At separation $u$ take the real stress pair at zero spatial offset minus its value at displacement $X$, averaged over $X\sim N(0,u^2 I_3/2)$. Call this $G(u)$. It is half the corresponding spatial difference on both ends. With $B\sim\mathrm{Beta}(1/2,5/2)$ put
$$
 Q(t)=\mathbb E_B\frac{u^6 G(u)}{240\pi},\qquad u=t/\sqrt B.
$$
Then, for $V\sim\mathrm{Gamma}(7/2,1)$ of unit rate, $c=\sqrt{1+V}$, and $Lf(t)=\mathbb E[c^{-6}f(ct)]$,
$$
 Q=(1-L)F,\qquad
 0\le F-\sum_{j=0}^{k-1} L^j Q=L^k F\le\rho^k F,\qquad
 \rho=\mathbb E c^{-6}\simeq0.029532394 .
$$
Here $k$ counts dilation steps. The error concerns this series only. The spatial and time averages still have infinite range.

**Proof.** The Gaussian representation of $e^{-uE}/(2E)$ from the shell note, followed by momentum integration and $s=u^2/(4\lambda)$, gives
$$
 u^6 I_4(u,m)/(240\pi)=\mathbb E_{S\sim\mathrm{Gamma}(3,1)}
 e^{-(um)^2/(4S)}.
$$
The constant follows by putting $m=0$ and integrating $2\pi r^5e^{-ur}$. Take $B$ independent of $S$. Changing variables from $(S,B)$ to $(SB,S(1-B))$ gives independent gammas of shapes $1/2,5/2$. Integrating the first one gives $e^{-tm}$ at $u=t/\sqrt B$. This proves the formula for $F$ with $P$ replacing $G$. Finiteness follows also from monotonicity of $u^6P(u)$.

Spatial averaging inserts $e^{-u^2r^2/4}$ into the subtracted term. At fixed $s$ it multiplies the radial Gaussian integral by $(1+s)^{-7/2}=\mathbb E e^{-sV}$. Substituting $s'=s(1+V)$ in the gamma density of shape three gives $c^{-6}$ and replaces $u$ by $cu$. The beta average now gives $LF$. All integrations of the separate positive kernels use Tonelli. Iteration and monotonicity of $F$ give the error. Even the elementary bound $\rho\le\mathbb E(1/V)/4=1/10$ follows from $(1+V)^3\ge4V$.

The numerical check also tests a different iteration. Hold the Gaussian covariance at $a I_3/2$ while changing squared time $x$. Then the subtracted term is $\mathbb E P(\sqrt{x+aV})$. After $n$ iterations the gamma shape is $k=7n/2$. For $a=x$ fixed at the starting value the relative residual is at most $\mathbb E V_k^{-3}=1/[(k-1)(k-2)(k-3)]$, by monotonicity of $u^6P(u)$.

## The competition evaluated on the same measurement

Set $a_j(z)=\mathbb E[c^{j-6}e^{-(c-1)z}]$, $q(z)=e^{-z}(1-a_0(z))$. Use the probability $q(tm)d\nu(m)/Q(t)$, writing brackets for its expectation. The effective cost $H=-Q'/Q$ satisfies
$$
 H=\langle h\rangle,\qquad H'=\langle R\rangle-\operatorname{Var}(h),\qquad
 h=m\frac{1-a_1}{1-a_0},\quad
 R=m^2\left[\frac{a_2-2a_1+a_0}{1-a_0}
 +\left(\frac{a_1-a_0}{1-a_0}\right)^2\right].
$$
Indeed $h=-\partial_t\log q(tm)$, $R=\partial_t h$, and the derivative of the probability density multiplies it by $H-h$. Differentiation is dominated on compact positive time intervals by exponential damping. The first numerator in $R$ averages $(c-1)^2$ with positive weights. Thus every massive shell stiffens, and the loss is entirely due to redistribution. This stiffening includes the effect of the chosen measurement. It occurs even on a free shell.

**A limit on this mechanism.** Cauchy gives $(a_1-a_0)^2\le a_0(a_2-2a_1+a_0)$. Maximizing $y^2e^{-y}$ at $y=2$ yields
$$
 0\le t^2 R\le C=\frac{4\rho}{e^2(1-\rho)^2}\simeq0.017 .
$$
The upper bound is uniform even when the measure accumulates at zero. Also $0\le m-h\le \rho/[et(1-\rho)]$ by the analogous first-power estimate. The tilted mass mean tends to $\Gamma=\inf\operatorname{supp}\nu$ since $1-\rho\le q(tm)e^{tm}\le1$. For any $\epsilon>0$ the mass above $\Gamma+\epsilon$ is exponentially negligible compared with the nonzero measure below $\Gamma+\epsilon/2$, also with a factor $m$ in the numerator. Thus $H\to\Gamma$ and
$$
 H(T)-\int_T^\infty\operatorname{Var}(h)dt
 \ \le\ \Gamma\ \le\ H(T)+C/T-\int_T^\infty\operatorname{Var}(h)dt .
$$
In particular a gapless reading must spend at least $H(T)$ in integrated redistribution even when its shell rigidity is strictly positive. A density $m^{p-1}dm$ for $p>0$ gives $Q\propto t^{-p}$ and $\operatorname{Var}(h)=\langle R\rangle+p/t^2$ exactly. This is a spectral control only.

## Interface and limits

A positive $\Gamma$ forces the original unit spatial difference to obey $D_{n+1}\le e^{-\Gamma} D_n$ by $E\ge m$ in the positive integral. The [stress theorem](../../../ym/lean/wightman/shift_stress.lean) then yields the selected lower bound $\Gamma/2$ given the realizing hierarchy and the shell identification. The reverse implication for the unselected mixture is not used. To approximate the new observable with finite boxes, first approximate the continuum averages by finite positive quadratures at fixed times and displacements, then take the prescribed nested limits for each finite list. Spatial tails are bounded by twice the connected reading and $u^6 P(u)$ is bounded for $u\ge t$. No claim of uniform convergence of raw lattice quadratures is needed.

The geometric error is unrelated to the physical decay rate. In particular $\nu=\delta_0$ gives $Q=1-\rho$ identically. An estimate on the actual Wilson law must control the inter-mass term or supply another independent restriction. The Lean file checks the algebra of the curvature, the two-component and general finite mixtures, and the iteration bound. [DilationBounds](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_dilation_bounds.lean) proves the integral iteration identity and geometric error given integrability and monotonicity. It also checks the continuous mixture identity and both uniform moment bounds with the weight $c^{-6}$ absorbed into the measure. The shell representation, beta and gamma reductions, differentiating the physical mixture and the large-time limit require separate proofs. Run `./verify.sh ym-stress-dilation` and `./verify.sh ym-stress-dilation-bounds`.

[DilationShell](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_dilation_shell.lean) checks the null atom and the drop implied by a positive mass floor. [ShiftShell](../../../ym/lean/wightman/shift_shell.lean) passes this drop to the stress theorem given the spectral representation of the measured pair. Run `./verify.sh ym-stress-dilation-shell` and `CHECK_SHIFT=shell sh checks/openai_continuum.sh` with the pinned source path supplied to the latter.
