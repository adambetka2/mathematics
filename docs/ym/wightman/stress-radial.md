# A lower bound on the loss of stress information

20 December 2026 · [Stress reading](../status.md) · [Tensor and boost identities](stress-boost-bound.md) · [Scalar Lean check](../../../ym/lean/wightman/shift_radial.lean)

**Result on paper.** With the continuum and stress hypotheses in the linked boost argument, the actual unselected spatial difference at separation $t=n+2$ satisfies
$$
 0<D_{n+l}\le\left(\frac{n+3}{n+l+3}\right)^8 D_n
 \qquad(n,l\in\mathbb N).
$$
In particular $D_{2n+3}\le D_n/256$. This gives a fractional loss over an interval growing with the separation. The per-step cost proved here is $8\log(1+1/(n+3))$, which tends to zero. This does not prove a mass gap.

## Summing the boosts

Work in one phase, with the positive spectral measure $\mu$ for the $00$ field in [equations (2)–(5)](stress-boost-bound.md#the-transverse-boost). Put $r=|p|$, $E\ge r$. Rotation invariance allows replacing $1-\cos p_1$ by its spherical average
$$
 w(r)=1-\frac{\sin r}{r},\quad w(0)=0,\qquad
 b(r)=r w'(r)=1-\cos r-w(r).
$$
Write $d(t)=\int e^{-tE}w\,d\mu$, half the differenced reading in that phase. Apply the boost identity in each direction $i$ to $\phi_i=p_i w e^{-tE}/E$ and sum. The spatial derivatives give $3w+b$. Differentiation in energy gives $-(tr^2/E+r^2/E^2)w$. Conservation gives $\sum_i p_i\,dv_i=E\,d\mu$, hence the right side is $-4d(t)$. Altogether
$$
 \int e^{-tE}\left[\left(t\frac{r^2}{E}+\frac{r^2}{E^2}-7\right)w-b\right]d\mu=0. \tag{1}
$$
For rigor, insert smooth cutoffs in energy below $\epsilon$ and above $L$, and a spatial cutoff identically one on the retained cone. The derivative of the low cutoff costs $O(1/\epsilon)$ on $[\epsilon,2\epsilon]$ and is multiplied by $r^2 w/E=O(\epsilon^3)$. Local finiteness suffices. Exponential damping and temperedness handle the high cutoff and differentiation of $d$. At the cone tip all weighted integrands vanish.

## The exact unit displacement matters

The angular inequality needed at all momenta is
$$
 b(r)\ge (2-r)w(r).
$$
For $r\ge3$ use $1-\cos r\ge0$. For $0\le r\le3$, use $w\le r^2/6$ and $1-\cos r\ge r^2/2-r^4/24$. Subtraction of $(3-r)r^2/6$ leaves $r^3(4-r)/24\ge0$. Both estimates follow from $\sin x\ge x-x^3/6$ for $x\ge0$ and the half-angle identity.

The left integrand of (1) before damping is at most $((t+1)E-8)w$. Therefore
$$
 8d(t)\le -(t+1)d'(t),\qquad
 \frac{d}{dt}\big[(t+1)^8d(t)\big]\le0.
$$
Compare any two positive times before averaging over the phases. Only the two separated readings enter the average. This avoids any assumption about measurable selection of spectral measures. The factor two cancels. [stress_pos](../../../ym/lean/wightman/shift_stress.lean) supplies strict positivity for the unselected integer readings.

The [Lean file](../../../ym/lean/wightman/shift_radial.lean) proves the angular inequality, integrates the pointwise comparison given (1), and proves monotonicity given differentiability and the derivative inequality. [Radial transfer](../../../ym/lean/wightman/shift_radial_transfer.lean) proves Laplace differentiation by domination at half the time, the phase comparison, averaging for the actual unselected reading, the factor 1/256, and the finite tolerance below. Run `CHECK_SHIFT=radial sh checks/openai_continuum.sh`. The remaining `Represented` input includes the construction of each radial spectral measure, its cone, damped integrability, identification of the integer readings and (1). The derivation of (1) from tensor identities with cutoff removal remains on paper.

## A finite consequence and the precise obstruction

For each fixed $n,l$ and tolerance $\delta>0$, [stress_limit](../../../ym/lean/wightman/shift_stress.lean) gives eventually on the nested period and mesh filter
$$
 B_n>0,\qquad B_{n+l}/B_n\le ((n+3)/(n+l+3))^8+\delta .
$$
For $l=2$ this compares the [squared bit predictions](shift-bits.md#2-a-fair-bit-from-the-actual-stress-insertion) one physical unit apart on the same box. For the near and far pin projections of [the innovation identity (4)](stress-innovation.md#3-what-changing-one-pin-costs) it gives
$$
 \|F-G\|^2\ge\|H-G\|^2+
 \left[1-((n+3)/(n+5))^8-\delta\right] B_n .
$$
This is a genuine lower bound on the difference of the two losses. No bound on thermal traces enters it.

To see where the missing strengthening would come from, put $s=E^2-r^2$. For $d(t)>0$ let brackets denote probability averaging with density $e^{-tE}w/d(t)$. Rearranging (1) gives
$$
 -\frac{d'(t)}{d(t)}
 =\left\langle \frac{s}{E}\right\rangle_t
 +\frac{1}{t}\left\langle 6+\frac{s}{E^2}+\frac{b}{w}\right\rangle_t .
$$
The second term is uniformly $O(1/t)$ since $b/w$ extends at zero, is continuous for $r>0$ and is bounded at infinity. A uniform positive cost cannot be obtained from that term. Positivity of $s$ almost everywhere would still allow concentration at arbitrarily small invariant mass.

The [invariant-mass calculation](stress-invariant.md#7-a-local-wilson-reading-for-both-spin-channels) bounds this first term above and below by Wilson stress readings. The [spatial translation argument](stress-transverse.md) also proves a recurring polynomial lower bound for it using the full charge law. Neither estimate supplies a uniform positive rate.

## Sharpness control

Take the free massless scalar improvement tensor from [the block control](stress-block.md#3-a-massless-control-that-wins-at-short-separation). The spectral weight for its $00$ component is proportional to $r^4 d^3p/(2r)$ on $E=r$. Then
$$
 d(t)\propto \int_0^\infty e^{-tr}r^5w(r)\,dr
 =\frac{120}{t^6}-\operatorname{Im}\frac{24}{(t-i)^5}
 \sim \frac{840}{t^8}.
$$
Thus the exponent eight is optimal for the identities used here. The example lacks the required translation charge and is no counterexample to Yang–Mills. [Numerical control](../../../ym/experiments/stress_odd_check.py) checks the exact integral at several separations.
