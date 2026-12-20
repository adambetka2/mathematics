# Two ways to bound a transfer operator

[Summary](../feedback.md) · [Verification targets](../../../checks/targets.tsv)

## A stronger fixed-spacing Wilson estimate

Use the repository's four-dimensional $SU(2)$ Wilson action and bare parameter $\beta$. The theorem here concerns its existing infinite-volume Osterwalder–Schrader space, at one lattice spacing per time step. There is no assumption on a continuum bridge or on a detector in this theorem.

For $0<\beta<1/72$, set

$$
r=\frac{(1-18\beta)(1-2\beta)}{\beta(1+6\beta)},\qquad
\lambda=\operatorname{arcosh}(1+r/2).
$$

For every physical $x\perp\Omega$ and integer $n\ge0$, [Lean proves](../../../ym/lean/ym_mass_gap/feedback/consequences.lean#L75)

$$
\boxed{\|T^n x\|\le e^{-n\lambda}\|x\|,\qquad e^{-\lambda}<2\beta.}
$$

The [previous bound in this repository](../../../ym/lean/ym_mass_gap/lattice/slab/moments.lean#L79) was $(18\beta)^n$. For example, at $\beta=0.01$ the new one-step upper bound is about $0.012854$, previously $0.18$. These are upper bounds on propagation, with no assertion of sharpness. Rigorous strong-coupling mass gap results have a substantial literature, including [Shen, Zhu and Zhu](https://arxiv.org/abs/2204.12737).

**Where the improvement comes from.** Let $C$ denote the one-link influence matrix `wilson4DMatrix (β/4)`. The [single-link estimate](../../../ym/lean/ym_mass_gap/feedback/consequences.lean) controls changes of every measurable test valued in $[0,1]$ when one other link is changed. Each shared plaquette costs at most $\beta$. The unweighted row sum is at most $18\beta$. The [weighted sweep](../../../ym/lean/ym_mass_gap/feedback/compare.lean) only needs $Cw\le w$ for the spatial decay profile, in addition to strict unweighted contraction to remove the remainder.

Assign cost $S_t$ to a spatial link in slice $t$ and $U_t$ to a time link starting there. The [actual plaquette count](../../../ym/lean/ym_mass_gap/feedback/incidence.lean) gives

$$
(Cw)_{\rm time}\le\beta(6U_t+6S_t+6S_{t+1}),
$$

$$
(Cw)_{\rm space}\le\beta(12S_t+S_{t-1}+S_{t+1}+2U_{t-1}+2U_t).
$$

Take $k=(1-6\beta)/(6\beta)$, $S_t=kH_t$ and $U_t=H_t+H_{t+1}$. The first row is balanced exactly in the upper envelope. Substitution in the second gives the sufficient condition

$$
H_{t-1}+H_{t+1}\le(2+r)H_t .
$$

On a periodic time axis take $H_t=2\cosh(\lambda\,d(t,0))$ with shortest distance on the circle. The [periodic inequality](../../../ym/lean/ym_mass_gap/feedback/circle.lean) includes the turn at the antipode. Scaling the weights by $e^{-\lambda n}$ gives a profile at least one on the distant support and exponentially small near the source. This yields [finite-volume covariance decay](../../../ym/lean/ym_mass_gap/feedback/directions.lean) for $0<\beta<1/18$. We use the [existing thermodynamic limit and reflection reconstruction](../../../ym/lean/ym_mass_gap/feedback/infinite.lean#L175) only in their established interval $0<\beta<1/72$.

Eliminating alternate sites in the scalar comparison replaces $r$ by $r(4+r)$ and doubles $\lambda$, as [proved here](../../../ym/lean/ym_mass_gap/feedback/law.lean). This is an exact property of the recurrence. It is not a renormalization rule for the interacting Wilson measure. Keeping $\beta$ inside this strong-coupling interval while shrinking the lattice spacing forces every centered correlation at positive physical time to disappear under the repository's [scaling assumptions](../../../ym/lean/ym_mass_gap/lattice/slab/moments.lean#L112). The estimate cannot by itself produce a nontrivial continuum theory.

## A different sufficient condition using both endpoints

For three unit representatives $L,Y,R$ of one state with $\langle L,Y\rangle=\langle R,Y\rangle=a$ and $\langle L,R\rangle=b$, projection onto endpoint functions and Cauchy–Schwarz with $L+R$ give

$$
2a^2\le(1+b)(1-F).
$$

For a fixed filtered detector with $a=D(t+h)/D(t)$ and $b=D(t+2h)/D(t)$, the limits are $e^{-h\Gamma}$ and $e^{-2h\Gamma}$. If $F\ge\eta\in(0,1)$ at arbitrarily late tilts, this gives the [fixed-length detector bound](../../../ym/lean/ym_mass_gap/feedback/bridge.lean#L111)

$$
\Gamma\ge \frac{\operatorname{atanh}\eta}{h}.
$$

For the **entire** state space assume a [window](../../../ym/lean/ym_mass_gap/feedback/rigidity.lean) of three isometric slice embeddings, the transfer correlations and the lower bound $F\ge\eta$ on every centered unit state. If $\|Tx\|^2\le q\|x\|^2$ on the centered space, positivity and the same projection inequality improve $q$ to $(1-\eta)(1+q)/2$. Iterating from $q=1$ gives

$$
\|T|_{\Omega^\perp}\|^2\le (1-\eta)/(1+\eta).
$$

This proposition needs a window and a lower bound. The directional Wilson proof above makes no claim to have established those hypotheses.

## What must survive refinement

Suppose an already specified continuous system is obtained via [convergence of the embedded correlations](../../../ym/lean/ym_mass_gap/lattice/survival.lean) at spacings $a_k\to0$. Assume the window criterion with $0<\eta_k<1$ on every approximant. The [scaling theorems](../../../ym/lean/ym_mass_gap/feedback/consequences.lean#L24) give two implications.

* If $\eta_k\ge\delta a_k$ infinitely often for one $\delta>0$, then the limiting transfer gap is at least $\delta$.
* If some centered state retains a positive correlation at positive physical time, every such certified $\eta_k$ is eventually bounded above by $L a_k$ for some finite $L$.

The target is therefore a controlled rate in physical units. A fixed amount of loss per vanishing lattice step would destroy the signal.
