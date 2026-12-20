# How much commutator growth can the GTG hypothesis afford?

20 December 2026 · [Direct approach](gtg-direct.md) · [Lean source](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean) · [Wilson flow calculation](gtg-dynamical-wilson-flow.md)

The [existing hypothesis](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_convexity_bridge.lean#L545) sets a **minimum** drop for the inverse square root of the commutator. Its energy clause also implies a **maximum total excess** above that drop. This second restriction matters for a dynamical derivation. A measurement can improve too fast. The result uses the order of limits in the original statement, with the time chosen first.

Sections 1–3 are formalized. Sections 4–5 use the analytic Wilson comparison on paper. The quantitative implication from bounds on a pair of clover readings is also formalized.

## 1. The first crossing

Write $c=c_N$, $z=C_*$ and $\mu=\mu_*$, each strictly positive, and let $\alpha>0$. Use $b$ for the physical inverse bare coupling, reserving $\beta$ for the free spacing parameter in the formal hypothesis. There is no assumption identifying them here. For a witness put
$$
 R_j=2^j e^{-c\beta},\qquad \gamma=\frac{\alpha\log 2}{c},\qquad
 u_j=C_j^{-1/2},\qquad e_j=\alpha\beta+B-j\gamma-u_j .
$$
The initial and descent inequalities imply $e_0\ge0$ and $e_{j+1}\ge e_j$ before the first crossing $K$ with $C_K\ge z$. This crossing exists since $u_j>0$. An exact identity at **every** level is
$$
                   u_j+e_j+\frac{\alpha}{c}\log R_j=B .             \tag{1}
$$
In particular $R_K<e^{cB/\alpha}$. If $K>0$, then $u_{K-1}>1/\sqrt z$, so $R_K=2R_{K-1}<2e^{c(B-1/\sqrt z)/\alpha}$. If $K=0$, then $R_K\le1$ by $\beta\ge0$. Put
$$
 R_{\max}=\min\left\{e^{cB/\alpha},
                   \max\{1,\,2e^{c(B-1/\sqrt z)/\alpha}\}\right\}.
$$
With $M_n(t)>0$ and $\kappa_n>0$ the last clause of `hgtg` is exactly
$$
 \frac{\mathrm{net}_n(t)}{M_n(t)}
  =\frac{\mathrm{bend}_n(t)+(c_A/4)\kappa_n M_n(t)+\mathrm{vacuum}_n(t)}{M_n(t)}
  \ \ge\ \frac{\mu}{R_j}
       \qquad(C_j\ge z).                                           \tag{2}
$$
It is strongest at $K$. With the same family, quantifiers and parameters as in the original theorem, [`mass_at_peak`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean#L341) gives
$$
              \exists m,\quad \mathrm{Final.AtMass}(Q,m)
             \ \land\ m\ge\frac{\mu}{R_{\max}}\ge\mu e^{-cB/\alpha}.
$$
The older lower bound was $\mu e^{-c\max(0,B)/\alpha}/2$. Both bounds require the full hypothesis.

## 2. A restriction on actual measurements

Fix any one excited detector in the family. For every $r>0$ above its spectral edge, [`late_upper`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean#L130) gives $\mathrm{net}_n(t)<rM_n(t)$ for all sufficiently late $t$ and then all sufficiently fine $n$ depending on $t$. This uses the existing convergence of the normalized price at fixed time, then the edge limit. By (2), any witness there has
$$
 \frac{\mu}{r}<R_K\le R_{\max},\qquad
 0\le e_i\le e_j\le e_K<B+\frac{\alpha}{c}\log\frac r\mu
      \qquad(0\le i\le j\le K).
$$
Thus [`step_band`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean#L196) gives
$$
 \boxed{\quad 0\le u_i-u_j-(j-i)\gamma
          < B+\frac{\alpha}{c}\log\frac r\mu .\quad}                \tag{3}
$$
This holds even if $\beta,C$ are chosen anew at each time and cutoff. The right side is a constant for this detector and these parameters. In particular $u_0=\alpha\beta+O(1)$ and the total extra drop over any number of steps stays bounded. Persistent excess of order $1/j$ is already too much across a growing interval with divergent harmonic sum. A refit of $\beta$ cannot repair a violation at any one mandatory step.

## 3. Sharpness for free sequences

For every $0<R<R_{\max}$, [`insert_radius`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean#L483) constructs an exact witness to the numerical part with first radius $R$. Take $K=0$ if $R\le1$, and otherwise choose any integer $K$ with $2^K\ge R$. Set
$$
 \beta=\frac{K\log2-\log R}{c},\quad
 u=\min\{1/\sqrt z,\ B-(\alpha/c)\log R\},\quad
 C_j=\big(u+(K-j)_+\gamma\big)^{-2}.
$$
Here $u>0$ and $K>0$ implies $u+\gamma>1/\sqrt z$. The first crossing is exactly $K$. Consequently
$$
 \frac{\mathrm{net}_n(t)}{M_n(t)}>\frac{\mu}{R_{\max}}
   \quad\Longrightarrow\quad
   \text{the full numerical witness exists at this cutoff and time}
   \quad\Longrightarrow\quad
 \frac{\mathrm{net}_n(t)}{M_n(t)}\ge\frac{\mu}{R_{\max}}
$$
for positive $\kappa_n,M_n(t)$. For the first implication choose $R$ strictly between $\mu M_n(t)/\mathrm{net}_n(t)$ and $R_{\max}$ and use monotonicity of $R_j$ after $K$. See [`of_strict_energy`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean#L513). This identifies the supremum precisely without assuming it is attained. It explains why proving more existence statements about arbitrary $C$ cannot substitute for a dynamical estimate of (2).


## 4. Clover averaging changes the sign

Use the original periodic Wilson measure, continuous flow, metric and window of the [Wilson calculation](gtg-dynamical-wilson-flow.md), with $L=\lfloor b^{1/32}\rfloor$, $s\to\infty$ and $4s\le L^{1/16}$. The normalization is $s^4$ times the expected commutator price. Each of the two marks now uses the clover average of the four adjacent flowed plaquettes in its plane with the same orientation, brought to the shared corner. More precisely average their projected skew parts to get $A_{ij}$ and use $\exp A_{ij}$ for the group element. Denote the scaled reading by $\mathcal C_{\rm cl}(s)$. Use complementary planes.

Write $\lambda_i=4\sin^2(k_i/2)$ and $\lambda=\sum_i\lambda_i$. At linear order the average multiplies a plaquette by $(1+e^{-ik_i})(1+e^{-ik_j})/4$. The transported frames on bounded stems change the leading calculation by a negligible amount. Indeed on the good cube the links in the common gauge are within $C(1+s)L^{7/2}/\sqrt b$ of one. This tends to zero faster than $\sqrt{\log b/L}$, and the other events are covered by the same tail bounds. Apply the coupling and moment estimates in sections 3–5 of the Wilson calculation to each of the four fixed translates. The two Gaussian colors are still independent, since the projection symbol between disjoint planes vanishes identically. Thus
$$
 \begin{aligned}
 v_{\rm cl}(s)
 &=s^2\int e^{-2s\lambda}(1-\lambda_i/4)(1-\lambda_j/4)
          \frac{\lambda_i+\lambda_j}{\lambda}\frac{d^4k}{(2\pi)^4},\\
 b^2\mathcal C_{\rm cl}(s)
 &=\frac{d c_A}{2}v_{\rm cl}(s)^2+O\!\left(s^4\sqrt{\log b/L}\right).
 \end{aligned}
$$
In the integral $k\in[-\pi,\pi]^4$. For the difference from the raw variance use $y=\sqrt s\,k$. To first order in $1/s$ the extra integrand against $e^{-2|y|^2}d^4y/(2\pi)^4$ is
$$
            -\frac{1}{4s}\frac{(y_i^2+y_j^2)^2}{|y|^2}.
$$
The angular fraction $(y_i^2+y_j^2)/|y|^2$ is uniform on $[0,1]$ by two independent exponential radial squares. Its second moment is $1/3$, its first moment $1/2$, and the radial mean of $|y|^2$ is one. The relative correction is therefore $-1/(6s)$. The integrated remainder is $O(s^{-2})$ by $\lambda\ge c'|k|^2$ and Taylor expansion with Gaussian domination. In detail the projection ratio differs from its continuum value by $O(|y|^2/s)$, the exponential by $O(e^{-c''|y|^2}|y|^4/s)$, and the filter offset is $O(|y|^2/s)$.

Combining with the raw $+1/(8s)$ coefficient gives
$$
 v_{\rm cl}(s)=v_\infty(1-1/(24s)+O(s^{-2})),\qquad
 \frac{\mathcal C_{\rm cl}(4s)}{\mathcal C_{\rm cl}(s)}
                 =1+\frac1{16s}+O(s^{-2}),\quad v_\infty=\frac1{128\pi^2}.
$$
The energy coefficient agrees with the tree calculation of [Fodor et al.](https://arxiv.org/pdf/1406.0827#page=8). Here the Wilson comparison bounds the interacting error at both times in the indicated joint limit.

For an independent numerical check use $e^{-2s\lambda}/\lambda=\int_{2s}^\infty e^{-r\lambda}dr$. With $a_j=e^{-2r} I_j(2r)$ for the modified Bessel functions,
$$
 v_{\rm cl}(s)=2s^2\int_{2s}^\infty
        \frac{a_1}{2r}\frac{a_0+a_1}{2}\,a_0^2\,dr.
$$
The first factor integrates $\lambda_i(1-\lambda_i/4)=\sin^2 k_i$ by parts. [The control](../../../ym/experiments/gtg_heat_kernel.py) compares this formula with a separate four-dimensional midpoint sum and tests the expansion.

## 5. Consequence for prescribed readings

Write $a=\sqrt{d c_A/2}\ v_\infty$ and $u(s)=1/\sqrt{\mathcal C(s)}$. The two predictions are
$$
 \begin{array}{ll}
 \text{raw} & u(s)-u(4s)\sim-3b/(32sa),\\[2pt]
 \text{clover} & u_{\rm cl}(s)-u_{\rm cl}(4s)\sim b/(32sa).
 \end{array}
$$
The raw reading violates descent. Clover obeys descent here but violates the upper bound in (3). For example take $A>a$ fixed. The conditions
$$
 \sqrt{C_i}\le A/b,\qquad
 C_{i+1}\ge (1+1/(32s))C_i,\qquad s\ge1
$$
already force
$$
 \frac b s <128A\left(\gamma+B+\frac{\alpha}{c}\log\frac r\mu\right)
$$
by [`clover_budget`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_crossing_budget.lean#L260) whenever the step is required. In this window $b/s\to\infty$.

The conclusion applies if the prescription **requires** these two adjacent readings, with all earlier readings below threshold, along fine cutoffs with $b\to\infty$. It also allows multiplication by a fixed positive normalization. It does not exclude a later starting scale, a scale-dependent correction or a comparison sequence bounded by the measurement. See the [finite stencil calculation](gtg-finite-stencils.md) for the extent of this obstruction and the [smoothed history construction](../wightman/gtg-smoothed-history.md) for a positive comparison through the weak regime.

