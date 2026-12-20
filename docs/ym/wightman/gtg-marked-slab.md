# The commutator in the normalized stress state

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Local action](../rigidity/gtg-mixed-action.md) · [Signed response](gtg-noisy-pin.md) · [Finite controls](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_marked_slab.lean)

**Paper result.** At every fixed late placement on the realizing refinement the original spatial plaquette commutator has a positive leading price even after weighting by the squared two-pin stress prediction. Its leading constant is exactly the vacuum constant. There is also an exact mixed Schwinger–Dyson identity with the actual stress pair inserted. Under the additional pressure and native size inputs the positive prediction-weighted inverse reading recovers the bare parameter to additive $o(1)$. Thus the leading local response survives normalization, but its leading term cancels from a comparison with the vacuum. This does not prove a lower bound for the energy of the normalized state.

## 1. Which expectations are being measured

Fix the physical period $R$, a multiple of four, with $D=D_N$ links per physical unit and $2T=RD$. Use the actual Wilson law with coefficient $b=\beta_{N,p}$ in the exponent. Let $X,U$ be the spatial links at times zero and $T$ respectively, $\theta$ reflection at zero. Use the [microscopic stress difference](../../../ym/lean/wightman/shift_read.lean#L75) $M$ at integer physical height $a=m+1\ge1$ with $R>4a+4$. It is a fixed finite linear combination of translated cutoff tokens, supported on a bounded number of time layers about $aD$. Denote
$$
 F=\mathbb E[M\mid X,U],\qquad B=\mathbb E|F|^2
       =\mathbb E[\overline{M\circ\theta} M].
$$
Both orientations are allowed. The normalized functionals for a local mark $W$ are
$$
      \Phi(W)=\frac{\mathbb E[\overline{M\circ\theta}\, W M]}{B},
      \qquad
      \Phi_+(W)=\frac{\mathbb E[|F|^2 W]}{B}.                       \tag{1}
$$
They agree for functions of the pins by conditional independence. For general $W$ crossing the pin only the second is a positive expectation on all fields. The [stress comparison](../../../ym/lean/wightman/shift_stress.lean#L153) gives a positive limit of $B$ in the ordered limits. We use periods sufficiently far out that their individual mesh limits of $B$ are positive. All limits below are **mesh first at each such fixed period**. They then pass to increasing refined periods at every fixed $a$, and only then to arbitrarily late $a$. No uniform mesh onset in $a,R$ is claimed.

The input for sections 2–4 is [`Construction.Realizes`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L37-L43), in particular [period divisibility](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CutoffTrajectory.lean#L25-L36), [the fixed stencil and continuity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L12-L24), [translation and reflected token identities](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L50-L70) and [`FixedPointReturns.fixedPeriod`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean#L28-L40). A two-point limit alone would leave out an important hypothesis. We also use the direct [ordinary Wilson local Gaussian calculation](../rigidity/gtg-dynamical-wilson-flow.md#3-coupling-curvature-with-an-infinite-gaussian-lattice-field). No finite physical pressure bound is used in those sections.

## 2. A slab estimate which does not use a bare stress norm

Let $P$ be the symmetric, nonnegative one-layer Wilson transfer on slice Haar with the spatial action equally divided. An overall scalar per step is immaterial. Write $Z=\operatorname{Tr}P^{RD}$. For a mark $L$ in a centered strip of $2d$ links, $2d<D$, use $M_L$ for the marked kernel of the strip, with the same normalization on each layer. Define
$$
        A_L=P^{D/2-d} M_L P^{D/2-d},\qquad
        s_R(L)=(\operatorname{Tr}|A_L|^R/Z)^{1/R}.
$$
For an observable on one slice take $d=0$ and use multiplication. Half-integral exterior powers are defined by positivity. They always combine into integer lengths in the traces below. All operators used in these products are in the indicated Schatten classes, by boundedness at a fixed cutoff and the trace-class transfer.

Place strips at the $R$ centers spaced one physical unit apart, using empty strips elsewhere. Trace Hölder gives
$$
             |\mathbb E\prod_{i=1}^{R} L_i|\le\prod_{i=1}^{R}s_R(L_i).
                                                                        \tag{2}
$$
An empty strip has $s_R=1$. The crucial point is that
$$
     s_R(L)^R=\frac{\operatorname{Tr}(A_L^* A_L)^{R/2}}Z
             \ \le\ \mathbb E |L|^R .                               \tag{3}
$$
The equality defines a Wilson moment of alternating translated copies of $L$ and the conjugate of its time reflection. The inequality is ordinary Hölder on this moment. In particular $s_R$ is unaffected by passing to the reflected adjoint. No inverse transfer appears.

For the actual stress difference use the **equality** in (3). All $R$ centers are distinct in physical time. Translate the entire arrangement by approximately half a physical unit to put all their limiting coordinates strictly inside the open period patch, including the center that otherwise lies on the seam. Expanding the differences yields finitely many $R$-token correlations covered by `fixedPeriod`. Thus $s_R(M)=O_{R,a}(1)$. If $z$ is any fixed spatial displacement in links, then
$$
                       s_R(\tau_z M-M)\longrightarrow0 .             \tag{4}
$$
Indeed expand (3) for that difference. Terms with opposite signs have the same limits since $z/D\to0$. This proof allows a sequence $z=o(D)$ by the same convergence. It applies also to the reflected mark. Here $R$ may be large, but is fixed before $N$ increases. We never estimate the right side of (3) on the stress insertion itself.

## 3. Averaging at the pin

For $W=W_N$ supported in a strip about zero with $\sup_N\|W_N\|_{2R}<\infty$ suppose
$$
 \lim_{J\to\infty}\limsup_{N\to\infty}
 \left\|\frac1J\sum_{j=1}^J \tau_{j e} (W_N-\mathbb E W_N)\right\|_2=0     \tag{5}
$$
for a fixed spatial direction $e$ in lattice units. Then
$$
                    \Phi(W_N)-\mathbb E W_N\longrightarrow0.          \tag{6}
$$
For fixed $j$, transfer the translation of $W_N$ to the two stress marks by translation invariance. Telescope their difference. Equations (2)–(4) show that the change in the numerator of (1) is $o(1)$, using $\|W_N\|_R$ for the third strip. We may therefore replace the centered mark by the average in (5) at any fixed $J$. Its $2R$ norm is bounded independently of $J,N$, so (5) also holds with the $R$ norm by interpolation. Apply (2) and (3) once more, then let $J$ increase. The estimates are uniform in the spatial location of $W_N$. If $W_N$ depends only on the near pin, (6) holds for $\Phi_+$ as well. A mark involving both pins jointly would require a separate argument.

One class satisfying (5) consists of any fixed polynomial in finitely many scaled plaquette curvatures, transported over fixed paths to a common base point, invariant under the common change of frame. We may add errors tending to zero in $L^{2R}$. To check the assertion use the [one-face exponential moment](../rigidity/gtg-dynamical-wilson-flow.md#2-a-uniform-one-face-estimate) and the [Gaussian cube coupling](../rigidity/gtg-dynamical-wilson-flow.md#3-coupling-curvature-with-an-infinite-gaussian-lattice-field). Average the origin of the entire fixed pattern over the central half of the coupled cube. The cost per specified face is $O(\log b/L)$, with $L=\lfloor b^{1/32}\rfloor$. Transports along the fixed paths converge to identity in that tree gauge. The exponential bound gives uniform moments of every fixed order for the scaled curvatures, so all fixed joint polynomial moments converge. This works also for several translates held fixed before taking the mesh limit.

The limiting centered Gaussian lattice two-form has a bounded Fourier multiplier, the orthogonal projection onto exact forms. Covariances at spatial displacements $je$ tend to zero by Fourier integration. The covariance of two fixed polynomial readings therefore tends to zero by Wick expansion. Taking the mesh limit in the square in (5) at each fixed $J$ and then taking the Cesàro average gives zero. This argument needs neither a rate in the realization nor a summable correlation estimate at the physical scale.


## 4. Actual GTG readings in this state

Take two spatial plaquettes at a common vertex, for example $P_{12}$ and $Q_{32}$, with private outgoing first links. Their Gaussian colors have per-component variance $v=1/2$ and covariance
$$
 \chi=\int_{[-\pi,\pi]^4}
 \frac{(1-\cos k_1)(1-\cos k_3)}{\sum_\alpha 2(1-\cos k_\alpha)}
                       \frac{d^4k}{(2\pi)^4}.
$$
Indeed their shared link direction is 2. In the exact-form multiplier the corresponding entry is $\zeta_1\bar\zeta_3/\sum_\alpha|\zeta_\alpha|^2$, $\zeta_i=e^{ik_i}-1$, up to orientation. In particular $|\chi|<1/2$ by strict Cauchy, since the two projected tests are not proportional on a set of full measure. Write $d_{\mathfrak g}$ for color dimension and $c_A$ for the adjoint Casimir in the normalized trace metric. The commutator price $C=1-\tau(PQP^{-1}Q^{-1})$ satisfies
$$
  \boxed{\quad \lim_{N\to\infty} b^2 \Phi_+(C)
      =\tfrac12 d_{\mathfrak g} c_A (1/4-\chi^2)>0 .\quad}              \tag{7}
$$
This uses the small-field expansion $b^2 C=\frac12\|[Z_P,Z_Q]\|^2+o_{L^{2R}}(1)$ with the actual scaled curvatures in place of their Gaussian limits. For the expansion use the smooth chart at identity and the exponential tails off it. In the limit decompose the second Gaussian into its regression on the first and an independent remainder. Only the latter enters the bracket. Formula (6) transfers this calculation to the marked pair. For $SU(2)$ the result is $3-12\chi^2$. Two complementary planes have $\chi=0$, so $b^2\Phi(C)\to d_{\mathfrak g}c_A/8$ for them as well. A temporal plaquette in that version requires the signed functional $\Phi$.

In the $SU(2)$ conventions of the [mixed action calculation](../rigidity/gtg-mixed-action.md#2-original-wilson-measure-proved-in-lean), let $H$ be the full positive Wilson action at unit coefficient, $e,f$ the private first links of the spatial pair, $A=\Delta_f C$, $n=\Delta_e A$, $d_0=\nabla_e A\cdot\nabla_e H$. There is an **exact** identity at finite cutoff once the stencils fit,
$$
              \Phi(n)=b\Phi(d_0),\qquad \Phi(n)\longrightarrow48 .     \tag{8}
$$
Integrate by parts at $e$. The two stress marks are unchanged in that variable. For the limit use $n=48-64(d(P)+d(Q)-C)$, $d(P)=1-\tau(P)^2$, and (6). In fact $\Phi_+(n)=\Phi(n)$ and $\Phi_+(|\nabla_e A|^2)=O(1/b)$ by (2)–(3) applied to a pin mark, since $\nabla_e A(1,1)=0$. These conclusions use no pressure assumption.

One can also insert a finite local electric variation. Let $K=P_{\rm tr}^T$ be the unmarked half kernel, where $P_{\rm tr}$ denotes the transfer to distinguish it from a plaquette. Let $A_M=K F$ here denote the **pointwise** marked half kernel. Use the same scalar per layer throughout. With $G_\pm=\nabla_e\log p_\pm$ the two half scores,
$$
 \frac{\|\nabla_e A_M\|_{\rm HS}^2}{b\|A_M\|_{\rm HS}^2}
       =\Phi(G_+\cdot G_-/b)
       =\frac{\|\nabla_e K\|_{\rm HS}^2}{b\|K\|_{\rm HS}^2}+o(1).      \tag{9}
$$
For the first equality differentiate the two marked integrals separately. For the second each $G_\pm/\sqrt b$ is a fixed sum of scaled temporal and spatial curvatures in the frame at $e$, with the appropriate orientations and half weights. Use (6) and differentiate the unmarked pair. This concerns the kernel $A_M$, not the quotient $F$.

## 5. The positive force reading and the derivative of the quotient

Here add the [native grade-four bound](gtg-information.md#1-growth-of-the-actual-insertion) $\|M\|_\infty\le D^{4+o(1)}$ and the fixed-physical-size [pressure bound (3)](shift-calendar-pressure.md#1-statements), including their restrictions. These are additional paper inputs. Normalize the transfer by its top eigenvalue and write $Z_h=\operatorname{Tr}P_{\rm tr}^h$. Then $1\le Z_h\le C_{R,c}$ for $h\ge cD$ at fixed $R,c>0$.

**Removing a link next to the near pin.** Set $G=\mathbb E[M\mid X_1,U]$. By the Markov property $F=\mathbb E[G\mid X,U]$. For every fixed $0<\epsilon<1$ we have
$$
      0\le \|G\|^2-\|F\|^2\le C_{R,a,\epsilon}D^{-1+\epsilon},
      \qquad
      \sup_e\mathbb E|\nabla_e F|^2
                 \le C_{R,a,\epsilon} b^2 D^{-1+\epsilon}.            \tag{10}
$$
Here and below the placement and physical period are fixed as $D$ grows. Use the entrywise estimate in [the interpolation argument](stress-shortening.md#4-a-nearly-linear-rate-by-interpolation) with $m=T+1,u=2$. Write $p_\pm$ temporarily for $P_{\rm tr}^{T\pm1}$, not the half densities. That estimate yields
$$
        (1-\delta)p_+\le p_-+E,\qquad
          \delta=O_{R,\epsilon}(D^{-1+\epsilon}),\qquad
          E\ge0,\quad\|E\|_{\rm HS}=O_{R,\epsilon}(D^{-12}).
$$
The marked kernel $A_-$ on $[1,T]$ is $p_-G$ pointwise. Multiply the estimate by $p_-|G|^2$ and integrate. Thus
$$
 (1-\delta)Z_{2T}\|G\|^2\le
           \|A_-\|_{\rm HS}^2+\|M\|_\infty^2\sqrt{Z_{2T-2}}\|E\|_{\rm HS}.
$$
This is the direction needed when the **near** pin moves inwards. It avoids dividing the error by a small entry.

For completeness there is no logarithmic loss from removing one unmarked link in the Hilbert–Schmidt norm. Write $A_M=P_{\rm tr}^l J P_{\rm tr}^k$ with a central strip of width $2d$ about $aD$, $l=aD-d$, $l+k+2d=T$. Take $r=\lfloor D/4\rfloor$. For $L=P_{\rm tr}^{l-r} J P_{\rm tr}^{k'}$, $k'=T/2-(l-r)-2d$, the difference $k-k'=T/2-r$ is positive. Then
$$
 \|P_{\rm tr}^{l-r} J P_{\rm tr}^k\|_{\rm HS}^2
   \le \sqrt{\operatorname{Tr}(L^*L)^2\, Z_{4(k-k')}}=O_{R,a}(1).       \tag{11}
$$
Indeed the trace is the four-token expression with centers separated alternately by $2(l-r)+2d$ and $2k'+2d$ links. Both distances have positive physical limits. Divide by $Z_{2T}$ to use `fixedPeriod`, again translating off the seam. The pressure bound controls the two traces of unmarked powers. Log convexity of the squared Hilbert–Schmidt norm in the length of the first arm, or ordinary convexity of its nonnegative sum of decaying exponentials, gives
$\|A_-\|_{\rm HS}^2-\|A_M\|_{\rm HS}^2=O_{R,a}(1/D)$. This proves the first inequality in (10). For the second differentiate $F$ conditionally. It is the covariance of $G$ with the first-layer force. Each link has just one incoming-to-the-half temporal plaquette and the spatial action at $X$ is constant under the conditional law. The Lie norm of the temporal score is at most $b$ by normalized Hilbert–Schmidt projection. Conditional Cauchy gives $\mathbb E|\nabla_eF|^2\le b^2\mathbb E|G-F|^2$.

**Now keep the actual positive weight.** Under $\Phi_+$ integration by parts gives
$$
   b\Phi_+(d_0)-\Phi_+(n)
      =\frac2B\operatorname{Re}\mathbb E[
          \overline F\,\nabla_e F\cdot\nabla_e A].
$$
Using (10), $\Phi_+(|\nabla_e A|^2)=O(1/b)$ and $b=O(\log D)$, we get
$$
 \left|b\Phi_+(d_0)-\Phi_+(n)\right|
             \le C_{R,a,\epsilon}\sqrt b\,D^{-(1-\epsilon)/2},\qquad
 \boxed{\quad\frac{\Phi_+(n)}{\Phi_+(d_0)}=b+o(1).\quad}               \tag{12}
$$
The limit $48$ in (8) ensures the denominator is positive eventually. The extra factor $b$ in passing to the additive error of the ratio is harmless. The argument applies to the actual six-staple force, including the temporal staples, even though (6) by itself did not transfer temporal marks to $\Phi_+$.

The [bridge information estimate](gtg-bridge-information.md) below gives a polylogarithmic replacement for $D^\epsilon$ with a stronger pressure input. Already (10) shows that the normalized prediction loses only a small amount under any one link derivative, even as the positive local price in (7) persists. It does **not** give a spatially summed lower bound. On a time slice there are order $D^3$ links at a fixed physical period. Nor can one sum a bound of order $D^{-1+\epsilon}$ over $D$ time steps to obtain a fixed fractional loss. The missing lower bound is the one in [the signed response estimate](gtg-noisy-pin.md#4-a-precise-lower-estimate-still-needed) or the energy comparison in the [original GTG hypothesis](../rigidity/gtg-direct.md#the-exact-gap-in-the-argument).

