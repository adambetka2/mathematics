# Running from the mixed commutator and the local action

20 December 2026 · [Signed full-slice frame](../wightman/gtg-noisy-pin.md) · [Direct approach](gtg-direct.md) · [Lean source](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean) · [Earlier probability-density reading](../wightman/shift-running.md)

There is a direct local Schwinger–Dyson measurement of the inverse coupling using a **mixed fourth derivative** of the GTG commutator. It has a nonzero flat-field term fixed by the Lie bracket. On the original 4D $SU(2)$ Wilson measure Lean proves the identity at every coupling and the positivity needed to divide at sufficiently weak coupling, uniformly in the size and aspect ratio of the box. On the selected history the measurement tracks the represented coupling to additive $o(1)$ on paper, even for typical local exteriors. Its decrease through successive weak levels has the sign and leading size required of inverse GTG running.

This uses the action on the current level. The [global density-ratio measurement](../wightman/shift-running.md) can dispense with the represented paths. Here one uses expectations of **local functions at the sampled field** together with the unit path action and its bilinear correction. The drift between levels is an input from the selected history. The calculation does not establish a beta function independently. The [commutator price itself](gtg-dynamical-wilson-flow.md) is another observable.

## 1. Measurement and conventions

Let $P,Q$ be complementary oriented plaquettes at a common vertex, and let $e,f$ be their respective outgoing first links. For a real function on the links let $X_{e,a}$ denote the derivative under $U_e\mapsto e^{tT_a}U_e$, in an orthonormal Lie basis under $|T|^2=-\tau(T^2)$ with normalized real trace $\tau$. Write $\nabla_e$ for the array of these derivatives and $\Delta_e=\sum_a X_{e,a}^2$. Define
$$
 C=1-\tau(PQP^{-1}Q^{-1}),\qquad A=\Delta_f C .
$$
Write the smooth part of the local energy as $bH+J$ with weight $e^{-bH-J}$. On the original Wilson measure $H=\sum_p(1-\tau(P_p))$ and $J=0$. On a represented level use the smooth truncated paths described in section 3. The two real marks, their expectations and the resulting reading are
$$
 \begin{aligned}
 n &=\Delta_e A-\langle\nabla_e A,\nabla_e J\rangle,
 &d_0&=\langle\nabla_e A,\nabla_e H\rangle,\\
 N&=\mathbb E n, &D&=\mathbb E d_0,\qquad
 \mathcal S=(D/N)^2,\quad u=1/\sqrt{\mathcal S}=N/D\quad(N,D>0).
 \end{aligned}                                                        \tag{1}
$$
Neither mark multiplies by the unknown scalar $b$. Both are gauge invariant by orthogonality of conjugation at the first vertex. At an Abelian group the numerator and denominator vanish. Dividing by either one then fails.

At the flat pair $P=Q=1$ the leading term of $C(e^{sT_a},e^{tT_j})$ is $\tfrac12s^2t^2\|[T_a,T_j]\|^2$. Therefore
$$
 \nabla_e A(1,1)=0,\qquad
 \Delta_e A(1,1)=2\sum_{a,j}\|[T_a,T_j]\|^2=2d_{\mathfrak g} c_A>0.    \tag{2}
$$
Taking the extra Laplacian in $f$ before testing in $e$ removes the small prefactor of the single-link Laplacian.

## 2. Original Wilson measure, proved in Lean

For $SU(2)$ use unit quaternions and $d(P)=1-\tau(P)^2$. In this convention $d_{\mathfrak g}=3$, $c_A=8$. Rotation about the imaginary units gives
$$
 \begin{aligned}
 C&=2|\operatorname{Im}P\times\operatorname{Im}Q|^2,\\
 \Delta_e C&=8(d(Q)-C),\quad A=8(d(P)-C),\\
 \Delta_e A&=48-64(d(P)+d(Q)-C).
 \end{aligned}                                                       \tag{3}
$$
For a quick verification, the sum of second derivatives of $\langle P,v\rangle^2$ is $2\|v\|^2-8\langle P,v\rangle^2$ by quaternion Parseval. Apply it to all three components of the cross product and to the trace. See [`mixed_eq`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L151).

The sign convention in the repository uses the sum of traces in the exponent. The derivative of the positive unit energy is the **negative** dot product of the rotated link tangent with the six-staple vector. Differentiating the invariant Haar integral of $(X_{e,a}A)e^{-bH}$ and summing gives
$$
                         \boxed{N=bD.}                               \tag{4}
$$
The [Haar and Wilson proof](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L294) works at any real coupling and for every $L^3\times T$ with $L,T\ge2$. Both the [single-link identity for $C$](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L373) and the [mixed one](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L386) are proved from the original law. The older [algebraic implication](../../../ym/lean/ym_mass_gap/quantum_rigidity/complex_flow_shield.lean#L664) assumed its expectation identity.

To see *uniform* positivity let $v=L^3T$ and let $S$ sum all $6v$ plaquette traces. For $\epsilon>0$ choose a neighborhood of one of Haar mass $p>0$ in which every product $u_1u_2u_3^{-1}u_4^{-1}$ has trace at least $1-\epsilon/12$. Then
$$
          Z=\int e^{bS}\ge p^{4v}e^{bv(6-\epsilon/2)}
                              \ge e^{bv(6-\epsilon)}
$$
for $b\ge\max(1,-8\log p/\epsilon)$. With $a=bv(6-\epsilon)$ the inequality $e^x-e^a\le(x-a)e^x$ gives $\mathbb E S\ge v(6-\epsilon)$. Translation invariance gives the estimate per site. The elementary inequalities
$$
     0\le d(P)+d(Q)-C\le 2(1-\tau(P))+2(1-\tau(Q))
$$
then give $48-128\epsilon\le N\le48$. Thus for a single $b_0$ and all $b\ge b_0$,
$$
          47\le N\le48,\qquad 47/b\le D\le48/b,\qquad
                            1/\sqrt{\mathcal S}=b .                 \tag{5}
$$
These are [`weak_traces`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L570), [`uniform_mixed`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L680) and [`wilson_running`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L696). The convergence $N\to48$ requires no volume hypothesis. At $b=0$ equation (4) gives $N=0$, so positivity is important.


## 3. Represented levels, paper argument

Use precisely the [selected history hypotheses and parameters](../wightman/gtg-smoothed-history.md#1-the-input-and-the-measurement), with $m$ the current level, $N_{\rm fine}\ge m$ the input depth and $p$ the period index. Write $D_m$ for inverse spacing, $b=b_m=\beta_m^{N_{\rm fine},p}$, $B=\widehat\beta_m=\bar b+\sigma\log D_m$, $\ell=\log B$. Here $\sigma>0$ is the slope of the pinned construction. As $m\to\infty$ the estimates are uniform in the period and all finer depths. The symbols $N,D$ without subscripts still denote the two expectations in (1).

At a represented level $m<N_{\rm fine}$ choose the [local energy in `Therm.Stove`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Kiln.lean#L23-L29) with the actual truncation radius $r_0=\lceil\ell^2\rceil^2$. For computing the marks use the following smooth extensions on the entire configuration space.

* $H$ uses the direct chord squared term with its direct coefficient, the square of the truncated transport row, and the cubic and quartic terms. Use the small-field formula with its indicators removed, summed over anchors and averaged over signed channels.
* $J$ uses the remaining bilinear atoms, again with their small-field masks set to one. The [path definition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/PathActions.lean#L223-L231) specifies the split. No regular activities are differentiated.

Only anchors within a polynomial in $\ell$ of $e$ contribute to either derivative. The path lengths, absolute coefficient budgets and derivative bounds are $B^{o(1)}$ for both functions locally, by the truncated length bound and the calendar estimates. At the final bare level use the smooth Wilson action and $J=0$.

**Size of the two marks.** On the event in a local box where all face chords are at most $\delta=B^{-1/2}\ell^{12}$, we have
$$
 \begin{aligned}
 \|\nabla_e A\|+\|\nabla_e H\|+\|\nabla_e J\|&\le B^{-1/2+o(1)},\\
 n&=2d_{\mathfrak g}c_A+O(B^{-1/2+o(1)}),\qquad
 |d_0|\le B^{-1+o(1)}.
 \end{aligned}                                                       \tag{6}
$$
Indeed $A$ is a smooth function of the two plaquettes, with first derivative zero at the flat pair. Each differentiated quadratic or higher path term retains at least one small curvature. A differentiated transport is bounded by the path length times a fixed constant. The same bounds hold with a constant multiple of $\delta$. Everywhere, including the exceptional set, the smooth extended marks are bounded by $B^{o(1)}$. By [`Therm.rare`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Rite.lean#L63-L71) the excluded probability is smaller than every inverse power of $B$.

**Preserve the exact derivative when estimating the error.** Choose a box of radius $q$, a sufficiently high fixed power of $\ell$, containing both marks and their collars well within the inner half. Use the [local integration construction](../wightman/gtg-smoothed-history.md#3-integration-by-parts-with-a-local-test) with active link $e$ alone, tape threshold $2\delta$ and smooth face cutoff $\chi$. In the interior on its support, the energy in the local test is $bH+J+E_0$ up to terms independent of $U_e$. Here $H$ and $J$ may be restricted to the inner anchors as this leaves their derivatives unchanged. The summed regular activity satisfies $|E_0|\le B^{-11/10+o(1)}$ by the [allowance](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L65-L77).

Allow a measurable weight $0\le W\le1$ on any of the links in the $q$-box except $e$. For one generator $X=X_{e,a}$ use the following test after division by a uniform bound:
$$
     W e^{E_0}\left[X(\chi\,XA)-\chi(XA)(bXH+XJ)\right].             \tag{7}
$$
The test is zero outside the cutoff region. Its product with the local `essence` density is an exterior constant times $W X(\chi\,XA\, e^{-bH-J})$. The constant includes all tape indicators which are independent of $e$, and the other indicators equal one on the support. The Haar integral in $U_e$ is zero, including with atypical exterior links. The support and [`fence`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Press.lean#L31) requirements hold in that same box.

By (6) the expression in brackets is $B^{o(1)}$ on the support. In the cutoff derivative term $X\chi=O(\delta^{-1})$ times a polynomial in $\ell$, and $XA$ pays that factor. Apply [`Therm.homes`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Caprice.lean#L58-L66) with any sufficiently large fixed integer exponent. Replacing $e^{E_0}$ by one costs $B^{-11/10+o(1)}\mathbb E W$ using the uniform bound. Discarding transition and cutoff errors costs less than any inverse power by the rare-face estimate. At the bare level the corresponding integration uses the actual Wilson density and has zero residual. Summing over the fixed basis gives, for every fixed $M>0$,
$$
 \begin{aligned}
 |\mathbb E[W(n-bd_0)]|&\le B^{-11/10+o(1)}\mathbb E W+O_M(B^{-M}),\\
 |\mathbb E[W(n-2d_{\mathfrak g}c_A)]|
     &\le B^{-1/2+o(1)}\mathbb E W+O_M(B^{-M}).
 \end{aligned}                                                       \tag{8}
$$
In the first line the full path derivative is retained. Replacing it by its linearization would lose the required absolute precision.

**Consequences.** For $W=1$, the numerator tends to $2d_{\mathfrak g}c_A$. By the first line $bD$ has the same limit, and
$$
      D>0,\quad N>0,\qquad
      \boxed{\quad |u_m-b_m|=O(B^{-1/10+o(1)}) .\quad}              \tag{9}
$$
To use [`inverse_control`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L721) if the limiting constant is small, rescale both marks by the same positive constant so that $N\ge2$ eventually. The reading is unchanged. The result also holds after weighting and normalizing by $\mathbb E W$ whenever $\mathbb E W\ge B^{-K}$ for any fixed $K$, using $M>K+2$.

More locally, take conditional expectations given the other links in that box. For every fixed $\zeta>0$, the conditional version of (9) holds with error $O(B^{-1/10+\zeta})$ except on an event of probability smaller than any inverse power. Indeed apply (8) separately to the indicators that either signed conditional residual exceeds $B^{-11/10+\zeta}$, and likewise to the second line with exponent $-1/2+\zeta$ (decrease $\zeta$ first if necessary). Those indicators are permitted weights. On the complement take the ratio of the two **conditional means**. No assertion is made for all links outside the box, or for a normalized weight with arbitrary growth. In particular (8) does not by itself control a late stress state.

## 4. What runs and what remains

Let $L_m=D_{m+1}/D_m\ge3$. The [transfer inequality](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L211-L231) and [drift budget](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L97-L108) give
$$
 \left|\frac{u_{m+1}-u_m}{\log L_m}-\sigma\right|
   \le J_{\rm stage}(m+1)^{-2}
    +\frac{|u_{m+1}-b_{m+1}|+|u_m-b_m|}{\log L_m}=o(1) .                \tag{10}
$$
Here $J_{\rm stage}\to\infty$ is the calendar index. The first term is supplied by the history. The second is controlled by (9). The [Lean inequalities](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_mixed_action.lean#L732) quantify this transfer.

Interpolate $u_m$ linearly in $\log D_m$. For every $\epsilon\in(0,\sigma)$ on all sufficiently weak levels, and every doubling contained in that range, this gives
$$
  (\sigma-\epsilon)\log 2\ \le\
    u(\log(1/R))-u(\log(1/(2R)))\
                          \le (\sigma+\epsilon)\log 2 .             \tag{11}
$$
This is a genuine sign for the local action response at successive levels, with explicit interpolation for a dyadic mesh. The level ratio itself need not be two. Equation (11) gives neither a sign for raw flowed commutators nor a bounded sum of the errors over every scale. In fact the [necessary prefix bound](gtg-crossing-budget.md#2-a-restriction-on-actual-measurements) implies that a literal fit to this reading over a growing weak interval would force $\alpha/c_N=\sigma$ and bounded cumulative excess of the correct sign. Picking a smaller slope without adjusting the comparison cannot do this.

A lower comparison can use (9) and the upper band on $b$ just as in [the smoothed construction](../wightman/gtg-smoothed-history.md#7-a-lower-comparison-sequence-for-the-gtg-step). What remains in either case is the **energy of the late normalized probe at the crossing radius**. The mixed response is an equilibrium identity. On the original Wilson measure (4) even holds with an arbitrary bounded weight independent of $U_e$ inside both expectations, by conditioning on the other links. The same reading can thus occur in a vacuum measurement with no excited energy. Passing to the state and producing a strictly positive energy price requires additional dynamics.

