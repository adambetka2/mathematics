# What the Wilson action forces in a GTG measurement

20 December 2026 · [Direct approach](gtg-direct.md) · [Lean module](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean) · [The original GTG condition](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_convexity_bridge.lean#L545) · [Prediction and stress](../status.md#what-the-vacuum-must-predict)

The first two bounds below hold on the **original periodic four-dimensional SU(2) Wilson measure** at every $\beta\ge0$. They give the initial GTG scale and a contribution involving both loops that survives arbitrary separate fits. The calculation in section 3 isolates a different effect in a stochastic block transition. The fixed positive energy remaining under long Euclidean cooling is still open.

## 1. A weighted lower bound directly from the action

Use the repository's unit quaternions, $\tau(p)=\mathrm{Re}\,p$, and
$$
 d(p)=1-\tau(p)^2,\qquad
 C(p,q)=1-\tau(pqp^{-1}q^{-1})=2|\mathrm{Im}\,p\times\mathrm{Im}\,q|^2.
$$
Here $d$ differs from the plaquette action $1-\tau(p)$. Take two elementary squares based at one site, with holonomies $P=P_{\mu\nu}$ and $Q=P_{\rho\sigma}$. Choose their first links $e,f$ in directions private to their respective planes. This includes complementary planes and distinct planes sharing an edge. Inverting a loop preserves $C$. Both lattice side lengths in `wilsonExpect4` are at least two.

For any continuous $W\ge 0$ independent of the two links, [`bare_wilson4`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L773) gives
$$
  \boxed{\mathbb E_\beta[W C(P,Q)]\ \ge\
           \frac{12}{(6\beta+4)^2}\mathbb E_\beta W.}                 \tag{1}
$$
In particular $1/\sqrt{\mathbb E C}\le (6\beta+4)/\sqrt{12}$. The [word version](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L726) also works if the links are the first factors of longer simple loops. It only requires $e$ to be absent in $Q$ after the first conditioning.

Indeed, the [exact conditional law](../../../ym/lean/ym_mass_gap/quantum_rigidity/concrete_4d_weak_lattice.lean#L218) of one link is a rotated radial law proportional to $\exp(b\tau(u))\,du$, where $du$ is probability Haar. The [six staples](../../../ym/lean/ym_mass_gap/master_assembly/su2_schwinger_dyson.lean#L540) give $0\le b\le6\beta$. Write $m(b)=\mathbb E_b\tau$ and
$$
 a(0)=0,\qquad a(b)=1-4m(b)/b\quad(b>0).
$$
The positive-$b$ definition in Lean is used only for $b>0$. The separate zero-field calculation uses Haar. Conjugation symmetry and the [single-link moment identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/sharp_4d_su2_decay_and_oneill.lean#L320) give
$$
\begin{aligned}
 \mathbb E_b\,\tau(up)^2 &=a\,\tau(p)^2+(1-a)/4,\\
 \mathbb E_b\,d(up)&=a\,d(p)+(1-a)3/4,\\
 \mathbb E_b\,C(up,q)&=a\,C(p,q)+(1-a)d(q).
\end{aligned}
$$
The project's rational lower bound on $m$ implies $0\le a\le b/(b+4)$. Conditioning on $e$ leaves at least $4d(Q)/(6\beta+4)$. Conditioning on $f$ then leaves at least $3/(6\beta+4)$ for $d(Q)$. These steps allow interactions between $e$ and $f$.

## 2. A contribution that requires both links

Let $F$ be any continuous function of all links except $f$, and $G$ any continuous function of all links except $e$. They can each use the entire exterior. [`wilson4_interaction`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L1399) proves that a single $c>0$ works simultaneously for every such choice, the above weights, lattice sizes and couplings.
$$
 \boxed{\mathbb E_\beta[W(C(P,Q)-F-G)^2]\ \ge\
                \frac{c}{(1+\beta)^4}\mathbb E_\beta W .}             \tag{2}
$$
In particular marginal plaquette terms, a vacuum mean, or an arbitrary prediction from every other time slice can all be subtracted. Taking $W$ supported on exterior events and using density gives the corresponding conditional statement. One may first use a countable dense list of continuous one-link functions and then use the positive continuous conditional density on the compact fibers. This last passage to measurable fits is a paper consequence. The Lean statement quantifies over continuous inputs.

Here is why the power of $\beta$ is four. Define
$$
 \Delta_{r,s} C(p,q)=C(rp,sq)-C(rp,q)-C(p,sq)+C(p,q).
$$
It annihilates both fitted terms. At any $p,q$, some pair of rotations makes $|\Delta_{r,s} C|>1/4$. Otherwise take the alternating sum for the four targets $\{1,i\}\times\{1,j\}$. This would bound $C(i,j)=2$ by $1$. A compactness argument yields a single finite list of $N$ rotation pairs with the sum of absolute differences at least $1/4$ at every input.

To implement a large rotation $r$ using small ones, set $g_\pm=(1\pm tr)/|1\pm tr|$, $w_\pm=|1\pm tr|^2$, $0<t\le1/2$. Because $C$ is quadratic in each quaternion, [exact interpolation](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L901) gives
$$
 2t^2\Delta_{r,s} C=\sum_\pm w_\pm\Delta_{g_\pm,s} C,\qquad
 \tau(g_\pm)\ge1-2t^2,\qquad \sum_\pm w_\pm=2+2t^2 .
$$
Use this in both slots. If $T$ implements a pair of the small rotations and $\rho$ is the normalized Wilson density relative to product Haar, the [action calculation](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L1022) gives
$$
    \int W\,\frac{\rho(TU)^2}{\rho(U)}\,dU
       \le e^{108\beta t^2}\mathbb E_\beta W .
$$
For one link the second difference of the log density has absolute value at most $24\beta t^2$ by the staple bound. For the two rotations $T=T_eT_f$ apply the one-link estimate to $4\log\rho(T_eT_fU)-3\log\rho(T_fU)$ and to $3\log\rho(T_fU)-2\log\rho(U)$. Their half sum is bounded by the average of $\log\rho(T_e^4 T_fU)$ and $\log\rho(T_f^3U)$ plus $108\beta t^2$. Apply the arithmetic-geometric mean inequality and preserve Haar. This avoids any assumption that the staples at the two links are independent.

Each small-rotation mixed difference thus costs at most $4e^{54\beta t^2}\sqrt{\mathbb E W\,\mathbb E[W(C-F-G)^2]}$ in weighted absolute mean. The two interpolations cost $(1+t^2)^2/t^4$. Take $t^2=1/[54(1+\beta)]$. A valid constant in (2) is $[e^2(64N\,54^2)^2]^{-1}$, with $e$ here Euler's number. Compactness supplies $N$ and the proof does not optimize it.

This is a nonzero **local** cost. For example, on a spatial slice it bounds the error of predicting the uncooled plaquette commutator from its neighbors in time. Replacing the commutator by a normalized, long-time filtered excitation would require an estimate of its dependence on the two links.


## 3. Separating a measured commutator from the last block transition

The [pinned transition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean#L36-L67), conditional on the finer field and the tags, multiplies each predicted link by independent noise. For the [fundamental SU(2) price](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Gauge/MatrixGroup.lean#L116), the noise has the radial law above, with $b$ equal to the kernel penalty times the input coupling. This identification uses the definitions in the pinned source. The local Lean file proves the integral identities in the project's unit-quaternion convention. It does not import the full external theory.

Take **edge-disjoint** elementary plaquettes sharing one basepoint. Write $P,Q$ for their predicted holonomies, $\tilde P,\tilde Q$ for their sampled holonomies and $u=a(b)^4$. Moving the noise through the oriented words uses conjugation and inversion invariance. Write $\mathbb E_*$ for conditional averaging over this last noise. [The exact formula](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L302) gives
$$
 \mathbb E_* C(\tilde P,\tilde Q)
 =u^2 C(P,Q)+u(1-u)(d(P)+d(Q))+\tfrac34(1-u)^2 .              \tag{3}
$$
In particular, $P=Q=1$ gives $F(b)=3(1-u)^2/4$. The [bounds](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L413) are
$$
 \frac{192}{(b+16)^2}\le F(b)\le\frac{192}{b^2}\quad(b>0),\qquad
 b+\frac{15}{2}\le\frac{\sqrt{192}}{\sqrt{F(b)}}\le
 b+\frac{15}{2}+\frac{55}{2b}\quad(b\ge3).
$$
A step from $b+t$ down to $b$ gives a decrease of at least $t-55/(2b)$ in the displayed inverse-square-root coordinate. This calculation on a flat input uses no predicted commutator. It does not say the actual history is flat or that its raw observable is monotone. It also does not apply to deterministic Wilson gradient flow.

For $b>0$, $u>0$ and [`recover_prediction`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_wilson_interaction.lean#L558) yields
$$
 C(P,Q)=
  \frac{\mathbb E_* C(\tilde P,\tilde Q)
 -(1-u)\mathbb E_*[d(\tilde P)+d(\tilde Q)]+\tfrac34(1-u)^2}{u^2}.       \tag{4}
$$
The signed angular statistic $J=C-\frac43 d(P)d(Q)$ obeys $\mathbb E_*J(\tilde P,\tilde Q)=u^2J(P,Q)$. Both identities persist upon multiplying by any integrable signed function of the finer input and tags and then integrating. Only the last noise is removed. To test information shared with the original Wilson field $U_N$, use two independent blocking histories given $U_N$. For any square-integrable reading $Y$ and its copy $Y'$, $\mathbb E[\bar Y Y']=\mathbb E|\mathbb E[Y\mid U_N]|^2$. The centered version measures the variance left after averaging over the entire history.

## 4. A lower bound before the last noise

**Paper calculation for review.** This section uses the internal [selected history](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L197-L232), the schedule estimates in [the calendar calculation](../wightman/shift-calendar.md#1-parameters-and-hypotheses-read-from-the-construction), the good-branch uniqueness of the [two minimizations](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean#L103-L178) and the [fine face tail](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OPE/Therm/Rite.lean#L14-L64) with its schedule and simplicity hypotheses. These are stronger inputs than the continuum adapter alone. This argument has not been formalized in Lean.

Take a step $m+1\to m$, $N\ge m+1$. Set
$$
 B=\widehat\beta_{m+1},\qquad L=D_{m+1}/D_m,\qquad J=J(m+1),\qquad
 S=16\sqrt{J+1}\,L .
$$
Here $D_m$ is the inverse spacing. The factors $L,J$ grow as $B^{o(1)}$. Consider complementary squares $12$ and $34$ and the predicted, pre-noise commutator $C_0$. With constants uniform in the period and $N$, for sufficiently large $m$,
$$
 \boxed{\quad \mathbb E C_0 \ \ge\ \frac{c}{B^2 L^4 (J+1)^6} .\quad}     \tag{5}
$$
In fact the standard deviation has the same lower bound up to the constant. At $N=m+1$ the input to this estimate is the original Wilson law. For $N>m+1$ the input has undergone earlier noisy transitions.

### Linearization of the predictor on the needed patch

Take a box of radius $(J+6)L$ containing the frames, all routes, and both sets of connectors. It embeds without wrapping at large $m$. Let the good event require every elementary square there to have chord at most $\delta=B^{-1/2}(\log B)^{12}$. Its complement has probability smaller than any fixed inverse power of $B$ by a union bound. Gauge-fix on a coordinate tree, traversing directions $2,4$ first on the low boundary of coordinate 1, then directions $1,3$. Every gauge-fixed link is within $O(((J+6)L)^2\delta)$ of $1$, by interchanging adjacent coordinate steps and bounding each enclosed elementary square. An explicit tree that avoids the two perturbations below is specified there.

Write $A_e=\mathrm{Im}\,U_e$ in this common frame. Bounds of the form $B^{-a+o(1)}$ below are deterministic on the good event, including bounded multiples of the perturbations. Every axial chord is $B^{-1/2+o(1)}$, so the frame minimization is selected. Comparison with the constant frame bounds its mean score by $B^{-1+o(1)}$. Each term in that score is nonnegative, and there are $B^{o(1)}$ terms. Setting one endpoint at the anchor shows that every frame value is $1+O(B^{-1/2+o(1)})$ in this gauge. Thus all connectors are this close to $1$, and the predictor uses its best branch. On unit quaternions the best element is the normalized weighted sum of the connectors, since price is one minus their Euclidean inner product with the candidate. Their weights sum to one.

Consequently, to first order the predicted link has imaginary part equal to the weighted sum of its straight paths' link fields plus the difference of the two weighted endpoint frame fields. The latter cancel on the plaquette. With $w$ the [patch weights](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean#L76-L94), the result is
$$
 \mathrm{Im}\,P_{\mu\nu}
   =\sum_z w(z)\sum_{e\in\partial\square_{\mu\nu}(z,L)}\!\!\!\pm A_e
      +O(B^{-1+o(1)}).                                             \tag{6}
$$
The bound follows by multiplying $B^{o(1)}$ factors with deviations $B^{-1/2+o(1)}$ and retaining the linear terms. No derivative of the choice of a minimizing frame is needed. The use of a common tree gauge is legitimate by uniqueness on the good branch. A change of frame conjugates the two predicted plaquettes at their common site. The tags have no effect on that branch.


### Two changes of the fine field with bounded cost

For the $12$ square change only direction-2 links occurring in its translated boundaries in (6). In direction $4$ do the same for the $34$ square. Those tails all have first coordinate at least $-JL/2$ relative to the common basepoint. Use the coordinate tree based at the low corner of the box with paths in the order $2,4,1,3$. Its direction-2 and direction-4 links have first coordinate $-(J+6)L$, so none changes. Fix the color axes $i,j$ in that tree gauge. In the original gauge the axes depend only on the tree. Conditional on it, each change is a fixed left translation in the varied fibers, hence preserves product Haar. The inverse uses the opposite signs.

For a direction-2 link at $x$ use the angle
$$
 u B^{-1/2} f_1(x),\qquad f_1(x)=S^{-3} x_1 \prod_{\ell=1}^4\chi(x_\ell/S),
 \qquad u\in\{-1,0,1\}
$$
about $i$. Use $v B^{-1/2}f_3(x)$ about $j$ in direction 4. The even function $\chi$ equals one on $[-1/2,1/2]$, vanishes outside $[-1,1]$ and is linear in between. The sum of squares of the two arrays is bounded since at most $(2S+1)^4$ sites contribute and $|f_\mu|\le S^{-2}$.

The [patch weights](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean#L74-L94) describe a sum of $J$ independent uniform offsets from an $L$-box. Each coordinate has mean zero and variance at most $JL^2/4$. Thus $\Pr_w(\|z\|_\infty>S/4)\le16 JL^2/S^2\le1/16$. At a central offset the weighted boundary sum of $f_1$ before averaging over $z$ is exactly $L^2/S^3$, with the orientation chosen accordingly. At every offset its absolute value is at most $3L^2/S^3$ by the Lipschitz bound in coordinate 1 for the difference between opposite sides. The same holds for $f_3$. Therefore both averaged slopes $s_1,s_3$ lie in $[3L^2/(4S^3),3L^2/S^3]$. Formula (6) on a translated input $T_{uv}U$ gives
$$
 \sqrt B\,\mathrm{Im}\,P = p+u s_1 i+O(B^{-1/2+o(1)}),\qquad
 \sqrt B\,\mathrm{Im}\,Q = q+v s_3 j+O(B^{-1/2+o(1)})
$$
for fixed vectors $p,q$ of size $B^{o(1)}$. Signs from a reversed orientation are immaterial below.

Let $\omega_{-1}=\omega_1=1,\ \omega_0=-2$. The mixed second difference eliminates the unknown $p,q$ and keeps the noncommuting term.
$$
 \sum_{u,v}\omega_u\omega_v C_0(T_{uv}U)
     = 8B^{-2}s_1^2s_3^2 + O(B^{-5/2+o(1)}).                       \tag{7}
$$
The main term comes from $2u^2v^2 s_1^2s_3^2 |i\times j|^2$. The error is uniform on the good event. Since $0\le C_0\le2$, (7) persists in expectation, including the negligible bad event. One can take $C_0$ to be the conditional mean over the tags at this step. On good translated inputs it agrees with the unique prediction. Any bounded prescription on the bad inputs gives the same estimate.

For the bare law the second derivative of $\log\rho$ along each simultaneous rotation is bounded below by $-C$. Each plaquette costs at most its coupling times the square of the sum of the absolute angular speeds on its four edges. Each edge occurs in six plaquettes and the coupling is $O(B)$. For an earlier block output, condition on the finer field and tags. Each product density obeys the bound because its coefficient is $O(B)$. Equivalently, if $T=T_{uv}$, the conditional densities have $\rho(TU)^2\le e^C\rho(U)\rho(T^2U)$, and Cauchy transfers this to their mixture. The same reasoning applies to $T^{-1}$.

The signed density of $\sum_{u,v}\omega_u\omega_v(T_{uv})_*\rho$ relative to $\rho$ has mean zero and $L^2(\rho)$ norm at most $16e^{C/2}$. Pairing with $C_0$ and using (7) proves the standard-deviation bound. For the mean in (5), (7) and nonnegativity imply that at least one of the nine translated inputs has $C_0\ge c B^{-2}s_1^2s_3^2$ on the good event. For this event of large $C_0$, each translated probability is at most $e^{C/2}$ times the square root of the original probability. A union bound gives a constant positive original probability, proving (5).

This proves a lower estimate at any sufficiently high **fixed** $m$ on the selected schedule, hence at fixed physical size $1/D_m$, under the stated inputs. At $N=m+1$ it also gives a direct test of the noiseless predictor on the bare Wilson input. It gives neither adjacent dyadic descent of the measured commutator nor a lower bound after projection through every earlier random step onto $U_N$. In particular the density difference in (7) has zero pairing with every function of unchanged links alone. A direct response to a separated stress insertion needs a different, one-sided change of measure.

## 5. From a mixed response to a physical test

For a local reading with an exactly calibrated inverse on the bare law, see [the commutator Laplacian and the Wilson force](gtg-mixed-action.md). It uses the two private links and the actual six-staple variation.

For a different observable, the [smoothed history argument](../wightman/gtg-smoothed-history.md) gives a way to estimate the variance that survives projection through **every** blocking step. It uses two spatial curvature components, variable smearing and a local integration theorem from the pinned construction. Its conclusion about the time dependence is confined to short separations.

The [time-odd link rotation calculation](../wightman/stress-link-rotations.md) keeps the action on the two time halves separate. It gives a variance budget for a sum of signed changes and relates the summed response to a physical drop. It leaves the uniform lower bound on that response open.

For the [GTG hypothesis](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_convexity_bridge.lean#L545), (1) supplies the initial inverse-square-root bound with $\alpha=6/\sqrt{12}$ and $B=4/\sqrt{12}$ in the bare coupling normalization. In using a specific continuum schedule one must also match its spacing and running constants. Equations (1)–(7) alone cannot give the crossing comparison
$$
    \frac{B_n(t)+(C_A/4)\kappa_n M_n(t)+V_n(t)}{M_n(t)}
                      \ge\frac{\mu_*}{R_k}.
$$
The left side depends on the normalized, time-filtered probe. Both bounds (1) and (2) also hold when the weight carries no excitation at all.
