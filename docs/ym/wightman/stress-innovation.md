# Testing the Wilson stress pair with a time-odd observable

[Physical target](../status.md) · [Stress theorem](../../../ym/lean/wightman/shift_stress.lean#L102) · [Odd observables](../../quantum/odd.md) · [Gaussian bridge](../../quantum/gaussian-bridge.md#6-direct-decay-on-a-periodic-time-circle)

**Slab criterion.** A time-odd observable in a slab of fixed physical thickness can certify a drop in the stress correlation. Its ordinary variance and its pairing with one stress insertion suffice. The trial can change with the cutoff, volume and separation. The proof uses the periodic Wilson law on the actual refinement. It requires no estimate of the thermal pressure, variance of a bare stress insertion or convergence of the trials.

**Open estimate.** At arbitrarily late separations a trial must retain a positive fraction of the reflected stress norm in (2) below. No uniform fraction at the running Wilson coupling is proved here. Sections 3 and 4 explain a separate sufficient condition under which time-odd trials capture the entire drop.

## 1. One trial in a fixed slab

Use one [realizing refinement and stress lift](../../../ym/lean/wightman/shift_closure.lean#L21) throughout. At a finite cutoff write $h=D_N$ for the number of links per physical unit and $2T=R h$ for the time period, with $4\mid R$. Denote spatial links at time $t$ by $X_t$. Write $\tau_b$ for shifting an observable forward by $b$ links, and $\theta_b$ for geometric time reflection about $b$, including reversal of time links. Complex conjugation is written separately. Use the ordinary path inner product $\langle A,B\rangle=\mathbb E[\bar A B]$.

Let $j$ index the refined periods. Use the [ordered filter](../../../ym/lean/wightman/shift_hierarchy.lean#L74) $\mathcal F$ on $(j,N)$. A bound holds eventually if some $j_0$ works so that for every $j\ge j_0$ it holds at all $N\ge N_0(j)$. A limit along $\mathcal F$ uses this condition for each tolerance. An upper limit means $\limsup_j\limsup_N$. Neither requires existence of a separate mesh limit for an auxiliary quantity. The finite estimates below need only hold eventually for each *fixed* finite list of times.

Take the complex spatial difference $M=M_n$ of the prescribed energy-density token in the [quartet](../../../ym/lean/wightman/shift_read.lean#L75). Its height tends to $1+n/2$ in physical units. The [rounded displacement](../../../ym/lean/wightman/shift_track.lean#L74) uses $\lceil nh/2\rceil+1$ additional links, so $M_{n+2i}=\tau_{ih}M_n$ exactly. All statements involving fixed translates apply once the stencils fit in the required intervals. Define
$$
 F_n=\mathbb E[M_n\mid X_0,X_T],\qquad
 B_n=\|F_n\|^2=\mathbb E[\overline{\theta_0 M_n}\, M_n],\qquad
 D_n=\lim_{(j,N)\to\mathcal F} B_n .
$$
The open halves are conditionally independent reflected copies given the two spatial pins, by factorization of the Wilson action. This proves the norm identity. The [stress limit](../../../ym/lean/wightman/shift_stress.lean#L157) identifies $D_n$ with the unselected reading. We use its positivity, monotonicity and the [reflection inequality](../status.md#one-physical-measurement) $D_{n+1}^2\le D_n D_{n+2}$.

Let $W$ be a square-integrable trial supported in the slab $[-2h,0]$, with $\theta_{-h}W=-W$. Closed slabs include spatial links on the boundary and only the time bonds between the boundaries. Then
$$
 \boxed{\quad
 \limsup_{j\to\infty}\limsup_{N\to\infty}
 \frac{2|\mathbb E[\bar W M_n]|^2}{\mathbb E|W|^2}
 \ \le\ D_n-D_{n+2}.
 \quad}                                                     \tag{1}
$$
Use zero for the quotient of a null trial. A sufficient Wilson estimate is
$$
 \exists\,0<\epsilon<1,\quad
 \exists^\infty n\ \exists^\infty j\ \exists^\infty N\,
 \exists W,\qquad
 2|\mathbb E[\bar W M_n]|^2\ge\epsilon B_n\,\mathbb E|W|^2,
 \quad \mathbb E|W|^2>0.                                   \tag{2}
$$
Each $\exists^\infty$ means arbitrarily large, with all earlier indices fixed. By (1), $D_{n+2}\le(1-\epsilon)D_n$ at the successful $n$. Reflection gives $D_{n+1}/D_n\le\sqrt{1-\epsilon}$. Thus the [single stress theorem](../../../ym/lean/wightman/shift_stress.lean#L102) gives
$$
                    m\ge-\tfrac14\log(1-\epsilon).
$$
For the literal finite one-step test in Lean take any strictly smaller exponent than $-\tfrac12\log(1-\epsilon)$ and use convergence at the two fixed separations.

[Ward.slab_limsup and Ward.slab_edge](../../../ym/lean/wightman/shift_innovation.lean) check the nested upper bound and the implication to the sharp edge on the chosen refinement. They assume the finite inner products in `SlabData` and use the upstream limit of each fixed stress reading. For the edge implication it suffices to multiply the two consecutive ratios. If both one-step drops failed, their product would violate the two-step bound. This avoids an additional reflection hypothesis for that implication.

[StressOrbit.Circle.trial_score](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_orbit.lean) constructs the finite data from periodic translation, reflection, the positive-half projection identity and the support of the two marks. It includes a null trial. Instantiating these operators and the projection identity for arbitrary square-integrable Wilson trials and matching their diagonal norms to the finite stress readings remain to be checked. The positive response (2) is open.

### Proof of (1)

This extends the [odd observable proof](../../quantum/odd.md#one-correlation-and-one-ordinary-variance) to trials varying on finite tori. Normalize the trial to unit path norm. Tile the time circle by $J=T/h$ translates $W_l=\tau_{2lh}W$. For $1\le l<J$,
$$
 c_l=-\mathbb E[\bar W W_l]\ge0,\qquad c_{J-l}=c_l.
$$
Indeed reflection about $(l-1)h$ takes $W$ to $-W_l$, and $W$ fits in one half. Positivity is the conditional-square identity at that reflection plane. By translation invariance,
$$
 0\le J^{-1}\Big\|\sum_{l=0}^{J-1}W_l\Big\|^2
       = 1-\sum_{l=1}^{J-1}c_l .
$$
Thus $\sum_{l=1}^k c_l\le1/2$ whenever $2k<J$.

Put $V=\theta_0 W=-\tau_{2h}W$. Form the joint Gram matrix of
$$
 u_i=\mathbb E[\tau_{ih} M\mid X_0,X_T],\qquad
 v_i=\mathbb E[\tau_{ih} V\mid X_0,X_T],\qquad i\ge0
$$
for each fixed finite set of indices. Reflection and translation make each of the four blocks depend only on the sum of its indices. In particular
$$
 \|u_i\|^2=B_{n+2i},\qquad \|v_i\|^2=c_{i+1},\qquad
 \langle v_0,u_0\rangle=\mathbb E[\bar W M].
$$
We can work entirely at finite cutoff. Fix integers $K,q\ge1$ with $2(q+2K+1)<J$ and with the translates through $u_q$ supported on the positive half before projection. Since $\sum_{i=0}^{q+2K}\|v_i\|^2\le1/2$, some $1\le k\le K$ satisfies $\|v_{2k}\|^2\le1/(2K)$. Set
$$
 y_i=\sum_{j=0}^{k-1}v_{i+2j},\qquad
 Q(x,z)=\langle x_0,z_0\rangle-\langle x_1,z_1\rangle
                          +q^{-1}\langle x_q,z_q\rangle .
$$
This form on the span of the two sequences $u,y$ is positive. For any linear combination $x$ the numbers $a_i=\|x_i\|^2$ obey
$a_i-2a_{i+1}+a_{i+2}=\|x_i-x_{i+2}\|^2$ by the sum-of-indices identity. Thus $q(a_1-a_0)\le a_q-a_0\le a_q$.

Cauchy gives $\|y_q\|^2\le k\sum_{j<k}\|v_{q+2j}\|^2\le K/2$. Moving one shift between the arguments and telescoping gives
$$
\begin{aligned}
 Q(y,u)&=\langle v_0-v_{2k},u_0\rangle+q^{-1}\langle y_q,u_q\rangle,\\
 Q(y,y)&=\sum_{j=0}^{k-1}(\|v_j\|^2-\|v_{j+k}\|^2)+q^{-1}\|y_q\|^2
        \le (1+K/q)/2 .
\end{aligned}
$$
Apply Cauchy in $Q$ and bound both remainder terms to obtain the **finite-box inequality** for $\mathbb E|W|^2=1$,
$$
 \sqrt2\,|\mathbb E[\bar W M]|
 \le\sqrt{(1+K/q)(B_n-B_{n+2}+B_{n+2q}/q)}
       +\sqrt{B_n/K}+\frac{\sqrt{K B_{n+2q}}}{q}.
$$
Take $q=K^2$. At fixed $n,K$ the size and support conditions hold eventually in $\mathcal F$. The three stress readings converge along this filter and $D_{n+2q}\le D_n$. Take the upper limit on the left and the ordinary filter limit on the right. Now send $K$ to infinity and square to obtain (1). No subsequence for the trial or its translates is needed.

The Lean proof starts with [cyclic tiling](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_tiling.lean). [StressForm](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_form.lean) proves positivity and Cauchy for $Q$. [StressSum](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_sum.lean) checks the finite sums and selects $k$. The mixed block only requires the stress translates through $q$. [StressBox](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_box.lean) combines the bounds with both error terms. [StressLimit](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_limit.lean) checks the two limits, including the literal nested limsup, and the one-step estimate from reflection.

Replay from the repository root with

```sh
./verify.sh ym-stress-tiling
./verify.sh ym-stress-form
./verify.sh ym-stress-sum
./verify.sh ym-stress-limit
./verify.sh ym-stress-box
./verify.sh ym-stress-orbit
CHECK_SHIFT=innovation sh checks/openai_continuum.sh
```

## 2. Which trial to estimate

[StressInnovation.slab_optimum](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_innovation.lean) proves (3) and attainment in a complex Hilbert space with a reflection-invariant slab. The conditional expectation and reflection identifications are inputs when applying it here. Run `./verify.sh ym-stress-innovation`.

The optimal trial over the whole slab has a simple description. Define
$$
 L(x,y)=\mathbb E[M\mid X_0=x,X_{-2h}=y],\qquad
 A=L(X_0,X_{-2h})-L(X_{-2h},X_0).
$$
The mark lies outside the slab. Its conditional mean given the entire slab is $L$, by the Wilson nearest-neighbor property. Reflection interchanges the arguments and preserves the law. Orthogonal projection onto the odd subspace is therefore $A/2$. Consequently
$$
 \sup_W \frac{2|\mathbb E[\bar W M]|^2}{\mathbb E|W|^2}
     =\tfrac12\|A\|^2 .                                     \tag{3}
$$
Only spatial slices separated by two physical units enter this optimum. They can span the whole spatial torus.

For a concrete restricted test use a list of gauge-invariant readings $Q_i$ inside the slab and $W_i=Q_i-\theta_{-h}Q_i$. One choice is a spatial sum of traces of loops on a fixed physical blocking grid with a variable spatial profile. Another is an [odd temporal force](../../quantum/odd.md#prescribing-a-response-without-a-conditional-wavefunction) with a gauge-equivariant field. The readings must retain the stress channel's spatial dependence. A purely translation-invariant trial pairs to zero. With $G_{ij}=\mathbb E[\bar W_i W_j]$ and $b_i=\mathbb E[\bar W_i M]$, the best left quotient in this span is $2b^*G^\dagger b$. Null combinations pair to zero, so this is ordinary least squares in the path norm. For pairwise orthogonal trials the contributions add. A proof for any such dictionary is enough. An arbitrary choice can miss the signal even if the theory is gapped.

## 3. What changing one pin costs

Here is a separate identity with an explicit correction from the far boundary. On the same configuration space and with the **same mark** $M=M_n$, set
$$
 F=\mathbb E[M\mid X_0,X_T],\quad
 H=\mathbb E[M\mid X_{-h},X_{T-h}],\quad
 G=\mathbb E[M\mid X_{-h},X_T].
$$
Both intervals of length $T$ are inside $[-h,T]$ and contain the mark in their overlap. Conditional on the spatial endpoints of either interval the interior is independent of its exterior. Thus $\mathbb E[F\mid X_{-h},X_T]=G=\mathbb E[H\mid X_{-h},X_T]$ by the tower law. Translation gives $\|H\|^2=B_{n+2}$. Pythagoras gives the exact difference of prediction errors
$$
 B_n-B_{n+2}=\|F-G\|^2-\|H-G\|^2.                            \tag{4}
$$
Moving the near pin creates the first loss. Moving the far pin creates the subtracted loss. Each is bounded by an antipodal norm at fixed separation. If $\mathbb E[Z\mid X_{-h},X_T]=0$ and $g$ is any function of those two pins, a lower bound for (4) is
$$
 2\operatorname{Re}\langle Z,F\rangle-\|Z\|^2-\|H-g\|^2 .
$$
This distinguishes a variation of the predicted stress from the variance of the original insertion conditional on its boundaries.

[StressInnovation.pin_difference and pin_optimum](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_innovation.lean) prove (4), the exact squared-error remainder of this lower bound and its attainment, assuming the two projections onto the common endpoint subspace agree.

## 4. A sufficient estimate to remove the far pin

Take the symmetric [Wilson transfer](shift.md#why-this-controls-a-local-word) with half spatial weights, normalized by its Perron eigenvalue. Write $K^l(x,y)$ for the kernel of its $l$th power against slice Haar, $\psi>0$ for the unit Perron vector, and $Z_l=\operatorname{Tr}K^l$. The positive Wilson kernel at nonnegative coupling has nonnegative operator spectrum by the temporal character expansion and gauge projection. The continuous strictly positive kernel gives the Perron vector. These $Z_l$ use the same spatial box and coupling and include the normalization by the top eigenvalue.

For a bounded mark $|U|\le b$ supported in $[0,s]$, $1\le s\le T/2$, the following finite inequality holds.
$$
\begin{aligned}
 \|\mathbb E[U\mid X_0,X_T]-\mathbb E[U\mid X_0]\|^2
 &\le 2 b^2 I(X_s;X_T\mid X_0)\\
 &\le 2 b^2\log(Z_{2T-2s}/Z_{2T})\\
 &\le 4 b^2(s/T)\log(Z_T/Z_{2T}).
\end{aligned}                                                \tag{5}
$$
The first line uses conditional independence of the marked interval given its endpoints. Apply Pinsker's inequality with natural logarithms to the conditional laws of $X_s$ given $(X_0,X_T)$ and given $X_0$, and average. For complex marks use the total variation bound on the modulus of the difference of the means.

For the second line the joint density of $(x,z,y)=(X_0,X_s,X_T)$ is
$$
 Z_{2T}^{-1}K^s(x,z)K^{T-s}(z,y)K^T(y,x).
$$
The conditional mutual information is the mean logarithm of the product
$$
 \frac{K^{T-s}(z,y)\psi(x)}{K^T(x,y)\psi(z)}
 \ \cdot\,
 \frac{K^{2T}(x,x)\psi(z)}{K^{2T-s}(x,z)\psi(x)} .
$$
The first factor has mean $Z_{2T-2s}/Z_{2T}$ by cancellation and $K^s\psi=\psi$. For the second, integrate over $y$ first, cancel $K^{2T-s}$ and use the same Perron identity to get mean one. Apply Jensen separately. The last line of (5) follows from convexity of $l\mapsto\log Z_l$ on $[T,2T]$ by the spectral sum.

[StressKernel.Bridge](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_kernel.lean) proves the density normalizations, cancellations and logarithmic bound for continuous strictly positive kernels on a compact probability space with the convolution and Perron identities. [StressPinsker](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_pinsker.lean) handles complex marks, and [StressTrace](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_trace.lean) derives the last interpolation from three spectral sums. [Bridge.trace_bound](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_far.lean) combines the three lines for a bounded measurable endpoint average. There is also a direct Wilson proof. [StressTransfer](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_transfer.lean) normalizes all slab lengths with the same Perron eigenpair. [StressEvenConvex](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_even_convex.lean) and [StressChord](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_chord.lean) obtain the chord bound by gluing and Cauchy–Schwarz on even lengths. [StressTransfer.far_pin](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_wilson.lean) therefore needs no spectral expansion. For even $T$ this gives exactly (5). For odd $T$ this route replaces $Z_T$ by $Z_{T-1}$, including in the corresponding sufficient hypothesis (6). The assertion about nonnegative operator spectrum is separate.

[StressMark](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_mark.lean) constructs the short pinned average of continuous real marks on the periodic Wilson cube. [StressProjection](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_projection.lean) checks both predictions against all continuous tests of their observed slices and proves the squared error bound under the original path measure. The full measurable complex path statement and the identification with the Hilbert projections of the stress lift remain to be verified.

A sufficient extra hypothesis, along the ordered limits, is
$$
                  \log(Z_T/Z_{2T})=o(R).                     \tag{6}
$$
For every fixed physical support $s/h=O(1)$ this makes the upper bound in (5) vanish. In particular (6) allows a bounded or logarithmically growing log trace. It does not force any fixed positive energy threshold. For example, abstract normalized transfer ratios $1,e^{-1/(Rh)}$ give bounded log traces and a physical gap $1/R$.

[StressTraceControl](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_trace_control.lean) verifies this example for arbitrary positive mesh denominators as the period diverges. In particular $R=2(n+1)$, $h=n+1$ and $T=(n+1)^2$ satisfy the exact size relation. The log ratio is bounded by $\log 2$ and the physical excitation energy tends to zero.

The actual stress lift may have unbounded ordinary norm as the mesh shrinks. To apply (5) to it, assume for each fixed $n$ bounded marks $U_k$ of fixed physical support inside the positive half, with bounds depending on $k,n$ but uniform in cutoff and period, such that
$$
 \lim_{k\to\infty}\limsup_j\limsup_N
       \|\mathbb E[M_n-U_k\mid X_0,X_T]\|=0.                 \tag{7}
$$
The squared norm is a separated reflected correlation of the differences. The [bounded replacement argument](shift-resolvent.md#4-from-predictions-to-the-sharp-edge) and [replication norm estimate](../row.md#4-a-bounded-replacement-with-no-loss-growing-with-the-length-of-the-row) indicate how to check this using the proof of [CYM Lemma 33.1, pp. 336–340](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf#page=336). The identification of those representatives with this stress lift and their approximation in (7) are extra inputs to this section. The pinned interface alone gives no such norm approximation.

Under (6) and (7), contraction of the complementary projection and (5) give
$$
 F_n=f_n(X_0)+o_{L^2}(1),\qquad f_n(X_0)=\mathbb E[M_n\mid X_0].
$$
First take the upper limit along $\mathcal F$ at fixed $k$, then send $k$ to infinity. Translation and the same result at $n+2$ make the far error in (4) vanish. Since $\mathbb E[F\mid X_{-h}]=\mathbb E[M\mid X_{-h}]$, one obtains
$$
 D_n-D_{n+2}=\lim_{(j,N)\to\mathcal F}
   \mathbb E\,\operatorname{Var}(f_n(X_0)\mid X_{-h})          \tag{8}
$$
where the limit denotes convergence in the ordered filter, without requiring each intermediate conditional variance to converge separately. Conditioning also on $X_h$ gives a lower bound using the [two-boundary test](../feedback.md).

In fact (3) then attains the full drop in the limit. The slab is exterior to $[0,T]$, so $L(X_0,X_{-2h})$ is the projection of $F_n$ onto those two pins. Thus $A=f_n(X_0)-f_n(X_{-2h})+o_{L^2}(1)$. For the cross term,
$$
\begin{aligned}
 \langle f_n(X_0),f_n(X_{-2h})\rangle
 &=\langle M_n,f_n(X_{-2h})\rangle+o(1)\\
 &=\langle F_{n+4},f_n(X_0)\rangle+o(1)\\
 &=\langle F_{n+4},F_n\rangle+o(1).
\end{aligned}
$$
The first equality uses the exact exterior projection onto $F_n$ before the approximation. The second uses translation and the definition of $F_{n+4}$. The final reflected pair equals $B_{n+2}$ by common translation of both marks by $h$ links. Hence $\|A\|^2/2\to D_n-D_{n+2}$.

The trace and approximation hypotheses are only used for (8) and this saturation statement. The positive lower test (2) remains available directly on the original Wilson ensemble. Its missing input is a quantitative lower bound on a normalized time-odd response at the physical couplings.

[StressReplacement](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_replacement.lean) uses nested extended nonnegative upper limits in (7). It permits a different bound and support constant for each replacement. [StressSaturation](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_saturation.lean) checks the projection and cross-term estimates for Hilbert spaces that vary across boxes. [StressRemoval](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_removal.lean) combines the finite transfer estimates with (6) and (7) to prove far-pin removal, (8) and the limiting slab score under the indicated projection, translation and stress-limit hypotheses. Neither (6) nor (7) has been established here for the Wilson stress lift.

Replay the far-pin argument with

```sh
./verify.sh ym-stress-pinsker
./verify.sh ym-stress-kernel
./verify.sh ym-stress-trace
./verify.sh ym-stress-far
./verify.sh ym-stress-trace-control
./verify.sh ym-stress-replacement
./verify.sh ym-stress-saturation
./verify.sh ym-stress-transfer
./verify.sh ym-stress-even-convex
./verify.sh ym-stress-chord
./verify.sh ym-stress-wilson
./verify.sh ym-stress-mark
./verify.sh ym-stress-projection
./verify.sh ym-stress-removal
```
