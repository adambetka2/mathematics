# How much spatial support can a signed Wilson test dispense with?

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Finite rotations](stress-link-rotations.md) · [Earlier spatial packing](stress-packing.md) · [Single projected commutator](gtg-smoothed-stress.md) · [Lean estimates](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_stress_packing.lean)

**Result on paper.** A bounded spatial patch with the full divergence cost can capture at most $O(t^{-3/2})$ of the one-unit loss of the actual stress prediction at separation $t$. This includes *all* the microscopic layers in the unit. A patch shrinking to a point has zero limiting fraction even at fixed separation. A collection can evade this bound by using enough spatial locations, by using coefficients with sufficiently extensive dependencies or by exploiting a smaller cost than the one used here.

There is a converse use of the estimate. A **lower** bound of order $t^{-3/2}$ relative to the stress **norm squared** on a single bounded patch, with a fixed coefficient along arbitrarily late separations, would already give a mass gap. This lower estimate on a signed response has not been obtained. It could be stronger than a gap if the particular probes have poor overlap at threshold.

## 1. Quantities in a periodic Wilson box

Use the paired stress difference $A,A^*$, $H=D_N$ links per physical unit and $t=2m+2$ of the [filtered time-odd estimate](stress-filtered-odd.md#2-sum-local-responses-without-a-distant-boundary-hypothesis). Use the same lag $l_j$ for the two orientations at each $0\le j<H$. Write
$$
 \Delta[A]=U_m[A]-U_{m+1}[A],\qquad
 M_{j,L}=\tau_{j+1}L-\tau_{j+1+l_j}L,\qquad L=A,A^*.
$$
Here $\tau$ is temporal translation. Take the spatial translation group $\Lambda$ of the finite box and denote spatial translations by $T_y$. A real linear combination of spatial translates can replace $A$ in the filtered estimate, with the same coefficients for the second orientation.

For each $j,L$ take a sum $W$ of the [odd scores](stress-link-rotations.md#1-one-trial-and-its-measured-response) at the pin, with associated even sum $Z$. Use a cost $c$ satisfying $\|W\|^2\le\|Z\|^2\le c$. This includes $c=2\sum_i\mathbb E|v_i|^2d_i$ for triangular finite rotations. Use the actual squares of the even scores instead if desired. Set
$$
 b(y)_{j,L}=\sqrt{2/c}\ \mathbb E[\bar W T_y M_{j,L}],
 \qquad S[A]=\|b(0)\|^2,                                             \tag{1}
$$
using zero at zero cost. The norm is Euclidean over both orientations and all steps. For the optimized rotations of [equation (6)](stress-link-rotations.md#4-a-direct-finite-inequality-in-the-physical-stress-channel), with the displayed diagonal cost, $S$ is exactly the left side there. In every case $S[A]\le\Delta[A]$. When varying the mark below, keep all trials and costs fixed.

Split the trial at one $j,L$ into groups $W_r$ with corresponding even sums $Z_r$. Require $\|Z_r\|^2\le c_r$ and $\sum c_r\le c$. One group always suffices. For each group take a set $D_r\subset\Lambda$ outside which $\langle Z_r,T_y Z_r\rangle=0$. Define
$$
                 v=\max_{j,L}\sum_r |D_r| .
$$
For an even score with zero conditional integral in its active links, a translate independent of those coordinates pairs to zero. A whole group also pairs to zero if every summand has this property. Include coefficient dependencies, the rotations themselves and the local action collars when counting. A cube of side $l$ in links suffices with $|D_r|\le(2l+1)^3$ if everything lies in that cube. For separate one-link rotations the number of links on which the full score depends, in the active direction, also bounds the cardinality. A coefficient allowed to see the whole pin can give $|D_r|=|\Lambda|$.

We prove the following strengthened packing inequality for *all* translates,
$$
             \sum_{y\in\Lambda}\|b(y)\|^2\le v\,\Delta[A].             \tag{2}
$$
For one group and any complex coefficients $a_y$, the row sums of the absolute Gram matrix of $T_{-y}Z_r$ are at most $|D_r|c_r$. The quadratic form is bounded by $|D_r|c_r\sum|a_y|^2$ by $2|a_y a_z|\le |a_y|^2+|a_z|^2$. The triangle inequality and Cauchy over the groups give a bound $vc\sum|a_y|^2$ for the even sum. The same bound holds for the odd sum by conditional independence of the reflected halves given the two pins, as in [equation (3)](stress-link-rotations.md#2-summing-many-trials-without-estimating-a-covariance-matrix). Cross-group orthogonality is unnecessary for this translation bound. The cost $c$ must still bound the untranslated even norm squared.

Now put $a_y=\mathbb E[\overline{T_{-y}W} M_{j,L}]$. The mixed expectation of the combined trial is $\sum |a_y|^2$. The [filtered time-odd estimate](stress-filtered-odd.md) for this combination gives (2) after summation. A zero combined norm forces all these pairings to vanish. These arguments work in finite volume and make no spatial mixing assumption.


## 2. A fourth moment using only four readings

Write $D(t)=D_{2m}$ and $\delta(t)=D(t)-D(t+2)>0$ for the limiting unselected readings. Define
$$
 \chi(t)=\frac{\delta(t-2)-2\delta(t)+\delta(t+2)}{\delta(t)}
 \quad (t\ge4).
$$
For each fixed spatial vector $z$ in physical units, take $z_N$ in links with $z_N/H\to z$ and set $P_{z_N}=2-T_{z_N}-T_{-z_N}$. Then
$$
 \boxed{\quad\lim\frac{\Delta[P_{z_N} A]}{\Delta[A]}
            \le \frac{33 |z|^4}{t^2}\chi(t).\quad}                    \tag{3}
$$
All box limits use the [realizing refinement](../status.md#exactly-what-to-prove-at-finite-cutoff), first fine mesh and then large period. Both lifts converge to the same label, so that $\Delta[A]\to2\delta(t)$. The spatial positions in (3) may vary over compact sets with uniform convergence. In the proof of [Term.limit](../../../ym/lean/wightman/shift_hierarchy.lean#L95), use the compact set of all the indicated **pairs** of locations instead of the singleton, in both `fixedPeriod` and `pointwise`. All time gaps stay positive. For the translated reflected products use spatial translation invariance to bring the first spatial point back to its original position. The compact set eventually lies inside the period patch. This also applies to a first difference in place of $P_{z_N}$. In that case the limit tends to zero as $z\to0$ by continuity of the separated stress correlation.

To see (3), work on each of the [positive stress shells](stress-invariant.md#2-positive-shell-measures) with mass $u\ge0$, spatial momentum $p$, $r=|p|$, $E=\sqrt{u^2+r^2}$. The central difference contributes $|2-2\cos(p\cdot z)|^2\le |z|^4 r^4$. After this bound the angular average of the original spatial difference supplies $2w(r)=2(1-\sin r/r)$. Up to a common constant the remaining measure for the loss on this shell is
$$
 d\lambda=e^{-tE}g(E)\,r^6\frac{dr}{E},\qquad g(E)=1-e^{-2E}.
$$
Put $b=r w'=1-\cos r-w$, $a=Eg'/g=2E/(e^{2E}-1)$, $\theta=r^2/E^2$. We use $0\le a,\theta\le1$ and $b\le2w$. For the latter, $r(2+\cos r)-3\sin r$ and its first two derivatives vanish at zero, and its third derivative is $r\sin r\ge0$ to $\pi$. Beyond $\pi$ the bound follows from $r\ge3$.

Integrate the derivatives of $e^{-tE}g(E) w(r)r^9$ and $e^{-tE}g(E) w(r)r^7 E$ respectively. Both boundary terms vanish, including on the null shell. This gives
$$
\begin{aligned}
 t\int r^4w\,d\lambda
   &=\int E r^2\big[(9+a\theta)w+b\big]\,d\lambda
     \le12\int E r^2 w\,d\lambda,\\
 t\int E r^2 w\,d\lambda
   &=\int E^2\big[(7+(1+a)\theta)w+b\big]\,d\lambda
     \le11\int E^2 w\,d\lambda .
\end{aligned}
$$
Use $4E^2\le e^{2E}-2+e^{-2E}$. The resulting comparison uses only positive shell moments and the three losses at $t-2,t,t+2$. These are finite, so the comparison integrates over the shells and then over phases with no choice of phasewise disintegration across the phase space. The product of constants is $12\cdot11/4=33$. This proves (3). Strict positivity of $\delta$ and $\chi$ follows from the positive nonzero differenced measure supported at $E>0$.


## 3. From finite cubes to a physical volume bound

Suppose along the boxes under consideration, at fixed $t$,
$$
             \limsup v/H^3\le V<\infty .
$$
Here $V$ can depend on $t$. It counts a volume of **overlapping translations**, with multiplicity across groups. It can be much smaller than the cube of the diameter of all active coordinates. For every $R>0$ the bound is
$$
 \limsup\sqrt{S[A]/\Delta[A]}\le\sqrt V
     \left[R^{-3/2}+\frac{3\sqrt{33}(\sqrt2+1)}{8}
                       R^{1/2}\frac{\sqrt{\chi(t)}}t\right].           \tag{4}
$$
In particular
$$
 \boxed{\quad \limsup\frac{S[A]}{\Delta[A]}\le
     \min\left(1,\ C V\,\frac{\chi(t)^{3/4}}{t^{3/2}}\right),
   \qquad C=16\left(\frac{\sqrt{33}(\sqrt2+1)}8\right)^{3/2}<37 .
          \quad}                                                     \tag{5}
$$
The minimizing radius in (4) has square $8t/(\sqrt{33}(\sqrt2+1)\sqrt\chi)$. Choose the radius after fixing the physical separation. No bound uniform in $R$ on the onset of the continuum limit is needed.

Here is a finite cube argument for (4). Average $b$ over centered cubes with side lengths $l_j=2^j l_0$ in links, $j=0,\ldots,n$, using intervals $[-l_j/2,l_j/2)$ and $l_0$ an even integer. Call these averages $B_j$. Take the period large enough to embed the cubes. By (2),
$$
                 \|B_n\|\le l_n^{-3/2}\sqrt{v\Delta[A]} .
$$
The cube at $j+1$ is the disjoint union of eight translates of the one at $j$ by $z=(l_j/2)(\pm1,\pm1,\pm1)$. Pair opposite translates. The vector $2(B_j-B_{j+1})$ is the average, over four directions up to sign, of the smaller cube averages of $2b(y)-b(y+z)-b(y-z)$. The entire vector in this last expression is the response to $P_z A$ with the original trials. Thus
$$
       \|B_j-B_{j+1}\|\le\frac{\sqrt v}{2l_j^{3/2}}
                                  \max_z\sqrt{\Delta[P_z A]}.          \tag{6}
$$
No count of microscopic layers enters the right side.

Fix $R,n$ and round $l_0$ so $l_j/H\to R_j=2^{j-n}R$. Divide by $\sqrt{\Delta[A]}$. By (3), the limiting upper bound in (6) is
$\sqrt V(3\sqrt{33}/8)\sqrt{R_j}\sqrt{\chi(t)}/t$.
The sum of $\sqrt{R_j}$ for $j<n$ is at most $(\sqrt2+1)\sqrt R$. To recover the value at zero use the **single untranslated** estimate in (1),
$$
 \|b(0)-B_0\|\le \max_{y\text{ in the first cube}}
                                    \sqrt{\Delta[(1-T_y)A]} .
$$
This avoids a volume factor on the error. After the box limits the normalized right side tends to zero as $n\to\infty$ by the compact comparison in section 2. This proves (4), including the case $V=0$. In particular the statement holds for trials chosen anew on every box. It also holds along cofinal successful boxes when an overlap bound is known only there.

## 4. Consequences for a direct approach

The positive real sequence $\delta(t)$ at the even times is log-convex by Cauchy with the extra positive spectral factor $g$. This survives averaging over phases. Its ratios satisfy $\delta(t+2)/\delta(t)\uparrow s\in(0,1]$. Thus $\chi(t)\to s^{-1}-2+s$. Since $D(t)\to0$ by [the radial inequality](stress-radial.md), $D(t)$ is the tail sum of the $\delta$'s. It follows that $\delta(t)/D(t)\to 1-s$. Indeed divide the tail by its first term and use geometric domination for $s<1$ and arbitrary fixed partial sums for $s=1$.

* If the active support and coefficient dependencies shrink so $v=o(H^3)$, then $S[A]/\Delta[A]\to0$ for every fixed $t\ge4$. For example, take any $o(H^3)$ separately costed, bounded-stencil local rotations per microscopic layer. Summing **all** $H$ temporal layers is already included.
* To capture a fixed fraction of $\Delta[A]$ along arbitrarily late separations requires at least order $t^{3/2}$ in $V$, or even more when $s=1$. At bounded $V$, the squared response fraction relative to $U_m$ is $o(t^{-3/2})$ if $s=1$.
* Therefore $S[A]\ge\epsilon t^{-3/2}U_m[A]$ on bounded-$V$ trials at arbitrarily late $m$, then arbitrarily large refined periods and then arbitrarily fine meshes, with one $\epsilon>0$, would imply $s<1$. More quantitatively it would give
$$
 \epsilon\le C V(1-s)(s^{-1}-2+s)^{3/4}
$$
for a common bound $V$. Then $D(t+2)/D(t)\to s$, and the [pinned stress argument](../../../ym/lean/wightman/shift_stress.lean#L153) gives a selected lower edge at least $-\tfrac14\log s$.

These statements concern the even cost of a **signed** trial. Neither an ordinary commutator variance nor a positive Euclidean correlation at the size of a weak window gives this lower bound. The [packed response strategy](stress-packing.md) can use all translates, which is consistent with (5). Coefficients using the whole pin, normalized trials using just their odd variance and tests in other channels need separate estimates.

**Lean scope.** The [file](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_stress_packing.lean) checks real Hilbert space versions of the linear combination, overlap cost and finite multiscale averaging bounds, the angular bound and the integral inequality with constant 33 given the two integration identities. The periodic Wilson application, passage to the continuum, integration by parts on the shells, optimization and spectral limits above are paper arguments.
