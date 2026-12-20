# Three Euclidean times and one sharp threshold

[final.lean](../../../ym/lean/ym_mass_gap/final.lean) · [Continuum proof](../../../ym/lean/ym_mass_gap/thermal/periods.lean) · [Wilson proof](../../../ym/lean/ym_mass_gap/thermal/slab.lean) · [Periodic measurements](../../quantum/periodic-limit.md)

**Three fixed times require a dense set of states.** The [local growing sums](../derived.md) and [pinned word test](../wightman.md#an-exact-test-on-any-one-refinement) instead allow arbitrarily late observation times. This difference matters for the choice of probes.

## The exact test

Fix $s\ge 0$, $h>0$ and a positive candidate lower bound $\delta$. For any vector of the same continuum sector write

$$
D_x(s)=\operatorname{Re}\langle x,T(s)x\rangle,\qquad
L_x(s)=D_x(s)-D_x(s+h),\qquad q=e^{-\delta h}.
$$

[`Periods.fixed_iff`](../../../ym/lean/ym_mass_gap/thermal/periods.lean#L237) proves

$$
\mu_x(0<E<\delta)=0\ \text{for all }x
\quad\Longleftrightarrow\quad
L_y(s+h)\le qL_y(s)\ \text{for every }y\in P
$$

for any **dense set** $P$. The right side needs only $s,s+h,s+2h$. [`Final.sharp_three_times`](../../../ym/lean/ym_mass_gap/thermal/transfer.lean#L28) uses all finite complex combinations of compactly smeared vacuum words. The [density argument](../../../ym/lean/ym_mass_gap/axis_continuum/density.lean) uses tempered products and adjoints. To identify the exact mass $m$, test $\delta=m$ and require a violation at every $m+\varepsilon$, $\varepsilon>0$. A different superposition may witness each violation.

The multiplier in $qL_y(s)-L_y(s+h)$ is

$$
e^{-sE}(1-e^{-hE})(q-e^{-hE}).
$$

It vanishes at the vacuum and at $\delta$, is negative strictly between, and positive above. This proves necessity. For sufficiency, extend the inequality to all vectors by continuity. Inserting $T(u)x$ advances the starting separation by $2u$. The inequality then holds arbitrarily late. The [exponential tilt](../../../ym/lean/ym_mass_gap/self_rotor/diagonal.lean) works in the measure weighted by $1-e^{-hE}$ and carries it back to every earlier time. For $x\perp\Omega$, the sequence

$$
D_x(t+(n+1)h)-qD_x(t+nh)
$$

is nondecreasing. It tends to zero by dominated convergence because there is no remaining atom at zero. Thus $D_x(t+h)\le qD_x(t)$, which excludes all spectral weight in the open interval.

**Why superpositions matter.** In a two-mode spectral example take $s=h=1$, $e^{-E_1}=0.9$, $e^{-E_2}=0.1$ and $q=1/2$. Both $(e_1+e_2)/\sqrt2$ and $(e_1-e_2)/\sqrt2$ pass with equality. Each energy contributes the same factor $0.09$ to the first loss before the squared amplitude. These two vectors span the excitation space. Their sum isolates the slow mode, whose ratio $0.9$ fails. A vacuum vector may be adjoined without changing the calculation.

The [Lean counterexample](../../../ym/lean/ym_mass_gap/self_rotor/assembly/equivalences_and_controls.lean#L1038) goes further. In a gapless $\ell^2$ sector a family with dense span passes the fixed test at $s=0$, $h=1$, $\delta=1/2$. The set of tested vectors itself fails to be dense.

## Two ways of making the comparison before the limit

### Positive transfer traces

Keep the exterior propagation and the insertion fixed. Extend the interior by zero, one or two blocks of $\ell$ lattice steps. The measurement step $\ell$ may exceed the thermal test period $t$. In top-eigenvalue normalization the three numerators have the form

$$
A_k=b+\sum_i c_i (r_i^\ell)^k,\qquad c_i\ge0,\quad k=0,1,2.
$$

For a reflected product the $c_i$ come from squared matrix elements with nonnegative exterior weights. The [thermal theorem](../../../quantum/lean/gromov/quantum/thermal.lean) assumes positive transfer spectra on rectangles and axis exchange. With $Z$ the log partition table, it uses

$$
2Z(3t,3t,3t,t)-Z(3t,3t,3t,2t)\le 10^{-3}
$$

to obtain $r_i^t\le 98/125$ for every remaining eigenvalue in every spatial cube of side $N\ge3t$. Since $0\le r_i\le1$, the same estimate holds for $r_i^\ell$ when $\ell\ge t$. Consequently

$$
A_1-A_2\le\frac{98}{125}(A_0-A_1).
$$

`Sample.compare` proves this by summing $c_i(1-r_i^\ell)(98/125-r_i^\ell)\ge0$. Every common additive term cancels, even if it diverges along refinement. `Linked` requires convergence of only the two differences. This abstract numerical relation still needs a regulator interpretation.

Three normalized two-point limits on the extended periods suffice as $N/t\to\infty$ by `of_observed`. They need no fourth-moment estimate. If the construction gives only the original symmetric tori, [`Square.linked`](../../../ym/lean/ym_mass_gap/periodic_square.lean) instead uses bounded matrix elements or a separated fourth moment on those tori. For [mixtures](../../../ym/lean/ym_mass_gap/periodic_phase.lean), full support, continuity and convexity of the rescaled losses allow arbitrarily late tests on the average to reach an individual phase. This latter argument needs more than a single triple on the average.

With mesh denominator $D$, take $\ell=\lceil hD\rceil$. For $t\le hD$ we have $\ell\ge t$ and $h\le\ell/D<h+1/D$. The [rounded step](../../../ym/lean/ym_mass_gap/thermal/periods.lean) converges to $h$ as $D\to\infty$. This calculation concerns the clock only. The physical convergence of the observations at those rounded times requires its own argument.

### Direct Wilson kernel

For a [supplied $SU(2)$ cutoff](../../../ym/lean/ym_mass_gap/rigidity_step/continuum.lean) let $R$ be its real symmetric Wilson block divided by its top eigenvalue. With the rectangular data and defect bound, the [existing estimate](../../../ym/lean/ym_mass_gap/rigidity_step/uniform.lean) bounds $\|Rz\|$ by $q_0\|z\|$ for $z$ orthogonal to the vacuum, $q_0=98/125$. For $a_j=\|R^jz\|^2$,

$$
q_0^2(a_0-a_1)-(a_1-a_2)
=\|R^2z-q_0^2z\|^2+(1-q_0^2)(q_0^2a_0-a_1)\ge0.
$$

Adding a multiple of the vacuum adds the same constant to every $a_j$. Integration over the rows of a continuous boundary kernel and addition of the real and imaginary parts preserve the estimate. [`Cutoff.Probe.compare`](../../../ym/lean/ym_mass_gap/thermal/slab.lean) proves it without a spectral expansion or an orthogonality requirement on the input. If one block represents physical time $\tau$, a squared norm advances by $2\tau$. The resulting mass bound is precisely $-\log(q_0^2)/(2\tau)=\log(125/98)/\tau$.

## How much matching accuracy is actually needed?

One consequence on paper is the variational formula for a theory with sharp mass $m$,

$$
e^{-mh}=\sup_{y\in P,\ L_y(s)>0}\frac{L_y(s+h)}{L_y(s)}.
$$

The upper bound follows from the test at $m$. Every $m+\varepsilon$ fails for some $y$ with positive denominator, since zero loss forces every later loss to vanish. Send $\varepsilon$ to zero. A finite list gives a lower bound on this supremum and hence an **upper** bound on the mass. Small ratios on a finite list alone give no positive lower bound.

There is room for an error measured relative to the first loss. Let $A_0,A_1$ be two regulated differences with $A_1\le q A_0$ and $0<q<1$. Suppose for each probe

$$
A_0\le (1+\eta_0)L_y(s),\qquad
L_y(s+h)\le A_1+\eta_1 L_y(s).
$$

Substitution gives the test with $q_{\rm eff}=q(1+\eta_0)+\eta_1$. For common nonnegative tolerances with $q_{\rm eff}<1$ the mass is at least $-\log(q_{\rm eff})/h$. At $q=98/125$, equal tolerances may be any $\eta<27/223$. These are one-sided errors relative to $L_y(s)$, including for nearly vacuum states. A uniform absolute error does not have this implication. This is an algebraic corollary of the checked criterion. No such relative estimate is asserted for the physical trajectory.

## What still needs to happen

Choose a physically justified cutoff sequence and identify its insertions independently of the inequality. On that same sequence, [`ThreeTimes` and `of_differences`](../../../ym/lean/ym_mass_gap/thermal/slab.lean) use two successive difference limits on a dense set with a common clock. The cutoff already carries the finite defect test and gluing inputs.

For general compact gauge presentations, [`from_word_schwinger_boxes` and `from_word_schwinger_cubes`](../../../ym/lean/ym_mass_gap/continuum_bridge/periodic_bridge.lean#L1509) extend convergence of **all pairs** of individual compact words to finite complex combinations. The symmetric-torus version also needs fourfold bounds on individual words and increasing volume relative to the test scale. The physical convergence, successful boxes and continuum theory remain open.
