# The local Yang–Mills existence and mass gap problem

[Lean entry point](../../ym/lean/ym_mass_gap/final.lean) · [Definitions](../../ym/lean/ym_mass_gap/shared/target.lean) · [Continuum requirements](continuum-target.md) · [Real-time reduction](derived.md) · [Pinned Wightman run](wightman.md)

**Open.** Fix the physical perturbative prescription `tables` first. For every gauge presentation $g$, `Final.Problem tables` asks for a theory $Q$ realizing `tables g` and a unique positive finite mass $m$ in that same theory. Both may depend on $g$. [An $SU(2)$ presentation](../../ym/lean/ym_mass_gap/continuum_target/foundations.lean#L613) proves the gauge class is nonempty. Existence of the required theories and the infrared estimate remain open.

## What counts as a mass gap

For the joint energy–momentum law $\mu_x$ of a state $x$, `AtMass Q m` means

$$
m>0,\qquad
\forall x,\quad\mu_x(0<p^0<m)=0,\qquad
\forall\varepsilon>0\ \exists x,\quad\mu_x(m\le p^0<m+\varepsilon)>0.
$$

[`sharp_iff`, `unique_mass` and `exact_target`](../../ym/lean/ym_mass_gap/shared/target.lean) identify this $m$ with the least upper bound of all excluded intervals and prove agreement with [`AllGroups`](../../ym/lean/ym_mass_gap/continuum_target/target.lean). The vacuum at zero and continuous spectrum at the edge are allowed. Uniqueness concerns the mass of a fixed theory. In `word_near` a single smeared field word detects each right neighborhood of the edge, with the word allowed to vary.

## What remains to prove

1. **Identify the observables.** Relate the [group presentations and filtered labels](../../ym/lean/ym_mass_gap/continuum_target/labels.lean) to the intended quantum observables, including mixing and null relations. `Fields.linear` preserves classical identities in one direction. `detected` prevents the loss of a field when a prescribed short-distance test separates it from zero.
2. **Construct the fields.** Justify the [correlation and Wilson coefficient tables](../../ym/lean/ym_mass_gap/continuum_target/short_distance.lean) independently. [Changing just the empty-word prediction to zero](../../ym/lean/ym_mass_gap/continuum_target/reference_check.lean) rules out every theory. The [real-time model](../../ym/lean/ym_mass_gap/derived/real_time_model.lean) derives the spectral data but still needs the local fields, stress Ward identity, trace asymptotic and ultraviolet and operator product expansions.
3. **Bound the long-time response.** [`problem_iff_halving`](../../ym/lean/ym_mass_gap/derived/halving.lean#L116) reduces this for the constructed model to one positive integer step $a$ per group. A weighted sum of the same first $an$ centered word correlations must halve between $an$ and $a(n+1)$ for arbitrarily large $n$. This gives $m\ge\log(2)/a$. [Matching a regulated signed difference](derived.md#what-a-cutoff-calculation-must-establish) needs convergence at each fixed index and a separate sign estimate.

The [pinned Wightman tests](wightman.md) work directly with the hierarchy of a supplied `run.Realizes B`. Their conclusions concern that run. To transfer its sharp edge to an existing local theory, [`atMass_iff_projection`](../../ym/lean/wightman/wightman_gap.lean#L139) asks for matching real-time autocorrelations on two families with dense spans. Constructing the local theory from the run would require additional identifications.

## Other ways to bound the same mass

All the following results start with $Q$. Each uses the clock and vacuum of that theory.

| Route | Physical input | Result |
|---|---|---|
| [Vacuum balance](../../ym/lean/ym_mass_gap/final.lean) | A matched total family and a bound on the signed response after retaining the bending and curvature terms | `vacuum_iff` characterizes exclusion at $\delta>0$. `from_vacuum`, `from_flexibility` and `from_gauss` give $m\ge\delta$. The Gauss constants are for the cubic $SU(2)$ geometry. |
| [Late returns](rotor/force.md) and [shear](../../ym/lean/ym_mass_gap/axis_continuum.lean) | Matched responses with a late fractional drop on a nonmeagre set of locally total probes, or a matched shear with the Ward and scale bounds | `from_returns` gives a positive mass. `from_shear` gives $m\ge s_0/2^{j+1}$ at unboundedly many indices. |
| [Three fixed times](final/three-times.md) | For $L_y(s)=\operatorname{Re}\langle y,(T(s)-T(s+h))y\rangle$, prove $L_y(s+h)\le e^{-\delta h}L_y(s)$ on every finite complex superposition of compactly smeared words | [`sharp_three_times`](../../ym/lean/ym_mass_gap/thermal/transfer.lean#L28) characterizes the sharp mass by success at $m$ and failure at every larger rate. |
| [Periodic transfer](../../ym/lean/ym_mass_gap/thermal/transfer.lean) | Matched transfer readings, individual word moments, or late mean tests with continuity and full support of the phase mixture | `from_periods`, `from_periodic` and `from_mixture` give $m\ge\log(125/98)$ divided by the corresponding physical duration. |
| [Wilson cutoffs](../../ym/lean/ym_mass_gap/thermal/slab.lean) and [finite boxes](../../ym/lean/ym_mass_gap/final/boxes.lean) | A successful box at each cutoff and two correlation differences matching the same states, or [pairwise complex word limits](../../ym/lean/ym_mass_gap/continuum_bridge/periodic_bridge.lean#L1509) with the additional fourfold bound for symmetric tori | `from_three_times` and `from_boxes` give $m\ge\log(125/98)/\tau$ at measurement step $2\tau$. `from_cubes` gives $m\ge\log(125/98)/h$ at step $h$. |

[Known obstructions](../../ym/lean/ym_mass_gap/assembly/synthesis.lean#L85) restrict two vacuum tests when the kinetic scale $\kappa_n\to+\infty$. The prediction test fails if $\kappa_n h_n^2\to\infty$ for spacing $h_n$. The reduced Gauss test fails if the incident squared norm is at most $\gamma$ times the disjoint one for a fixed $0<\gamma<6$, as in the [matched cubic frames](../../ym/lean/ym_mass_gap/vacuum/assembly/cubic_gauss.lean#L366). The full signed response remains open.

[Calibration and complex bounds](boxes.md) can supply passed boxes. Agreement with the continuum still needs proof. [`thermal_floor`](../../ym/lean/ym_mass_gap/thermal/transfer.lean#L100) fixes a log-partition table and takes the infimum $\theta$ of successful durations. If that set is nonempty and every success matches the same phase on a total family, then $\theta>0$ and $m\ge\log(125/98)/\theta$. The table type alone cannot certify its Wilson origin.

## Replay

From the repository root, `./verify.sh ym-final` checks the [statements](../../ym/lean/ym_mass_gap/final/statement_audit.lean), [axiom lists](../../ym/lean/ym_mass_gap/final/audit.lean) and exported proofs. Use `./verify.sh ym-derived` for the real-time reduction, `./verify.sh continuum-bridge` for the local Euclidean and periodic bridges, and the [separate replay commands](wightman.md#replay) for the pinned interface.
