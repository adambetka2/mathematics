# One controlled time refinement in four-dimensional SU(2) Wilson theory

**What survives the step?** A positive, normalized plaquette correlation at a chosen positive time can be matched exactly by changing the bare coupling when the number of time steps doubles. The resulting coarse field has unequal spatial and temporal responses. Removing all interactions except spatial plaquettes on the retained slices incurs an error of **exactly quadratic order** in the fine coupling for the full class of tests on any fixed finite region.

**What limits iteration?** A strengthened estimate on every centered state rules out a surviving positive-time correlation for any scaling sequence confined to the original Wilson interval. This includes sequences approaching its upper endpoint. The finite-step theorem and this obstruction use the same infinite-volume Wilson construction.

Start with [the matched step](../../ym/lean/ym_mass_gap/lattice/slab/result.lean), [the local discrepancy](../../ym/lean/ym_mass_gap/lattice/slab/sharp.lean), [the two-coupling comparison](../../ym/lean/ym_mass_gap/lattice/slab/two_couplings.lean), [the obstruction](../../ym/lean/ym_mass_gap/lattice/slab/moments.lean) and [the conditional continuum criterion](../../ym/lean/ym_mass_gap/lattice/slab/limit.lean). The declarations are in `YMMassGap.Slab`.

## Setup and meaning of the scale change

Use the repository's [Wilson measure](../../ym/lean/ym_mass_gap/lattice/wilson4_d.lean) with weight $\exp(\beta\sum_p P_p)$, where $P_p$ is the normalized fundamental trace. Space stays at fixed spacing. We assign a time step $a$ on one grid and $a/2$ on the other, so $n$ and $2n$ steps cover the same assigned interval $L=na$. Physical calibration beyond that identification would require additional estimates.

The map $B$ keeps each spatial link at even time and replaces a temporal link by the ordered product of two fine links. [Block](../../ym/lean/ym_mass_gap/lattice/slab/block.lean) checks gauge covariance, time reflection, translation by two fine steps, and locality. A test supported in radius $R$ pulls back to radius at most $2R+1$. The induced expectation is $E_d^B F=E_d(F\circ B)$, with $E_d$ the infinite-volume Wilson expectation. [BlockedOS](../../ym/lean/ym_mass_gap/lattice/slab/blocked_os.lean) constructs its Osterwalder–Schrader system and identifies the connected correlations of **all** positive-time local gauge-invariant tests with the corresponding fine-grid correlations.

The detector is the spatial $(0,1)$ plaquette $P$ at time zero. We center it separately under each measure, then divide by its own standard deviation. Its autocorrelation is

$$
r_b(n)=\frac{E_b[P\,\tau_nP]-E_b[P]^2}{E_b[P^2]-E_b[P]^2}.
$$

The denominator is positive throughout $0<b<1/72$. [Plaquette](../../ym/lean/ym_mass_gap/lattice/slab/plaquette.lean) relates this formula to a unit vector in the reconstructed Hilbert space. [Continuity](../../ym/lean/ym_mass_gap/lattice/slab/continuity.lean) proves continuity in the coupling by uniform approximation with finite cubes on closed subintervals of this range.

## The exact match and its limits

Choose $0<c<\beta_*$, where $\beta_*$ is the explicit [one-step positivity threshold](../../ym/lean/ym_mass_gap/lattice/excitation/one_step.lean). For every integer $n\ge1$ and

$$
0<b\le\min\left\{c/2,\;\frac{(c^4/4096)^2}{18}\right\},
$$

there is a fine coupling $b<d\le c$ with $r_d(2n)=r_b(n)>0$. The same value is the normalized $n$-step correlation under $E_d^B$. On the whole vacuum complement the fine $2n$-step and blocked $n$-step transfer norms are at most $(18c)^{2n}$. A concrete sufficient choice checked in Lean is $c=10^{-34}$ and $0<b\le10^{-281}$. These very conservative numbers reflect the estimates. The proof gives existence for each chosen separation, with no uniqueness or numerical value for $d$.

The proof combines the previously established one-step lower bound with positivity of transfer moments. For $b<\beta_*$,

$$
(b^4/4096)^n\le r_b(n)\le(18b)^n,\qquad
r_b(n)^2\le r_b(2n)\le(18b)^n r_b(n).
$$

The fine signal at $b$ is strictly smaller than the target. At $c$ the lower bound reaches it. [Step](../../ym/lean/ym_mass_gap/lattice/slab/step.lean) applies the intermediate value theorem. Any independently justified upper endpoint satisfying $r_b(n)\le r_c(2n)$ works in `tune`, without monotonicity.

Write $r=r_b(n)$ and $Q=\max\{(18b)^n,(18d)^{2n}\}$. [Later](../../ym/lean/ym_mass_gap/lattice/slab/later.lean) controls subsequent samples for $k\ge0$,

$$
|r_d(2(k+1)n)-r_b((k+1)n)|\le r(Q^k-r^k).
$$

The normalized squared residual after projecting $T^n\psi$ onto the original plaquette line is $r_b(2n)-r_b(n)^2$. [Projection](../../ym/lean/ym_mass_gap/lattice/slab/projection.lean) converts this into a comparison between the two Hilbert spaces, using an independent all-state estimate for the discarded directions. Matching one scalar does not determine the transfer operator.

## A sharp local error for the blocked field

[Eliminate.sharp](../../ym/lean/ym_mass_gap/lattice/slab/sharp.lean) compares $E_d^B$ on a fixed region of coarse radius $R\ge1$ with a precise reference $S_{R,d}$. On a fine cube of radius $2R+3$ keep only spatial plaquettes at even times with coefficient $d$, integrate all links with the resulting Gibbs law, and apply the same map $B$. For $0<d\le1/1920000$,

$$
\frac{d^2}{32}\le
\sup_{\substack{|F|\le1,\ F\ \mathrm{measurable}\\
\mathrm{supp}(F)\subseteq \mathrm{radius}\ R}}
|E_d^B F-S_{R,d}F|
\le C(R)d^2 .
$$

Here support means dependence only on links anchored in that radius. This supremum uses the full unit ball of bounded tests, without a factor of one half. With $\mathcal L_K$ the fine links in the cube of radius $K$ and $H_K$ its odd-time spatial links,

$$
C(R)=2\cdot72^2|\mathcal L_{2R+1}|+80|H_{2R+3}|.
$$

The upper constant grows with $R$. The estimate applies uniformly to every test at fixed support, including tests without gauge symmetry. A growing physical smearing region in lattice units needs separate control.

* [Removal](../../ym/lean/ym_mass_gap/lattice/slab/removal.lean) and [Hidden](../../ym/lean/ym_mass_gap/lattice/slab/hidden.lean) prove a bound of $80d^2$ per removed hidden link. The retained field is invariant under the center flip at that link. The linear contribution of the incident faces cancels. Iteration allows overlapping neighborhoods and arbitrary face coefficients bounded by $d$.
* [LocalLaw](../../ym/lean/ym_mass_gap/lattice/slab/local_law.lean) identifies the surviving faces and adds the error of restricting the infinite-volume measure to the comparison cube.
* The temporal plaquette has zero mean under the slice reference. Under blocking it becomes a $1\times2$ rectangle. Only the two orders of the two faces tiling that rectangle contribute to the quadratic coefficient. [Cover](../../ym/lean/ym_mass_gap/lattice/slab/cover.lean) proves the cancellation, [Join](../../ym/lean/ym_mass_gap/lattice/slab/join.lean) evaluates the two Haar integrals and [Series](../../ym/lean/ym_mass_gap/lattice/slab/series.lean) sums the contributions. The remainder depends on at most thirty nearby faces. This supplies the lower test.

## Why two couplings appear

Write $P_s=P$ and $P_t$ for the $(0,3)$ temporal plaquette. For $0<d\le1/120$ the [infinite-volume estimates](../../ym/lean/ym_mass_gap/lattice/slab/flow.lean) give

$$
|E_d^B P_s-d/4|\le256d^2,\qquad
|E_d^B P_t-d^2/16|\le60000d^3 .
$$

For any $0<b,d\le1/8192$, at least one of the two means under the isotropic infinite-volume Wilson law at $b$ differs from its blocked target by at least $\max(b,d)/16$. This applies even to the coupling that matched the normalized time signal exactly.

A concrete trial action assigns $s=d$ to spatial plaquettes and $t=d^2/4$ to temporal plaquettes. [Trial](../../ym/lean/ym_mass_gap/lattice/slab/trial.lean) uses every active face of an ordinary finite cube. [Fit.two_couplings](../../ym/lean/ym_mass_gap/lattice/slab/two_couplings.lean) bounds the two errors relative to $E_d^B$ by $512d^2$ and $60001d^3$, respectively, for every cube radius $K\ge1$ and $0<d\le1/120$. For $d\le1/16384$ its **maximum absolute error** is strictly smaller than for any infinite isotropic fit with $0<b\le1/8192$.

This trial addresses two means. Its infinite-volume limit, its normalized dynamical correlation, and the remaining effective interactions are separate questions. The earlier uniform bound over all local tests concerns the **spatial slice reference**.

## What happens across scales

[Tilt](../../ym/lean/ym_mass_gap/lattice/slab/tilt.lean) improves the single-link estimate by controlling both directions of a density tilt. [Sweep](../../ym/lean/ym_mass_gap/lattice/slab/sweep.lean) and [Decay](../../ym/lean/ym_mass_gap/lattice/slab/decay.lean) adapt the original Wilson comparison argument. The finite periodic covariance bound applies for $0<\beta<1/18$. We use the existing infinite-volume construction only for $0<\beta<1/72$. There the all-state bound improves from $72\beta$ to $18\beta$ per step,

$$
\|T_\beta^m v\|\le(18\beta)^m\|v\|,\qquad v\perp\Omega.
$$

The certified lattice decay exponent improves by $\log4$. Since $18\beta<1/4$ throughout this interval, centered states of bounded norm lose all signal at a fixed positive time as $a\to0$. [no_survival](../../ym/lean/ym_mass_gap/lattice/slab/moments.lean) gives the result for every approximating sequence in that interval under [Survival.Scaling](../../ym/lean/ym_mass_gap/lattice/survival.lean), including convergence at time zero and vacuum preservation. It rules out a positive-time centered state in the proposed limit even if the coupling approaches $1/72$. This is an obstruction within this family of measures and assumptions.

[Chain](../../ym/lean/ym_mass_gap/lattice/slab/chain.lean) proves that for every finite depth $N$ one may choose a positive starting coupling and match through $N$ time doublings. The common response satisfies $r\le4^{-2^N}$. Thus the seed can depend on $N$. For approximate matching the cumulative absolute drift is at least $r_0-4^{-2^N}$ if the final grid lies in the interval.

## A conditional test for a different trajectory

[Split](../../ym/lean/ym_mass_gap/lattice/slab/split_result.lean) and [Limit](../../ym/lean/ym_mass_gap/lattice/slab/limit.lean) separate the two estimates needed for a sequence of actual OS systems. The target continuum OS system and convergence of its correlations are inputs. Take an aligned time $n_j a_j=L>0$.

1. Begin with a centered Rayleigh bound $q$ on the first slab. Decompose each finer state orthogonally into a represented part and a discarded part. Compare the represented part to an equal-norm coarse state with error $e_j$, bound the discarded part by $\rho_j\le q-s_j$ with $s_j>0$, and bound the mixed matrix element by $\eta_j$ times the two norms. Completing a square costs $e_j+\eta_j^2/s_j$. If the running total including $q$ stays below some $Q<1$ with $Q>0$, the continuum semigroup satisfies the exponential bound with rate $-\log Q/L$.
2. Keep a positive reserve in one **unnormalized** centered covariance at $L$ after summing the allowed losses. This yields a positive-time state in the limit. The covariance must use the same embeddings as the assumed scaling limit.

The concrete one-step comparison represents only the plaquette line and uses a separate Wilson contraction estimate on its complement. Iteration with a positive reserve requires a different trajectory. A next test is to construct the two-coupling OS system, transport a fixed physical smearing through it, and bound the induced interactions in a norm that stays useful as the support grows. Spatial refinement, strong continuity and identification of a continuum field theory also require independent arguments.

## Reproduce

From the math directory with its pinned Lean toolchain and dependencies available, run

```sh
lake build +ym_mass_gap.lattice.slab
./verify.sh slab
```

[StatementAudit](../../ym/lean/ym_mass_gap/lattice/slab/statement_audit.lean) unfolds the observables, reference action, trial action and selected conclusions. [Audit](../../ym/lean/ym_mass_gap/lattice/slab/audit.lean) covers every named theorem and lemma in this module. The verification script checks the axiom lists and replays the exported dependencies with four kernels.
