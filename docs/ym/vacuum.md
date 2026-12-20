# Why could a flexible vacuum have rigid excitations?

[Main theorem](../../ym/lean/ym_mass_gap/final.lean#L56) · [Lean modules](../../ym/lean/ym_mass_gap/vacuum) · [Open continuum target](final.md) · [Independent thermal test](thermal.md)

> Flexibility and rigidity can be two measurements of the same infinitesimal deformation.
>
> — Adam

We want to know whether self-interaction prevents *arbitrarily good* cancellation of the energy cost. A nonzero cost for each individual deformation would still allow a sequence of cheaper and cheaper excitations. Our conjectured mechanism needs one positive floor in physical units.

## Measure the same deformation twice

Start with a theory $Q$ and center a probe $x$ by removing its vacuum component. If the result $y$ is nonzero, the [detector](../../ym/lean/ym_mass_gap/vacuum/detector.lean) projects its joint spectral law onto energy. The vacuum atom is gone. The lower edge $\Gamma_y$ can still be zero.

For $t>0$ the return amplitude and filtered mean energy are

$$
D(t)=\langle y,e^{-tH}y\rangle,\qquad
M(t)=-D'(t)/D(t).
$$

Filter the probe by $e^{-tH/2}$ and normalize it. Predict that state from the two Euclidean times a distance $h$ on either side. Let $q(t,h)$ be the minimum squared error of the symmetric linear predictor, divided by $h$. The [prediction proof](../../ym/lean/ym_mass_gap/vacuum/prediction.lean) constructs the optimizer and gives

$$
q(t,h)\le M(t),\qquad \lim_{h\downarrow0}q(t,h)=M(t).
$$

The same $M(t)$ measures half the energy curvature when we rotate away from the vacuum toward that normalized state. See the [derivation](feedback/infinitesimal.md) and [quantum definition](response/quantum.md). This identity works even with gapless spectra.

## Where self-interaction enters

At cutoff $n$ we need the [vacuum equation and integrated Bochner identity](response/vacuum.md) for that probe. In the $SU(2)$ convention, with all terms normalized by $D_n(t)$, the [balance](../../ym/lean/ym_mass_gap/vacuum/balance.lean) is

$$
R_n=B_n+\frac{\kappa_n}{2}M_n+V_n=\frac{D_n''}{D_n}.
$$

Here $B_n$ is squared bending, $\kappa_n/2$ is the link curvature coefficient, and $V_n$ is the signed vacuum contribution. The geometric realization is an input. Given convergence of the separated correlators and the split, Lean proves that if $\kappa_n\to\infty$ then $(B_n+V_n)/\kappa_n\to-M(t)/2$. The leading cancellation occurs even for a gapped spectrum.

The energy left per unit of flexibility satisfies

$$
\lim_{t\to\infty}\lim_{n\to\infty}\frac{R_n(t)}{M_n(t)}
=\lim_{t\to\infty}\frac{D''(t)}{-D'(t)}=\Gamma_y.
$$

[Refinement](../../ym/lean/ym_mass_gap/response/refinement.lean) controls the time derivatives. [Weighting the spectrum by energy](../../ym/lean/ym_mass_gap/crossing/dynamics.lean) preserves its lower edge because the centered state has no vacuum atom. [`vacuum_iff`](../../ym/lean/ym_mass_gap/final.lean#L42) spells out the consequence. Assuming a uniform lower bound on this exact remainder would restate the spectral question.

## The estimate to attack

Choose a single spacing schedule $h_n>0$ and a common $\delta>0$. For every nonzero centered probe in a family with dense linear span, seek arbitrarily late fixed $t$ and, at each such $t$, arbitrarily fine cutoffs with

$$
\boxed{B_n(t)+V_n(t)+
  \left(\frac{\kappa_n}{2}-\delta\right)q_n(t,h_n)\ge0.}
$$

We require $\kappa_n/2\ge\delta$ eventually. Replacing $q_n$ by its upper bound $M_n$ then proves $R_n\ge\delta M_n$. [`from_flexibility`](../../ym/lean/ym_mass_gap/final.lean#L56) carries this estimate to $m\ge\delta$ in the given theory. **Deriving the boxed inequality from the vacuum dynamics remains open.** The prediction data must come from the same probe and cutoff. We cannot pass to $h=0$ separately at each cutoff and infer a uniform estimate for a prescribed schedule.

### Which time spacings can work?

The [spacing theorem](../../ym/lean/ym_mass_gap/vacuum/spacing.lean) gives a way to reject a test before estimating the vacuum term. Suppose the boxed test succeeds, $h_n\to0$, and $0\le\alpha\le\liminf_n\kappa_n h_n^2$. Then every nonzero centered probe in the tested family satisfies

$$
\delta+\frac{\alpha}{6}\Gamma_y^2\le\Gamma_y.
$$

The [same inequality holds for the sharp mass](../../ym/lean/ym_mass_gap/vacuum/spacing.lean#L178), even when no probe attains it. Completing the square gives $2\alpha\delta\le3$. Thus a schedule with $\kappa_n h_n^2\to\infty$ fails even in a massive theory. If the tested probes have unbounded lower edges, every positive $\alpha$ fails, since each edge would have to be below $6/\alpha$. Density of their span alone does not imply unbounded edges.

The key is the error in using a finite spacing. For $z=hE\ge0$, the midpoint predictor misses the infinitesimal cost by at least

$$
z-\frac32+2e^{-z}-\frac12e^{-2z}
\ge \frac{z^3}{3(1+z)^2}.
$$

The optimal predictor has even smaller loss. Taking an affine lower bound before averaging gives, for any $c\ge0$,

$$
M_n-q_n\ge h_n^2\left[c^2M_n-\frac23c^3(1+h_nM_n)\right].
$$

Set $c=\Gamma_y$ in the proof, keeping the experimental spacing fixed. The boxed test requires $R_n-\delta M_n\ge(\kappa_n/2-\delta)(M_n-q_n)$. Refine at fixed positive time, then take late times. Both the mean and the cost per unit mean tend to $\Gamma_y$. This argument needs no third moment convergence. Choosing $\kappa_n h_n^2\to0$ removes this obstruction while leaving the dynamical estimate open.

### Is this obstruction exact?

Yes, with a time consistency assumption. Suppose $U(a)U(b)x=U(a+b)x$ on each measured vector for positive $a,b$. Suppose $h_n\to0$, $\alpha=\liminf_n\kappa_n h_n^2$ is finite and $\kappa_n/2\ge\delta>0$ eventually. The [converse](../../ym/lean/ym_mass_gap/vacuum/recovery.lean) gives

$$
\begin{aligned}
&\text{PredictionTest at every }0<r<\delta\\
&\quad\Longleftrightarrow\quad
\forall y,\quad \Gamma_y-\frac{\alpha}{6}\Gamma_y^2\ge\delta .
\end{aligned}
$$

Here $y$ runs over nonzero centered probes. The slack in $r$ matters. No direction of approach to the boundary is assumed. When $\alpha=0$, this recovers exactly the sector gap at least $\delta$. For $\alpha>0$, the largest detector edges can matter as well as the smallest.

The proof uses the trial $x/2$ in both directions. The amount by which the optimal predictor can improve on this trial is at most $\|(I-U(h))^2x\|^2/2$. Composition makes this an observable fourth difference. Write $J(t)=D''(t)$ at a cutoff. For $t$ more than two units beyond the smearing cut, Lean proves

$$
M-q \le \frac{h^2}{D(t)}
\left(\frac{(c-1)J(t)+e^{-c}J(t-1)}{3}
 +\frac h2 J(t-2)\right).
$$

The earlier readings control the high energies. At $c=\Gamma_y$, the coefficient of $h^2$ approaches $\Gamma_y^3/3$ after refinement and then late time, matching the lower bound. This uses convergence of separated correlators. It requires no uniform Taylor expansion. The exact characterization tells us which measurement to try. It still takes a dynamical argument to establish a positive value.

### Three ways to investigate the missing bound

- [Gauss's law](../../ym/lean/ym_mass_gap/vacuum/gauss.lean) gives a sufficient test with normalized diagonal Hessian energy $D_0$. Replace $R_n$ by $8\kappa_n M_n/9+22\kappa_n^2D_0/15+V_n$. [The gauge estimate](crossing/wilson.md) explains the constants. If the discarded positive energy diverges at fixed $t$, `Geometry.obstruction` rules out that shortcut at this time. Keep the full balance in that case.
- [The field's magnetic force](self-rotor.md) supplies a rotating adjoint vector. A gauge-invariant excitation has to return to a singlet. [A control model](rotor/control.md) exhibits a slow singlet even when the charged legs are costly. The [force and shear tests](../../ym/lean/ym_mass_gap/vacuum/force.lean) keep the neutral correlations explicit.
- [An equal-time magnetic bound](magnetic.md) uses the differentiated vacuum equation to replace the unknown signed Hessian by measured force correlations. It gives a separate sufficient test for the same spectral edge.

## Scope

[`Family`](../../ym/lean/ym_mass_gap/vacuum/sector.lean) requires one sector, a total probe family and a common kinetic scale. It does not construct the regulated fields, identify their derivatives with Wilson observables or establish the group-dependent geometric inputs. The [all-groups theorem](../../ym/lean/ym_mass_gap/final.lean#L72) also needs the continuum construction and legitimate reference data for each group. Run `./verify.sh ym-vacuum` from the math directory to check the implications.
