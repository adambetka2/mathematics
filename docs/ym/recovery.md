# Can a sideways measurement detect a mass gap?

**Research notes, 16 December 2026.** The [research map](bending/results.md) and [Lean audit](bending/three.md) now cover the analytic reductions and conditional lattice estimates. The earlier physical derivations below remain research arguments for review. The four-dimensional Yang–Mills problem is open here.

**Follow-up.** [One normal bend and the Einstein constraint](bending.md) reduce the full tensor test below to one stress derivative. We also obtain a calibrated radius and an exact transverse momentum law. The long-time estimate for the interacting theory is still missing.

## The idea in one minute

Create a local perturbation using derivatives of the stress tensor, wait a Euclidean time $t$, and measure how much the response changes when the detector moves sideways by $\sqrt{tb}$. Here $b>0$ is a fixed physical length, and we use relativistic units. Form the sum of reflected two-point functions over the tensor indices as specified in [Width](recovery/width.md). We obtain

$$
\frac{C(t,\sqrt{tb}\,e_1)}{C(t,0)}\ \longrightarrow\ e^{-b\Gamma/2},
\qquad \frac{\Gamma}{2}\le m\le\Gamma .
$$

Here $\Gamma$ is the energy threshold in this measurement and $m$ the lowest positive energy in a single nontrivial vacuum phase. The first formula comes from Euclidean rotations and positivity. The lower bound on $m$ is the harder part. Our [argument](recovery/ward.md) uses locality, the relativistic spectrum and the fact that the energy density generates translations. A generic scalar field may completely miss a decoupled sector. The total energy density has to translate it.

In particular, if a sideways shift removes at least a fraction $\delta>0$ of the response at arbitrarily late times, then $m\ge-\log(1-\delta)/b$. The absolute amplitude can be tiny. The estimate must resolve a fixed **relative** fraction. The same lower bound applies almost everywhere in a positive mixture under the phase hypotheses. For a finite number of times there is no such conclusion.

## The attack we would try next

We can settle for a **partial overlap**. Let $X_t$ denote the state created by the stress tests at time $t/2$ in the reflected Hilbert space. Choose a trial vector $Y_t$ with spatial momenta in $c/\sqrt t\le |k|\le C/\sqrt t$. It suffices to show, for any fixed $p>0$,

$$
\limsup_{t\to\infty}
\frac{|\langle X_t,Y_t\rangle|^2}{\|X_t\|^2\|Y_t\|^2}\ \ge\ p .
$$

This would give $m\ge pc^2/6$ by [the momentum argument](recovery/width.md#a-cheaper-way-to-try-to-prove-the-width-bound). We would first test spatial averages of renormalized gauge-invariant local operators and products of two such averages. Use smooth separated supports, project the total momentum into the band and optimize the coefficients by the reflected Gram matrix. For trial vectors $Y_i$, a Gram matrix $G_{ij}=\langle Y_i,Y_j\rangle$ and overlaps $v_i=\langle Y_i,X_t\rangle$, the best captured fraction is $v^*G^+v/D(t)$. A lower bound for any chosen coefficients suffices. A poorly conditioned fitted matrix alone is weak evidence.

We would vary the trial radius around $\sqrt{tb}$, hold the physical time fixed through both cutoff limits, then increase that time. The key mathematical task is to bound the relative overlap uniformly along an unbounded sequence. We can challenge candidate estimates with small hidden spectral weights, increasing volumes, changing operator bases and the other boundary of a periodic box. If the overlap decays for one family, discard that family. If the sideways ratio tends to one for the full measurement in a single phase, the theorem predicts zero gap there.

## What we learned by trying to break it

| Test | Result |
|---|---|
| Massive free scalar, mass one | The stress tensor sees the two-particle threshold two. The sideways ratio tends to $e^{-1}$ for $b=1$. The heat-smoothed square projected onto $1\le\sqrt t\,|k|\le3$ captures a limiting 70.66% of the squared norm. [Derivation](recovery/free.md) |
| Massless free scalar | The same ratio looks small at early times and tends to one. The field spreads on the larger scale $t$. [Calculation](recovery/free.md) |
| Actual bare $SU(2)$ Wilson fields | Our comparison gives a massless short-distance profile in a growing range of lattice separations. It does not reach long physical times. [Estimate](recovery/clover.md) |
| A periodic Markov chain | Near and far losses can cancel exactly. A one-boundary proof can pass for the wrong reason. [Identity and counterexample](recovery/slabs.md) |
| A hidden mode of weight $10^{-30}$ | A convincing early decay rate can miss the spectral edge. Keeping exact cutoff inverses can also overcharge a mode absent in the limit. [Examples](recovery/recovery.md) |

## Where to check the mathematics

1. **Continuum.** [The factor of two](recovery/ward.md) is the highest-priority proof to scrutinize, especially the spatial Fourier continuation and the quadrant lemma. [Flux](recovery/flux.md) lists the analytic inputs for turning a Euclidean Ward identity into the needed commutator. [Width](recovery/width.md) proves the profile, momentum and volume tests. [Free](recovery/free.md) constructs an explicit trial.
2. **Lattice route.** [Test](recovery/test.md) gives a second sufficient criterion using one reflected energy-density difference and one late contraction per growing box. [Slabs](recovery/slabs.md) derives two-boundary corrections and unconditional integral tests via adjoint derivatives. [Recovery](recovery/recovery.md) separates exact and approximate inverses.
3. **Independent microscopic results.** [Comparison](recovery/comparison.md) uses tree gauges, entropy and Gaussian transport for periodic four-dimensional $SU(2)$. [Local](recovery/local.md) treats arbitrary bounded local gauge invariants. [Packets](recovery/packets.md) gives a growing family of spectral bands and an upper bound $O(\beta^{-1/24}(\log\beta)^{1/6})$ on the lowest positive lattice energy. [Clover](recovery/clover.md) applies this method to the bare stress test.

The microscopic branch takes infinite volume first. The [continuum program discussed by the Yang–Mills group](https://github.com/yang-mills-group/YM) uses a fixed-volume ultraviolet limit followed by a subsequential volume limit. We have neither exchanged those limits nor checked every continuum hypothesis against that construction. The gravitational motivation suggests looking at stress as a response to metric variation. No eleven-dimensional dynamics or gravitational mass scale enters these proofs.

## Reproduce the checks

From this directory, with Python, NumPy and SciPy installed, run

```sh
uv run python -B checks.py
uv run python -B clover_check.py
```

[Recorded output](../../ym/data/wilson-recovery.txt) covers direct matrix and Fourier calculations, noncommuting quaternion checks, solvable bridges, free-field quadratures and the Gaussian lattice reference. The numerics do not simulate the interacting Wilson law and cannot certify the analytic arguments.
