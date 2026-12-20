# Can the geometry of a bend measure a mass gap?

[Previous experiments](recovery.md) · [Earlier geometry program](../plan/program.md) · [Reproducible checks](../../ym/data/bending/results.txt)

**16 December 2026.** [Current results and open steps](bending/results.md) · [Lean coverage](bending/three.md)

We found a direct use of the metric variation, the projected-source cost calculation and the flat Einstein constraint inverse. The argument reduces a spectral question to how a measured radius grows. A physical bound on that growth for four-dimensional Yang–Mills remains open.

## What connects the two problems

Bend one spatial coordinate of a flat four-dimensional sheet into a helix. The intrinsic metric stays flat. Now vary the embedding normally by a small, position-dependent amount. At first order this changes only one component of the metric. A stress measurement with this source probes $T_{11}$. By differentiating the spatial test we obtain one observable $B=f*\partial_1T_{11}$ that discards constant phase contributions.

The earlier geometry results ask which changes can be prescribed and what becomes invisible. Here the full metric inverse fails on this particular embedding, but one accessible component suffices. Four nearby Lorentz boosts recover $\partial_0T_{00}$ exactly from the transformed observable. The boost interpolation costs $4/r^3$ for a tilt window of width $2r$. Only the proof uses the boosts.

Feed the same one-component metric change into the flat Einstein Hamiltonian constraint on a spatial slice. The composition is
$$
\boxed{w\ \mapsto\ w(dx^1)^2\ \mapsto\
-(\partial_2^2+\partial_3^2)w.}
$$
This singles out two transverse directions. One can move the detector there while preserving every index of the measured field under Euclidean rotations involving time and the displacement. This gives an exact radial two-point formula and a compact measurement of its spectral edge. The helix fits in the proposed eleven-dimensional ambient space but uses only six dimensions. No new gravitational force or preferred dimension is inferred.

## The radius test

At Euclidean time separation $t$, translate the measured state over a region of transverse radius $R$, parameterized by the unit three-ball. Remove the best constant and linear fit on the ball. These four terms are exactly the scalar obstruction modes in our flat constraint solver. The remainder is a source the solver can correct. Define $R_{50}(t)$ as the radius at which this remainder contains half the squared norm of the translated data.

Our derivation gives a unique radius for every separated continuum time and a numerical calibration
$$
\Gamma=a_{1/2,1}\lim_{t\to\infty}\frac{t}{R_{50}(t)^2},
\qquad a_{1/2,1}\simeq 7.08791482 .
$$
Here $\Gamma$ is the measured stress threshold. For a single nontrivial phase, the [earlier locality and Ward argument](recovery/ward.md), if valid under the specified hypotheses, gives $\Gamma/2\le m\le\Gamma$ for the lowest positive energy of the entire theory. The radius calculation itself does not need the Ward argument. It measures $\Gamma$ independently.

| Field or measure | Late radius behavior | Evidence |
|---|---|---|
| Free scalar with mass one | $R_{50}^2/t\to 3.54395741\ldots$ | The integral gives 3.5410 at $t=2048$. The stress creates a pair. |
| Massless free scalar, separated points | $R_{50}/t\simeq0.89100109$ | Exact scaling. The coefficient is evaluated by quadrature. |
| Bare $SU(2)$ Wilson stress at weak coupling | $R_{50}/t\to c_*\simeq0.89100109$ | Conditional on our comparison proof, with infinite volume first and $t^{10}\epsilon_\beta\to0$ in lattice units. |
| Physical Yang–Mills stress | Unknown | We need the renormalized label and a bound at arbitrarily late physical times. |

For a general gapless channel the theorem gives $R_{50}^2/t\to\infty$. Linear growth is specific to the examples. The estimates in the table for the Wilson law concern microscopic lattice separations, which may all shrink to zero in physical units.

## The next inequality to attack

Choose a fixed physical length $b$. It suffices to find **any** strictly positive lower bound on the correctable fraction at $R=\sqrt{bt}$ along unbounded times. Even a small fraction works. The equivalent momentum test gives a concrete variational target. Use one trial in the sector $|P_\perp|\ge1/\sqrt{bt}$. A squared overlap of at least $p$ surviving along unbounded times would give
$$
m\ge \frac{1}{4b\log(1/p)} .
$$
The [one-component trial](bending/trial.md) captures 67.34% in a particular free-field band. A test on the interacting theory must determine its own overlap. The earlier finite-time example with a gapless contribution of weight $10^{-30}$ explains why a good fit over a finite interval is insufficient.

## Proof map

1. [Normal displacement and four boosts](bending/normal.md) gives the support-preserving variation, the obstruction to nonlinear lifting on this embedding, the spectral identity and its sharp interpolation cost.
2. [Compact test on the Einstein ball](bending/ball.md) composes the operators and expresses the measured quantity as an average of local decay rates.
3. [Transverse trials and projected corrections](bending/trial.md) derives the exact momentum tail, a sufficient squared overlap, and the extension of our real solver to Hilbert-valued observations.
4. [Unique radius and calibration](bending/radius.md) proves strict monotonicity even though individual plane waves fail that test. The proof covers every fixed polynomial degree.
5. [Checks and the Wilson window](bending/results.md) gives the free-field derivation, the hidden-mode test and the bare Wilson asymptotic.

Run `uv run python -B experiment.py` and `uv run python -B projection.py` here with NumPy, SciPy and SymPy installed. [Recorded results](../../ym/data/bending/results.txt) include direct algebraic and numerical checks. The [new tests](../../ym/data/bending/bench.txt) and [formal coverage map](bending/three.md) separate proved analytic statements from proposed physical realizations.
