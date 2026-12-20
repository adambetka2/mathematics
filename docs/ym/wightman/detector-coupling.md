# A coupling test for the energy detector

20 December 2026 · [Lean criterion](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_coupling.lean) · [Lean stress bridge](../../../ym/lean/wightman/shift_detector_coupling.lean) · [Experiment](../../../ym/experiments/detector_coupling.py) · [Results](../../../ym/data/detector-coupling.txt)

**Open.** None of the ten tests supplies a positive physical rate on the four-dimensional Wilson refinement. What Lean proves is a new implication for this project. A fixed fractional contraction on just a harmonic fraction of the detector signal suffices. That fraction is measured by a reflected pair, so the test can be made without estimating a conditional expectation configuration by configuration.

## What to measure

Use the [same two pins, physical shift, ordered filter and stress difference](stress-innovation.md#1-one-trial-in-a-fixed-slab). At fixed n write F and G for the conditional predictions of M_n and M_{n+2} given the same spatial slices at 0 and half-period. Write
$$
 B_n=E|F|^2,\quad C_n=\Re E[\bar F G],\quad B_{n+2}=E|G|^2.
$$
The required limits are D_n, D_{n+1}, D_{n+2}. The middle one is a separate mixed reading. Translation in the continuum gives the midpoint separation. Do not equate it with the rounded diagonal at finite cutoff. The abstract edge adapter takes the limits, quadratic positivity, reconstruction, trace test and phases as hypotheses.

For continuous pin weights, [WilsonOrder](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_order.lean) derives both quadratic inequalities from the finite Wilson law for two real components local to the same half. [WilsonOrder.drops](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_drops.lean) applies this to a family of boxes with varying half-lengths and couplings. It requires eventual locality at each fixed separation, positive nonincreasing limiting readings, both limits, and the two success inequalities below on a set of boxes frequent in the refinement filter with divergent total signal fraction. Its conclusion is the drop criterion. The subsequent edge implication still uses the reconstruction hypotheses.

Choose a real weight $0\le W\le1$ on the pins. Set
$$
 A=E W|F|^2,\qquad L=\Re E W\bar F G,\qquad V=E W|G|^2.
$$
For example $L=\Re E[W\overline{\theta M_n} M_{n+2}]$ by conditional independence of the two reflected halves. Similarly A and V are weighted diagonal pairs. For $q=e^{-\gamma}<1$ the target is
$$
 A\ge p_n B_n,\qquad L\le q A,\qquad \sum_n p_n=\infty,\quad p_n\ge0.
$$
At each fixed n it suffices to find arbitrarily large refined periods and then arbitrarily fine cutoffs with the two bounds simultaneously. W may change every time. Take W zero and p_n zero at skipped n. A concrete first target is $p_n=c/(n+1)$ for some fixed positive c at all sufficiently late n. Ordinary probability of W alone does not count. [SignalMass.rare_signal](../../../ym/lean/ym_mass_gap/quantum_rigidity/signal_mass.lean) gives a four-state reversible example. For every positive tolerance, complete cancellation occurs on an event whose probability exceeds one minus the tolerance, while both the positive fraction of signal there and the total relative loss are smaller than the tolerance. The example concerns one stationary step and makes no assertion about the Wilson law.

## Proof and limitations

Put $r_n=D_{n+1}/D_n$. The unweighted square divided by $B_n$ has limit
$$
 E|G-r_n F|^2/B_n\to r_n(r_{n+1}-r_n).
$$
The ratios are positive and at most one by the stress theorem. The square forces them to increase weakly, so the sum of these limits is at most one. For $r=r_n\ge q$,
$$
 E|G-rF|^2\ge E W|G-qF|^2+2(r-q)(qA-L)+(r-q)^2A\ge(r-q)^2p_n B_n.
$$
If any $r_k>q$, every later square in the limit costs at least $(r_k-q)^2 p_n$, an impossibility. Hence every ratio is at most q. This gives Drops and [stress_edge](../../../ym/lean/wightman/shift_stress.lean#L102) gives $\mathrm{Edge}(T,\gamma/2)$. The pointwise version takes W to indicate $|G|\le q|F|$. The weighted version also allows cancellations. Lean uses positivity and domination of the weighted quadratic for all real t. [Reflected measurements](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_pins.lean) proves this positivity and domination from the product law of the two reflected halves conditional on the pins. It includes complex insertions, a pin space varying with the cutoff, and the harmonic example. For continuous marks and continuous weights the Wilson factorization follows from [WilsonPins.disintegrate](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_pins.lean). The mixed continuum limit and the supply of successful weights remain separate inputs. [WilsonMeasurable.disintegrate](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_measurable.lean) extends the factorization to all measurable pin weights in the unit interval by replacing both spatial slices with independent Haar draws. [The residual bound](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_events.lean) then includes indicators. [The contraction event](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_contraction.lean) supplies the mixed bound even where the initial prediction vanishes. [WilsonMeasurable.event_drops](../../../ym/lean/ym_mass_gap/quantum_rigidity/wilson_event_drops.lean) uses the fraction of squared signal on this event as its dynamical input.

This is a way to *certify* decay. It does not derive it from convexity. If ratios already stay strictly below q, taking W equal to one eventually works by convergence. Conversely, when the limiting ratio exceeds q, the displayed estimate bounds the total attainable successful mass on every sufficiently late tail. A finite list of successes gives no asymptotic guarantee.

## Ten tests and their failure points

Cinna Davis's [common reset](https://github.com/1337isnot1337/solved-conjectures/blob/0f68c661018a35056d4789f3af45be8bfa3464df/results/one-third-two-thirds/PROOF.md#the-reset-atom), [finite layer bound](https://github.com/1337isnot1337/solved-conjectures/blob/0f68c661018a35056d4789f3af45be8bfa3464df/results/frankl-conditional-path-occupancy/LAYER-INTERFACES.md#an-effective-margin-in-terms-of-the-finite-state-count) and [coordinate conditioning](https://github.com/1337isnot1337/solved-conjectures/blob/0f68c661018a35056d4789f3af45be8bfa3464df/results/relay-initial-slope/PROOF.md#the-strict-converse) motivated tests 1, 3 and 6. The applications below are our experiments.

Enumerate the 24 binary tetrahedral elements inside SU(2). Three parallel links between two vertices leave two loops x,y up to common conjugation. Integrate the shared temporal rail exactly. Each temporal factor is proportional to $e^{\beta a\cdot b}$ on unit quaternions. The spatial log weight is $\beta g(u+v+0.65 x\cdot y)$ with u,v the scalar parts. Exchange R swaps the loops. This is a finite gauge analogue with a real odd detector u−v. It has neither the physical spatial volume nor the continuum stress normalization.

H is h steps of the stationary ground-state Markov chain, f the prediction after s such blocks normalized in stationary L². Compare lower bounds on $1-\|Hf\|^2$. Numbers below use β=9, g=0.01, h=1, s=5. The loss is 0.201523. Small floating-point tolerances are used in the assertions.

| Test | Bound | How it was tested and where it stops |
|---|---:|---|
| 1. Common reset | 0.0000353 | Sum column minima, then apply conditional variance to the common component. Ten independent copies give $3.03\,10^{-45}$ even though the detector only sees one. |
| 2. Transport of detector values | 0.168146 | Couple the laws of f under rows x and Rx by sorted quantiles. The squared mean difference is $4(Hf)^2$, bounded above by transport cost. Unobserved independent copies disappear. No controlled coupling of the actual complex predictions across a physical slab. |
| 3. Fold the odd transfer | 0.194780 | Keep one per exchange pair, take absolute values of $H_{ij}-H_{i,Rj}$ and bound by its reversible spectral radius. Requires uniform cancellation across physical boxes and a compatible involution. |
| 4. Free transfer comparison | 0 | Discard spatial half weights bounded by one and divide the free odd norm by the interacting Perron root. The quotient exceeds one in the weak spatial test. |
| 5. Level cuts | 0.027001 | Average the absolute increment of $f|f|$ on stationary two-step edges, square and divide by eight by Cauchy. No uniform conductance estimate for the prediction levels. |
| 6. Conditional resampling | 0.106788 | Retain only variance inside each fiber of the next u given the starting state. Bound needs a macroscopic part of the predicted signal to fluctuate inside fibers. |
| 7. Opposite signs | 0.046583 | Average the smaller conditional second moment of positive and negative parts. Conditional variance dominates it. Slow modes can keep their sign. |
| 8. Time-odd current | 0.199939 | Project onto the fixed detector (the loop difference) at opposite ends of a slab. In operator notation use $|\langle f,(I-H^2)v\rangle|^2/\langle v,(I-H^2)v\rangle$. A fixed local trial loses overlap in continuous spectra. |
| 9. Weighted contraction | 0.005662 | Here 56.6% of the signal has absolute prediction ratio at most 0.9. Positivity of H gives the conservative one-box bound 0.01 times that fraction. The stronger Lean argument uses many times. |
| 10. Odd trace | 0.084755 | Bound the squared odd norm by the eighth root of the odd sixteenth trace. Ten copies with exchange on the first alone already give zero useful bound. |

[Finite stationary proofs](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_stationary.lean) covers the common reset, the mean bound for any transport coupling, signed cuts, fiber and sign variance, the optimized trial quotient and the contraction event. The trial is stated in its stationary covariance form. Test 9 takes the quadratic comparison of H² with H on f as input. The optimality of the quantile coupling, the spectral norm estimates in tests 3, 4 and 10 and the numerical evaluations are outside that file.

The stationary tests are screens. In particular a finite periodic bridge need not be the stationary one-pin chain. Even in genuine Wilson geometry a crude reset using only bounded normalized plaquettes across a time cut with $3L^3$ spatial links gives a common fraction $e^{-6\beta L^3}$ relative to the uncoupled terminal weight. This follows by bounding numerator and normalizer in opposite directions. Repeating h times gives a certificate at most $h e^{-6\beta L^3}$, vanishing on growing physical boxes. This only rules out that certificate.

## Retests

* On a circle of length 2T use the symmetric normalized transfer K. The matrix $K^s M K^{T-s}$ contains the two-pin conditional prediction multiplied entrywise by the square root of the pin probability, up to common normalization. Separate parity blocks before taking powers to avoid roundoff from the vacuum. At β=9, g=0.01, h=1, s=320, T=1320 the near-pin cut $|u-v|\ge1$ captures 28.84% and gives L/A about 0.89568. At β=12, s=10, T=160 it captures only 0.83% with L/A about 0.90594, failing q=0.9. The threshold scan includes the constant weight as a baseline.
* A centered Gaussian spectral control has $D_n=e^{-n}+10^{-10}(1-e^{-n})/n$. Its continuous energy density reaches zero with no detector atom there. For standard independent Gaussians X,Y the normalized predictions are X and $r_n X+\sigma Y$ with $\sigma^2=r_n(r_{n+1}-r_n)$. Under the $X^2$ weight, Y/X has density $2/[\pi(1+z^2)^2]$ by integrating over X. The 0.9 event has mass 0.999964 at n=20, 0.0002695 at 100 and about $2.17\,10^{-7}$ at 1000. Asymptotically it is of order $n^{-3}$. [DetectorTail.deceptive](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_tail.lean) proves the failure of every finite ratio screen with threshold above exp(−1) for a sufficiently small positive contamination. The proof uses the continuous spectral integral directly. [DetectorGaussian](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_gaussian.lean) derives the ratio density from the two Gaussian coordinates. [DetectorTail.noise_limit](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_noise.lean) proves that $n\sigma$ tends to one for any fixed positive contamination. [DetectorCubic](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_cubic.lean) rescales the acceptance interval. [DetectorGaussianTest](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_gaussian_test.lean) proves that for any fixed $0<q<1$, the signal fraction times $n^3$ tends to a strictly positive constant. Its sum is finite, so this event cannot meet the divergent-fraction criterion in the Gaussian example.
* A spatial heat trial in a spectrum $m+x$ with x gamma distributed with shape 5/2 exactly matches the predictor when its multiplier is $e^{-sx}$. Adding an independent exponential internal energy y makes the matched spatial trial fall from 0.657 at age 1 to 0.000028 at 10000 even for m=0.2. The true loss stays above 0.329. [DetectorDiffuse](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_diffuse.lean) checks the Laplace factors and the matched quotient in the script. With the internal exponential energy and nonnegative mass, the quotient is at most $3/(1+s)$ at every age $s\ge 0$, whereas the true loss is at least $1-e^{-2m}$. Without the internal energy the quotient equals the loss.

## Candidate to keep for the Wilson trial

Take two three-momenta p,k, $E=\sqrt{m^2+p^2}+\sqrt{m^2+k^2}$ and spectral weight proportional to $|p+k|^2 e^{-p^2-k^2}d^3p\,d^3k$. This is a soluble model of a spatial difference coupling to a pair. Evaluate test 8 with $H=e^{-E}$ and f proportional to $e^{-s(E-2m)}$. Try
$$
 v=\exp[-s(a|p+k|^2+b|p-k|^2)] .
$$
At m=1/4 and s=100, (1,0) gives about 0.00050, (1,1) gives 0.64407 against actual loss 0.64686, and (0.5,1.5) gives 0.46431. The maximum absolute change across these and the other columns from 80 to 120 quadrature nodes per coordinate is under 0.000020. This is a numerical stability check.

[DetectorAngles.reduce](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_angles.lean) checks the first reduction for equal coefficients. The trial separates into a product of radial Gaussians. Integrating the relative cosine from $-1$ to $1$ turns the weighted angular factor into $2(p^4 k^2+p^2 k^4)$ for radial magnitudes $p,k$. This covers the denominator, cross term and squared trial by taking powers zero, one and two. [DetectorRadial.factor](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_radial.lean) integrates both radii and gives four times the product of the fourth and second moments for a common one-particle profile.

There is an analytic explanation. For fixed m positive, set $a=b=1/(4m)$. Rescale both momenta by $1/\sqrt{s}$. The trial and predictor converge in the rescaled integrals to the same Gaussian. For $s\ge1$, the single-particle scaled energy excess is
$$
 \frac{|p|^2}{\sqrt{m^2+|p|^2/s}+m}\ge \sqrt{m^2+|p|^2}-m,
$$
so exponential tails dominate every needed polynomial moment. The trial quotient tends to the entire loss $1-e^{-4m}$. At zero mass, scaling momenta by $1/s$ gives loss asymptotic to $8/s$ by homogeneity of the weighted six-dimensional integral. Even allowing $a=b=s/8$ recovers only a vanishing amount. At s=100 it gives 0.06298 out of 0.07650. Assuming a positive m here would insert the desired physics.

[DetectorMassive](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_massive.lean) proves convergence of the rescaled radial moments, including the pure trial and pure predictor endpoints. [DetectorMassless](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_massless.lean) also controls the first difference of moments, needed because the leading terms cancel in the loss. [DetectorPair](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_pair.lean) combines them into the two limits above. [DetectorLightTrial.vanishes](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_light_trial.lean) proves that the absolute gain goes to zero for any eventually nonnegative common coefficient, including $s/8$. This leaves the relative gain undetermined.

[DetectorCartesian.conversion](../../../ym/lean/ym_mass_gap/quantum_rigidity/detector_cartesian.lean) checks the normalization for equal coefficients. Reversing the second three-momentum cancels the cross term. For a common radial profile, the integral over the two Cartesian momenta is $A^2/2$ times the radial and relative cosine integral, where $A$ is three times the volume of the three-dimensional unit ball. The positive factor cancels from both ratios. The proof integrates to infinity. The numerical cutoff, quadrature errors and general unequal-coefficient change of variables remain separate checks.

**Concrete next Wilson test.** Use two separately gauge-invariant spatial loop observables centered on the same slice. Form centered products at independent locations, apply the detector's spatial difference to the common translation, and smear both the midpoint and the relative separation on widths proportional to the square root of the age in physical units. Subtract the time-reflected copy to make a [slab trial](stress-innovation.md). Compare its squared stress pairing divided by its ordinary variance and B_n with a midpoint-only control. Scan several widths without using a putative mass. The missing result is a nonvanishing uniform fraction at arbitrarily late times, or the divergent weighted mass estimate above for pin cuts. The two-particle calculation gives a reason to include the relative coordinate. It supplies no Wilson overlap estimate.

## Replay from the repository root

```sh
OPENBLAS_NUM_THREADS=1 uv run python -B ym/experiments/detector_coupling.py
lake env lean -DwarningAsError=true ym/lean/ym_mass_gap/quantum_rigidity/detector_coupling.lean
./verify.sh detector-pins
./verify.sh ym-wilson-order
./verify.sh ym-wilson-drops
./verify.sh ym-wilson-measurable
./verify.sh ym-wilson-events
./verify.sh ym-wilson-contraction
./verify.sh ym-wilson-event-drops
./verify.sh ym-signal-mass
./verify.sh detector-stationary
./verify.sh detector-tail
./verify.sh ym-detector-diffuse
./verify.sh ym-detector-gaussian
./verify.sh ym-detector-noise
./verify.sh ym-detector-cubic
./verify.sh ym-detector-gaussian-test
./verify.sh ym-detector-angles
./verify.sh ym-detector-radial
./verify.sh ym-detector-cartesian
./verify.sh ym-detector-massive
./verify.sh ym-detector-massless
./verify.sh ym-detector-pair
./verify.sh ym-detector-light-trial
CHECK_SHIFT=stress bash checks/openai_continuum.sh
```

The Python screen uses NumPy and SciPy. The last command rebuilds the upstream comparison workspace. For this run both additions were compiled with warnings as errors against an existing ShiftStress build, with its source checked against the repository. The printed dependencies of the edge implication are propext, Classical.choice and Quot.sound.
