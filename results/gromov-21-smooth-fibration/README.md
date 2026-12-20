# 29. G21, smooth fibration

Source — [G21, smooth fibration](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16)

## Target from the shortlist

**Hard.** Upgrade short lifts to full parametric continuation on the free locus at the conjectured dimension.

## Statement check

[Gromov, Conjecture 21, page 16](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=16)
asks for Serre lifting at q ≥ n(n+1)/2 + n + 1. The preceding theorem
uses a higher dimension. I found no matching public Lean proof by
the conjecture number or the free immersion lifting property.

Here we isolate the compact circle and Euclidean target. Use periodic
coordinates with period one, write a metric as its positive speed squared,
and test continuity in parameters jointly with each spatial derivative.
Two independent velocity and acceleration coordinates witness freeness
via a nonzero minor. We seek a continuous transport for arbitrary families
of initial free curves and destination metrics, stationary wherever the
two speeds agree. Pullback to parameter space times an interval gives
homotopy lifting. This leaves higher dimensions and curved targets open.

## Partial result

[circle](lean/fibration/proof.lean) proves the stated transport for arbitrary
topological parameter spaces. Normalize both arclength primitives to
increase by one per period. Compose the inverse old primitive with
the new one and multiply the original curve by the ratio of lengths.
The determinant witnessing freeness picks up two powers of the scale
and three powers of the change of parameter's derivative. The chain
rule cancels the second derivative term. Continuity of the inverse
follows by bracketing between fixed arguments. The derivative formula
then gives joint continuity to every order by induction.
