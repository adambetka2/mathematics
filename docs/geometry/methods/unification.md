# One experiment on both sides of the threshold

[Lean imports](../../../methods/lean/gromov/unification.lean) · [Audit](../../../methods/lean/gromov/unification/audit.lean) · [Rigidity](../../../results/gromov-76-cartan-rigidity/README.md) · [Short lifting](../micro/lifting.md) · [Curved metrics](../curved/conormal.md)

Take a connected source, mark two distinct points, and freeze the map on a neighborhood of the first. Can you move the second without changing any intrinsic distances?

[Theorem `dichotomy`](../../../methods/lean/gromov/unification/threshold.lean) answers this in the Euclidean metric equation. Let $s=n(n+1)/2$, assume $n,q>0$, $q\ne s$, and suppose the nontrivial connected smooth source has at least one immersion into $\mathbb R^q$. Typical means a Whitney-open dense family relative to smooth immersions. All statements compare the same parametrized first fundamental form.

| Typical behavior | Exact range under these hypotheses |
| --- | --- |
| Agreement on any nonempty open patch forces agreement everywhere with any smooth realization of the metric. | $q<s$ |
| Inside any prescribed open neighborhood of any point one can realize any given translation velocity there by an actual short isometric deformation, fixed outside a compact subset of that neighborhood. | $q>s$ |

The second assertion prescribes $Y_t=X+tv$ on a smaller open neighborhood for all sufficiently small $t\ge0$. Every spatial derivative varies jointly continuously. Time differentiability elsewhere is unnecessary. For four source dimensions the test fixes the whole map at $q=4,\ldots,9$ and permits local motion at $q\ge11$. It gives no answer at $q=10$.

[The dimension law and multiplicity theorem](../../../results/gromov-77-multiplicity/README.md) extend the experiment. The same inverse counts the derivatives of localized bendings, and the same lift moves any finite number of marked patches independently while preserving the metric. Squared chords distinguish the resulting maps up to all ambient rigid motions.

## How the results meet

* [Span](../../../methods/lean/gromov/unification/span.lean) proves that a certified immersion spans the target affinely in every neighborhood. A local affine relation would annihilate an invertible frame of positive derivatives. Therefore any two affine motions agreeing on an open overlap coincide. [Continuation](../../../methods/lean/gromov/unification/continuation.lean) propagates the local motion in [item 76](../../../results/gromov-76-cartan-rigidity/lean/gromov/rigidity/manifold.lean) over the whole connected open comparison domain. This needs no simple connectivity.
* A translation changes no first derivatives. [Motion](../../../methods/lean/gromov/unification/motion.lean) feeds that local path to [the lifting theorem for item 77](../../../results/gromov-77-microflexibility/lean/gromov/lifting/conclusion.lean) and keeps the exterior fixed. [Threshold](../../../methods/lean/gromov/unification/threshold.lean) uses the complement of the first point as the prescribed neighborhood to show that motion contradicts agreement on a fixed patch. Two relatively open dense families must intersect if any immersion exists. This yields both converses.
* [Ambient](../../../methods/lean/gromov/unification/ambient.lean) proves that the universal curved assertion `Case42 n q` itself implies $q>s$. Specializing to the identity metric on $\mathbb R^q$ gives an actual Euclidean differential inverse. The argument for the [necessary bound](../../../results/gromov-77-microflexibility/lean/gromov/flat.lean) then applies. In particular at equality **the universal finite differential inversion assertion fails**, although the nonlinear experiment is unresolved there.

For general smooth target metrics, [`sharp42_reorder`](../../../methods/lean/gromov/unification/ambient.lean) gives the equivalence `Case42 n q ↔ slots n < q` in all dimensions except the [remaining range](../curved/reorder.md). [Item 42](../../../results/gromov-42-curved-targets/lean/gromov/curved/statement.lean) is exactly the missing sufficiency implication for that range in this formulation. The Euclidean experiment uses translations, so these results do not give compactly supported nonlinear deformations for every curved metric.

[sharp_background](../../../methods/lean/gromov/unification/background.lean) gives an equivalence with the same strict inequality in **all** dimensions for a [restricted class of metrics](../curved/background.md). Its proof uses the identity metric for necessity. [remaining42](../../../methods/lean/gromov/unification/background.lean) isolates precisely the conjunction of the dimension and metric restrictions still open here.

## What this says about the gravity hypothesis

If the observed metric is an induced metric, the experiment asks whether knowing it and one fixed patch determines the embedding. The answer changes with the number of ambient coordinates in this Euclidean model. A positive definite Euclidean pullback cannot be a Lorentzian spacetime metric. The curved inverse does allow indefinite target signature, but applies to generic maps, without imposing a particular spacetime, evolution equation or measurement law. It provides no gravitational coupling or gravity-specific observational prediction.
