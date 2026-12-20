# 20. G42, curved metric conjecture

Source — [G42, curved metric conjecture](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42)

## Target from the shortlist

**Near extension.** Replace compactness of the analytic target by cocompactness under analytic isometries. Transport finitely many local tests along the action and check the atlas and order bounds. [Compact theorem](../../docs/geometry/curved/analytic.md). The arbitrary smooth case is below.

## Statement check

[Gromov's first item 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42)
asks for generic infinitesimal invertibility when $q>n(n+1)/2$.
The target here is the locally analytic metric case with cocompact
analytic isometries. A public Lean search, including the OpenAI
catalogue, found the compact-target theorem in this repository and no
matching cocompact result.

We use a compact set meeting each isometry orbit. Isometries satisfy
the pullback metric identity in ordinary coordinates. No freeness,
properness, or discreteness of the action is needed.

## Lean result

[arbitrary_atlas](lean/analytic_targets/arbitrary.lean) proves the stated extension. Let
$M^n,N^q$ be nonempty Hausdorff second countable smooth manifolds,
$n>0$ and $q>n(n+1)/2$. The smooth pseudo-Riemannian metric $h$ may have
any signature. Each target point needs one supplied chart in which the
metric matrix is analytic at that point. Neither manifold needs to be compact.

There is one strong Whitney open dense set of smooth maps with a right
inverse to the linearized metric pullback. Two finite jet orders work
throughout this set. The inverse uses smooth rules on open jet domains
in the original charts, for every smooth symmetric tensor variation.
`arbitrary_openness` also gives local openness and short parametric lifts
via the existing nonlinear theorem. The stronger `smooth_action` and
`smooth_openness` only require smooth isometries. The case of general
smooth metrics without the local analyticity assumption remains outside
this result.

## Proof

1. Apply [patch_at](../gromov-42-curved-targets/lean/gromov/curved/analytic/patch.lean)
   and take a finite subcover of the compact set meeting the orbits.
   For an isometry $f$ carrying a point into a patch $W$ with chart $d$,
   use $d∘f$ on the translated patch $f^{-1}(W)$. The coordinate metric
   matrix is unchanged. For each compact subset $L$ of that patch,
   $f(L)$ is compact and its image under $d$ is exactly the required
   coordinate set. The original solver therefore works at the same order.
   [uniform.lean](lean/analytic_targets/uniform.lean) bounds every translated order by the finite
   maximum. [of_bounded](../gromov-42-curved-targets/lean/gromov/curved/analytic/manifold.lean)
   raises the orders to a common one.
2. A chart in this formalization must belong to the supplied atlas.
   [transport.lean](lean/analytic_targets/transport.lean) verifies closure for a maximal analytic
   atlas. For an arbitrary atlas, [enlarge.lean](lean/analytic_targets/enlarge.lean) adjoins
   all translated charts and retains the original chart at each point.
   [align.lean](lean/analytic_targets/align.lean) and [metric.lean](lean/analytic_targets/metric.lean) compare choices
   of representatives through an original chart, using the cocycle and
   surjectivity of chart derivatives to obtain a consistent metric.
3. [window.lean](lean/analytic_targets/window.lean) and [generic.lean](lean/analytic_targets/generic.lean) transfer
   Whitney openness and density back to the original atlas. Continuity
   of the jet coordinate change gives one tolerance for the finitely
   many tests active near each point. A locally finite refinement assembles
   these tolerances. [restrict.lean](lean/analytic_targets/restrict.lean) returns the inverse in
   the original chart labels using equality of the metric germs.

## Verification

The [audit](lean/analytic_targets/audit.lean) expands the hypotheses, finite-order rules and
first variation identity. All four theorems use only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
lake build +analytic_targets.arbitrary
lake env lean --root=results/gromov-42-cocompact-analytic-targets/lean -DwarningAsError=true results/gromov-42-cocompact-analytic-targets/lean/analytic_targets/audit.lean
```
