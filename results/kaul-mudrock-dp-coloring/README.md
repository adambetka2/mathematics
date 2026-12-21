# A proposed counterexample to eventual polynomiality in DP coloring

[Kaul and Mudrock, Question 7](https://arxiv.org/abs/1904.07697) asks whether every finite graph has a DP color function eventually given by one polynomial. [Kaul, Mudrock, Sharma and Ullyot](https://arxiv.org/abs/2608.02335) prove this for bipartite graphs. Our example has triangles.

**Result and verification boundary.** Lean proves non-polynomiality for the explicit Whitney expansion, gauge normalization, the general counting formula starting with proper color assignments, the full finite low-rank identity [LowTable](lean/dpcoloring/low_table.lean) directly inside the Lean 4 kernel (`low_table_data.lean` + `low_table.lean`, using only standard Lean axioms and zero `native_decide`), and completion invariance for arbitrary partial DP-covers (`RawPartial`, `rawPartial_isLeast_iff`). The unconditional theorems [raw_not_eventually_polynomial_unconditional](lean/dpcoloring/low_table.lean) and [raw_partial_not_eventually_polynomial_unconditional](lean/dpcoloring/low_table.lean) therefore disprove Kaul–Mudrock Question 7 directly on raw full and partial DP color assignments without any Python trust boundary. [compile_cube.py](compile_cube.py) remains available only as an optional generator/independent cross-check.

Run `./verify.sh dp-coloring` from the repository root. This builds the modules, audits [17 roots](lean/dpcoloring/audit.lean) (including `DP.Cube.lowTable`, `DP.Cube.raw_not_eventually_polynomial_unconditional`, `DP.Cube.rawPartial_isLeast_iff`, and `DP.Cube.raw_partial_not_eventually_polynomial_unconditional`), and replays the exported proof with the repository's paranoid kernel checks. Use `uv run python -B results/kaul-mudrock-dp-coloring/compile_cube.py --write` only to regenerate the edge and word lists.

## The graph and the obstruction

Start from the binary four-cube, retaining its original edges. Add a center joined to all four corners of each square face. Identify antipodes, including opposite face centers. This gives eight corner classes and twelve face centers. [The exact edges](lean/dpcoloring/expansion.lean) have a third coordinate encoding the spanning tree frame. In [Raw](lean/dpcoloring/frames.lean) each edge gets an independent arbitrary permutation regardless of the tag. A proper assignment avoids all these edge matchings. Partial matchings ([RawPartial](lean/dpcoloring/low_table.lean)) can be completed to full permutations and completion can only reduce the count, formalized in `rawPartial_isLeast_iff` and `raw_partial_not_eventually_polynomial_unconditional`.

After labels are transported along 19 tree edges, each triangle tests one permutation identity. When they all hold, the remaining transport consists of one common involution on a specified set of twisted edges and identity elsewhere. [DPParity](lean/dpcoloring/parity.lean) propagates the actual 48 equations. See also the [covering-space proof](../../docs/results/dp/README.md).

The propagation works color by color. Let D count failures over triangles and colors with multiplicity. For a color x write y for the result of traversing edge 3. If all triangle tests hold at both x and y, every active letter preserves or exchanges the pair as specified by its twist bit. At most 2D colors fail this test. Let F count fixed points of the edge-3 permutation. If D=F=0 the involution partitions all q colors into pairs, so q is even. For every even q, reversal of the color order on twisted edges gives D=F=0.

For a connected edge set, a root color determines its entire component. It must be fixed by all the component loops. When all words have even twist this factor differs from q by at most 2D. Otherwise it differs from F by at most 2D. The [loop proof](lean/dpcoloring/loops.lean) handles inverses and arbitrary products. The [product estimate](lean/dpcoloring/products.lean) controls simultaneous components.

For our fixed expansion let s=84 count twisted squares and let t be the number of remaining signed terms after forest and triangle aggregation. [DPMinimum](lean/dpcoloring/minimum.lean) constructs a polynomial B and proves, for q ≥ 1+2s+34t,

$$Z(p)\ge B(q)+Dq^{16}+Fq^{15}.$$

At D=F=0 equality holds. The minimum agrees with B on every sufficiently large even integer and strictly exceeds it on every sufficiently large odd integer. Two polynomials agreeing on an infinite set coincide. This proves [cube_not_eventually_polynomial](lean/dpcoloring/expansion.lean) without fitting a polynomial or assuming the optimizing cover is flat.

## The finite identity

[DPForest](lean/dpcoloring/forest.lean) proves that constraining all edges in a subset is equivalent to choosing a jointly fixed color independently at every root. [DPCount](lean/dpcoloring/count.lean) proves inclusion–exclusion and splits off the terms of rank at least four. Here rank is 20 minus the number of components with isolates retained. The whole high-rank sum is identical on both sides by construction. No enumeration of 2⁶⁴ subsets is executed.

These are the remaining rows of the identity. Write w for a joint fixed-set count on the indicated component.

| Rank | Selected edges | Number | Signed contribution per subset |
|---:|---|---:|---|
| 0 | Empty | 1 | q²⁰ |
| 1 | Single edge | 64 | −q¹⁹ |
| 2 | Two edges | 2,016 | q¹⁸ |
| 2 | Triangle | 48 | −w q¹⁷ |
| 3 | Three-edge forest | 41,616 | −q¹⁷ |
| 3 | Triangle and one extra edge | 2,928 | +w q¹⁶ |
| 3 | Square | 192 | +w q¹⁶ |
| 3 | Two triangles sharing an edge | 96 | −w q¹⁶ |

There are no four-cliques. Rank at most three permits at most four vertices in a connected component. A cyclic component is therefore a triangle, triangle with pendant edge, square or diamond. A triangle can also be accompanied by one disjoint edge. A selected square counts even if its ambient vertices have a chord that was not selected. A diamond needs both loops based at the same vertex. The triangle terms sum to −48q¹⁸+Dq¹⁷. The 61 choices of an extra edge per triangle yield 61 copies of its fixed-point test. These identities explain every coefficient of [low and assemble](lean/dpcoloring/cube.lean).

The Lean kernel proof in [low_table_data.lean](lean/dpcoloring/low_table_data.lean) and [low_table.lean](lean/dpcoloring/low_table.lean) avoids enumerating all 46,961 subsets by proving a degree-1 leaf removal lemma for all forest and triangle-plus-edge subsets, classifying all rank-≤3 subsets via component cardinalities and `no_K4` into the nine pairwise-disjoint families above, proving explicit bijections for the 48 triangles, 192 squares, and 96 diamonds, and discharging `DP.Cube.lowTable : LowTable` using only `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`). The external Python script independently cross-checks all 46,961 subsets through rank three, but is no longer part of the trust base.

## Scope of the gauge argument

The cube proof uses gauge frames, holonomy and control of defects. Its flat group is cyclic of order two. Thus it does not demonstrate a need for noncommuting transformations. The [quaternion example](../../docs/results/dp/README.md#3-a-graph-encoding-noncommuting-transport) forces noncommutation in eventual optimizers; that 248-vertex $Q_8$ construction is formalized unconditionally in Lean 4 in [results/dong-yang-dp-undecidability](../dong-yang-dp-undecidability/) (`q8_counterexample.lean`, proving exact least eventual quasiperiod 8 and forced noncommutation in every eventual minimizer). See also [what GTG detects in Yang–Mills](../../docs/ym/rigidity/gtg-scope.md).
