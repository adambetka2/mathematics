# 17. G74, minimum target dimension

Source — [G74, minimum target dimension](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67)

## Target from the shortlist

**Direct lower bound for full-dimensional data classes.** Count $k$-jets of the two tensors against $(k+2)$-jets of maps. This forces $q\ge s+S_4$ for universal realization of an open jet class. [Differential inversion](../gromov-higher-order-pde/README.md) needs strict inequality. Equality for existence is undecided.

## Statement check

Gromov p. 67 asks for minimum dimension as a function of regularity.
Here the target is the shortlist's necessary bound for full-dimensional
jet data at order two. We use the project's Ψ₂ convention in
[higher_isometric.lean](../gromov-higher-order-pde/lean/higher_order_pde/defs/higher_isometric.lean),
including all three pairings and their factor 1/3. Raw derivatives use
the project's iterated Leibniz product. Symmetric entries are indexed by
multisets, once each. Instead of total degree the proof uses rectangular
jets with each coordinate order below k, contained in total order n(k−1).
A single such box suffices. Input derivatives have each order below k+2.
A search for G74 higher isometric minimum dimension Lean and a project
scan found the distinct differential inversion result, no matching
formal open-jet image obstruction. No claim is made for sparse data,
low regularity, equality or worldwide novelty.

## Result

[Formal obstruction](lean/jet_dimension/proof.lean), [local smooth prolongation](lean/jet_dimension/smooth.lean),
[sufficiency & exact dim-1 equality](lean/jet_dimension/sufficiency.lean), and [audit](lean/jet_dimension/audit.lean) establish:

1. **Necessary lower bound (`gromov74`, `smooth_bound`):** When `q < qThreshold n = s_{n,2} + s_{n,4}` and `k > 2n(q+1)`, the missing formal and smooth `k`-jets are dense (`interior (Set.range (actual p x k))` is empty), including the explicit check `n = 2, q = 7, k = 33`.
2. **Universal smooth & formal jet openness above threshold (`gromov74_smooth_nonempty_interior_above_threshold`, `gromov74_observe_nonempty_interior_above_threshold`):** Direct converse to `smooth_bound` and `gromov74` for EVERY `n : ℕ`, EVERY `q > qThreshold n`, EVERY open chart `O`, EVERY `p, x : O`, and EVERY jet order `k : ℕ`: both `actual p x k` and `observe k` have **nonempty interior** in `Data n k` (bridging `HigherOrderPDE.HigherIsometric.higher_isometric_sharp_openness` via compactly supported bumped Taylor perturbations).
3. **Resolution of the undecided equality case at `n = 1` (`gromov74_dim1_global_polar`, `gromov74_dim1_equality_jet_open`, `gromov74_dim1_equality_observe_open`, `gromov74_iff_dim1`):**
   At `n = 1, q = 2 = qThreshold 1` (strictly below the differential-inversion threshold `q > 2`), every smooth pair `(G, K)` on `ℝ` with `G > 0` and `(G')² < 4 G K` is realized globally by a smooth planar curve `(f, g)` via polar hodograph integration. Consequently, both `actual p x k` and `observe k` have **nonempty interior** in `Data 1 k` for EVERY `k`, giving the exact characterization:
   `(∀ k > 2(q+1), (interior (Set.range (actual p x k))).Nonempty) ↔ qThreshold 1 ≤ q`.
4. **Decoupled `n`-dimensional curve-product realization (`gromov74_product_curves`):** Realizes arbitrary diagonal product data `(∑ G_i(x_i) dx_i², ∑ K_i(x_i) dx_i⁴)` with `G_i > 0` and `(G_i')² < 4 G_i K_i` globally in target dimension `2n`.
