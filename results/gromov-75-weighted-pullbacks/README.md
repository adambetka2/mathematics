# 19. G75, weighted pullbacks

Source — [G75, weighted pullbacks](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=68)

## Target from the shortlist

**Direct lower bound.** For variable scalar weights, $\sum_i(q_i+1)\ge s$ is necessary for arbitrary metrics by the same count. Use [the existing upper bounds](../gromov-local-embeddings/README.md) for comparison. The conformally flat positive-summand question is stronger.

## Statement check

[Gromov p. 68, question 75](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=68)
uses squared smooth weights. Allow arbitrary signed weight functions,
which enlarges the attainable set. Flatten the q_i Euclidean coordinates
into d = sum q_i columns, each assigned its group's weight. There are a
weight functions. Unweighted columns are allowed too. The statement
tests nonempty interior of the image in a sufficiently large rectangular
jet box. It also makes sense for the mixed problem #18. No matching
public Lean result was located for G75 in the project or by web search.

## Result

[Formal obstruction](lean/weighted_pullbacks/proof.lean), [smooth prolongation](lean/weighted_pullbacks/smooth.lean),
[sufficiency & positive-summand constructions](lean/weighted_pullbacks/sufficiency.lean), and
[grouped audit](lean/weighted_pullbacks/audit.lean) give the sharp necessary lower bound together with explicit sufficiency and positive-summand realizations:

1. **Necessary lower bound (`gromov75`, `smooth_bound`, `square_bound`, `grouped`):** A nonempty open set of metric `k`-jets requires `∑ (q_i + 1) ≥ s = n(n+1)/2` (for both signed smooth weights and squared smooth weights `W_i^2`). Below this threshold the missing formal jets are dense.
2. **Formal jet surjectivity at `a + d = 2s` (`gromov75_observe_surjective`):** With `a = d = s` rank-1 weighted summands (`c r = some r`, total count `∑ (q_i + 1) = 2s`, twice the lower bound `s`), the formal jet observation map `observe c n k` is surjective onto `Data n k` (and has nonempty interior) for every `n, k`.
3. **Smooth signed-weight surjectivity at `a + d = 2s` (`gromov75_smooth_actual_surjective`):** On every open chart `O ⊂ ℝ^n` and every `p, x : O`, with `a = d = s` rank-1 summands (`∑ (q_i + 1) = 2s`), `actual c p x k` is surjective onto `Data n k` (constructed explicitly via smooth Taylor polynomials and linear potentials).
4. **Smooth squared-weight nonempty interior at `a + d = 2s` (`gromov75_squared_jet_nonempty_interior`):** On every open chart `O ⊂ ℝ^n` and every `p, x : O`, `k : ℕ`, with `a = d = s` rank-1 summands (`∑ (q_i + 1) = 2s`), the squared-weight smooth jet map `u ↦ actual c p x k (fun i y => u.1 i y ^ 2) u.2` has **nonempty interior** in `Data n k` (using a smooth radial bump + `Real.sqrt` to realize all jets in the open positive simplicial cone). Whether nonempty interior holds in the intermediate range `s ≤ ∑ (q_i + 1) < 2s` for general metrics remains open.
5. **Global positive simplicial cone (`gromov75_positive_cone_squared_weights`):** On every open chart `O ⊂ ℝ^n`, with `s` fixed linear potentials `Z_r` (`a = d = s`), every smooth symmetric 2-tensor `g` in the nonempty open positive simplicial cone `∀ t y, 0 < invBasis (fun u => g u y) t` is realized globally on `O` as `∑_{r < s} U_r(y)^2 (dZ_r)^2` with strictly positive smooth `U_r > 0`.
6. **Single positive conformally flat summand (`gromov75_conformally_flat_realization`):** Every conformally flat metric `exp(2 φ(y)) ∑ dx_i²` is realized globally by a single positive conformally flat summand (`a = 1, d = n`, total `a + d = n + 1 < s` for all `n ≥ 3`).
