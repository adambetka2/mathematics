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

[Formal obstruction](lean/weighted_pullbacks/proof.lean), [smooth prolongation](lean/weighted_pullbacks/smooth.lean) and
[grouped audit](lean/weighted_pullbacks/audit.lean) prove that a nonempty open set of metric jets
requires sum(q_i + 1) ≥ n(n+1)/2. Below this threshold the missing formal
jets are dense. The smooth version handles arbitrary scalar weights and
the squares in the source. It gives no sufficiency or classification of
positive conformally flat summands.
