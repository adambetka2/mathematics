# 23. G53, higher-degree local realization

Source — [G53, higher-degree local realization](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=48)

## Target from the shortlist

**Direct special case.** Odd diagonal forms allow exact local realization with an injective differential, including tensors vanishing to arbitrary order. Append cancelling coordinate pairs if needed. General curved tensors still require a new argument.

## Already public

[universal_odd](../gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/universal.lean)
gives a single smooth H with a linear left projection B. Its SectionAt
property only needs differentiability and symmetry at the point, even when
the field vanishes. [projection_derivative](../gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/lift.lean#L49)
says the same B is a left inverse on tangent vectors. These two public
results supply the requested odd diagonal local case. Both were already
listed in the [public audit](../gromov-higher-order-pde/lean/higher_order_pde/waring/exact_result/audit.lean)
on origin/main. No new proof claimed.
