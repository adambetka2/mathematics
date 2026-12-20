# 31. De Leo, partial immersions to partially free maps

Source — [De Leo, partial immersions to partially free maps](https://arxiv.org/abs/1010.5362)

## Target from the shortlist

**Paper. Strong fit.** Formalize composition with a free map using first and second derivatives along the distribution.

## Statement check

De Leo, [Theorem 2 and definitions on pp. 2–3](https://arxiv.org/pdf/1010.5362).
This is a paper theorem. A search for a public Lean version and a scan of
the repository found no match. The printed definition requires C² for
freeness, so both maps are taken C² locally. Work pointwise in an arbitrary
source chart and local frame. Sym2 indexes unordered pairs with repetition.
Full rank of first and second rows is equivalently injectivity of the
differential and independence of second rows modulo its range. The
conclusion uses the full row family directly, including frame derivatives.

## Result

[composition_rows](lean/partial_freeness/proof.lean) proves the composition assertion for all
intermediate dimensions, starting from the combined row condition for
every constant basis. Extending the independent image frame to a basis
handles noncritical dimensions. Projection kills the entire first-order
correction, including derivatives of the vector fields. The [audit](lean/partial_freeness/audit.lean)
checks the row formulation and standard axioms. The critical-dimension
existence corollary would additionally require an explicit free map.
