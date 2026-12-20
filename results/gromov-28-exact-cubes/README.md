# 8. G28, exact cubes

Source — [G28, exact cubes](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=35)

## Target from the shortlist

**Near, exact one-forms.** Target $5(S_3+n)$ for smooth compact sources and $6(S_3+n)$ for general smooth sources. This specializes 7 and does not settle the low-regularity optimum.

## Statement check

[Gromov question 28](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=35)
asks for a minimum for symmetric cubic tensors using exact one-forms.
This target asks for smooth upper bounds, including on noncompact sources.
The same model of smooth manifolds as in [#7](../gromov-13-differential-waring/README.md)
is used. Searches for a public Lean proof of these manifold bounds found
no match. The general minimum and the low regularity question are separate.

## Result

[Proof](lean/exact_cubes/proof.lean) and [expanded audit](lean/exact_cubes/audit.lean) specialize
[#7](../gromov-13-differential-waring/lean/differential_waring/proof.lean) to degree three. The smooth
potentials are globally defined, so the one-forms are exact. The
number of potentials is 5 times the sum of the cubic fibre dimension
and the manifold dimension in the compact case, and 6 times that sum
in general. The two theorems use only standard Lean axioms.
