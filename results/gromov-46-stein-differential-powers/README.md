# 4. G46, Stein sources

Source — [G46, Stein sources](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=43)

## Target from the shortlist

**Direct special case.** Every holomorphic symmetric tensor on a finite-dimensional Stein manifold is induced from a finite diagonal target. Use a proper holomorphic embedding and Cartan B, then A.

## Statement check

Gromov §3.7, question 46 asks a broader question about inducing structures.
Here the target tensor is the sum of pure coordinate powers, with p ≥ 2
as in question 45. Degree one would force exactness. We evaluate a
multilinear field on repeated vectors, which sees precisely its symmetric
part in characteristic zero. Holomorphicity is tested on all local
holomorphic parametrizations, including coordinate charts. A map specified
near a point can be assigned arbitrary values elsewhere.

We use the neighborhood retract presentation. Every finite-dimensional
Stein manifold admits a closed holomorphic embedding into finite complex
affine space and hence a holomorphic neighborhood retraction by
[Docquier–Grauert](https://www.math.ens.psl.eu/~benoist/refs/Siu.pdf#page=12).
These classical facts are external. The Lean input retains only the two
maps and their regularity near the image, dropping even closedness. It does
not assume any global expansion of the tensor. Searches for a public Lean
proof under Gromov 46, Stein manifolds and holomorphic differential
powers turned up no match.

## Checked result

[The proof](lean/stein_sources/proof.lean) differentiates r ∘ e = id and expands each vector
in the ambient coordinate basis. The resulting coefficients are those of
the pullback by r evaluated along e, hence holomorphic by the test above.
[Polarization and the product rule](lean/stein_sources/algebra.lean) remove the coefficients.
Taking complex p-th roots absorbs all remaining constants, even for even p.
The resulting list is finite and independent of the base point.

The [audit](lean/stein_sources/audit.lean) unfolds the input and conclusion. The affine case
needs no retraction data. Both declarations use only standard Lean axioms.
