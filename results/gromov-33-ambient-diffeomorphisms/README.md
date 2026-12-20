# 15. G33, ambient diffeomorphisms

Source — [G33, ambient diffeomorphisms](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=36)

## Target from the shortlist

**Direct local answer.** For a compact regular embedded source in Euclidean space, all sufficiently small smooth metric changes are realized by ambient diffeomorphisms. Use [openness](../de-leo-smooth-openness/lean/gromov/joint.lean), stability of embeddings and isotopy extension. Restricted pseudogroups remain separate.

## Statement check

[Gromov, question 33, p. 36](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=36)
asks when an ambient diffeomorphism realizes a prescribed induced form.
We take the full smooth diffeomorphism group of Euclidean space and
a compact embedded member of a family with the project's Whitney
local metric openness. The desired diffeomorphism must have smooth
inverse and be the identity outside a compact set. The requested
metric is compared in all source charts. No isotopy extension theorem
is assumed. A search for public Lean proofs of smooth ambient isotopy
extension and of this metric statement found no matching theorem.

## Result

[Proof](lean/ambient_diffeomorphisms/proof.lean) and [expanded audit](lean/ambient_diffeomorphisms/audit.lean) give the compact
embedded case. For any compact smooth embedded immersion X, every
sufficiently C¹-close smooth map Y equals F ∘ X for an ambient
diffeomorphism F with compactly supported displacement. The proof
constructs [local chart inverses](lean/ambient_diffeomorphisms/patch.lean) by projecting onto a
complement and applying the inverse function theorem. A finite smooth
partition on the ambient space extends Y−X. The [first-jet estimates](lean/ambient_diffeomorphisms/estimate.lean)
and a [single Whitney window](lean/ambient_diffeomorphisms/window.lean) bound its derivative by 1/2.
[Global inversion](lean/ambient_diffeomorphisms/inverse.lean) then yields F and a smooth inverse.

Applying this extension to the project's joint theorem gives the local
metric statement for embedded members of one strong Whitney open dense
family whenever q > n(n+1)/2. No assertion that every member is embedded
is needed. No restricted pseudogroup is treated.
