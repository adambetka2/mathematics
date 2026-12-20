# 11. G25, topology of formal solutions

Source — [G25, topology of formal solutions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34)

## Target from the shortlist

**Direct stable result.** Apply E to whole section spaces with $S_p+n$ extra trivial slots. No fixed-width classification is implied.

## Statement check

[Gromov p. 34, questions 25–26](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=34)
asks about the topology of continuous formal solutions. The stable claim in
note E concerns an odd diagonal form with a fixed base map. Use the
compact-open topology on covectors over the disjoint union of source
charts with linear compatibility on overlaps. The base is locally compact.
The auxiliary solution is supplied, as in the two-representation formula.
Its existence at width S_p+n belongs to #10. Regular means surjectivity of
the differential of the tensor map, without asserting hyperregularity.
A public Lean search found the sphere eversion h-principle for open ample
relations but no match for this equality-constrained stabilization.

## Result

[contract](lean/section_topology/proof.lean) and [audit](lean/section_topology/audit.lean) prove the padded inclusion
is nullhomotopic for every positive degree and any supplied auxiliary
solution, in the ordinary and regular loci. This works at any auxiliary
width, including S_p+n. It does not construct an auxiliary section or
classify the unpadded spaces.
