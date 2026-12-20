import gromov.local_decomp.spacetime_germ

/-!
Audit file for `Gromov.LocalDecomp.SpacetimeGerm`: prints the exact elaborated types and axiom
dependencies (`#print axioms`) of every public root theorem.
Must compile cleanly with `-DwarningAsError=true` and report ONLY subsets of
`[propext, Classical.choice, Quot.sound]`.
-/

#check @Gromov.LocalDecomp.SpacetimeGerm.spacetimeFlatGerm
#check @Gromov.LocalDecomp.SpacetimeGerm.spacetimeLocalEmbed
#check @Gromov.LocalDecomp.SpacetimeGerm.explicitSpacetimeGerm
#check @Gromov.LocalDecomp.SpacetimeGerm.spacetimeMap_machine
#check @Gromov.LocalDecomp.SpacetimeGerm.mapStep7_machine
#check @Gromov.LocalDecomp.SpacetimeGerm.exists_U_good_mapStep7_zero
#check @Gromov.LocalDecomp.SpacetimeGerm.spacetimeMap_isometry
#check @Gromov.LocalDecomp.SpacetimeGerm.contDiff_spacetimeMap
#check @Gromov.LocalDecomp.SpacetimeGerm.rank_M_19
#check @Gromov.LocalDecomp.SpacetimeGerm.rank_I8_mod19

#print axioms Gromov.LocalDecomp.SpacetimeGerm.spacetimeFlatGerm
#print axioms Gromov.LocalDecomp.SpacetimeGerm.spacetimeLocalEmbed
#print axioms Gromov.LocalDecomp.SpacetimeGerm.explicitSpacetimeGerm
#print axioms Gromov.LocalDecomp.SpacetimeGerm.spacetimeMap_machine
#print axioms Gromov.LocalDecomp.SpacetimeGerm.mapStep7_machine
#print axioms Gromov.LocalDecomp.SpacetimeGerm.exists_U_good_mapStep7_zero
#print axioms Gromov.LocalDecomp.SpacetimeGerm.spacetimeMap_isometry
#print axioms Gromov.LocalDecomp.SpacetimeGerm.contDiff_spacetimeMap
#print axioms Gromov.LocalDecomp.SpacetimeGerm.rank_M_19
#print axioms Gromov.LocalDecomp.SpacetimeGerm.rank_I8_mod19
