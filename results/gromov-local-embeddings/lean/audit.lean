import gromov.local_decomp

-- ============================================================================
-- Goal 1: Regular Flat Germs & Local Isometric / Pseudo-Riemannian Embeddings
-- ============================================================================
#print axioms Gromov.LocalDecomp.regularFlatGerm_of_universal
#print axioms Gromov.LocalDecomp.circleMap_universal_regular
#print axioms Gromov.LocalDecomp.universalRegularFlatGerm_one
#print axioms Gromov.LocalDecomp.regularFlatGerm_one
#print axioms Gromov.LocalDecomp.Multiplier24.hopfMultiplier24_mem_coeffs
#print axioms Gromov.LocalDecomp.Multiplier24.hopfMultiplier24_mem_ideal
#print axioms Gromov.LocalDecomp.Multiplier24.limit_two_ge_five
#print axioms Gromov.LocalDecomp.FlatGermTwo.hopfMap_smooth
#print axioms Gromov.LocalDecomp.FlatGermTwo.hopfMap_flat
#print axioms Gromov.LocalDecomp.FlatGermTwo.hopfMap_multiplier_ne_zero
#print axioms Gromov.LocalDecomp.FlatGermTwo.hopfMap_universal_regular
#print axioms Gromov.LocalDecomp.FlatGermTwo.universalRegularFlatGerm_two
#print axioms Gromov.LocalDecomp.FlatGermTwo.regularFlatGerm_two
#print axioms Gromov.LocalDecomp.FreeFlatGerm.regularFlatGerm_free
#print axioms Gromov.LocalDecomp.LocalEmbed.local_isometric_embedding_of_flat_germ
#print axioms Gromov.LocalDecomp.LocalEmbed.local_isometric_embedding_one
#print axioms Gromov.LocalDecomp.LocalEmbed.local_isometric_embedding_two
#print axioms Gromov.LocalDecomp.LocalEmbed.local_isometric_embedding_free
#print axioms Gromov.LocalDecomp.PseudoEmbed.no_euclidean_indefinite
#print axioms Gromov.LocalDecomp.PseudoEmbed.local_pseudo_embedding_of_flat_germ
#print axioms Gromov.LocalDecomp.PseudoEmbed.local_pseudo_embedding_doubling
#print axioms Gromov.LocalDecomp.PseudoEmbed.global_pseudo_immersion_doubling

-- ============================================================================
-- Goal 2: Gromov's Flat Torus Obstruction & Perturbation Theorems
-- ============================================================================
#print axioms Gromov.LocalDecomp.TorusObstruct.clifford_obstructed
#print axioms Gromov.LocalDecomp.TorusObstruct.clifford_cylinder_obstructed
#print axioms Gromov.LocalDecomp.TorusObstruct.clifford_approx_flat_embedding
#print axioms Gromov.LocalDecomp.TorusPerturb.regularFlatTorus_of_universal
#print axioms Gromov.LocalDecomp.TorusPerturb.torus_perturbation_of_regular
#print axioms Gromov.LocalDecomp.TorusPerturb.torus_one_regular_and_perturb
#print axioms Gromov.LocalDecomp.TorusPerturb.torus_two_hopf_regular_and_perturb
#print axioms Gromov.LocalDecomp.TorusPerturb.multiCircleTorus_regular_and_perturb
#print axioms Gromov.LocalDecomp.TorusPerturb.torus_three_free_perturb
#print axioms Gromov.LocalDecomp.TorusPerturb.torus_free_flat_perturb

-- ============================================================================
-- Goal 3A: Sharp Conformal Inversion & Openness Threshold (q ≥ s_n)
-- ============================================================================
#print axioms Gromov.LocalDecomp.ConfLower.conformal_necessary_dimension
#print axioms Gromov.LocalDecomp.ConfLower.conformal_impossible_below
#print axioms Gromov.LocalDecomp.ConfLower.conformalInfinitesimal_nonempty_necessary
#print axioms Gromov.LocalDecomp.ConfLower.not_conformal_nonempty_below
#print axioms Gromov.LocalDecomp.ConfLower.not_conformal_generic_below
#print axioms Gromov.LocalDecomp.ConfSeed.conf_first_multiplier
#print axioms Gromov.LocalDecomp.ConfAlg.conf_algebraic_certificate
#print axioms Gromov.LocalDecomp.ConfAlg.conf_covered_ge_three
#print axioms Gromov.LocalDecomp.ConfOpen.confLocallyOpen_of_plan
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_one_one
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_above
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_at_threshold_ge_two
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_at_threshold_ge_three
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_sharp_domain
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_sharp_nonempty
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_sharp_threshold
#print axioms Gromov.LocalDecomp.ConfOpen.conformal_goodSet_of_two_mul_le
#print axioms Gromov.LocalDecomp.ConfGoodSetSharp.not_goodSet_below_two_mul
#print axioms Gromov.LocalDecomp.ConfGoodSetSharp.conformal_goodSet_iff

-- ============================================================================
-- Goal 3B: Gromov 75 Weighted Pullback Metric Decompositions
-- ============================================================================
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_of_flat_germ
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_one
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_two
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_free
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_of_sharp_flat_germ
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_conformal_open
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_conformal_open_goodSet
#print axioms Gromov.LocalDecomp.Decomp75.local_decomp75_rank_one
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_rank_one
#print axioms Gromov.LocalDecomp.Decomp75.local_decomp75_rank_one_sharp
#print axioms Gromov.LocalDecomp.Decomp75.decomp75_rank_one_sharp
