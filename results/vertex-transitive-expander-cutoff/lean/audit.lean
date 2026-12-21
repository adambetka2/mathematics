import expander_cutoff

/-!
# Axiom Audit for `expander_cutoff`

Prints the exact axiom footprint of every main theorem in the library.
Every listed constant must report only subsets of
`[propext, Classical.choice, Quot.sound]`, and is replayed from scratch
via `leanexport` + `lake check --from-export ... --paranoid`.
-/

-- Module 1: basic.lean
#print axioms ExpanderCutoff.RevKernel.heatKernel_poisson_hasSum
#print axioms ExpanderCutoff.RevKernel.heatKernel_nonneg
#print axioms ExpanderCutoff.RevKernel.heatKernel_pos_of_reachable
#print axioms ExpanderCutoff.RevKernel.heatKernel_row_sum
#print axioms ExpanderCutoff.RevKernel.heatKernel_hasDerivAt
#print axioms ExpanderCutoff.martingale_second_moment_hasDerivAt
#print axioms ExpanderCutoff.varentropy_eq_integral_dirichlet
#print axioms ExpanderCutoff.spectral_gap_l2_contraction
#print axioms ExpanderCutoff.varentropy_to_tv_window

-- Module 2: fisher_harnack.lean
#print axioms ExpanderCutoff.fMinus_tangent
#print axioms ExpanderCutoff.poisson_shift_chi2_bound
#print axioms ExpanderCutoff.universal_fisher_bound
#print axioms ExpanderCutoff.noneq_chi2_hasDerivAt
#print axioms ExpanderCutoff.local_poincare_obstruction

-- Module 3: left_right.lean
#print axioms ExpanderCutoff.CayleyWalk.twisted_bakry_emery_pointwise
#print axioms ExpanderCutoff.CayleyWalk.twisted_bakry_emery_dirichlet
#print axioms ExpanderCutoff.CayleyWalk.cross_second_moment_hasDerivAt
#print axioms ExpanderCutoff.CayleyWalk.exact_lr_varentropy_identity
#print axioms ExpanderCutoff.CayleyWalk.inversion_defect_varentropy_bound
#print axioms ExpanderCutoff.CayleyWalk.zero_defect_sharp_varentropy
#print axioms ExpanderCutoff.TransitiveAction.weakly_symmetric_varentropy_bound

-- Module 4: subadditive.lean
#print axioms ExpanderCutoff.TransitiveAction.vt_endpoint_kl_bound
#print axioms ExpanderCutoff.TransitiveAction.vt_entropy_subadditive
#print axioms ExpanderCutoff.TransitiveAction.vt_subadditive_l1_concentration
#print axioms ExpanderCutoff.l1_surprisal_to_tv_window

-- Module 5: teleportation.lean
#print axioms ExpanderCutoff.telRevKernel_transitive
#print axioms ExpanderCutoff.telRevKernel_spectral_gap
#print axioms ExpanderCutoff.telRevKernel_heatKernel_eq
#print axioms ExpanderCutoff.telRevKernel_tv_exact
#print axioms ExpanderCutoff.telRevKernel_no_cutoff

-- Module 6: advanced.lean
#print axioms ExpanderCutoff.ent_hasDerivAt
#print axioms ExpanderCutoff.varentropy_hasDerivAt
#print axioms ExpanderCutoff.bihari_sqrt_bound
#print axioms ExpanderCutoff.varentropy_le_entropy_prod_var
#print axioms ExpanderCutoff.CayleyWalk.right_twisted_bakry_emery_pointwise
#print axioms ExpanderCutoff.CayleyWalk.lr_surface_supermodular
#print axioms ExpanderCutoff.CayleyWalk.martingale_first_half_dominance
#print axioms ExpanderCutoff.CayleyWalk.inversion_defect_duhamel
#print axioms ExpanderCutoff.CayleyWalk.inversion_defect_l2_le_odd_entropy_prod
#print axioms ExpanderCutoff.CayleyWalk.middle_insertion_chi2_bound
#print axioms ExpanderCutoff.prodKernel_heatKernel_eq
#print axioms ExpanderCutoff.product_ent_add
#print axioms ExpanderCutoff.product_varentropy_add
#print axioms ExpanderCutoff.runDist_rev
#print axioms ExpanderCutoff.runDist_shift_lip
#print axioms ExpanderCutoff.shift_lipschitz_barrier

-- Module 7: parabolic.lean
#print axioms ExpanderCutoff.universal_time_fisher_bound
#print axioms ExpanderCutoff.kl_data_processing
#print axioms ExpanderCutoff.vt_entropy_diminishing_increments
#print axioms ExpanderCutoff.vt_entropy_subadditive_real
#print axioms ExpanderCutoff.vt_entropy_deriv_antitone
#print axioms ExpanderCutoff.ent_second_hasDerivAt
#print axioms ExpanderCutoff.vt_entropy_second_deriv_nonpos
#print axioms ExpanderCutoff.localKLProd_nonneg
#print axioms ExpanderCutoff.varentropy_hasDerivAt_local_kl
#print axioms ExpanderCutoff.dirichlet_sub_four_entDeriv_nonpos_of_ratio
#print axioms ExpanderCutoff.varentropy_le_local_kl_bihari
#print axioms ExpanderCutoff.l1_surprisal_le_renyi2_gap
#print axioms ExpanderCutoff.CayleyWalk.jensenGapR_nonneg
#print axioms ExpanderCutoff.CayleyWalk.jensenGapL_nonneg
#print axioms ExpanderCutoff.CayleyWalk.inversion_defect_eq_jensen_gap_diff
#print axioms ExpanderCutoff.CayleyWalk.jensen_gap_mean_le_renyi_gap
