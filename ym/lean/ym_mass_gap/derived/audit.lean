import ym_mass_gap.derived

-- Cubic incidence and the reduced Gauss test
#print axioms YMMassGap.Vacuum.Assembly.Cubic.incident_count
#print axioms YMMassGap.Vacuum.Assembly.Cubic.incident_exact
#print axioms YMMassGap.Vacuum.Assembly.Cubic.row_bound
#print axioms YMMassGap.Vacuum.Assembly.Cubic.Frame.star
#print axioms YMMassGap.Vacuum.Assembly.Cubic.Frame.outer
#print axioms YMMassGap.Vacuum.Assembly.Cubic.geometry
#print axioms YMMassGap.Vacuum.Assembly.Cubic.obstruction

-- Wilson insertions and regulated vacuum moments
#print axioms YMMassGap.Infrared.WilsonInsertion.ofHolonomy
#print axioms YMMassGap.Infrared.WilsonInsertion.trace_le_one
#print axioms YMMassGap.Infrared.WilsonInsertion.link_lap
#print axioms YMMassGap.Infrared.score_moments
#print axioms YMMassGap.Infrared.wilson_link_virial
#print axioms YMMassGap.Infrared.wilson_link_bounds
#print axioms YMMassGap.Infrared.IsWilsonSquare.laplacian
#print axioms YMMassGap.Infrared.wilson_potential_lap
#print axioms YMMassGap.Infrared.su2_wilson_character
#print axioms YMMassGap.Infrared.link_hessian_split
#print axioms YMMassGap.Infrared.wilson_hessian_bounds

-- Individual detector budgets
#print axioms YMMassGap.QuantumRigidity.ReciprocalRigidity.reciprocal_gap_iff_sparse
#print axioms YMMassGap.QuantumRigidity.ReciprocalRigidity.individualBudget_iff
#print axioms YMMassGap.QuantumRigidity.ReciprocalRigidity.generic_detector
#print axioms YMMassGap.QuantumRigidity.ReciprocalRigidity.mass_iff_individual_budgets
#print axioms YMMassGap.QuantumRigidity.ReciprocalRigidity.mass_of_individual_budgets
#print axioms YMMassGap.QuantumRigidity.ReciprocalRigidity.problem_iff_individual_budgets

-- Real-time reconstruction
#print axioms YMMassGap.ContinuumBridge.time_continuous_of_lorentz
#print axioms YMMassGap.ContinuumBridge.continuous_of_time
#print axioms YMMassGap.ContinuumBridge.exists_packets
#print axioms YMMassGap.ContinuumBridge.law_of_packet
#print axioms YMMassGap.ContinuumBridge.limit_law
#print axioms YMMassGap.ContinuumBridge.unit_law
#print axioms YMMassGap.ContinuumBridge.joint_law
#print axioms YMMassGap.ContinuumBridge.filter_law
#print axioms YMMassGap.ContinuumBridge.energy_lower
#print axioms YMMassGap.ContinuumBridge.nonneg_derivative
#print axioms YMMassGap.ContinuumBridge.energy_all_frames
#print axioms YMMassGap.ContinuumBridge.forward_of_all_frames
#print axioms YMMassGap.ContinuumBridge.forward_of_bounded_frames
#print axioms YMMassGap.ContinuumBridge.OneFrame.exists_laws
#print axioms YMMassGap.ContinuumBridge.OneFrame.toTranslations
#print axioms YMMassGap.ContinuumBridge.OneFrame.energy_nonneg
#print axioms YMMassGap.ContinuumBridge.OneFrame.ofFields
#print axioms YMMassGap.ContinuumBridge.OneFrame.law_eq
#print axioms YMMassGap.ContinuumBridge.cauchy_char

-- Continuity, Euclidean evolution and vacuum
#print axioms YMMassGap.ContinuumBridge.Translations.zero
#print axioms YMMassGap.ContinuumBridge.Translations.continuous
#print axioms YMMassGap.ContinuumBridge.Translations.average_apply
#print axioms YMMassGap.ContinuumBridge.Translations.average_cont
#print axioms YMMassGap.ContinuumBridge.Translations.average_add
#print axioms YMMassGap.ContinuumBridge.Translations.average_diag
#print axioms YMMassGap.ContinuumBridge.Translations.average_symm
#print axioms YMMassGap.ContinuumBridge.Translations.average_zero
#print axioms YMMassGap.ContinuumBridge.Translations.limit_diag
#print axioms YMMassGap.ContinuumBridge.Translations.limit_fixed
#print axioms YMMassGap.ContinuumBridge.Translations.average_vac
#print axioms YMMassGap.ContinuumBridge.Translations.projects
#print axioms YMMassGap.ContinuumBridge.Translations.atom
#print axioms YMMassGap.ContinuumBridge.Translations.toSector
#print axioms YMMassGap.ContinuumBridge.Translations.reconstruction

-- Spectral projection laws
#print axioms YMMassGap.ContinuumBridge.laplace_approx
#print axioms YMMassGap.ContinuumBridge.projection_symm
#print axioms YMMassGap.ContinuumBridge.projection_inter
#print axioms YMMassGap.ContinuumBridge.projection_hasSum

-- Energy projections and their applications
#print axioms YMMassGap.ContinuumBridge.Energy.mass
#print axioms YMMassGap.ContinuumBridge.Energy.exists_projection
#print axioms YMMassGap.ContinuumBridge.Energy.diag
#print axioms YMMassGap.ContinuumBridge.Energy.sq_norm
#print axioms YMMassGap.ContinuumBridge.Energy.hamiltonian
#print axioms YMMassGap.ContinuumBridge.Energy.normalized
#print axioms YMMassGap.ContinuumBridge.Energy.gap_iff
#print axioms YMMassGap.ContinuumBridge.Energy.laplace
#print axioms YMMassGap.ContinuumBridge.Energy.unique
#print axioms YMMassGap.ContinuumBridge.Energy.euclidean
#print axioms YMMassGap.ContinuumBridge.Energy.core
#print axioms YMMassGap.ContinuumBridge.Energy.core_mass
#print axioms YMMassGap.ContinuumBridge.Energy.opposite_mass

-- The exact continuum target
#print axioms YMMassGap.ContinuumBridge.RealTimeModel.toTheory
#print axioms YMMassGap.ContinuumBridge.RealTimeModel.ofTheory
#print axioms YMMassGap.ContinuumBridge.RealTimeModel.atMass_iff
#print axioms YMMassGap.ContinuumBridge.problem_iff_real_time
#print axioms YMMassGap.ContinuumBridge.signal_eq
#print axioms YMMassGap.ContinuumBridge.ratio_limit
#print axioms YMMassGap.ContinuumBridge.budget_iff_ratio
#print axioms YMMassGap.ContinuumBridge.generic_mass
#print axioms YMMassGap.ContinuumBridge.problem_iff_ratio

-- Finite probe lists and a single signed regulator observable
#print axioms YMMassGap.ContinuumBridge.compact_samples
#print axioms YMMassGap.ContinuumBridge.signal_inner
#print axioms YMMassGap.ContinuumBridge.reading_nonneg
#print axioms YMMassGap.ContinuumBridge.reading_le
#print axioms YMMassGap.ContinuumBridge.gap_iff_reading
#print axioms YMMassGap.ContinuumBridge.root_limit
#print axioms YMMassGap.ContinuumBridge.reading_limit
#print axioms YMMassGap.ContinuumBridge.atMass_iff_reading
#print axioms YMMassGap.ContinuumBridge.massive_iff_reading
#print axioms YMMassGap.ContinuumBridge.reading_step
#print axioms YMMassGap.ContinuumBridge.reading_decay
#print axioms YMMassGap.ContinuumBridge.reading_of_gap
#print axioms YMMassGap.ContinuumBridge.half_step
#print axioms YMMassGap.ContinuumBridge.reading_half
#print axioms YMMassGap.ContinuumBridge.gap_iff_halving
#print axioms YMMassGap.ContinuumBridge.samples_spec
#print axioms YMMassGap.ContinuumBridge.massive_iff_halving
#print axioms YMMassGap.ContinuumBridge.mass_of_regulated_halving
#print axioms YMMassGap.ContinuumBridge.massive_iff_regulated_halving
#print axioms YMMassGap.ContinuumBridge.problem_iff_halving
