import reverse_burnett.interactions
import reverse_burnett.continuum
import reverse_burnett.lorentz_tt
open Wave3.Burnett

example {I J E : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [AddCommGroup E] [Module ℝ E] {δ d : ℝ} (p : 0 < δ) (m : 1 ≤ d) (h : 4 < d * δ)
    (F : J → (I → ℝ) → ℝ) (hf : ∀ j, Interaction (E := E) δ (F j)) :
    ∃ x : I → ℝ, (∀ i, d ≤ x i ∧ x i ≤ d * (2 * Fintype.card J + 1)) ∧
      ∀ j, 1 < |F j x| := finite_interactions p m h F hf

#print axioms Wave3.Burnett.selection
#print axioms Wave3.Burnett.finite_interactions
#print axioms Wave3.Burnett.selection_margin
#print axioms Wave3.Burnett.finite_interactions_margin
#print axioms Wave3.Burnett.exists_eps_net
#print axioms Wave3.Burnett.compact_net_selection
#print axioms Wave3.Burnett.local_ball_continuum_selection
#print axioms Wave3.Burnett.lacunary_linear_lower
#print axioms Wave3.Burnett.lacunary_null_quadratic_lower
#print axioms Wave3.Burnett.compact_continuum_lacunary_selection
#print axioms Wave3.Burnett.minkInner_futureNull_eq_chordal
#print axioms Wave3.Burnett.minkInner_futureNull_neg_of_ne_dir
#print axioms Wave3.Burnett.minkInner_futureNull_sep_bound
#print axioms Wave3.Burnett.non_u1_null_beam_separation
#print axioms Wave3.Burnett.non_u1_interaction_square
#print axioms Wave3.Burnett.polPlus_isTT
#print axioms Wave3.Burnett.polCross_isTT
#print axioms Wave3.Burnett.polBasis_orthonormal
#print axioms Wave3.Burnett.polAngle_isTT_and_unit
#print axioms Wave3.Burnett.polBasis_linearIndependent
#print axioms Wave3.Burnett.pd4_gwAnsatz
#print axioms Wave3.Burnett.burnett_stress_energy_decomp
#print axioms Wave3.Burnett.oscillatory_integral_bound
#print axioms Wave3.Burnett.burnett_weak_limit
