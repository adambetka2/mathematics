import frankl_union_closed

/-!
# Audit: Frankl's Union-Closed Sets Conjecture Formal Package

Asserts the clean public types of the main theorems and prints the foundational dependencies of
every exported theorem across `statement`, `boppana`, `entropy`, and `exact_half`.
Every exported theorem depends strictly on Lean 4's standard logical foundations
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace FranklUnionClosedAudit

open FranklUnionClosed

-- Clean type assertions for the main exported theorems
example {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    cPhi * (u * binEnt v + v * binEnt u) ≤ binEnt (u * v) :=
  boppana_ineq hu0 hu1 hv0 hv1

example {α : Type*} [DecidableEq α] {F : Finset (Finset α)} (hF : NontrivialUnionClosed F) :
    HasAbundantElement F ((3 - Real.sqrt 5) / 2) :=
  frankl_golden_ratio_bound hF

example {α : Type*} [DecidableEq α] {F : Finset (Finset α)} (hF : NontrivialUnionClosed F) :
    HasAbundantElement F (38 / 100) :=
  frankl_bound_38_percent hF

example {α : Type*} [DecidableEq α] {F : Finset (Finset α)} (hF : NontrivialUnionClosed F) :
    HasAbundantElement F (3819 / 10000) :=
  frankl_bound_3819 hF

example {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hF : NontrivialUnionClosed F) (hU : (F.biUnion id).card ≤ 5) :
    HasAbundantElement F (1 / 2) :=
  frankl_of_card_univ_le_five hF hU

example {p : ℝ} (hp : (1 / 2 : ℝ) < p) :
    ∃ F : Finset (Finset (Fin 1)), NontrivialUnionClosed F ∧ ¬ HasAbundantElement F p :=
  frankl_half_is_sharp hp

end FranklUnionClosedAudit

-- 1. Statement & Basic Combinatorial Identities (`statement.lean`)
#print axioms FranklUnionClosed.nontrivialUnionClosed_iff_ne_singleton_empty
#print axioms FranklUnionClosed.sum_countElem_eq_sum_card
#print axioms FranklUnionClosed.biUnion_mem_of_unionClosed
#print axioms FranklUnionClosed.hasAbundantElement_one_of_card_eq_one

-- 2. Golden-Ratio Binary Entropy Inequality (`boppana.lean`)
#print axioms FranklUnionClosed.boppana_ineq

-- 3. Finite Shannon Entropy Library & Gilmer–AHS–Boppana Theorem (`entropy.lean`)
#print axioms FranklUnionClosed.ent_nonneg
#print axioms FranklUnionClosed.ent_le_log_card
#print axioms FranklUnionClosed.ent_uniformDist
#print axioms FranklUnionClosed.condEnt_nonneg
#print axioms FranklUnionClosed.rvEnt_pair_eq_add_condEnt
#print axioms FranklUnionClosed.condEnt_le_condEnt_comp
#print axioms FranklUnionClosed.rvEnt_fin_bool_eq_sum_condEnt
#print axioms FranklUnionClosed.rvEnt_or_ge_sum_phi_condEnt
#print axioms FranklUnionClosed.frankl_golden_ratio_bound
#print axioms FranklUnionClosed.frankl_bound_38_percent
#print axioms FranklUnionClosed.frankl_bound_3819

-- 4. Exact 1/2 Structural Classes & Sharpness (`exact_half.lean`)
#print axioms FranklUnionClosed.frankl_singleton_bound
#print axioms FranklUnionClosed.frankl_of_mem_singleton
#print axioms FranklUnionClosed.frankl_pair_sum_bound
#print axioms FranklUnionClosed.frankl_of_mem_pair
#print axioms FranklUnionClosed.frankl_of_average_size
#print axioms FranklUnionClosed.frankl_of_card_univ_le_five
#print axioms FranklUnionClosed.frankl_of_card_univ_le_four
#print axioms FranklUnionClosed.frankl_of_card_le_four
#print axioms FranklUnionClosed.unionClosed_of_chain
#print axioms FranklUnionClosed.frankl_chain_count_bound
#print axioms FranklUnionClosed.frankl_of_chain
#print axioms FranklUnionClosed.frankl_of_downward_closed
#print axioms FranklUnionClosed.frankl_upward_closed_bound
#print axioms FranklUnionClosed.frankl_of_upward_closed
#print axioms FranklUnionClosed.frankl_closed_under_compl_exact
#print axioms FranklUnionClosed.frankl_of_closed_under_compl
#print axioms FranklUnionClosed.frankl_of_powerset
#print axioms FranklUnionClosed.frankl_half_is_sharp
#print axioms FranklUnionClosed.nontrivialUnionClosed_insert_empty
#print axioms FranklUnionClosed.hasAbundantElement_of_insert_empty
