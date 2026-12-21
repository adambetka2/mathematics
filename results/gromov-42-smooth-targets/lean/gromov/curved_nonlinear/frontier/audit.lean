import gromov.curved_nonlinear.frontier.reorder_4r4
import gromov.curved_nonlinear.frontier.nullity_two_r2
import gromov.curved_nonlinear.frontier.loss5_saving
import gromov.curved_nonlinear.frontier.noetherian_gabber
import gromov.curved_nonlinear.frontier.eleven_ambient_ne_bot

/-!
# Full Theorem-Type and Axiom Audit for `Gromov.CurvedNonlinear.Frontier`

1. Prints the exact type (`#check`) of every main exported theorem across all five frontier modules.
2. Prints the exact axiom dependencies (`#print axioms`) for:
   - the complete conjunction of every monomorphic theorem in each of the three main frontier
     modules (`audit_reorder_4r4_all`, `audit_nullity_two_r2_all`, `audit_eleven_ambient_all`),
   - every individual theorem in `loss5_saving.lean` and `noetherian_gabber.lean`, and
   - the crown-jewel theorems (`case42_20_214`, `nonlinear_case42_20_214_compact`,
     `case42_nullity_two_except_11_67`, `nonlinear_case42_nullity_two_except_11_67`,
     `ambient_I_ne_bot_11_67`, `case42_11_67_of_radical_involutive`,
     `conjecture42_iff_remaining_frontier`).

Every `#print axioms` must report only subsets of `[propext, Classical.choice, Quot.sound]`.
-/

open Gromov.CurvedNonlinear.Frontier

/-! ### 1. Exact Types (`#check`) of All Main Definitions & Theorems -/
#print Gromov.CurvedNonlinear.Frontier.InNullityTwoR2Region
#print Gromov.CurvedNonlinear.Frontier.Remaining42Frontier

#check @no_displacement_4r4
#check @case42_4r4
#check @nonlinear_case42_4r4
#check @case42_20_214
#check @nonlinear_case42_20_214
#check @nonlinear_case42_20_214_compact
#check @case42_19_194
#check @nonlinear_case42_19_194

#check @no_persistent_nullity_two_r2
#check @dilation_lift_nullity_two_r2
#check @no_displacement_nullity_two_r2
#check @case42_nullity_two_r2
#check @nonlinear_case42_nullity_two_r2
#check @case42_nullity_two_except_11_67
#check @nonlinear_case42_nullity_two_except_11_67
#check @case42_13_93
#check @nonlinear_case42_13_93
#check @no_persistent_13_93
#check @dilation_lift_13_93
#check @case42_14_107
#check @nonlinear_case42_14_107
#check @no_persistent_14_107
#check @dilation_lift_14_107
#check @case42_17_156
#check @nonlinear_case42_17_156
#check @no_persistent_17_156
#check @dilation_lift_17_156

#check @no_saving
#check @finite_support
#check @rigidity
#check @no_residual5_of_curl
#check @curl_of_linearLayers

#check @minimal_prime_involutive
#check @cohen_coefficient_field
#check @noetherian_gabber
#check @noetherian_gabber_radical

#check @taylorRadAnn_closed
#check @ambient_I_ne_bot_loss5
#check @ambient_I_ne_bot_11_67
#check @no_persistent_of_radical_involutive_loss5
#check @no_persistent_11_67_of_radical_involutive
#check @dilation_lift_11_67_of_radical_involutive
#check @case42_11_67_of_radical_involutive
#check @nonlinear_case42_11_67_of_radical_involutive
#check @conjecture42_iff_remaining_frontier
#check @nonlinear_all_of_remaining_frontier

/-! ### 2. Exhaustive Transitive Axiom Audits (`#print axioms`) -/

private theorem audit_reorder_4r4_all :
    (∀ n q, Gromov.CurvedNonlinear.Next42.InReorder4r4Region n q → Gromov.Curved.Case42 n q) ∧
    (∀ n q, Gromov.CurvedNonlinear.Next42.InReorder4r4Region n q → Gromov.CurvedNonlinear.NonlinearCase42 n q) ∧
    Gromov.Curved.Case42 20 214 ∧
    Gromov.CurvedNonlinear.NonlinearCase42 20 214 ∧
    Gromov.Curved.Case42 19 194 ∧
    Gromov.CurvedNonlinear.NonlinearCase42 19 194 :=
  ⟨case42_4r4, nonlinear_case42_4r4, case42_20_214, nonlinear_case42_20_214,
    case42_19_194, nonlinear_case42_19_194⟩

private theorem audit_nullity_two_r2_all :
    (∀ n q, InNullityTwoR2Region n q → ¬Gromov.Curved.Conormal.Coisotropic.Persistent n q) ∧
    (∀ n q, InNullityTwoR2Region n q → Gromov.Curved.Conormal.Dilation.Lift n q) ∧
    (∀ n q, InNullityTwoR2Region n q → Gromov.Curved.Case42 n q) ∧
    (∀ n q, InNullityTwoR2Region n q → Gromov.CurvedNonlinear.NonlinearCase42 n q) ∧
    (∀ n q, 0 < n → Gromov.slots n < q → n < 3 * (q - Gromov.slots n + 3) → (n, q) ≠ (11, 67) →
      Gromov.Curved.Case42 n q) ∧
    (∀ n q, 0 < n → Gromov.slots n < q → n < 3 * (q - Gromov.slots n + 3) → (n, q) ≠ (11, 67) →
      Gromov.CurvedNonlinear.NonlinearCase42 n q) ∧
    Gromov.Curved.Case42 13 93 ∧ Gromov.CurvedNonlinear.NonlinearCase42 13 93 ∧
    ¬Gromov.Curved.Conormal.Coisotropic.Persistent 13 93 ∧
    Gromov.Curved.Conormal.Dilation.Lift 13 93 ∧
    Gromov.Curved.Case42 14 107 ∧ Gromov.CurvedNonlinear.NonlinearCase42 14 107 ∧
    ¬Gromov.Curved.Conormal.Coisotropic.Persistent 14 107 ∧
    Gromov.Curved.Conormal.Dilation.Lift 14 107 ∧
    Gromov.Curved.Case42 17 156 ∧ Gromov.CurvedNonlinear.NonlinearCase42 17 156 ∧
    ¬Gromov.Curved.Conormal.Coisotropic.Persistent 17 156 ∧
    Gromov.Curved.Conormal.Dilation.Lift 17 156 :=
  ⟨no_persistent_nullity_two_r2, dilation_lift_nullity_two_r2,
    case42_nullity_two_r2, nonlinear_case42_nullity_two_r2,
    case42_nullity_two_except_11_67, nonlinear_case42_nullity_two_except_11_67,
    case42_13_93, nonlinear_case42_13_93, no_persistent_13_93, dilation_lift_13_93,
    case42_14_107, nonlinear_case42_14_107, no_persistent_14_107, dilation_lift_14_107,
    case42_17_156, nonlinear_case42_17_156, no_persistent_17_156, dilation_lift_17_156⟩

private theorem audit_eleven_ambient_all :
    (∀ n q, Gromov.Curved.Conormal.Quadratic.Closed (Gromov.Curved.Conormal.Ambient.horizontal q) (taylorRadAnn n q)) ∧
    (∀ n q, Gromov.CurvedNonlinear.Eleven.InLoss5Region n q → Gromov.Curved.Conormal.Ambient.I n q ≠ ⊥) ∧
    Gromov.Curved.Conormal.Ambient.I 11 67 ≠ ⊥ ∧
    (Gromov.Curved.Conormal.Quadratic.Closed (Gromov.Curved.Conormal.Ambient.horizontal 67)
      (Gromov.Curved.Conormal.Ambient.Graded.ann 11 67).radical →
      ¬Gromov.Curved.Conormal.Coisotropic.Persistent 11 67) ∧
    (Gromov.Curved.Conormal.Quadratic.Closed (Gromov.Curved.Conormal.Ambient.horizontal 67)
      (Gromov.Curved.Conormal.Ambient.Graded.ann 11 67).radical →
      Gromov.Curved.Conormal.Dilation.Lift 11 67) ∧
    (Gromov.Curved.Conormal.Quadratic.Closed (Gromov.Curved.Conormal.Ambient.horizontal 67)
      (Gromov.Curved.Conormal.Ambient.Graded.ann 11 67).radical →
      Gromov.Curved.Case42 11 67) ∧
    (Gromov.Curved.Conormal.Quadratic.Closed (Gromov.Curved.Conormal.Ambient.horizontal 67)
      (Gromov.Curved.Conormal.Ambient.Graded.ann 11 67).radical →
      Gromov.CurvedNonlinear.NonlinearCase42 11 67) ∧
    (Gromov.Curved.Conjecture42 ↔ ∀ n q, Remaining42Frontier n q → Gromov.Curved.Case42 n q) ∧
    ((∀ n q, Remaining42Frontier n q → Gromov.Curved.Case42 n q) →
      ∀ n q, 0 < n → Gromov.slots n < q → Gromov.CurvedNonlinear.NonlinearCase42 n q) :=
  ⟨taylorRadAnn_closed, ambient_I_ne_bot_loss5, ambient_I_ne_bot_11_67,
    no_persistent_11_67_of_radical_involutive, dilation_lift_11_67_of_radical_involutive,
    case42_11_67_of_radical_involutive, nonlinear_case42_11_67_of_radical_involutive,
    conjecture42_iff_remaining_frontier, nonlinear_all_of_remaining_frontier⟩

#print axioms audit_reorder_4r4_all
#print axioms nonlinear_case42_20_214_compact
#print axioms audit_nullity_two_r2_all
#print axioms audit_eleven_ambient_all

#print axioms no_saving
#print axioms rigidity
#print axioms no_residual5_of_curl
#print axioms curl_of_linearLayers

#print axioms minimal_prime_involutive
#print axioms cohen_coefficient_field
#print axioms noetherian_gabber
#print axioms noetherian_gabber_radical

#print axioms case42_20_214
#print axioms case42_nullity_two_except_11_67
#print axioms ambient_I_ne_bot_11_67
#print axioms case42_11_67_of_radical_involutive
#print axioms conjecture42_iff_remaining_frontier
