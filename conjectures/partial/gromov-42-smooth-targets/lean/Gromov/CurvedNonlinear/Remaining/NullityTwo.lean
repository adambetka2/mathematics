module

public import Gromov.CurvedNonlinear.Remaining.ResidualExclusion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Gromov.Curved Gromov.Curved.Conormal Gromov.Jets
open Gromov.CurvedNonlinear.Eleven

theorem no_persistent_loss5 {n q : ℕ} (hreg : InLoss5Region n q) :
    ¬Coisotropic.Persistent n q := by
  intro hpers
  have hn := hreg.1
  have hq := hreg.2.1
  have hu := two_mul_le_of_loss5 hn hq
  have hl := (Dilation.canonical (by omega) hq hu).mp hpers
  apply mobile_reduces_loss5 hreg (RingHom.ker_isPrime Dilation.project) hl
    (Dilation.zero_stable n q) (Dilation.zero_mobile n q)
  intro K ν _ _ _ _ r η A d B _ h
  exact no_residual5 B hn (by omega) h

theorem case42_loss5 {n q : ℕ} (hreg : InLoss5Region n q) : Curved.Case42 n q :=
  Classical.byContradiction fun hf => no_persistent_loss5 hreg (persistent_only_loss5 n q hreg hf)

theorem case42_11_67 : Curved.Case42 11 67 :=
  case42_loss5 ⟨by decide, by decide, by decide⟩

theorem nonlinear_case42_11_67 : NonlinearCase42 11 67 :=
  case42_nonlinear case42_11_67

theorem case42_nullity_two (n q : ℕ) (hn : 0 < n) (hq : slots n < q)
    (h3 : n < 3 * (q - slots n + 3)) : Curved.Case42 n q := by
  by_cases h : (n,q) = (11,67)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact case42_11_67
  exact case42_nullity_two_except_11_67 n q hn hq h3 h

theorem nonlinear_case42_nullity_two (n q : ℕ) (hn : 0 < n) (hq : slots n < q)
    (h3 : n < 3 * (q - slots n + 3)) : NonlinearCase42 n q :=
  case42_nonlinear (case42_nullity_two n q hn hq h3)

def HigherNullity (n q : ℕ) : Prop :=
  slots n < q ∧ 3 * (q - slots n + 3) ≤ n

theorem conjecture42_iff_higher_nullity :
    Curved.Conjecture42 ↔ ∀ n q : ℕ, HigherNullity n q → Curved.Case42 n q := by
  constructor
  · intro h n q hq
    exact h n q (by have := hq.2; omega) hq.1
  intro h n q hn hq
  rcases lt_or_ge n (3 * (q - slots n + 3)) with h3 | h3
  · exact case42_nullity_two n q hn hq h3
  exact h n q ⟨hq,h3⟩

end Gromov.CurvedNonlinear.Frontier
end
