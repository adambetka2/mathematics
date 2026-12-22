module

public import HigherOrderPDE.HigherIsometric.AllDimensions.Avoid
public import Gromov.Curved.Certificate

@[expose] public section

set_option autoImplicit false
noncomputable section

open Gromov.Curved.Poly
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllDimensions

theorem hasRegularCover_above {n q : ℕ} (hn : 0 < n) (hq : qThreshold n < q) :
    HasRegularCover n q := by
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨b, hb_mem, S, G, hS_ne, _, hcov⟩ :=
    Gromov.Curved.Poly.certificate_of hq_pos (idealPsi2 n q) (idealAvoids_above hn hq)
  exact ⟨b, S, G, hS_ne, hb_mem, hcov⟩

theorem hasRegularCover_two_nine : HasRegularCover 2 9 :=
  hasRegularCover_above (by omega : 0 < 2) (by decide : qThreshold 2 < 9)

theorem allPointsOpen_above : AllPointsOpenAbove := by
  intro n q hn hq
  obtain ⟨b, S, G, hS_ne, hb_mem, hcov⟩ := hasRegularCover_above hn hq
  exact higher_isometric_global_openness_of_cover hS_ne hb_mem hcov

theorem allPointsOpen_two_nine : AllPointsOpen29 :=
  allPointsOpen_above (by omega : 0 < 2) (by decide : qThreshold 2 < 9)

end HigherOrderPDE.HigherIsometric.AllDimensions
end
