module

public import gromov.curved.layer.boundary

@[expose] public section

/-! Generic inversion for every source dimension through nine, with a second route in the region n ≤ 2(q − s) + 7. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Gromov.Jets Ambient
variable {n q : ℕ}

theorem two_spare (hn : 9 ≤ n) (hq : slots n < q)
    (h2 : n ≤ 2 * (q - slots n) + 7) : Case42 n q := by
  by_contra ht
  exact no_thick hn (by omega) (Torsion.necessary hn hq h2 ht)

theorem range42 (hn : 0 < n) (hq : slots n < q)
    (h : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5) : Case42 n q := by
  by_cases h3 : n ≤ 3 * (q - slots n) + 5
  · exact Overlap.range42 hn hq h3
  exact two_spare (by omega) hq (by omega)

theorem nine_forty_six : Case42 9 46 := range42 (by decide) (by decide) (by decide)

theorem reduced42 : Conjecture42 ↔
    ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 → Case42 n q := by
  refine ⟨fun h n q hn hq _ => h n q (by omega) hq,fun h => ?_⟩
  intro n q hn hq
  by_cases h3 : n ≤ 9 ∨ n ≤ 3 * (q - slots n) + 5
  · exact range42 hn hq h3
  exact h n q (by omega) hq (by omega)

end Gromov.Curved.Conormal.Layer
end
