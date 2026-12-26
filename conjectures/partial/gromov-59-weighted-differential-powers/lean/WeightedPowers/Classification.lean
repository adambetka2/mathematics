module

public import WeightedPowers.Separation
public import WeightedPowers.RadialObstruction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

theorem question59 : Question59 := by
  refine ⟨?_,classification,positive_obstruction⟩
  intro n p hp
  have hp₂ : 2 ≤ p := by omega
  exact ⟨complex_polynomial n p hp₂,complex_entire n p hp₂,real_polynomial n p hp₂,
    fun he _ => global_criterion hp₂ he⟩

end Wave3.Weighted.EvenPowers
end
