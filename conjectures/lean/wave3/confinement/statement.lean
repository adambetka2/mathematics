module
public import wave3.center_symmetry.dlr
public import wave3.center_symmetry.proof
public import ym_mass_gap.infrared.discriminating
@[expose] public section
noncomputable section
namespace Wave3.Area
open Wave3.Center YMMassGap YMMassGap.Strings YMMassGap.Infrared

abbrev Target := WilsonConfinementSU2

def bias (β : ℝ) (R : ℕ) (U : ConfigZ4) (i : Fin 4) :=
  mean ((wilson β 1).K R U) (component 0 1 i)

def Screening (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in Filter.atTop, ∀ U, qnorm (bias β R U) ≤ Real.exp (-c * R)

def AreaLaw (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ μ, DLR β μ → ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
    |mean μ (rectWilsonLoopZ4 R T)| ≤ Real.exp (-c * R * T)
end Wave3.Area
