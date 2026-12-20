module
public import higher_order_pde.higher_isometric.axis.conclusion
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Lattice (n : ℕ) := Fin n → ℤ
def shift (z : Lattice n) : R n := fun i => (z i : ℝ)
def Torus (f : R n → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x z, f (x + shift z) = f x

def Generic (U : Set (R n → R q)) : Prop :=
  (∀ X ∈ U, Torus X) ∧
  (∀ X ∈ U, ∃ m : ℕ, ∃ r : ℝ, 0 < r ∧
    ∀ Y, Torus Y → Small m (Y-X) r → Y ∈ U) ∧
  ∀ X, Torus X → ∀ m : ℕ, ∀ r : ℝ, 0 < r → ∃ Y ∈ U, Small m (Y-X) r

def G73 (n q : ℕ) : Prop :=
  ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
    Generic U ∧ ∀ Y ∈ U, (∀ x, jet d Y x ∈ S.domain) ∧
    ∀ m : ℕ, ∀ r : ℝ, 0 < r → ∃ s : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ X : R n → R q, Torus X → Small s (X-Y) ε →
      ∀ e : R n → Target2 n, Torus e → (∀ x, ValidTarget2 (e x)) → Small s e ε →
      ∃ u : R n → R q, Torus u ∧ Small m u r ∧ Psi2 (X+u) = Psi2 X + e
end Wave3.PeriodicMetrics
