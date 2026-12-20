module
public import wave3.homotopy_classes.induction
public import wave3.homotopy_classes.orders
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every formal class in the critical dimension contains a free map.
The source and target can have any finite coordinate labels, and the
derivative columns may be ordered arbitrarily. -/
theorem all_orders (hI : 2 ≤ Fintype.card I)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 3) / 2)
    {σ : J → Slot I} (hs : Covers σ) : RealizesAll σ := by
  obtain ⟨K,_,_,ρ,F,hK,hρ,hf,hn⟩ :=
    (ready _ hI).transfer (Fintype.equivFin I).symm
  obtain ⟨G,hg,hd⟩ := null_order hρ hs hK hJ hf hn
  exact realize hs hg hd

def DeLeo : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let q := n * (n + 3) / 2
    (∃ σ : Fin q → Slot (Fin n), Covers σ) ∧
    ∀ σ : Fin q → Slot (Fin n), Covers σ → RealizesAll σ

theorem deLeo : DeLeo := by
  intro n hn
  exact ⟨exists_order _ _ (by simp),fun _ hs => all_orders (by simpa) (by simp) hs⟩
end Wave3.Classes
