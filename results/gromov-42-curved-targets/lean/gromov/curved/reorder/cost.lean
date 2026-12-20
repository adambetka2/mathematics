module

public import gromov.curved.overlap.range
public import gromov.curved.dilation.criterion

@[expose] public section

/-! Reordering a triple with fixed columns imposes all three separation conditions in one quotient. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Reorder

open Overlap
open LinearMap Module
variable {K E W : Type} [Field K] [AddCommGroup E] [AddCommGroup W]
    [Module K E] [Module K W] [Module.Finite K W]
    {D L U V : Submodule K W} {m : ℕ} {S : Fin m → Submodule K W}

def Obstructed (S : Fin m → Submodule K W) (D : Submodule K W) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ L : Submodule K W,
    D ≤ L ∧ (∀ t, t ≠ i → t ≠ j → t ≠ k → S t ≤ L) ∧ Separate L (S j) (S k) ∧
    Separate L (S i) (S k) ∧ Separate L (S i) (S j) ∧
      (Shared L (S i) (S j) ∨ Shared L (S i) (S k) ∨ Shared L (S j) (S k))

omit [Module.Finite K W] in
lemma Obstructed.omit_row {S : Fin (m+1) → Submodule K W} (h : Obstructed S D) (l : Fin (m+1)) :
    Obstructed (S ∘ l.succAbove) (D ⊔ S l) := by
  intro i j k hij hik hjk
  obtain ⟨L,hL,hout,hr,hs⟩ := h (l.succAbove i) (l.succAbove j) (l.succAbove k)
    (Fin.succAbove_right_injective.ne hij) (Fin.succAbove_right_injective.ne hik)
    (Fin.succAbove_right_injective.ne hjk)
  refine ⟨L,sup_le hL (hout _ (l.succAbove_ne _).symm (l.succAbove_ne _).symm
    (l.succAbove_ne _).symm),fun t ti tj tk => ?_,hr,hs⟩
  exact hout _ (Fin.succAbove_right_injective.ne ti) (Fin.succAbove_right_injective.ne tj)
    (Fin.succAbove_right_injective.ne tk)

lemma Obstructed.two {S : Fin 3 → Submodule K W} (h : Obstructed S D) :
    finrank K D + 2 ≤ finrank K W := by
  obtain ⟨L,hl,_,he,_⟩ := h 0 1 2 (by decide) (by decide) (by decide)
  exact (he.shrink hl).budget

lemma Obstructed.costly (h : Obstructed S D) (hm : 3 ≤ m) :
    ∃ i, finrank K D + 2 ≤ finrank K ↥(D ⊔ S i) := by
  by_contra! hsmall
  obtain ⟨L,hl,_,h₁,h₂,h₃,hs⟩ := h ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
    (by simp) (by simp) (by simp)
  have hc (i : Fin m) : finrank K ↥(L ⊔ S i) ≤ finrank K L + 1 :=
    one hl (by have := hsmall i; omega)
  rcases hs with he|he|he
  · exact disjoint h₃ (hc _) (hc _) he
  · exact disjoint h₂ (hc _) (hc _) he
  exact disjoint h₁ (hc _) (hc _) he

theorem Obstructed.size (h : Obstructed S D) (hm : 3 ≤ m) :
    finrank K D + 2*m ≤ finrank K W + 4 := by
  induction m, hm using Nat.le_induction generalizing D with
  | base => have := h.two; omega
  | succ k hk ih =>
    obtain ⟨i,hi⟩ := h.costly (by omega)
    have := ih (h.omit_row i)
    omega

end Gromov.Curved.Conormal.Reorder
end
