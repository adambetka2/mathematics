module

public import gromov.curved.overlap.dimension

@[expose] public section

/-! Four labels need at least four dimensions. After ignoring the fourth label, the first three can neither overlap nor be independent in pairs as required. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Overlap

open LinearMap Module
variable {K E W : Type} [Field K] [AddCommGroup E] [AddCommGroup W]
    [Module K E] [Module K W] [Module.Finite K W]
    {D L U V : Submodule K W} {m : ℕ} {S : Fin m → Submodule K W}

def Blocked (S : Fin m → Submodule K W) (D : Submodule K W) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ L : Submodule K W,
    D ≤ L ∧ (∀ t, t ≠ i → t ≠ j → t ≠ k → S t ≤ L) ∧ Separate L (S j) (S k) ∧
      (Shared L (S i) (S j) ∨ Shared L (S i) (S k) ∨ Shared L (S j) (S k))

omit [Module.Finite K W] in
lemma Blocked.omit_row {S : Fin (m+1) → Submodule K W} (h : Blocked S D) (l : Fin (m+1)) :
    Blocked (S ∘ l.succAbove) (D ⊔ S l) := by
  intro i j k hij hik hjk
  obtain ⟨L,hL,hout,hr,hs⟩ := h (l.succAbove i) (l.succAbove j) (l.succAbove k)
    (Fin.succAbove_right_injective.ne hij) (Fin.succAbove_right_injective.ne hik)
    (Fin.succAbove_right_injective.ne hjk)
  refine ⟨L,sup_le hL (hout _ (l.succAbove_ne _).symm (l.succAbove_ne _).symm
    (l.succAbove_ne _).symm),fun t ti tj tk => ?_,hr,hs⟩
  exact hout _ (Fin.succAbove_right_injective.ne ti) (Fin.succAbove_right_injective.ne tj)
    (Fin.succAbove_right_injective.ne tk)

lemma Blocked.two {S : Fin 3 → Submodule K W} (h : Blocked S D) :
    finrank K D + 2 ≤ finrank K W := by
  obtain ⟨L,hl,_,he,_⟩ := h 0 1 2 (by decide) (by decide) (by decide)
  exact (he.shrink hl).budget

theorem Blocked.four {S : Fin 4 → Submodule K W} (h : Blocked S D) :
    finrank K D + 4 ≤ finrank K W := by
  by_contra! hsize
  have hc (i : Fin 4) : finrank K ↥(D ⊔ S i) ≤ finrank K D + 1 := by
    have := (h.omit_row i).two
    omega
  have ha : finrank K D < finrank K ↥(D ⊔ S 3) := by
    obtain ⟨L,hl,_,he,_⟩ := h 0 1 3 (by decide) (by decide) (by decide)
    have ht := (he.shrink hl).size
    rw [sup_comm (S 1),← sup_assoc] at ht
    have := one (show D ≤ D ⊔ S 3 from le_sup_left) (hc 1)
    omega
  let T := D ⊔ S 3
  have hu (i : Fin 4) : finrank K ↥(T ⊔ S i) ≤ finrank K T + 1 :=
    one le_sup_left (hc i)
  have pick (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hi : 3 ≠ i) (hj : 3 ≠ j) (hk : 3 ≠ k) :
      Separate T (S j) (S k) ∧
      (Shared T (S i) (S j) ∨ Shared T (S i) (S k) ∨ Shared T (S j) (S k)) := by
    obtain ⟨L,hl,hout,he,hs⟩ := h i j k hij hik hjk
    have hT : T ≤ L := sup_le hl (hout 3 hi hj hk)
    have ht := he.budget
    have htl : T = L := Submodule.eq_of_le_of_finrank_le hT (by unfold T; omega)
    rw [htl]
    exact ⟨he,hs⟩
  have h₁ := pick 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := pick 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := pick 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases h₁.2 with he|he|he
  · exact disjoint h₃.1 (hu _) (hu _) he
  · exact disjoint h₂.1 (hu _) (hu _) he
  exact disjoint h₁.1 (hu _) (hu _) he

theorem Blocked.size (h : Blocked S D) (hm : 4 ≤ m) :
    finrank K D + m ≤ finrank K W := by
  induction m, hm using Nat.le_induction generalizing D with
  | base => exact h.four
  | succ k hk ih =>
    have hh : ∃ i, ¬ S i ≤ D := by
      by_contra! h0
      obtain ⟨L,hl,_,he,_⟩ := h ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
        (by simp) (by simp) (by simp)
      exact he 0 ((sup_le ((h0 _).trans hl) ((h0 _).trans hl)).trans le_sup_left)
    obtain ⟨i,hi⟩ := hh
    have hu := ih (h.omit_row i)
    have ht : D < D ⊔ S i := lt_of_le_not_ge le_sup_left
      (fun he => hi (le_sup_right.trans he))
    have := Submodule.finrank_lt_finrank_of_lt ht
    omega

end Gromov.Curved.Conormal.Overlap
end
