module
public import wave3.homotopy_classes.sum_cross
public import wave3.homotopy_classes.mixed
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


lemma cross_seed {n : ℕ} (hn : 2 ≤ n) (hs : Seed n) : CrossNull (Fin n) := by
  obtain ⟨U,V,N,C,hw,_,h⟩ := mixed_deform hn hs
  exact CrossNull.of_seed hw ⟨C,h⟩

lemma cross_fin (n : ℕ) (hn : 2 ≤ n) : CrossNull (Fin n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 2
    · subst n; exact cross_seed hn seed2
    by_cases k : n = 3
    · subst n; exact cross_seed hn seed3
    have hu := (cross_seed (by decide) seed2).sum (ih (n-2) (by omega) (by omega))
    exact hu.transport (Fintype.equivOfCardEq (by simp; omega))

theorem cross_null (n : ℕ) (hn : 2 ≤ n) (I : Type) [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = n) :
    ∃ W : (Fin 2 × I) → Space (Fin 2 ⊕ I) → ℝ, (∀ j, Periodic (W j)) ∧
      Null (fun x => Matrix.of fun i j : Fin 2 × I => H (W i) (.inl j.1) (.inr j.2) x) :=
  (cross_fin n hn).transport (Fintype.equivOfCardEq (by rw [Fintype.card_fin,hI]))
end Wave3.Classes
