module
public import wave3.free_tori.induction
public import wave3.free_tori.three

@[expose] public section
noncomputable section
namespace Wave3.FreeTori

/-- Smooth free periodic maps in every positive dimension, at the exact
critical target size. -/
theorem gromov22 : Gromov22 := all_of_three three

theorem standard_torus (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : Fin (n*(n+3)/2) → Space (Fin n) → ℝ, Free F := by
  obtain ⟨I,A,_,_,_,hi,ha,F,hf⟩ := gromov22 n hn
  let ρ := Fintype.equivFinOfCardEq hi
  let e := (Fintype.equivFinOfCardEq ha).symm
  have H := hf.relabel ρ
  refine ⟨fun i => F (e i) ∘ proj ρ,fun i => H.regular (e i),?_⟩
  intro x g h hs
  obtain ⟨c,hc,hd⟩ := H.onto x g h hs
  refine ⟨c ∘ e,fun i => ?_,fun i j => ?_⟩
  · exact (e.sum_comp (fun a => c a * D (F a ∘ proj ρ) i x)).trans (hc i)
  · exact (e.sum_comp (fun a => c a * Wave3.FreeTori.H (F a ∘ proj ρ) i j x)).trans (hd i j)
end Wave3.FreeTori
