module

public import WeightedPullbacks.Directions

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

variable {c : Assignment a d}

lemma single_plane (l : Fin n) (U : Fin d → Vec n) (i : Fin a) (r : Fin d)
    (hr : c r = some i) (h : ∀ s, s ≠ r → c s = some i → U s = 0) :
    square (U r) ∈ (planes c l U).range := by
  refine ⟨(0, fun j => if i = j then 1 else 0), ?_⟩
  rw [planes_apply, map_zero, zero_add, Finset.sum_eq_single r]
  · simp [coeff, hr]
  · intro s _ hsr
    cases hs : c s with
    | none => simp [coeff]
    | some j =>
      by_cases hj : i = j
      · subst j
        rw [h s hsr hs, show square (0 : Vec n) = 0 by ext; simp [square], smul_zero]
      · simp [coeff,hj]
  · simp

lemma fresh_range (l : Fin n) (U : Fin d → Vec n) (i : Fin a) (r : Fin d)
    (hr : c r = some i) (h : ∀ s, c s = some i → U s = 0) (u : Vec n) :
    (planes c l U).range ≤ (planes c l (Function.update U r u)).range := by
  rintro _ ⟨⟨v,w⟩, rfl⟩
  refine ⟨(v, Function.update w i 0), ?_⟩
  simp only [planes_apply, add_right_inj]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = r
  · subst s
    simp [hr, h r hr, coeff, show square (0 : Vec n) = 0 by ext; simp [square]]
  rw [Function.update_of_ne hs]
  cases hcs : c s with
  | none => rfl
  | some j =>
    by_cases hj : j = i
    · subst j
      simp [h s hcs, show square (0 : Vec n) = 0 by ext; simp [square]]
    · simp [coeff,hj]

lemma weight_rank (l : Fin n) (hc : Used c) (m : ℕ) (hm : m ≤ a) :
    ∃ U : Fin d → Vec n,
      (∀ r i, c r = some i → m ≤ i.val → U r = 0) ∧
        min (n+m) (symDim n 2) ≤ finrank ℝ (planes c l U).range := by
  induction m with
  | zero =>
    refine ⟨0,fun _ _ _ _ => rfl,?_⟩
    have hle : (leading l).range ≤ (planes c l 0).range := by
      rintro _ ⟨v,rfl⟩
      refine ⟨(v,0),?_⟩
      simp [planes_apply, show square (0 : Vec n) = 0 by ext; simp [square]]
    refine le_trans ?_ (Submodule.finrank_mono hle)
    rw [finrank_range_of_inj (leading_inj _),finrank_pi,Fintype.card_fin,add_zero]
    exact min_le_left _ _
  | succ m ih =>
    obtain ⟨U,hu,hU⟩ := ih (by omega)
    by_cases ha : symDim n 2 ≤ finrank ℝ (planes c l U).range
    · exact ⟨U, fun r i hi h => hu r i hi (by omega), le_trans (min_le_right _ _) ha⟩
    obtain ⟨u,hout⟩ := square_outside (planes c l U).range (by omega)
    let i : Fin a := ⟨m,hm⟩
    obtain ⟨r, hr⟩ := hc i
    have h (s : Fin d) (hs : c s = some i) := hu s i hs le_rfl
    let V := Function.update U r u
    have hv : square u ∈ (planes c l V).range := by
      have hh := single_plane l V i r hr (fun s hs he => by
        simpa [V,hs] using h s he)
      simpa [V] using hh
    have hlt : (planes c l U).range < (planes c l V).range :=
      lt_of_le_not_ge (fresh_range l U i r hr h u) (fun hback => hout (hback hv))
    have hrank := Submodule.finrank_lt_finrank_of_lt hlt
    refine ⟨V, ?_, by omega⟩
    intro s j hj hle
    have hs : s ≠ r := by
      rintro rfl
      have hh := Option.some.inj (hr.symm.trans hj)
      subst j
      exact Nat.not_succ_le_self _ hle
    exact (Function.update_of_ne hs _ _).trans (hu s j hj (by omega))

end Wave3.Pullbacks.Frame
end
