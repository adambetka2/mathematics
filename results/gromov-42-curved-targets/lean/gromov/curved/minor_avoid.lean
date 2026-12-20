module

public import gromov.curved.minor_motion

@[expose] public section

/-! Simultaneously discard failure of immersion, two independent dependencies, and tangency at a single dependency. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Module
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set (R n)} {Z : P × R n → Frame n q} {L : P × R n → Rate n q}
    {p : P} {x : R n} {b c : Vec n} {i : Tag n}

variable [FiniteDimensional ℝ P]

theorem dense (hq : n + 2 * Fintype.card (Tag n) ≤ 2*q+1) (hu : 2*n ≤ q)
    (hp : 0 < finrank ℝ P)
    (hZ : ∀ p x, x ∈ O → ContDiffAt ℝ ∞ Z (p,x))
    (hL : ∀ p x, x ∈ O → ContDiffAt ℝ ∞ L (p,x))
    (hm : Directions O (fun z i => Z z (.inl i)))
    (hs : ∀ p x, x ∈ O → Function.Surjective (fderiv ℝ Z (p,x)))
    (hh : ∀ p x, x ∈ O → High Z L (p,x)) :
    Dense {p | ∀ x ∈ O, independent (stack (Z (p,x)) (L (p,x)))} := by
  let U := fun z i => Z z (.inl i)
  let A := ⋃ i, Avoid.regular (incidence U i)
  let B := ⋃ i, ⋃ d, Avoid.regular (joint Z L i d)
  have he : Dense ((Prod.fst '' A) ∪ (Prod.fst '' B))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union,max_lt_iff]
    constructor
    · have ha : dimH (Prod.fst '' A) ≤ dimH A :=
        (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
      apply ha.trans_lt
      unfold A
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ↑(finrank ℝ P - 1)) (iSup_le (fun i => ?_))
        (Nat.cast_lt.mpr (by omega))
      refine (Avoid.regular_dim (incidence U i)).trans ?_
      simp only [finrank_prod,Coords,R,finrank_pi,Fintype.card_fin,finrank_self]
      exact Nat.cast_le.mpr (by omega)
    · have ha : dimH (Prod.fst '' B) ≤ dimH B :=
        (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
      apply ha.trans_lt
      unfold B
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (b := ↑(finrank ℝ P - 1)) (iSup_le (fun i => ?_))
        (Nat.cast_lt.mpr (by omega))
      rw [dimH_iUnion]
      apply iSup_le
      intro d
      refine (Avoid.regular_dim (joint Z L i d)).trans ?_
      simp only [Source,Output,finrank_prod,Vec,Coords,R,finrank_pi,Fintype.card_fin,finrank_self]
      exact Nat.cast_le.mpr (by omega)
  apply he.mono
  intro p h x hx
  apply stack_independent
  · apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    by_contra hn
    obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    let c := (b i)⁻¹ • b
    have hc : c i = 1 := inv_mul_cancel₀ hi
    have hz : columns _ _ (U (p,x)) c = 0 := by
      rw [show c = _ from rfl,map_smul,show columns _ _ (U (p,x)) b = 0 from hb,smul_zero]
    have hU : ∀ r y, y ∈ O → ContDiffAt ℝ ∞ U (r,y) := fun r y hy =>
      contDiffAt_pi.mpr fun j => contDiffAt_pi.mp (hZ r y hy) (.inl j)
    exact h (.inl ⟨(p,x,c),mem_iUnion.mpr ⟨i,regular_incidence hU hm p x hx c i hc hz⟩,rfl⟩)
  intro i b hi hb
  constructor
  · intro c hc he'
    by_contra hn
    exact h (.inr ⟨(p,x,b,c),mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨none,
      singular (hZ p x hx) (hL p x hx) (hs p x hx) hi hc hb he' hn⟩⟩,rfl⟩)
  · intro j hj c hc he'
    exact h (.inr ⟨(p,x,b,c),mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨some j,
      tangent (hZ p x hx) (hL p x hx) (hs p x hx) (hh p x hx) hi hc hb hj he'⟩⟩,rfl⟩)

end Gromov.Curved.Minor
end
