module

public import gromov.curved.overlap.edge
public import gromov.curved.overlap.axes
public import gromov.curved.many.control

@[expose] public section

/-! Assemble the triple tests over the actual space of restrictions, keeping the basis of omitted coordinates fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Overlap

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (reads raw plane linear_plane CanMove brackets samples atSymbol_field)
open Gromov.Curved.Conormal.Many (localRow acts atom_mem split_plane produce reselect room Room)

theorem can_move (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (hq : slots n + 2 ≤ q) (hl : loss ≤ q - slots n + 1) (hf : Slice.Freedom p ξ) :
    ∃ (d : ℕ) (B : Board A ξ d), CanMove B.omegaForm := by
  classical
  let m := q - slots n + 2
  obtain ⟨d,r,a,D,hD⟩ := family h hn (show m ≤ q - slots n + 2 from le_rfl)
  let F (e : Cut ↪ Fin m) := samples (brackets (D e))
  let g (j : Σ e : Cut ↪ Fin m, ↥(F e)) := j.2.val
  obtain ⟨O,hO,ho⟩ := h.control (by omega) hf g
  let P := O.rangeRestrict
  let S (i : Fin m) := (localRow A ξ r (a i)).map P
  by_contra! hno
  have hh : Blocked S ⊥ := by
    intro i j k hij hik hjk
    let e := labels i j k hij hik hjk
    let C := D e
    have hr : C.P.row = r := (hD e).1
    have ha : C.P.axis = e.trans a := (hD e).2
    have hei : (layer C 0).map P = S i := by unfold layer; rw [hr,ha]; rfl
    have hej : (layer C 1).map P = S j := by unfold layer; rw [hr,ha]; rfl
    have hek : (layer C 2).map P = S k := by unfold layer; rw [hr,ha]; rfl
    have he (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0)
        (hp : plane x y ∈ (LinearMap.ker P).map (acts C)) : False := by
      obtain ⟨u,hu,hu'⟩ := hp
      have hz : O u = 0 := congrArg Subtype.val (show P u = 0 from hu)
      obtain ⟨δ,hi,hδ⟩ := ho u hz
      apply hno d C
      refine ⟨δ,x,y,hxy,fun l k => ?_⟩
      exact (atSymbol_field (F := brackets C) (v := u.val) δ hi
        (fun f hm => hδ ⟨e,⟨f,hm⟩⟩) l k).trans (congrFun (congrFun hu' l) k)
    refine ⟨(LinearMap.ker (acts C)).map P,bot_le,?_,?_,?_⟩
    · intro t ti tj tk
      apply Submodule.map_mono
      intro x hx
      have hu : x.val ∈ Many.quiet A ξ r (a t) := hx
      apply hu.2 C hr.symm
      rw [ha]
      intro l
      change a t ≠ a (e l)
      apply a.injective.ne
      fin_cases l <;> simp [e,labels,ti,tj,tk]
    · intro w hw
      rw [← hej,← hek,← Submodule.map_sup] at hw
      obtain ⟨z,x,y,hz,hxy,hr⟩ := Many.cancel P (acts C) hw
        (produce C h hn 1 0) (produce C h hn 0 1)
      rw [linear_plane] at hr
      exact he x y hxy ⟨z,hz,hr⟩
    rw [← hei,← hej,← hek]
    exact one_edge C P h hn (he 1 0 (.inl one_ne_zero))
  have hs := hh.size (by unfold m; omega)
  rw [finrank_bot,zero_add] at hs
  unfold m at hs
  omega

end Gromov.Curved.Conormal.Overlap
end
