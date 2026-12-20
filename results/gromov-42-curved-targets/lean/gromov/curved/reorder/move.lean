module

public import gromov.curved.reorder.columns

@[expose] public section

/-! The same comparison space works for all three choices of the distinguished row. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Reorder

open Overlap
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (reads raw plane linear_plane CanMove brackets samples atSymbol_field)
open Gromov.Curved.Conormal.Many (localRow acts atom_mem split_plane produce reselect room Room)

theorem can_move (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (hq : slots n + 2 ≤ q) (hl : loss + 5 ≤ 2 * (q - slots n + 2)) (hf : Slice.Freedom p ξ) :
    ∃ (d : ℕ) (B : Board A ξ d), CanMove B.omegaForm := by
  classical
  let m := q - slots n + 2
  obtain ⟨d,r,a,D,hD,hcol⟩ := boards h hn (show m ≤ q - slots n + 2 from le_rfl)
  let F (e : Cut ↪ Fin m) := samples (brackets (D e))
  let g (j : Σ e : Cut ↪ Fin m, ↥(F e)) := j.2.val
  obtain ⟨O,hO,ho⟩ := h.control (by omega) hf g
  let P := O.rangeRestrict
  let S (i : Fin m) := (localRow A ξ r (a i)).map P
  by_contra! hno
  let L (e : Cut ↪ Fin m) := (LinearMap.ker (acts (D e))).map P
  have move (e f : Cut ↪ Fin m) (he : ∀ i, ∃ j, f i = e j) : L e ≤ L f := by
    apply Submodule.map_mono
    apply kernel_mono _ _ (hcol _ _)
    intro l
    obtain ⟨t,ht⟩ := he l
    exact ⟨t,by rw [(hD f).2,(hD e).2,Function.Embedding.trans_apply,
      Function.Embedding.trans_apply,ht]⟩
  have triple (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      let T := L (labels i j k hij hik hjk)
      (∀ t, t ≠ i → t ≠ j → t ≠ k → S t ≤ T) ∧ Separate T (S j) (S k) ∧
        (Shared T (S i) (S j) ∨ Shared T (S i) (S k) ∨ Shared T (S j) (S k)) := by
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
    refine ⟨?_,?_,?_⟩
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
  have hh : Obstructed S ⊥ := by
    intro i j k hij hik hjk
    obtain ⟨ho',hp,hs⟩ := triple i j k hij hik hjk
    refine ⟨_,bot_le,ho',hp,?_,?_,hs⟩
    · apply (triple j i k hij.symm hjk hik).2.1.shrink
      apply move
      intro l
      fin_cases l
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
      exact ⟨2,rfl⟩
    apply (triple k i j hik.symm hjk.symm hij).2.1.shrink
    apply move
    intro l
    fin_cases l
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  have hs := hh.size (by unfold m; omega)
  rw [finrank_bot,zero_add] at hs
  unfold m at hs
  omega

end Gromov.Curved.Conormal.Reorder
end
