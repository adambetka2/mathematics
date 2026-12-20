module

public import gromov.curved.many.axes
public import gromov.curved.many.choice
public import gromov.curved.many.plane
public import gromov.curved.many.control

@[expose] public section

/-! Choose the two rows after computing a single space of constraints on the finite union of samples. Changes at the remaining rows have zero response on that triple. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (reads raw plane linear_plane CanMove brackets samples atSymbol_field)

theorem can_move (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (hq : slots n < q) (hl : loss ≤ q - slots n) (hf : Slice.Freedom p ξ) :
    ∃ (d : ℕ) (B : Board A ξ d), CanMove B.omegaForm := by
  classical
  let m := q - slots n + 1
  obtain ⟨d,r,a,D,hD⟩ := family h hn (show m ≤ q - slots n + 1 from le_rfl)
  let F (ij : Pair m) := samples (brackets (D ij))
  let g (j : Σ ij : Pair m, ↥(F ij)) := j.2.val
  obtain ⟨O,hO,ho⟩ := h.control (by omega) hf g
  let S (i : Fin m) := localRow A ξ r (a (some i))
  have hc : finrank K (range O) < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]; unfold m; omega
  obtain ⟨i,j,hij,he⟩ := choose_pair S O hc (by rw [Fintype.card_fin]; unfold m; omega)
  let ij : Pair m := ⟨(i,j),hij⟩
  let C := D ij
  have hr : C.P.row = r := (hD ij).1
  have ha : C.P.axis = (labels ij).trans a := (hD ij).2
  have hs (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : S k ≤ LinearMap.ker (acts C) := by
    intro x hx
    have hu : x.val ∈ quiet A ξ r (a (some k)) := hx
    apply hu.2 C hr.symm
    rw [ha]
    intro t
    change a (some k) ≠ a (labels ij t)
    apply a.injective.ne
    fin_cases t <;> simp [labels,ij,ki,kj]
  obtain ⟨w,hw⟩ := he (LinearMap.ker (acts C)) hs
  have hp (x y : K) : plane x y ∈ (S i ⊔ S j).map (acts C) := by
    have ht := produce C h hn x y
    rw [hr,ha] at ht
    exact ht
  obtain ⟨u,x,y,hu,hxy,he⟩ := cancel O (acts C) hw (hp 1 0) (hp 0 1)
  rw [linear_plane] at he
  obtain ⟨δ,hi,hδ⟩ := ho u hu
  refine ⟨d,C,δ,x,y,hxy,fun l k => ?_⟩
  exact (atSymbol_field (F := brackets C) (v := u.val) δ hi
    (fun f hm => hδ ⟨ij,⟨f,hm⟩⟩) l k).trans (congrFun (congrFun he l) k)

end Gromov.Curved.Conormal.Many
end
