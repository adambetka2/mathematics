module

public import gromov.curved.reorder.cost

@[expose] public section

/-! Permuting three unused rows preserves the adjugate columns and the kernel of all bracket readings. -/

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

variable {m : ℕ}

lemma choose_axes (hz : ξ ≠ 0) (a : Cut ↪ ν) (ha : ∀ i j, a j ≠ B.P.row i) :
    ∃ B' : Board A ξ d, B'.P.row = B.P.row ∧ B'.P.axis = a ∧ B'.col = B.col := by
  let P := { B.P with axis := a, omit_row := ha }
  obtain ⟨F,hF,hv⟩ := P.frame hz
  exact ⟨⟨P,B.e,B.tag,F,hF,hv,B.detect⟩,rfl,rfl,rfl⟩

theorem boards (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (hm : m ≤ q - slots n + 2) :
    ∃ (d : ℕ) (r : Fin d → ν) (a : Fin m ↪ ν)
      (D : (Cut ↪ Fin m) → Board A ξ d), (∀ ij,
        (D ij).P.row = r ∧ (D ij).P.axis = ij.trans a) ∧
        ∀ e f, (D e).col = (D f).col := by
  classical
  obtain ⟨d,hc,⟨B⟩⟩ := h.board (by omega)
  let r := B.P.row
  have ht := Fintype.card_subtype_compl (fun j => j ∈ Set.range r)
  change _ = Fintype.card ν - Fintype.card (Set.range r) at ht
  have hr := Fintype.card_range_le r
  rw [Fintype.card_fin] at hr
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card {j // j ∉ Set.range r} by
      rw [Fintype.card_fin,ht]
      omega)
  let l := a.trans (Function.Embedding.subtype _)
  have he (ij : (Cut ↪ Fin m)) : ∀ i j, (ij.trans l) j ≠ B.P.row i := by
    intro i j hh
    exact (a (ij j)).property ⟨i,hh.symm⟩
  choose D hD using fun ij => choose_axes B h.ne _ (he ij)
  exact ⟨d,r,l,D,fun e => ⟨(hD e).1,(hD e).2.1⟩,fun e f =>
    (hD e).2.2.trans (hD f).2.2.symm⟩


lemma kernel_mono (C : Board A ξ d) (hc : C.col = B.col)
    (ha : ∀ i, ∃ j, C.P.axis i = B.P.axis j) :
    LinearMap.ker (acts B) ≤ LinearMap.ker (acts C) := by
  have move (i : Quadratic.I) : ∃ j, C.six i = B.six j := by
    obtain ⟨x,hx⟩ := columns i
    obtain ⟨y,hy⟩ := ha x
    rcases hx with rfl|rfl
    · exact ⟨fstCol y, by simp only [Board.six,join_fst,Board.out,hc,hy]⟩
    exact ⟨sndCol y, by simp only [Board.six,join_snd,Board.out,hc,hy]⟩
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  funext i j
  obtain ⟨l,hl⟩ := move i
  obtain ⟨k,hk⟩ := move j
  have he : brackets C i j = brackets B l k := by rw [brackets,brackets,hl,hk]
  change Pencil.atSymbol ξ (brackets C i j) u.val = 0
  rw [he]
  exact congrFun (congrFun hu l) k

end Gromov.Curved.Conormal.Reorder
end
