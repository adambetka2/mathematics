module

public import gromov.curved.many.board

@[expose] public section

/-! One shared normal coordinate and any two others among all the unused coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)


abbrev Pair (m : ℕ) := {ij : Fin m × Fin m // ij.1 ≠ ij.2}

variable {m : ℕ}

def labels (ij : Pair m) : Cut ↪ Option (Fin m) where
  toFun := ![none,some ij.val.1,some ij.val.2]
  inj' := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [ij.property,Ne.symm ij.property]

theorem family (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (hm : m ≤ q - slots n + 1) :
    ∃ (d : ℕ) (r : Fin d → ν) (a : Option (Fin m) ↪ ν)
      (D : Pair m → Board A ξ d), ∀ ij,
        (D ij).P.row = r ∧ (D ij).P.axis = (labels ij).trans a := by
  classical
  obtain ⟨d,hc,⟨B⟩⟩ := h.board (by omega)
  let r := B.P.row
  have ht := Fintype.card_subtype_compl (fun j => j ∈ Set.range r)
  change _ = Fintype.card ν - Fintype.card (Set.range r) at ht
  have hr := Fintype.card_range_le r
  rw [Fintype.card_fin] at hr
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin m)) ≤ Fintype.card {j // j ∉ Set.range r} by
      rw [Fintype.card_option,Fintype.card_fin,ht]
      omega)
  let l := a.trans (Function.Embedding.subtype _)
  have he (ij : Pair m) : ∀ i j, ((labels ij).trans l) j ≠ B.P.row i := by
    intro i j hh
    exact (a (labels ij j)).property ⟨i,hh.symm⟩
  choose D hD using fun ij => reselect B h.ne _ (he ij)
  exact ⟨d,r,l,D,hD⟩

end Gromov.Curved.Conormal.Many
end
