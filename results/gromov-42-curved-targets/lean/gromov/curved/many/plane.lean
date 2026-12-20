module

public import gromov.curved.many.row

@[expose] public section

/-! Both members of the separating pencil can be produced using only rows one and two. -/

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

def acts : ↥(raw A) →ₗ[K] Form K := (reads B).comp (raw A).subtype

def localRow (A : Adapter p ν) (ξ : Vec n K) (r : Fin d → ν) (l : ν) :=
  (quiet A ξ r l).comap (raw A).subtype

omit [CharZero K] in
lemma split_plane (x y : K) :
    plane x y = x • (atom K 3 5 - atom K 4 0 - atom K 2 1) +
      y • (atom K 2 3 + atom K 2 4 - atom K 5 1) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [plane,atom,Quadratic.unit]

theorem produce (h : Room A.mat ξ b c t loss) (hn : loss + 8 ≤ n)
    (x y : K) :
    plane x y ∈ (localRow A ξ B.P.row (B.P.axis 1) ⊔
      localRow A ξ B.P.row (B.P.axis 2)).map (acts B) := by
  let S := (localRow A ξ B.P.row (B.P.axis 1) ⊔
      localRow A ξ B.P.row (B.P.axis 2)).map (acts B)
  have he (i : Cut) (a j : Quadratic.I) (hi : i = 1 ∨ i = 2)
      (ha : a = fstCol i ∨ a = sndCol i) : atom K a j ∈ S := by
    obtain ⟨u,hu,hu'⟩ := atom_mem B h hn i a j ha
    refine ⟨⟨u,hu.1⟩,?_,hu'⟩
    rcases hi with rfl|rfl
    · exact Submodule.mem_sup_left hu
    exact Submodule.mem_sup_right hu
  rw [split_plane]
  exact S.add_mem
    (S.smul_mem x (S.sub_mem (S.sub_mem (he 1 3 5 (by decide) (by decide))
      (he 2 4 0 (by decide) (by decide))) (he 1 2 1 (by decide) (by decide))))
    (S.smul_mem y (S.sub_mem (S.add_mem (he 1 2 3 (by decide) (by decide))
      (he 1 2 4 (by decide) (by decide))) (he 2 5 1 (by decide) (by decide))))

end Gromov.Curved.Conormal.Many
end
