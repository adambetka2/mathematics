module

public import gromov.curved.many.room

@[expose] public section

/-! A finite list of polynomials needs a common finite list of partials for every unrestricted change. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (raw)
variable {ι : Type} [Fintype ι]

lemma finite_list (A : Adapter p ν) (f : ι → Pol n q) :
    ∃ (s : Finset (Universal.Index n q)), (∀ v ∈ s, v.2 ≠ 0) ∧
      ∀ (u : ↥(raw A)) (j : ι),
        u.val (f j) = ∑ v : ↥s, u.val (X (.inl v.val)) * p (Ambient.diff v.val (f j)) := by
  classical
  let S := Finset.univ.biUnion (fun j => (f j).vars)
  let s := S.toLeft.filter (fun t => t.2 ≠ 0)
  refine ⟨s,fun v hv => (Finset.mem_filter.mp hv).2,fun u j => ?_⟩
  let g : ι ⊕ ↥s → Pol n q := Sum.elim f (fun v => X (.inl v.val))
  obtain ⟨τ,_,r,w,hr,hw⟩ := u.property.2 g
  have he (v : ↥s) : u.val (X (.inl v.val)) =
      ∑ k, w k * p (Ambient.diff (r k) (X (.inl v.val))) := hw (.inr v)
  simp_rw [he,Finset.sum_mul]
  rw [Finset.sum_comm,show u.val (f j) = _ from hw (.inl j)]
  apply Finset.sum_congr rfl
  intro k _
  change w k * p (Ambient.diff (r k) (f j)) = _
  by_cases hk : r k ∈ s
  · rw [Finset.sum_eq_single_of_mem (⟨r k,hk⟩ : ↥s) (Finset.mem_univ _)]
    · simp [Ambient.diff,pderiv_X]
    intro v _ hv
    have hh : v.val ≠ r k := fun he => hv (Subtype.ext he)
    simp [Ambient.diff,pderiv_X,hh]
  have hx : Sum.inl (r k) ∉ (f j).vars := by
    intro hm
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_toLeft.mpr
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hm⟩),hr k⟩)
  rw [Ambient.diff,pderiv_eq_zero_of_notMem_vars hx,map_zero,mul_zero]
  symm
  apply Finset.sum_eq_zero
  intro v _
  have hh : v.val ≠ r k := fun he => hk (he ▸ v.property)
  simp [Ambient.diff,pderiv_X,hh]

end Gromov.Curved.Conormal.Many
end
