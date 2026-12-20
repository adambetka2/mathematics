module

public import gromov.curved.conormal_budget

@[expose] public section

/-! Apply the field-derivative budget separately to the first jet and to the nonpivot second derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}
namespace Adapter

open Module LinearMap

lemma unit_diff (r l : Fin q) (i j : Fin n) :
    diff (r,unitMI i) (U l j) = if (r,i) = (l,j) then 1 else 0 := by
  simp [diff,U,coord,pderiv_X,Pi.single_apply,Universal.unit_inj,eq_comm]

lemma rank (h : ¬Tests (RingHom.ker p)) (hq : 2*n ≤ q) : full p := by
  let M := Matrix.of fun r i => p (U r i)
  have he : Budget n M := budget_of p h U (fun r i => (r,unitMI i))
    (fun _ i => by simpa using inc_ne 0 i) (fun _ _ => 1) (fun _ _ => one_ne_zero)
    (fun r i l j => by simp [unit_diff,apply_ite p])
  apply (injective_iff_map_eq_zero M.mulVecLin).mpr
  intro b hb
  by_contra hn
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by by_contra! h; exact hn (funext h)
  let g : Matrix (Fin q) (Fin n) K →ₗ[K] (Fin q → K) := {
    toFun := fun B => B *ᵥ b
    map_add' := fun _ _ => add_mulVec _ _ _
    map_smul' := fun _ _ => smul_mulVec _ _ _ }
  have hg : Function.Surjective g := by
    intro w
    refine ⟨Matrix.of fun r j => if j = i then w r / b i else 0,?_⟩
    ext r
    simp [g,mulVec,dotProduct,ite_mul,div_mul_cancel₀ _ hi]
  obtain ⟨obs,ho⟩ := he
  have ha := output_bound obs g hg (range M.mulVecLin) (fun B hB => by
    obtain ⟨δ,hδ⟩ := ho B hB
    exact ⟨_,(differentiate δ hδ b hb).symm⟩)
  have hc := one_loss M.mulVecLin b hn hb
  rw [finrank_pi,Fintype.card_fin] at ha hc
  omega

lemma diff_U (l r : Fin q) (t : SymSlot n) (i : Fin n) :
    diff (l,pairIndex t) (U r i) = 0 := by
  have hv : unitMI i ≠ pairIndex t := Universal.unit_ne_pair _ _ _
  simp [diff,U,coord,pderiv_X,hv]

lemma diff_H (l r : Fin q) (t : SymSlot n) (i j : Fin n) :
    diff (l,pairIndex t) (H r i j) = if r = l ∧ Sym2.mk j i = t then 1 else 0 := by
  have hu (a k) : pderiv (.inl (l,pairIndex t)) (U a k) = (0 : Pol n q) := diff_U _ _ _ _
  simp [diff,H,Γ,coord,gamma,pderiv_X,hu,Pi.single_apply,Universal.double_slot]

def weight (s : SymSlot n) (K : Type) [Field K] : K :=
  if s.out.1 = s.out.2 then 1 else 2

omit [CharZero K] in
lemma diff_Z (l r : Fin q) (t s : SymSlot n) :
    p (diff (l,pairIndex t) (Z r (.inr s))) =
      if r = l ∧ s = t then weight s K else 0 := by
  rw [Z_right]
  have h (i j : Fin n) : pderiv (.inl (l,pairIndex t)) (H r i j) =
      (if r = l ∧ Sym2.mk j i = t then (1:Pol n q) else 0) := diff_H _ _ _ _ _
  by_cases hd : s.out.1 = s.out.2
  · rw [ite_eq_left hd,add_zero]
    simp only [diff,h,Sym2.eq_swap (a := s.out.2),Sym2.mk_fst_out_snd_out,weight,
      ite_eq_left hd,apply_ite p,map_one,map_zero]
  · rw [ite_eq_right hd]
    simp only [diff,map_add,h,Sym2.eq_swap (a := s.out.2),Sym2.mk_fst_out_snd_out,weight,
      ite_eq_right hd,apply_ite p,map_one,map_zero]
    split <;> norm_num

lemma normal_Z (l : ν) (s : SymSlot n) :
    A.normalEntry l s = ∑ r, A.normal l r * Z r (.inr s) := by
  simp [normalEntry,Z,pair,unitRows,Finset.sum_apply,Pi.single_apply]

lemma frozen_normal (l k : ν) (t : SymSlot n) (r : Fin q) :
    diff (A.index k,pairIndex t) (A.normal l r) = 0 :=
  (A.fn l r).1 ((pderiv (.inl (A.index k,pairIndex t)) :
    Derivation ℝ (Pol n q) (Pol n q)).restrictScalars ℚ) (fun _ _ => diff_U _ _ _ _)

lemma entry_change [DecidableEq ν] (k : ν) (t : SymSlot n) (l : ν) (s : SymSlot n) :
    p (diff (A.index k,pairIndex t) (A.normalEntry l s)) =
      if (k,t) = (l,s) then p A.scale * weight s K else 0 := by
  rw [normal_Z]
  have hz (r) : pderiv (.inl (A.index k,pairIndex t)) (A.normal l r) = 0 :=
    A.frozen_normal l k t r
  have he (r) : p (pderiv (.inl (A.index k,pairIndex t)) (Z r (.inr s))) =
      if r = A.index k ∧ s = t then weight s K else 0 := diff_Z _ _ _ _
  simp only [diff,map_sum,pderiv_mul,hz,zero_mul,zero_add,map_mul,he]
  rw [Finset.sum_eq_single_of_mem (A.index k) (Finset.mem_univ _)]
  · rw [A.pivot]
    by_cases h₁ : k = l
    · subst k
      simp only [ite_true,Prod.mk.injEq,true_and,eq_comm (a := t) (b := s),mul_ite,mul_zero]
    · simp [h₁,Ne.symm h₁]
  · intro j _ hj
    simp [hj]

lemma prescribe_mat : Prescribe p A.normalEntry := by
  classical
  have hdeg (t : SymSlot n) : pairIndex t ≠ 0 := inc_ne _ _
  refine prescribe p A.normalEntry (fun k t => (A.index k,pairIndex t))
    (fun _ t => hdeg t) (fun _ s => p A.scale * weight s K) (fun k s => mul_ne_zero A.unit ?_) A.entry_change
  · unfold weight
    split <;> norm_num

lemma with_control {d : ℕ} (h : Control p ∅ d) : Budget d A.mat :=
  Prescribe.budget p A.prescribe_mat h

lemma affordable (h : ¬Tests (RingHom.ker p)) : Budget n A.mat :=
  A.with_control ((control_or_test p n ∅).resolve_left h)

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
