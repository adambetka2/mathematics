module
public import wave3.free_tori.induction
public import wave3.mixed_hessian.proof

@[expose] public section
noncomputable section
namespace Wave3.FreeTori
theorem cross_swap {m n : ℕ} (h : ExistsCross m n) : ExistsCross n m := by
  obtain ⟨I,J,A,_,_,_,_,_,hi,hj,ha,F,hf⟩ := h
  let ρ := Equiv.sumComm I J
  refine ⟨J,I,A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    hj,hi,ha.trans (Nat.mul_comm m n),fun a => F a ∘ proj ρ,
    fun a => (hf.regular a).pull _ ρ.injective,?_⟩
  intro x g
  obtain ⟨c,hc⟩ := hf.onto (proj ρ x) (fun i j => g j i)
  refine ⟨c,fun i j => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (hc j i)
  apply congrArg (fun t => c a * t)
  exact (congrFun (H_pull (hf.regular a).smooth ρ ρ.injective (.inr i) (.inl j)) x).trans
    (H_sym (hf.regular a).smooth (.inr i) (.inl j) _)

open Wave3.MixedHessian Matrix
theorem cross33 : ExistsCross 3 3 := by
  obtain ⟨F,hf,hd⟩ := cross_free_three
  refine ⟨Fin 3,Fin 3,Block,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,by simp,by simp,by simp [Block],F,hf,?_⟩
  intro x g
  let col : Block ≃ Fin 3 × Fin 3 := Fintype.equivOfCardEq (by simp [Block])
  obtain ⟨c,hc⟩ := vecMul_surjective_iff_isUnit.mpr
    ((mixed col F x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hd col x)))
      (fun a => g (col a).1 (col a).2)
  refine ⟨c,fun i j => ?_⟩
  simpa only [vecMul,dotProduct,mixed,of_apply,Equiv.apply_symm_apply] using
    congrFun hc (col.symm (i,j))

/-- All positive torus dimensions outside De Leo's one-dimensional obstruction. -/
theorem all_pairs (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : ExistsCross m n :=
  cross_generate (cross_swap (cross_all m hm))
    (cross_swap (cross_generate (cross_swap cross23) cross33 m hm)) n hn
end Wave3.FreeTori
