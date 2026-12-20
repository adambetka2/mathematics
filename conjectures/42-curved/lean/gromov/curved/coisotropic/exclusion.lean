module

public import gromov.curved.coisotropic.rank
public import gromov.curved.slice.range

@[expose] public section

/-! With at most n restrictions on positive jet variations, a bracket-compatible singular symbol is impossible in every dimension above the threshold. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

open Ambient.Graded
variable {J : Ideal (Symb n q)}

lemma lifts (h : Compatible p ξ J) (hp : Bounded (RingHom.ker p)) (hq : slots n < q)
    (hξ : ξ ≠ 0) (hb : A.B ξ *ᵥ b = 0) (hn : b ≠ 0)
    (ht : Tangent A ξ b J) :
    Lifts A.mat ξ b := by
  have hi (i : Fin n) : ∃ z, A.B ξ *ᵥ z = A.B' ξ i *ᵥ b := by
    let d := (pderiv (R := Pol n q) i).restrictScalars ℚ
    have hh (F) (hf : F ∈ low n q) (hz : F ∈ J) :
        eval₂Hom p ξ (d F) = 0 * eval₂Hom p ξ (d F) := by
      rw [zero_mul]
      exact congrFun (stationary h hp hq hξ hb hn ht hf hz) i
    have hx := ht d d 0 hh
    simp only [zero_mul,sub_zero] at hx
    exact hx
  choose z hz using hi
  have hzm (i) : A.mat *ᵥ z i = 0 := by
    funext l
    rw [← A.right ξ,hz,A.right']; rfl
  have hzd (i j) : Adapter.contract ξ (z i) j = b (Sym2.mk i j) := by
    apply mul_left_cancel₀ A.unit
    rw [← A.left,← A.left' ξ,hz]
  intro u
  refine ⟨∑ i, u i • z i,?_,?_⟩
  · change A.mat.mulVecLin _ = 0
    have hh (i) : A.mat.mulVecLin (z i) = 0 := hzm i
    simp only [map_sum,map_smul,hh,smul_zero,Finset.sum_const_zero]
  · ext j
    rw [map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hzd]
    rfl

theorem exclude (h : Compatible p ξ J) (hp : Bounded (RingHom.ker p))
    (hq : slots n < q) (hξ : ξ ≠ 0) (hb : A.B ξ *ᵥ b = 0) (hn : b ≠ 0)
    (ht : Tangent A ξ b J)
    (hm : FixedBudget n A.mat ξ) : False := by
  have hu := lifts h hp hq hξ hb hn ht
  obtain ⟨t,ht⟩ : ∃ t, b t ≠ 0 := by by_contra! hh; exact hn (funext hh)
  obtain ⟨hbm,hbd⟩ := A.separate _ hb
  let i := t.out.1
  obtain ⟨z,hz,he⟩ := hu (unitRows K i)
  let c := z - (z t / b t) • b
  have hp' : Pairing A.mat ξ b c t := by
    refine ⟨hbm,?_,hbd,ht,?_,?_,.inr hu⟩
    · simp [c,mulVec_sub,mulVec_smul,hz,hbm]
    · simp [c,div_mul_cancel₀ _ ht]
    intro hc
    have hw := congrFun (congrArg (Adapter.contract ξ) hc) t.out.2
    rw [show Adapter.contract ξ c = Adapter.contract (unitRows K i) b by simp [c,hbd,he]] at hw
    exact ht (by simpa [Adapter.contract,unitRows,Pi.single_apply,ite_mul,i,
      Sym2.mk_fst_out_snd_out] using hw)
  exact hp'.fixed_simple hξ hu hm (hq.trans_le A.count)

theorem obstructed (hq : slots n < q) (hξ : ξ ≠ 0) (hf : Slice.Freedom p ξ)
    (hs : SingularTests A.bundle (eval₂Hom p ξ)) : ¬ Iterated p ξ := by
  intro hi
  have hb : Bounded (RingHom.ker p) := by
    by_contra hh; exact hf.no_tests (Conditions.tests (many hh _))
  obtain ⟨b,hb',hn⟩ := hs.kernel
  exact exclude hi hb hq hξ (A := A) hb' hn (tangent_full hb') (hf.fixed A)

end Gromov.Curved.Conormal.Coisotropic
end
