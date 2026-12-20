module

public import gromov.curved.conormal_split

@[expose] public section

/-! At a stationary characteristic there must be two independent normal relations. Either both kill the covector or every motion of the covector lifts. -/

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

structure Pairing (M : Matrix ν (SymSlot n) K) (ξ : Fin n → K)
    (b c : Sym n K) (t : SymSlot n) : Prop where
  first : M *ᵥ b = 0
  second : M *ᵥ c = 0
  ker : contract ξ b = 0
  pivot : b t ≠ 0
  zero : c t = 0
  live : c ≠ 0
  either : contract ξ c = 0 ∨ ∀ u, ∃ z, M *ᵥ z = 0 ∧ contract ξ z = contract u b

lemma separate (b : Sym n K) (h : A.B ξ *ᵥ b = 0) :
    A.mat *ᵥ b = 0 ∧ contract ξ b = 0 := by
  constructor
  · funext i
    rw [← A.right ξ,h]; rfl
  · funext i
    apply (mul_eq_zero.mp _).resolve_left A.unit
    rw [← A.left,h]; rfl

theorem pairs_of (hq : slots n < q) (hξ : ξ ≠ 0)
    (hs : Slow p ξ) (ht : SingularTests A.bundle (eval₂Hom p ξ)) :
    ∃ b c t, Pairing A.mat ξ b c t := by
  obtain ⟨b,hb,hb'⟩ := ht.kernel
  obtain ⟨t,hb0⟩ : ∃ t, b t ≠ 0 := by by_contra! h; exact hb' (funext h)
  obtain ⟨hbm,hbd⟩ := A.separate _ hb
  by_cases hh : ∀ z, A.B ξ *ᵥ z = 0 → z t = 0 → z = 0
  case neg =>
    push Not at hh
    obtain ⟨c,hc,hc0,hc'⟩ := hh
    obtain ⟨hcm,hcd⟩ := A.separate _ hc
    exact ⟨b,c,t,hbm,hcm,hbd,hb0,hc0,hc',.inl hcd⟩
  have hd : Fintype.card (SymSlot n) < Fintype.card (Fin n) + Fintype.card ν := by
    rw [symSlot_card,Fintype.card_fin]; exact lt_of_lt_of_le hq A.count
  have hu (i : Fin n) : ∃ z, A.B ξ *ᵥ z = A.B' ξ i *ᵥ b :=
    lift_simple (A.onto hξ) hd ht (A.flat hs) hb hb0 hh i
  choose z hz using hu
  have hzm (i) : A.mat *ᵥ z i = 0 := by
    funext l
    rw [← A.right ξ,hz,A.right']; rfl
  have hzd (i j) : contract ξ (z i) j = b (Sym2.mk i j) := by
    apply mul_left_cancel₀ A.unit
    rw [← A.left,← A.left' ξ,hz]
  let i := t.out.1
  let c := z i - (z i t / b t) • b
  refine ⟨b,c,t,hbm,?_,hbd,hb0,?_,?_,.inr ?_⟩
  · simp [c,mulVec_sub,mulVec_smul,hzm,hbm]
  · simp [c,div_mul_cancel₀ _ hb0]
  · intro he
    have hu := congrFun (congrArg (contract ξ) he) t.out.2
    exact hb0 (by simpa [c,hbd,hzd,i,Sym2.mk_fst_out_snd_out] using hu)
  · intro u
    refine ⟨∑ i, u i • z i,?_,?_⟩
    · change A.mat.mulVecLin _ = 0
      have hh' (i) : A.mat.mulVecLin (z i) = 0 := hzm i
      simp only [map_sum,map_smul,hh',smul_zero,Finset.sum_const_zero]
    · ext j
      rw [map_sum]
      simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hzd]
      rfl

theorem pairs (hq : slots n < q) (hξ : ξ ≠ 0)
    (hs : Slow p ξ) (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0) :
    ∃ b c t, Pairing A.mat ξ b c t :=
  A.pairs_of hq hξ hs (A.vanish ht)

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
