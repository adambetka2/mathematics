module

public import gromov.curved.quadratic.board

@[expose] public section

/-! The three residual minors vanish in the original prime even if the kernel grows after specialization. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν}

namespace Board
variable (B : Board A ξ d)
variable {L : Type} [Field L] (ψ : RingS n q →+* L)

lemma place_inj : Function.Injective B.place := by
  intro i j h
  exact Sum.inr.inj (Sum.inr.inj (B.e.injective h))

lemma two_rows (z : Sym n L) (hz : A.bundle.map ψ *ᵥ z = 0) :
    B.Z.map ψ *ᵥ z = z (B.tag false) • Pi.single (B.place false) 1 +
      z (B.tag true) • Pi.single (B.place true) 1 := by
  funext i
  obtain ⟨i,rfl⟩ := B.e.surjective i
  rcases i with i|i|k
  · rw [B.up,hz]
    simp [place]
  · rw [B.mid,hz]
    simp [place]
  · change (B.Z.map ψ *ᵥ z) (B.place k) = _
    rw [B.down]
    cases k <;> simp [place]

lemma unit_col (k : Bool) :
    (B.Z.map ψ).adjugate *ᵥ Pi.single (B.place k) 1 = ψ ∘ B.col k := by
  funext i
  simp only [mulVec,dotProduct_single_one,Function.comp_apply,col]
  exact (congrArg (fun N => N i (B.place k)) (ψ.map_adjugate B.Z)).symm

lemma reduce (hs : ψ B.Z.det ≠ 0) (ht : SingularTests A.bundle ψ) :
    ∃ a b : L, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ j, a * ψ (B.out j false) + b * ψ (B.out j true) = 0 := by
  obtain ⟨z,hz,hz'⟩ := ht.kernel
  let a := z (B.tag false)
  let b := z (B.tag true)
  have he : ψ B.Z.det • z = a • (ψ ∘ B.col false) + b • (ψ ∘ B.col true) := by
    have hh := congrArg (fun y => (B.Z.map ψ).adjugate *ᵥ y) (B.two_rows ψ z hz)
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_add,mulVec_smul,
      mulVec_smul,B.unit_col,B.unit_col] at hh
    rw [RingHom.map_det]
    exact hh
  refine ⟨a,b,?_,fun j => ?_⟩
  · by_contra! h
    rw [h.1,h.2,zero_smul,zero_smul,add_zero] at he
    exact hz' ((smul_eq_zero.mp he).resolve_left hs)
  have hh := congrArg (fun y => A.bundle.map ψ *ᵥ y) he
  rw [mulVec_smul,hz,smul_zero,mulVec_add,mulVec_smul,mulVec_smul] at hh
  rw [out,out,eval_mul,eval_mul]
  exact congrFun hh.symm _

theorem minors {J : Ideal (RingS n q)} (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → F ∈ J) : ∀ i, minor B.six i ∈ J := by
  obtain ⟨E,hE,w,hw,_⟩ := fraction_at J hp
  have hs : w B.Z.det ≠ 0 := fun he => B.determinant (hl (by rw [← hw]; exact he))
  have hh : SingularTests A.bundle w := by
    intro s
    rw [← RingHom.mem_ker,hw,A.sub]
    exact ht _ (.start _ _ (A.normal_c s))
  obtain ⟨a,b,hu,h⟩ := B.reduce w hs hh
  have hd (i j) : B.out i false * B.out j true - B.out i true * B.out j false ∈ J := by
    rw [← hw,RingHom.mem_ker,map_sub,map_mul,map_mul]
    rcases hu with ha|hb
    · apply (mul_eq_zero.mp _).resolve_left ha
      linear_combination w (B.out j true) * h i - w (B.out i true) * h j
    apply (mul_eq_zero.mp _).resolve_left hb
    linear_combination w (B.out i false) * h j - w (B.out j false) * h i
  intro i
  fin_cases i
  · exact hd 0 1
  · exact hd 0 2
  exact hd 1 2

end Board

end Gromov.Curved.Conormal.Quadratic
end
