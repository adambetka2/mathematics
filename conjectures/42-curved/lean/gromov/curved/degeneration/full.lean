module

public import gromov.curved.degeneration.same

@[expose] public section

/-! At an involutive prime containing the symbol minors, a generic displacement cannot have the required kernel jump. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

def Contains (J : Ideal (Symb n q)) :=
  ∀ c d : Weight n q, Normal c → minor U H Sym2.mk c d ∈ J

theorem full (hq : slots n < q) (hu : 2*n ≤ q)
    (hi : Involutive J) (hm : Contains J) (he : RingHom.ker (eval₂Hom p ξ) = J)
    (hz : ξ ≠ 0) (hf : Slice.Freedom p ξ) : False := by
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank hf.no_tests hu)
  have hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J := by
    intro s
    rw [A.sub]
    exact hm _ _ (A.normal_c s)
  have ht : SingularTests A.bundle (eval₂Hom p ξ) :=
    fun s => RingHom.mem_ker.mp (he.symm ▸ hs s)
  obtain ⟨b,hb,hn⟩ := ht.kernel
  have hp : Bounded (RingHom.ker p) := by
    by_contra hh; exact hf.no_tests (Conditions.tests (many hh _))
  have hl := le_of_eq he.symm
  exact lt_irrefl _ (jump (hi.compatible hl) hl hp hq hz (hf.fixed A)
    (positive hb hn) (eval₂Hom p ξ) he)

theorem no_generic (hq : slots n < q) (hu : 2*n ≤ q)
    (hi : Involutive J) (hm : Contains J) (he : RingHom.ker (eval₂Hom p ξ) = J)
    (hz : ξ ≠ 0) (hp : Slice.Fractions (eval₂Hom p ξ))
    {F : Symb n q} (hF : F ∈ J) {v : Fin n → K} (hv : eval₂Hom p v F ≠ 0) :
    ¬Bounded (RingHom.ker p) := by
  intro hb
  obtain ⟨η,E,hE,_,π,hx,hk⟩ := same commute hp (show Involutive (RingHom.ker (eval₂Hom p ξ))
    by rw [he]; exact hi) (F := F) (by rwa [← RingHom.mem_ker,he]) hv
  apply full hq hu hi hm (hk.trans he) _ (Slice.freedom hb hx)
  intro h
  apply hz
  funext i
  have ht : MvPolynomial.X i ∈ RingHom.ker
      (eval₂Hom (π.comp (Slice.base commute p ξ η)) (Slice.moved π ξ η)) := by
    rw [RingHom.mem_ker,eval₂Hom_X',h]; rfl
  rw [hk,RingHom.mem_ker,eval₂Hom_X'] at ht
  exact ht

end Gromov.Curved.Conormal.Degeneration
end
