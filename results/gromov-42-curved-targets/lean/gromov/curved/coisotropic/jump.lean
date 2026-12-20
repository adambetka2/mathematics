module

public import gromov.curved.coisotropic.section_result
public import gromov.curved.coisotropic.syzygy

@[expose] public section

/-! Compare the kernel dimensions at a prime and at its specialization. No hypothesis on their size or difference is needed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

open Ambient.Graded
variable {J : Ideal (Symb n q)} {L : Type} [Field L]

omit [CharZero K] in
lemma positive {ι σ : Type} [Fintype σ] {M : Matrix ι σ K} {z : σ → K}
    (h : M *ᵥ z = 0) (hn : z ≠ 0) : 0 < nullity M := by
  let v : ker M.mulVecLin := ⟨z,h⟩
  let _ : Nontrivial (ker M.mulVecLin) := ⟨⟨v,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  exact finrank_pos

omit [CharZero K] in
lemma local_column {R ι σ : Type} [CommRing R] [Algebra ℚ R]
    [Fintype σ] [DecidableEq σ] [Fintype ι] (T : Subalgebra ℚ R)
    (B : Matrix ι σ R) (ψ : R →+* K) (φ : R →+* L)
    (hB : ∀ i j, B i j ∈ T)
    (hl : RingHom.ker φ ≤ RingHom.ker ψ) (hp : 0 < nullity (B.map ψ))
    (hd : nullity (B.map ψ) ≤ nullity (B.map φ)) :
    ∃ v : σ → R, (∀ s, v s ∈ T) ∧ (∀ i, (B *ᵥ v) i ∈ RingHom.ker φ) ∧ ψ ∘ v ≠ 0 := by
  let M : Matrix ι σ T := Matrix.of fun i j => ⟨B i j,hB i j⟩
  let ρ := T.val.toRingHom
  have he : RingHom.ker (φ.comp ρ) ≤ RingHom.ker (ψ.comp ρ) :=
    fun f hf => hl (show ρ f ∈ RingHom.ker φ from hf)
  obtain ⟨v,hv,hn⟩ := section_of_nullity M (ψ.comp ρ) (φ.comp ρ) he hp hd
  refine ⟨ρ ∘ v,fun i => (v i).property,fun i => ?_,hn⟩
  rw [RingHom.mem_ker]
  simp only [mulVec,dotProduct,map_sum,map_mul,Function.comp_apply]
  exact congrFun hv i

theorem jump (h : Compatible p ξ J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hp : Bounded (RingHom.ker p)) (hq : slots n < q) (hξ : ξ ≠ 0)
    (hm : FixedBudget n A.mat ξ) (hb : 0 < nullity (A.B ξ))
    (φ : Symb n q →+* L) (hφ : RingHom.ker φ = J) :
    nullity (A.bundle.map φ) < nullity (A.B ξ) := by
  by_contra! hd
  have hl' : RingHom.ker φ ≤ RingHom.ker (eval₂Hom p ξ) := by rwa [hφ]
  obtain ⟨v,hv,hk,hn⟩ := local_column (low n q) A.bundle (eval₂Hom p ξ) φ
    (entries A) hl' hb hd
  rw [hφ] at hk
  exact hn (vanishing h hl hp hq hξ hm hv hk)

lemma obstruction (hq : slots n < q) (hξ : ξ ≠ 0) (hf : Slice.Freedom p ξ)
    (hJ : J.IsPrime) (hi : Involutive J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) :
    ∃ (L : Type) (_ : Field L) (φ : Symb n q →+* L), RingHom.ker φ = J ∧
      0 < nullity (A.bundle.map φ) ∧ nullity (A.bundle.map φ) < nullity (A.B ξ) := by
  have hp : Bounded (RingHom.ker p) := by
    by_contra hh; exact hf.no_tests (Conditions.tests (many hh _))
  obtain ⟨E,hE,w,hw,_⟩ := fraction_at J hJ
  have hu : SingularTests A.bundle w := fun s => by rw [← RingHom.mem_ker,hw]; exact hs s
  have hv : SingularTests A.bundle (eval₂Hom p ξ) := fun s => hl (hs s)
  obtain ⟨z,hz,hz'⟩ := hu.kernel
  obtain ⟨y,hy,hy'⟩ := hv.kernel
  exact ⟨E,hE,w,hw,positive hz hz',jump (hi.compatible hl) hl hp hq hξ
    (hf.fixed A) (positive hy hy') w hw⟩

end Gromov.Curved.Conormal.Coisotropic
end
