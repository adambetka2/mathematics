module

public import gromov.curved.coisotropic.exclusion

@[expose] public section

/-! Any polynomial kernel relation over the bracket ideal involving at most the second map jets must vanish in every component at specialization. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

open Ambient.Graded
variable {J : Ideal (Symb n q)} {v : SymSlot n → Symb n q}

omit [CharZero K] in
lemma product_rule {σ ι R : Type} [Fintype σ] [CommRing R] [Algebra ℚ R]
    (ψ : R →+* K) (B : Matrix ι σ R) (y : σ → R)
    (d e : Derivation ℚ R R) (a : K)
    (h : ∀ i, ψ (d ((B *ᵥ y) i)) = a * ψ (e ((B *ᵥ y) i))) :
    (B.map (fun v => ψ (d v) - a * ψ (e v))) *ᵥ (ψ ∘ y) ∈ range (B.map ψ).mulVecLin := by
  refine ⟨fun j => a * ψ (e (y j)) - ψ (d (y j)),?_⟩
  funext i
  have hh := h i
  simp only [mulVec,dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    Finset.mul_sum] at hh
  change ((B.map ψ) *ᵥ _) i = _
  rw [← sub_eq_zero] at hh ⊢
  simp only [mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,← Finset.sum_sub_distrib] at *
  rw [← neg_zero,← hh,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma tangent (A : Adapter p ν) (ξ : Fin n → K)
    (hv : ∀ s, v s ∈ low n q) (hk : ∀ i, (A.bundle *ᵥ v) i ∈ J) :
    Tangent A ξ (eval₂Hom p ξ ∘ v) J := by
  intro d e a h
  apply product_rule _ _ _ d e a
  intro i
  apply h _ _ (hk i)
  exact (low n q).sum_mem fun j _ => (low n q).mul_mem (entries A i j) (hv j)

theorem vanishing (h : Compatible p ξ J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hp : Bounded (RingHom.ker p)) (hq : slots n < q) (hξ : ξ ≠ 0)
    (hm : FixedBudget n A.mat ξ) (hv : ∀ s, v s ∈ low n q)
    (hk : ∀ i, (A.bundle *ᵥ v) i ∈ J) : eval₂Hom p ξ ∘ v = 0 := by
  have hb : A.B ξ *ᵥ (eval₂Hom p ξ ∘ v) = 0 := by
    funext i
    have hh : eval₂Hom p ξ ((A.bundle *ᵥ v) i) = 0 := hl (hk i)
    simpa only [mulVec,dotProduct,map_sum,map_mul,Adapter.B,Matrix.map_apply,
      Function.comp_apply,Pi.zero_apply] using hh
  by_contra hn
  exact exclude h hp hq hξ hb hn (tangent A ξ hv hk) hm

end Gromov.Curved.Conormal.Coisotropic
end
