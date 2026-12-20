module

public import gromov.curved.coisotropic.projection

@[expose] public section

/-! A matrix whose nullity does not increase has a polynomial kernel vector with a nonzero specialization. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Matrix LinearMap Module
variable {σ ι R K L : Type} [CommRing R] [Field K] [Field L]
    [Fintype σ] [DecidableEq σ] [Fintype ι] {d : ℕ}

def vector (B : Matrix ι σ R) (r : Fin d → σ) (s : σ → ι ⊕ Fin d) : σ → R :=
  (chart B r s).adjugate *ᵥ (fun i => Sum.elim (fun _ => 0) (fun _ => 1) (s i))

omit [Fintype ι] in
lemma vector_spec {B : Matrix ι σ R} {r : Fin d → σ} {s : σ → ι ⊕ Fin d}
    {ψ : R →+* K} (hd : d ≤ nullity (B.map ψ)) (hs : ψ (chart B r s).det ≠ 0) :
    B.map ψ *ᵥ (ψ ∘ vector B r s) = 0 ∧ ∀ j, ψ (vector B r s (r j)) = ψ (chart B r s).det := by
  obtain ⟨z,hz,hv⟩ := prescribe hd hs (fun _ => 1)
  let y (i : σ) : R := Sum.elim (fun _ => 0) (fun _ => 1) (s i)
  have he : ψ ∘ y = (chart B r s).map ψ *ᵥ z := by
    funext j
    change ψ (Sum.elim (fun _ => (0 : R)) (fun _ => 1) (s j)) =
      ((complete B r).map ψ *ᵥ z) (s j)
    cases s j with
    | inl a => rw [up,hz]; exact map_zero _
    | inr i => rw [down,hv]; exact map_one _
  have hx : ψ ∘ vector B r s = ψ (chart B r s).det • z := by
    have hh : ψ ∘ vector B r s = (chart B r s).adjugate.map ψ *ᵥ (ψ ∘ y) := by
      funext i
      simp only [vector,mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,
        Function.comp_apply,y]
    rw [hh,he,show (chart B r s).adjugate.map ψ = ((chart B r s).map ψ).adjugate from
      ψ.map_adjugate (chart B r s)]
    change ((chart B r s).map ψ).adjugate *ᵥ ((chart B r s).map ψ *ᵥ z) = _
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,RingHom.map_det]; rfl
  refine ⟨by rw [hx,mulVec_smul,hz,smul_zero],fun j => ?_⟩
  change (ψ ∘ vector B r s) (r j) = _
  rw [hx,Pi.smul_apply,hv,smul_eq_mul,mul_one]

theorem section_of_nullity (B : Matrix ι σ R) (ψ : R →+* K) (φ : R →+* L)
    (hl : RingHom.ker φ ≤ RingHom.ker ψ) (hp : 0 < nullity (B.map ψ))
    (hd : nullity (B.map ψ) ≤ nullity (B.map φ)) :
    ∃ v : σ → R, B.map φ *ᵥ (φ ∘ v) = 0 ∧ ψ ∘ v ≠ 0 := by
  obtain ⟨r,s,hs⟩ := choose_chart B ψ rfl
  have ht : φ (chart B r s).det ≠ 0 := fun h => hs (hl h)
  refine ⟨vector B r s,(vector_spec hd ht).1,fun hz => ?_⟩
  have hh := (vector_spec le_rfl hs).2 ⟨0,hp⟩
  exact hs (hh.symm.trans (congrFun hz _))

end Gromov.Curved.Conormal.Coisotropic
end
