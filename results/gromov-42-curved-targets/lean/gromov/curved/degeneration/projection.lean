module

public import gromov.curved.degeneration.full

@[expose] public section

/-! Any involutive prime with a genuine covector constraint and nonzero covector must restrict arbitrarily high positive map derivatives. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

def baseIdeal (J : Ideal (Symb n q)) : Ideal (Pol n q) := J.comap MvPolynomial.C

def nonzero (J : Ideal (Symb n q)) := ∃ i : Fin n, MvPolynomial.X i ∉ J

def restricts (J : Ideal (Symb n q)) :=
  ∃ F ∈ J, ∃ d, F.coeff d ∉ baseIdeal J

omit [CharZero K] in
lemma projection {p : Pol n q →+* K} (he : RingHom.ker (eval₂Hom p ξ) = J) :
    RingHom.ker p = baseIdeal J := by
  ext a
  rw [← he,baseIdeal,Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker,eval₂Hom_C]

lemma detects {F : Symb n q} {d : Fin n →₀ ℕ} (p : Pol n q →+* K)
    (hd : F.coeff d ∉ RingHom.ker p) : ∃ v, eval₂Hom p v F ≠ 0 := by
  by_contra! hh
  have : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  have he : MvPolynomial.map p F = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [eval_map,map_zero]
    exact hh v
  apply hd
  rw [RingHom.mem_ker,← coeff_map,he]
  rfl

theorem unbounded (hq : slots n < q) (hu : 2*n ≤ q) (hj : J.IsPrime)
    (hi : Involutive J) (hm : Contains J) (hn : nonzero J) (hr : restricts J) :
    ¬Bounded (baseIdeal J) := by
  obtain ⟨K,hK,ψ,hψ,hp⟩ := fraction_at J hj
  have : CharZero K := (RingHom.charZero_iff
    (ψ.comp (algebraMap ℚ (Symb n q))).injective).mp inferInstance
  let p := ψ.comp (MvPolynomial.C : Pol n q →+* Symb n q)
  let ξ := fun i : Fin n => ψ (MvPolynomial.X i)
  have he : ψ = eval₂Hom p ξ := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [eval₂Hom_C]; rfl
    intro i; rw [eval₂Hom_X']
  rw [he] at hψ hp
  obtain ⟨i,hi'⟩ := hn
  have hz : ξ ≠ 0 := fun h => hi' (by rw [← hψ,RingHom.mem_ker,eval₂Hom_X',h]; rfl)
  obtain ⟨F,hF,d,hd⟩ := hr
  rw [← projection hψ] at hd ⊢
  obtain ⟨v,hv⟩ := detects p hd
  exact no_generic hq hu hi hm hψ hz hp hF hv

end Gromov.Curved.Conormal.Degeneration
end
