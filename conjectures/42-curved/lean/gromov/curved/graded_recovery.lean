module

public import gromov.curved.graded_adjoint

@[expose] public section

/-! The finite adjoint calculation rules out a nonzero residual density value. Graded finiteness upgrades this to an actual multiplier. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}


open Gromov.Jets Gromov.Curved.Symbol Gromov.Curved.Adjoint
open Descent

variable {n q : ℕ} {W : Type} [AddCommGroup W] [Module R W]
    {D' : Fin n → Derivation ℚ R R} {L : Fin n → W →+ W} {S : Submodule R W} {X : Fin q → MI n → R}
    {Z : SymSlot n → MI n → W} {B : ℕ → Subring R}
    {K : Type} [Field K] [CharZero K]

theorem residual (hq : slots n < q)
    (A : AdjointData D' L S X Z B)
    (p : R →+* K) (hp : ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v)
    (h : Free p X B) (s : SymSlot n) :
    atZero Z s ∈ sat (S ⊔ RingHom.ker p • (⊤ : Submodule R W)) (RingHom.ker_isPrime p) := by
  classical
  let k := side n
  let v : Cols n k → W := fun t => Z t.1 (coord t.2)
  choose w hw he using fun i : Rows n q k => prolong A i.1 (coord i.2)
  choose b hb hb' using fun i => (hw i).collect
  let M := fun (i : Rows n q k) (t : Cols n k) => top X i t + b i t
  have heq (i : Rows n q k) : ∑ t, M i t • v t ∈ S := by
    simp only [M,v,add_smul,Finset.sum_add_distrib,decode,hb']
    exact he i
  obtain ⟨d,hd,u,f,hf,hu⟩ := Descent.lift p hp M (base s)
    (fun e he => recover hq (Adjoint.triangular h b hb) e he s)
  refine ⟨d,hd,?_⟩
  change d • v (base s) ∈ _
  rw [multiply_row M v _ _ _ _ hu]
  exact Submodule.add_mem_sup (S.sum_mem fun i _ => S.smul_mem _ (heq i))
    (Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul (hf t) Submodule.mem_top)

omit [Algebra ℚ R] in
lemma fraction_at (P : Ideal R) (hp : P.IsPrime) :
    ∃ (K : Type) (_ : Field K) (p : R →+* K), RingHom.ker p = P ∧
      ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v := by
  let K := FractionRing (R ⧸ P)
  let p := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
  have he : RingHom.ker p = P := by
    ext x
    rw [RingHom.mem_ker,← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) K)
  refine ⟨K,inferInstance,p,he,fun v => ?_⟩
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective (R ⧸ P) v
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective d
  have hn : p d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ P) K)).mpr
    (nonZeroDivisors.ne_zero hd)
  exact ⟨d,a,hn,(mul_div_cancel₀ _ hn).symm⟩

namespace Ambient.Graded

theorem at_infinity {P : Ideal (Pol n q)} (hq : slots n < q) (hp : P.IsPrime)
    (h : I n q ≤ P) (hs : Stable (horizontal q) P) (hm : mobile P) : AtInfinity P := by
  obtain ⟨K,hK,p,rfl,hp'⟩ := fraction_at P hp
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  apply characteristic hp hs h
  intro s
  change cell q s 0 ∈ _
  rw [unit_eq]
  exact Submodule.smul_mem _ _ (residual hq (data n q) p hp' (freedom p hm) s)

end Ambient.Graded

end Gromov.Curved.Conormal
end
