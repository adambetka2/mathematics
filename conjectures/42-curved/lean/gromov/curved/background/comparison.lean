module

public import gromov.curved.background.laws

@[expose] public section

/-! Independent target observables over a field point would already be independent as functions on the original family of chart metrics. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {C₀ : Metrics q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

lemma read_values (hc : m ∈ C₀) (hm : Metric m) (ho : IsOpen O) (o x : O) (hF : OnPatch O F)
    (f : ℕ → Pol n q) (ht : ∀ i, ∀ a ∈ (f i).vars, ∃ j, a = Sum.inr j)
    (g : MvPolynomial ℕ ℝ) :
    ((instanceModel hm ho o hF).read (aeval f g)).val x =
      aeval (fun i => aeval (values C₀) (forget n q (f i))) g (⟨m,hc⟩,F x.val) := by
  let L : (C₀ × R q → ℝ) →ₐ[ℝ] ℝ := Pi.evalAlgHom ℝ (fun _ => ℝ) (⟨m,hc⟩,F x.val)
  let W : Fn o →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ => ℝ) x).comp (smoothRing o).val
  change W ((instanceModel hm ho o hF).read (aeval f g)) = L (aeval _ g)
  rw [comp_aeval_apply,comp_aeval_apply,comp_aeval_apply]
  exact congrArg (fun z : ℕ → ℝ => aeval z g)
    (funext fun i => eval_forget (ht i) hc hm ho o x hF)

omit [CharZero K] in
lemma independent (hl : laws n C₀ ≤ RingHom.ker p)
    (f : ℕ → Pol n q) (ht : ∀ i, ∀ a ∈ (f i).vars, ∃ j, a = Sum.inr j)
    (ha : letI : Algebra ℝ K := (p.comp C).toAlgebra
          AlgebraicIndependent ℝ (fun i => p (f i))) :
    AlgebraicIndependent ℝ (fun i => aeval (values C₀) (forget n q (f i))) := by
  let _ : Algebra ℝ K := (p.comp C).toAlgebra
  let w : Pol n q →ₐ[ℝ] K := { p with commutes' := fun _ => rfl }
  apply algebraicIndependent_iff.mpr
  intro g hg
  have he : aeval f g ∈ laws n C₀ := by
    apply mem_laws
    intro m hc hm O ho o F hF
    exact Subtype.ext (funext fun x => (read_values hc hm ho o x hF f ht g).trans (congrFun hg _))
  have hz : w (aeval f g) = 0 := hl he
  rw [comp_aeval_apply] at hz
  exact algebraicIndependent_iff.mp ha g hz

theorem finite_algebra (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (ha : FiniteAlgebra C₀) : FiniteTests (laws n C₀) := by
  apply finite_of
  intro P hp hi
  by_contra ht
  have hb : Bounded P := by by_contra hh; exact ht (Conditions.tests (many hh _))
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_minimalPrimes_le hi
  have he := unbounded hn hq hu (stable n C₀) hp ht hQ hl
  obtain ⟨L,hL,w,rfl,_⟩ := fraction_at Q hQ.1.1
  have : CharZero L := (RingHom.charZero_iff
    (w.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨f,_,hi',hf,_⟩ := Degeneration.sequence ∅ hp hb hl he
  exact ha (fun i => forget n q (f i)) (independent ((base_le _).trans hQ.1.2) f
    (fun i a h => ((hf i).2.2 _ h).2) hi')

end Gromov.Curved.Conormal.Background
end
