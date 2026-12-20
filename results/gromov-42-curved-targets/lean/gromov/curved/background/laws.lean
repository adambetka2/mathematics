module

public import gromov.curved.background.program

@[expose] public section

/-! Identities common to a family of actual chart metrics. Differentiating a vanishing identity along a smooth map keeps it in the ideal. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

abbrev Metrics (q : ℕ) := Set (R q → Mat q)
abbrev Data (q : ℕ) := MvPolynomial (Component q × MI q) ℝ
variable {C₀ : Metrics q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

def laws (n : ℕ) (C₀ : Metrics q) : Ideal (Pol n q) :=
  ⨅ m ∈ C₀, ⨅ hm : Metric m, ⨅ O : Set (R n), ⨅ ho : IsOpen O,
    ⨅ o : O, ⨅ F : R n → R q, ⨅ hf : OnPatch O F,
      RingHom.ker (instanceModel hm ho o hf).read.toRingHom

lemma laws_le (hc : m ∈ C₀) (hm : Metric m) (ho : IsOpen O) (o : O) (hf : OnPatch O F) :
    laws n C₀ ≤ RingHom.ker (instanceModel hm ho o hf).read.toRingHom :=
  iInf_le_of_le m (iInf_le_of_le hc (iInf_le_of_le hm (iInf_le_of_le O
    (iInf_le_of_le ho (iInf_le_of_le o (iInf_le_of_le F (iInf_le _ hf)))))))

lemma mem_laws {f : Pol n q} (h : ∀ m ∈ C₀, ∀ (hm : Metric m) (O : Set (R n)) (ho : IsOpen O)
    (o : O) (F : R n → R q) (hf : OnPatch O F), (instanceModel hm ho o hf).read f = 0) :
    f ∈ laws n C₀ := by
  simp only [laws,Submodule.mem_iInf,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  exact h

theorem stable (n : ℕ) (C₀ : Metrics q) : Stable (horizontal q) (laws n C₀) := by
  intro i f hf
  apply mem_laws
  intro m hc hm O ho o F hF
  let W := instanceModel hm ho o hF
  have he : W.read f = 0 := laws_le hc hm ho o hF hf
  change W.read (total q i f) = 0
  rw [← W.rule,he,map_zero]

def values (C₀ : Metrics q) (j : Component q × MI q) (x : C₀ × R q) :=
  atTarget x.1.val j.1 j.2 x.2

def FiniteAlgebra (C₀ : Metrics q) : Prop :=
  ∀ f : ℕ → Data q, ¬AlgebraicIndependent ℝ (fun i => aeval (values C₀) (f i))

def forget (n q : ℕ) : Pol n q →ₐ[ℝ] Data q :=
  aeval (Sum.elim (fun _ => 0) X)

lemma eval_forget {f : Pol n q} (h : ∀ a ∈ f.vars, ∃ j, a = Sum.inr j)
    (hc : m ∈ C₀) (hm : Metric m) (ho : IsOpen O) (o x : O) (hF : OnPatch O F) :
    ((instanceModel hm ho o hF).read f).val x =
      aeval (values C₀) (forget n q f) (⟨m,hc⟩,F x.val) := by
  rw [forget,comp_aeval_apply]
  let L : (C₀ × R q → ℝ) →ₐ[ℝ] ℝ := Pi.evalAlgHom ℝ (fun _ => ℝ) (⟨m,hc⟩,F x.val)
  let W : Fn o →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ => ℝ) x).comp (smoothRing o).val
  change W (aeval (symbolAt hm ho o hF) f) = L (aeval _ f)
  rw [comp_aeval_apply,comp_aeval_apply]
  apply eval₂Hom_congr' rfl _ rfl
  intro a ha _
  obtain ⟨⟨g,b⟩,rfl⟩ := h a ha
  simp only [Sum.elim_inr,aeval_X]
  rfl

end Gromov.Curved.Conormal.Background
end
