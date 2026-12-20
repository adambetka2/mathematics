module

public import gromov.curved.background.finite
public import gromov.curved.background.manifold

@[expose] public section

/-! The metric entries alone can be used to check the hypothesis. No restriction on source dimension beyond the strict threshold. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {C₀ : Metrics q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Compare

lemma at_standard {g : Tensors q (R q)} (hh : PseudoMetric g) : Metric (g (std q)) := by
  refine ⟨?_,fun y => hh.1.2.1 (std q) y (Set.mem_univ _),
    fun y => hh.2 (std q) y (Set.mem_univ _)⟩
  exact contDiffOn_univ.mp (hh.1.1 (std q))

lemma FiniteMetric.generated (hf : FiniteMetric m) (hm : Metric m) : Generated {m} := by
  obtain ⟨d,g,F,hF⟩ := hf.presentation hm
  let C₀ : Metrics q := {m}
  let l : (R q → ℝ) →ₐ[ℝ] (C₀ × R q → ℝ) :=
    { toFun := fun f w => f w.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨d,fun i => l (g i),F,fun j => ?_⟩
  rw [← comp_aeval_apply,hF]
  funext x
  have he : x.1.val = m := x.1.property
  rw [values,he]
  rfl

theorem finite_metric (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hn : 0 < n) (hq : slots n < q) {g : Tensors q (R q)}
    (hh : PseudoMetric g) (ha : FiniteMetric (g (std q))) :
    ∃ U : Set (M → R q), Generic n q U ∧ Curved.Inverts n g U :=
  global_chart M hn hq hh (at_standard hh) (ha.generated (at_standard hh))

end Gromov.Curved.Conormal.Background
end
