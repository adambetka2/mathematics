module

public import gromov.curved.background.comparison
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-! A finite list of common generators suffices. They need not be coordinates or polynomials in the coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {C₀ : Metrics q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

def Generated (C₀ : Metrics q) : Prop :=
  ∃ (d : ℕ) (g : Fin d → C₀ × R q → ℝ)
    (F : Component q × MI q → MvPolynomial (Fin d) ℝ),
      ∀ j, aeval g (F j) = values C₀ j

theorem Generated.finite_algebra (hg : Generated C₀) : FiniteAlgebra C₀ := by
  obtain ⟨d,g,F,hF⟩ := hg
  intro f ha
  have hh (i : ℕ) : aeval g (aeval F (f i)) = aeval (values C₀) (f i) := by
    rw [comp_aeval_apply,funext hF]
  have hi : AlgebraicIndependent ℝ (fun i => aeval F (f i)) := by
    apply AlgebraicIndependent.of_comp (aeval g)
    simpa only [Function.comp_def,hh] using ha
  have hc := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_nat] at hc
  exact (Cardinal.mk_lt_aleph0 (Fin d)).not_ge hc

end Gromov.Curved.Conormal.Background
end
