module

public import gromov.curved.background.christoffel

@[expose] public section

/-! From a finite differential algebra containing the metric entries to one polynomial presentation of the entire connection tower. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open scoped ContDiff Manifold
open Gromov.Jets Ambient Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {q : ℕ} {m : R q → Mat q} {A : Subalgebra ℝ (R q → ℝ)}

open MvPolynomial
def FiniteMetric (m : R q → Mat q) : Prop :=
  ∃ A : Subalgebra ℝ (R q → ℝ), A.FG ∧ Closed A ∧ ∀ i j, entry m i j ∈ A

theorem FiniteMetric.presentation (h : FiniteMetric m) (hm : Metric m) :
    ∃ (d : ℕ) (g : Fin d → R q → ℝ) (F : Component q × MI q → MvPolynomial (Fin d) ℝ),
      ∀ j, aeval g (F j) = atTarget m j.1 j.2 := by
  obtain ⟨A,hA,hc,he⟩ := h
  obtain ⟨s,hs,hh⟩ := Subalgebra.fg_def.mp (fg_larger m hA)
  obtain ⟨d,g,rfl⟩ := hs.fin_embedding
  rw [Algebra.adjoin_range_eq_range_aeval] at hh
  have ht (j : Component q × MI q) : atTarget m j.1 j.2 ∈ (aeval (R := ℝ) g).range := by
    rw [hh]
    exact all_orders hm hc he _ _
  choose F hF using fun j => AlgHom.mem_range _ |>.mp (ht j)
  exact ⟨d,g,F,hF⟩

theorem of_generators {s : Set (R q → ℝ)} (hs : s.Finite) (ha : ∀ f ∈ s, ContDiff ℝ ∞ f)
    (hd : ∀ i f, f ∈ s → partialF i f ∈ Algebra.adjoin ℝ s)
    (he : ∀ i j, entry m i j ∈ Algebra.adjoin ℝ s) : FiniteMetric m :=
  ⟨_,Subalgebra.fg_def.mpr ⟨s,hs,rfl⟩,closed_adjoin ha hd,he⟩

end Gromov.Curved.Conormal.Background
end
