module

public import ym_mass_gap.opposite.shifted

/-! Equality of the rectangular table under a change of group coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter
open YMMassGap.Torus

namespace YMMassGap.Opposite.Seam
variable {G : Type} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] [MeasurableSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]
  {A : Action G} {β : ℝ}

theorem presentation (e : SU2 ≃ᵐ G) (law : MeasurePreserving e su2Haar ν)
    (mul : ∀ a b, e (a*b) = e a * e b)
    (energy_eq : ∀ a, A.E (e a) = (su2 β).E a)
    (links_eq : ∀ a, A.link (e a) = 0) :
    table A ν = table (su2 β) su2Haar := by
  let f : SU2 →* G := MonoidHom.mk' e mul
  have inv (a) : e a⁻¹ = (e a)⁻¹ := map_inv f a
  have part_eq {W ι : Type} [Fintype W] [Fintype ι] (u : ι → W → W) :
      part A ν u = part (su2 β) su2Haar u := by
    have d := (measurePreserving_arrowCongr' (fun _ : W × ι => su2Haar)
      (fun _ : W × ι => ν) (Equiv.refl _) e fun _ => law).integral_comp'
      (fun U => exp (-(energy A u U)))
    unfold part links
    rw [← d]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change exp (-energy A u (fun i => e (U i))) = exp (-energy (su2 β) u U)
    have h (p i j) : hol u (fun k => e (U k)) p i j = e (hol u U p i j) := by
      simp only [hol,mul,inv]
    simp only [energy,h,energy_eq,links_eq,su2]
  funext a b c t
  unfold table torus
  rw [part_eq]

end YMMassGap.Opposite.Seam
