import analytic_immersions.general
open Wave3.Warp
open scoped ContDiff
example {m : ℕ} (a : Speed) (f : Fin m → Speed) :
    ∃ F : Option (Fin m) → X m → ℝ × ℝ,
      (∀ i, ContDiff ℝ ω (F i)) ∧ (∀ x y, Translates x y → ∀ i, F i y = F i x) ∧
      ∀ x v, (∑ i, energy (F i) x v) =
        (a.f x.1 * v.1)^2 + ∑ i, ((f i).f x.1 * v.2 i)^2 := warped a f

#print axioms Wave3.Warp.warped
#print axioms Wave3.Warp.dimension
#print axioms Wave3.Warp.realAnalyticTorusImmersion_add
#print axioms Wave3.Warp.analytic_plane_waves
#print axioms Wave3.Warp.analytic_twisted_warped_block
#print axioms Wave3.Warp.analytic_twisted_warped_sum
#print axioms Wave3.Warp.analytic_arbitrary_flat_torus
#print axioms Wave3.Warp.analytic_flat_plus_waves
