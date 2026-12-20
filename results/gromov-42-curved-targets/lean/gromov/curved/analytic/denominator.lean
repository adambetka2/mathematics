module

public import gromov.curved.analytic.tests

@[expose] public section

/-! One denominator and a single finite cover of its failure set in
a neighborhood of any analytic point. The sum of squares is taken only
after specializing the individual equations at real jets. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)

theorem from_tests {I : Ideal (LocalPoly n x)} (ht : Extension.FiniteTests I) :
    ∃ (b : Poly n x) (G : Finset (Check n x)), MvPolynomial.map (project x) b ∈ I ∧
      ∀ᶠ y in 𝓝 x, Covered b G y := by
  classical
  obtain ⟨B,G,H⟩ := ht
  let T := B.image fun a => liftPoly (a.val : LocalPoly n x)
  refine ⟨∑ b ∈ T, b^2,G.image liftCheck,?_,covered_near ?_⟩
  · rw [map_sum]
    apply I.sum_mem
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    rw [map_pow,map_lift,sq]
    exact I.mul_mem_left _ a.property
  intro J hJ hk hb
  let π := (MvPolynomial.map (project x) : Poly n x →+* LocalPoly n x)
  have he : (Ideal.map π J).IsPrime := Ideal.map_isPrime_of_surjective (maps_onto n x) hk
  have hh (a : ↥I) (ha : a ∈ B) : a.val ∈ Ideal.map π J := by
    rw [← map_lift a.val]
    exact Ideal.mem_map_of_mem π (hb _ (Finset.mem_image_of_mem _ ha))
  obtain ⟨z,hz,h⟩ := H _ he hh
  exact ⟨_,Finset.mem_image_of_mem _ hz,lift_holds hk h⟩

instance rational (x : R q) : Algebra ℚ (Stalk x) :=
  ((algebraMap ℝ (Stalk x)).comp (algebraMap ℚ ℝ)).toAlgebra

theorem denominator (hn : 0 < n) (hq : slots n < q) (hm : Metric m) (ha : AnalyticAt ℝ m x) :
    ∃ (b : Poly n x) (G : Finset (Check n x)),
      MvPolynomial.map (project x) b ∈ Extension.ideal (Extension.read (localData hm ha) n) ∧
      ∀ᶠ y in 𝓝 x, Covered b G y :=
  from_tests (Extension.tests (localData hm ha) hn hq)

end Gromov.Curved.Conormal.Analytic
