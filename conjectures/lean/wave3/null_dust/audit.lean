import wave3.null_dust.flat
noncomputable section
namespace Wave3.Dust
open Gromov.Physics.Einstein.FlatCorrection
open scoped ContDiff

example : OscillatoryRepair := repair

example (A : Coeff) (v : Field) (x : X) :
    energy A v x = ∑ i : I, ∑ j : I, A (.inr (i,j)) x *
      (FreeTori.D v i x * FreeTori.D v j x) := by
  simp [energy,Fintype.sum_sum_type,Fintype.sum_prod_type,principal]

example (A : Coeff) {J : Type} [Fintype J] (m : Channels → J → Mode)
    (l : ℝ) (x : X) (i : I) : vector A m l x i = -defect A (m (some i)) l x := rfl

#print axioms Wave3.Dust.expansion
#print axioms Wave3.Dust.repair
#print axioms Wave3.Dust.finite_beams
#print axioms Wave3.Dust.reactive
#print axioms Wave3.Dust.patch_beams
#print axioms Wave3.Dust.nonlinear
end Wave3.Dust
