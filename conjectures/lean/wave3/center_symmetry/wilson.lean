module
public import wave3.center_symmetry.gibbs
public import wave3.center_symmetry.action
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology Set


/-- Finite sets of oriented links in the open spatial box and the time slab. -/
instance activeFintype (N R : ℕ) : Fintype (Box.Inside N R) := (active_finite N R).fintype

/-- Finite Wilson conditional laws. The active variables have density
proportional to the exponential of the sum of the touched plaquette
terms with respect to their product Haar probability measure. -/
def wilson (β : ℝ) (N : ℕ) : Spec N :=
  Box.gibbsSpec N (wilsonAction β N) (wilson_cont β N)
    (wilson_local β N) (wilson_exterior β N)

theorem wilson_mean (β : ℝ) (N R : ℕ) (U : ConfigZ4) {f : Obs} (hf : Continuous f) :
    mean ((wilson β N).K R U) f =
      (∫ X, f (Box.fill U X) * Real.exp (wilsonAction β N R (Box.fill U X))
        ∂piHaar (Box.Inside N R)) /
      (∫ X, Real.exp (wilsonAction β N R (Box.fill U X)) ∂piHaar (Box.Inside N R)) :=
  Box.mean_eq (N := N) (R := R) (w := Box.weight (wilsonAction β N R))
    (wilson_cont β N R).rexp (Box.weight_pos _) hf U

theorem wilson_partition_pos (β : ℝ) (N R : ℕ) (U : ConfigZ4) :
    0 < ∫ X, Real.exp (wilsonAction β N R (Box.fill U X)) ∂piHaar (Box.Inside N R) :=
  Box.avg_pos (N := N) (R := R) (f := Box.weight (wilsonAction β N R))
    (wilson_cont β N R).rexp (Box.weight_pos _) U
end Wave3.Center
