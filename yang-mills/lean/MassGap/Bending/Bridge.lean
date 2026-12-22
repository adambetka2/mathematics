module

public import MassGap.Bending.Boost
public import MassGap.Bending.Sharp
public import MassGap.Bending.Price
public import MassGap.Bending.Mixture
public import MassGap.Bending.Current

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Real Set Topology MeasureTheory
namespace YMMassGap.Bending

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {X : Type*} [MeasurableSpace X] {S : Spectrum} {m h t b p : ℝ}
    {J : Jet V} {L : ℝ → Submodule ℝ V}

namespace Probe

end Probe

theorem consistency (hx : S.Excited) (hh : 0 < h) (ht : S.cut < t) :
    Tendsto (fun u => Square.contrast S u (2*h*u)) atTop
      (𝓝 (liminf (fun i => Relative.score S h 2 (Return.time t i)) atTop)) := by
  rw [Relative.exact_edge hx hh ht (by decide : 2 ≠ (0:ℕ)),
    show Difference.mask h S.edge ^ 2 = Square.response (2*h*S.edge) by
      unfold Difference.mask Square.response;ring_nf]
  exact Square.calibration S (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

end YMMassGap.Bending
