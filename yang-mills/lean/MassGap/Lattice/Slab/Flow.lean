module

public import MassGap.Lattice.Slab.Series
public import MassGap.Lattice.Slab.Anisotropy

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

variable {b d : ℝ}

theorem rectangle_response (hd : Window d) (hs : d ≤ 1/120) :
    |blocked temporal d - d^2/16| ≤ 60000*d^3 := by
  rw [blocked,mean_eq _ hd]
  refine le_of_tendsto
    ((wilson4DInfExpect_tendsto_cube hd (local_block temporal_local)).sub tendsto_const_nhds).abs
    (eventually_atTop.2 ⟨2,fun _ h => Strip.rectangle_cube h hd.1 hs⟩)

theorem rectangle_positive (hd : Window d) (hs : d ≤ 1/1920000) :
    d^2/32 ≤ blocked temporal d := by
  have hh := (abs_le.mp (rectangle_response hd (by linarith))).1
  linarith only [hh,mul_le_mul_of_nonneg_right hs (sq_nonneg d)]

theorem no_isotropic_fit (hb : Window b) (hd : Window d) (hs : max b d ≤ 1/8192) :
    max b d / 16 ≤ max |blocked spatialPlaqObs d - mean spatialPlaqObs b|
      |blocked temporal d - mean temporal b| := by
  rcases le_total b d with h | h
  · rw [max_eq_right h] at hs ⊢
    exact obstruction hb hd h hs
  rw [max_eq_left h] at hs ⊢
  refine le_trans ?_ (le_max_right _ _)
  have ht := (abs_le.mp (square_response hb).2.1).1
  have hu := le_of_abs_le (square_response hd).2.2
  linarith only [neg_le_abs (blocked temporal d - mean temporal b), ht, hu,
    pow_le_pow_left₀ hd.1.le h 2,mul_le_mul_of_nonneg_right hs hb.1.le,hb.1]

end YMMassGap.Slab
end
