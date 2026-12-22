module

public import MassGap.Lattice.Slab.Flow

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Fit

variable {K : ℕ} {b d : ℝ}

theorem two_couplings (hd : Window d) (hs : d ≤ 1/120) (hK : 1 ≤ K) :
    |blocked spatialPlaqObs d - trial K d (d^2/4) spatialPlaqObs| ≤ 512*d^2 ∧
    |blocked temporal d - trial K d (d^2/4) temporal| ≤ 60001*d^3 := by
  have hw := trial_window hd
  rw [blocked_spatial]
  constructor
  · rw [abs_le]
    have h := abs_le.mp (space hd hw.2 hK)
    have h' := abs_le.mp (square_response hd).1
    constructor <;> linarith
  · rw [abs_le]
    have h := abs_le.mp (time d hw.1 hK)
    have h' := abs_le.mp (rectangle_response hd hs)
    have hh := mul_le_mul_of_nonneg_right hs (pow_pos hd.1 3).le
    constructor <;> linarith [pow_pos hd.1 3]

def error (d : ℝ) (E : (ConfigZ4 → ℝ) → ℝ) :=
  max |blocked spatialPlaqObs d - E spatialPlaqObs| |blocked temporal d - E temporal|

theorem strict_improvement (hd : Window d) (hs : d ≤ 1/16384) (hK : 1 ≤ K)
    (hb : Window b) (hb' : b ≤ 1/8192) :
    error d (trial K d (d^2/4)) < error d (fun F => mean F b) := by
  have hi := no_isotropic_fit hb hd (max_le hb' (by linarith))
  refine lt_of_lt_of_le ?_ hi
  unfold error
  have hh := two_couplings hd (by linarith) hK
  have h1 := mul_le_mul_of_nonneg_right hs hd.1.le
  have h2 := mul_le_mul_of_nonneg_right hs (sq_nonneg d)
  have h3 := le_max_right b d
  exact max_lt (hh.1.trans_lt (by linarith [hd.1])) (hh.2.trans_lt (by linarith [hd.1]))

end Fit

end YMMassGap.Slab
end
