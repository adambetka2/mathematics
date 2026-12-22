module

public import Gromov.Physics.Transition.Rows
public import Gromov.Physics.Projected.Channels

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

def recoverAll (t : ℝ) (a : State) : State :=
  let n := recoverN t a
  let y := t*a 9 + a 3/8 - 3*a 8/2
  let z := -a 3/2
  ![a 0,a 5,a 6,a 9,n,a 2+8*n,y,z,
    -t*a 5 - 3*n - 2*z + 3*a 4 - 2*y,
    t*a 0 + 2*t^2*n + 3*a 1 + 12*n]

theorem recovery (t : ℝ) (w : State) (i : Fin 10) :
    recoverAll t (sample t w) i = weights t i * coordinates t w i := by
  simp only [recoverAll, recoverN_exact]
  fin_cases i <;> simp [sample,weights,coordinates] <;> ring

def third (t : ℝ) : State →ₗ[ℝ] State where
  toFun := recoverAll t
  map_add' w v := by
    funext i
    fin_cases i <;> simp [recoverAll,recoverN] <;> ring
  map_smul' c w := by
    funext i
    fin_cases i <;> simp [recoverAll,recoverN] <;> ring

def fourth (t : ℝ) : State →ₗ[ℝ] State where
  toFun := coordinates t
  map_add' w v := by
    funext i
    fin_cases i <;> simp [coordinates,sample] <;> ring
  map_smul' c w := by
    funext i
    fin_cases i <;> simp [coordinates,sample] <;> ring

def D3 (t : ℝ) : CMat := LinearMap.toMatrix' (third t)
def D4 (t : ℝ) : CMat := LinearMap.toMatrix' (fourth t)

theorem D3_exact (t : ℝ) (w : State) :
    D3 t *ᵥ (A t 0 *ᵥ w) = fun i => weights t i * coordinates t w i := by
  rw [read_centre,D3,LinearMap.toMatrix'_mulVec]
  exact funext (recovery t w)

theorem D4_exact (t : ℝ) (w : State) :
    D4 t *ᵥ w = coordinates t w := by
  rw [D4,LinearMap.toMatrix'_mulVec]
  rfl

theorem D3_smooth (i j : Fin 10) : ContDiff ℝ ∞ (fun t => D3 t i j) := by
  change ContDiff ℝ ∞ (fun t => recoverAll t (Pi.single j 1) i)
  fin_cases i <;> simp [recoverAll,recoverN] <;> fun_prop (disch := intro; positivity)

theorem D4_smooth (i j : Fin 10) : ContDiff ℝ ∞ (fun t => D4 t i j) := by
  change ContDiff ℝ ∞ (fun t => coordinates t (Pi.single j 1) i)
  fin_cases i <;> simp [coordinates,sample] <;> fun_prop

end Gromov.Physics.Sensors
