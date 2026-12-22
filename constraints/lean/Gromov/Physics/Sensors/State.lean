module

public import Gromov.Physics.Sensors.Operators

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

def omegaR (r : ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) (i j : Fin 3) : ℝ :=
  (1/2) * (r⁻¹ * pderiv i (fun q => Y q j) x - r⁻¹ * pderiv j (fun q => Y q i) x)

def state (r : ℝ) (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) : State :=
  ![N x, r⁻¹ * pderiv 0 N x, r⁻¹ * pderiv 1 N x, r⁻¹ * pderiv 2 N x,
    Y x 0, Y x 1, Y x 2, omegaR r Y x 0 1, omegaR r Y x 0 2, omegaR r Y x 1 2]

lemma state_eq (r : ℝ) (hr : 0 < r) (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3)
    (hn : ContDiff ℝ ∞ N) (hy : ContDiff ℝ ∞ Y) :
    kidState3 vacMetric3 (fun y => N (r⁻¹ • y)) (fun y => Y (r⁻¹ • y)) (r • x) =
      state r N Y x := by
  have he (f : Vec 3 → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
      pderiv i (fun y => f (r⁻¹ • y)) (r • x) = r⁻¹ * pderiv i f x := by
    rw [pderiv_dilate (hf.differentiable (by simp) _),inv_smul_smul₀ hr.ne']
  have hv (i j : Fin 3) :
      pderiv i (fun y => Y (r⁻¹ • y) j) (r • x) = r⁻¹ * pderiv i (fun y => Y y j) x :=
    he _ (contDiff_pi.mp hy j) _
  funext i
  fin_cases i <;> simp [kidState3,kidIdxEquiv3,kidIdxOfFin10,kidState,show vacMetric3 = flatMetric from rfl,
    covDerivVec_flat,he _ hn,hv,inv_smul_smul₀ hr.ne',state,omegaR]

theorem apply_res (fast : Bool) {t r : ℝ} {K : Tensor} (hk : Extended t r K)
    (N : Vec 3 → ℝ) (V : Vec 3 → Vec 3)
    (hn : ContDiff ℝ ∞ N) (hv : ContDiff ℝ ∞ V)
    (hr : 0 < r) (hr' : r ≤ 1/2)
    {x : Vec 3} (hx : x ∈ unitBall) (ha : AugNoKIDJet vacMetric3 (vacK3 t) vacRows (r • x)) :
    (res fast (t,r)).apply (adjField K N V) x =
      fun i => r^4 * (factor fast t i * coordinates t (state r N V x) i) := by
  let n' (y : Vec 3) := N (r⁻¹ • y)
  let v' (y : Vec 3) := V (r⁻¹ • y)
  have hn' : ContDiff ℝ ∞ n' := hn.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Vec 3 => r⁻¹ • y))
  have hv' : ContDiff ℝ ∞ v' := hv.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Vec 3 => r⁻¹ • y))
  have inpatch {y : Vec 3} (hy : y ∈ unitBall) := in_chart
    ((abs_of_pos hr).le.trans hr') (unitBall_subset_closedBallE_one hy)
  have heN : (fun y => n' (r • y)) = N := by
    funext y
    simp [n',inv_smul_smul₀ hr.ne']
  have heV : (fun y => v' (r • y)) = V := by
    funext y
    simp [v',inv_smul_smul₀ hr.ne']
  have he (e : Entry) : Scaled r (r^(degree e)) x (fun y => adjField K N V y e)
      (fun z => adjField (vacK3 t) n' v' z e) := by
    constructor
    · filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
      have h := dilate_adj n' v' hn' hv' (inpatch hy) (hk.2.2.2.1 y hy) (hk.2.2.2.2 y hy) e
      rw [heN,heV] at h
      exact h
    · filter_upwards [vacPatch3_isOpen.mem_nhds (inpatch hx)] with z hz
      exact contDiffAt_pi.mp (einsteinFlat_adj_contDiffAt (flatMetric_isMetric.atPt z)
        (vacK3_contDiffAt_patch t hz) hn'.contDiffAt hv'.contDiffAt) e
  rw [res,weighted_apply _ (obs_top fast t) r x _ _ he,obs_apply fast t n' v' hn' hv' (inpatch hx) ha,
    state_eq r hr N V x hn hv]
  rfl

end Gromov.Physics.Sensors
