module

public import Gromov.Physics.Obstruction.Green

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Obstruction
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash Gromov.Physics.Shrinking

def axial (x : Vec 3) : Vec 3 := ![0,0,-bumpEta x]

def axialTest : CcInfB EuclVec := by
  let v : EuclVec := toE3 ![0,0,-1]
  have he : (fun x => toE3 (axial x)) = fun x => bumpEta x • v := by
    funext x
    ext i
    fin_cases i <;> simp [v,axial]
  refine ⟨fun x => toE3 (axial x), ?_, ?_, ?_⟩
  · rw [he]
    exact bumpEta_contDiff.smul contDiff_const
  · rw [he]
    exact bumpEta_hasCompactSupport.smul_right
  · refine Set.Subset.trans ?_ bumpEta_tsupport_subset_unitBall
    refine closure_minimal (fun x hx => subset_closure ?_) isClosed_closure
    change bumpEta x ≠ 0
    intro hz
    exact hx (by change toE3 (axial x) = 0; rw [congrFun he x,hz,zero_smul])

def witness : Y := (0, embedL2B axialTest)

theorem shift_z {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) {x : Vec 3} (hx : x ∈ unitBall) :
    shift r x 2 ≤ -1 := by
  have hc (i : Fin 3) : |x i| ≤ 1 :=
    (coord_abs_le_euclNorm x i).trans ((mem_unitBall_iff_euclNorm x).mp hx).le
  have hu : |u x| ≤ 3 := by
    rw [u, abs_le]
    constructor <;> linarith [(abs_le.mp (hc 1)).1,(abs_le.mp (hc 1)).2,
      (abs_le.mp (hc 2)).1,(abs_le.mp (hc 2)).2]
  have hs : u x^2 ≤ 9 := by nlinarith [sq_abs (u x),abs_nonneg (u x)]
  have he : |r^3*(x 0*u x^2)| ≤ (1/2:ℝ)^3*(1*9) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hr, abs_of_nonneg (sq_nonneg (u x))]
    gcongr
    exact hc 0
  simp [shift,b,remainder,rot,cubic]
  linarith only [(abs_le.mp he).1]

theorem sees_witness (t : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    1 ≤ probe t r witness := by
  have hρ : (witness.1 : Vec 3 → ℝ) =ᵐ[μB] (fun _ => 0) := Lp.coeFn_zero _ _ _
  have hj : (witness.2 : Vec 3 → EuclVec) =ᵐ[μB] fun x => toE3 (axial x) :=
    embedL2B_coeFn axialTest
  rw [probe_integral t r (J := axial) hρ hj]
  have hη : (∫ x in unitBall, bumpEta x) = 1 := by
    rw [← bumpEta_integral, ← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ unitBall
    · exact Set.indicator_of_mem hx _
    · exact (Set.indicator_of_notMem hx _).trans (image_eq_zero_of_notMem_tsupport
        (fun h => hx (bumpEta_tsupport_subset_unitBall h))).symm
  have hm : ContinuousOn (fun x => toE3 (shift r x)) ball :=
    (toE3.continuous.comp (shift_smooth r).continuous).continuousOn
  have hh : Integrable (fun x => (0:ℝ) * lapse t r x + euclInner (axial x) (shift r x)) μB := by
    apply (L2.integrable_inner witness.2 (onB (fun x => toE3 (shift r x)))).congr
    filter_upwards [hj,onB_ae hm] with x hx hy
    rw [hx,hy,real_pair,zero_mul,zero_add]
  rw [← hη]
  refine integral_mono_ae (bumpEta_contDiff.continuous.integrable_of_hasCompactSupport
    bumpEta_hasCompactSupport).integrableOn hh ?_
  filter_upwards [ae_restrict_mem unitBall_measurableSet] with x hx
  simp [euclInner,axial,Fin.sum_univ_succ]
  nlinarith [mul_le_mul_of_nonneg_left (shift_z hr hr' hx) (bumpEta_nonneg x)]

theorem witness_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1/2 →
      ∀ v, L t r v = witness → c ≤ r^3 * (|t|+r) * ‖v‖ := by
  obtain ⟨C,hc,h⟩ := uniform_residual
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  refine ⟨1/C, by positivity, fun t r ht hr hr' v hv => ?_⟩
  have hu := h t r ht (by rwa [abs_of_pos hr]) v
  rw [abs_of_pos hr] at hu
  rw [div_le_iff₀ hc']
  calc
    _ ≤ probe t r witness := sees_witness t hr hr'
    _ = r^3 * residual t r v := by rw [← hv,weak_pairing ht hr hr']
    _ ≤ r^3 * (C * (|t|+r) * ‖v‖) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hu) (by positivity)
    _ = _ := by ring

end Gromov.Physics.Obstruction
