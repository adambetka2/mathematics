module

public import Gromov.Physics.Sensors.Mean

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

def rotLoad (φ : Bump) (i j : Fin 3) : Y :=
  (1/2 : ℝ) • (-loadV (pderivCcInfB i φ) j + loadV (pderivCcInfB j φ) i)

def loads (r : ℝ) (φ : Bump) : Fin 10 → Y :=
  ![r • loadH φ, -loadH (pderivCcInfB 0 φ), -loadH (pderivCcInfB 1 φ), -loadH (pderivCcInfB 2 φ),
    r • loadV φ 0, r • loadV φ 1, r • loadV φ 2,
    rotLoad φ 0 1, rotLoad φ 0 2, rotLoad φ 1 2]

def column (t r : ℝ) (φ : Bump) (i : Fin 10) : Y :=
  ∑ j, D4 t i j • loads r φ j

variable {N : Scalar} {V : Shift} (hn : ContDiff ℝ ∞ N) (hv : ContDiff ℝ ∞ V)
  (φ : Bump) {r : ℝ} (hr : 0 < r)

theorem state_continuous (r : ℝ) {N : Scalar} {Y : Shift}
    (hn : ContDiff ℝ ∞ N) (hy : ContDiff ℝ ∞ Y) (i : Fin 10) :
    Continuous (fun x => state r N Y x i) := by
  have hc (j) := (pderiv_contDiff j hn).continuous
  have hd (j k) := (pderiv_contDiff j (contDiff_pi.mp hy k)).continuous
  have h (k) := (contDiff_pi.mp hy k).continuous
  have hn' := hn.continuous
  have hd' (j k) : Continuous (fun x => r⁻¹ * pderiv j (fun y => Y y k) x) :=
    continuous_const.mul (hd j k)
  have he (j k) : Continuous (fun x => omegaR r Y x j k) :=
    continuous_const.mul ((hd' j k).sub (hd' k j))
  fin_cases i
  · exact hn'
  · exact continuous_const.mul (hc 0)
  · exact continuous_const.mul (hc 1)
  · exact continuous_const.mul (hc 2)
  · exact h 0
  · exact h 1
  · exact h 2
  · exact he 0 1
  · exact he 0 2
  · exact he 1 2

include hn hv hr in
lemma rot_pair (i j : Fin 3) :
    measure N V (rotLoad φ i j) = r * avg φ (fun x => omegaR r V x i j) := by
  have h (j) := contDiff_pi.mp hv j
  have hc (a b) := (pderiv_contDiff a (h b)).continuous
  rw [rotLoad,map_smul,map_add,map_neg,measure_V _ hn.continuous hv.continuous,
    measure_V _ hn.continuous hv.continuous,avg_parts _ (h j),avg_parts _ (h i)]
  simp only [omegaR,smul_eq_mul,avg_mul]
  have he (i j) : Continuous (fun x => r⁻¹ * pderiv i (fun q => V q j) x) :=
    continuous_const.mul (hc i j)
  rw [avg_sub _ (he i j) (he j i),avg_mul,avg_mul]
  field_simp
  ring

include hn hv hr in
theorem loads_pair (i : Fin 10) :
    measure N V (loads r φ i) = r * avg φ (fun x => state r N V x i) := by
  have h (i j) := rot_pair hn hv φ hr i j
  fin_cases i <;> simp [loads, state,measure_H _ hn.continuous hv.continuous,
    measure_V _ hn.continuous hv.continuous,h,avg_parts _ hn, avg_mul,
    mul_inv_cancel_left₀ hr.ne']

include hn hv hr in
theorem column_pair (t : ℝ) (i : Fin 10) :
    measure N V (column t r φ i) = r * avg φ (fun x => coordinates t (state r N V x) i) := by
  have he (x : Vec 3) : coordinates t (state r N V x) i =
      ∑ j, D4 t i j * state r N V x j := congrFun (D4_exact _ _).symm i
  simp only [column,map_sum,map_smul,smul_eq_mul,loads_pair hn hv φ hr,he]
  have hc (j : Fin 10) : Continuous (fun x => D4 t i j * state r N V x j) :=
    continuous_const.mul (state_continuous _ hn hv j)
  rw [avg_sum _ hc,mul_sum]
  exact sum_congr rfl fun j _ => by rw [avg_mul,mul_left_comm]

theorem column_bound (φ : Bump) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 ≤ r → r ≤ 1 →
      ∀ i, ‖column t r φ i‖ ≤ C := by
  let F (p : ℝ × ℝ) := column p.1 p.2 φ
  have hc : Continuous F := by
    refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    have hl : Continuous (fun p : ℝ × ℝ => loads p.2 φ j) := by
      fin_cases j <;> simp [loads, continuous_const] <;> constructor <;> exact continuous_snd.smul continuous_const
    exact ((D4_smooth i j).continuous.comp continuous_fst).smul hl
  obtain ⟨C,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := F) (s := (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1)) hc.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun t r ht hr hr' i =>
    (norm_le_pi_norm _ i).trans ((h (t,r) ⟨abs_le.mp ht,hr,hr'⟩).trans (le_max_left _ _))⟩

end Gromov.Physics.Sensors
