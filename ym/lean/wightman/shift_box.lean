import ShiftWords
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# One fixed smooth energy-density test

Exactly (2 n + 2)^3 translates make the spatial cutoff. The plateau
contains the Euclidean ball of radius n. Along the separation axis
the support extends at most to n+2, without a factor √3.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


open Metric SchwartzMap Real
open scoped ContDiff ComplexConjugate

theorem coord {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem space_bound (x : Spacetime) : ‖YangMills.spatial x‖ ≤ ‖x‖ := by
  have e : ‖x‖^2 = ‖YangMills.spatial x‖^2 + time x ^ 2 := by
    rw [spatial_sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
    simp [time,timeAxis,Real.norm_eq_abs]
  nlinarith [e,norm_nonneg x,sq_nonneg (time x)]

def gate (b y : ℝ) := smoothTransition (y+b)-smoothTransition (y-b)

theorem gate_one (n : ℕ) {y : ℝ} (h : |y| ≤ n) : gate (n+1) y = 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rw [gate,smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem gate_bound {b y : ℝ} (h : gate b y ≠ 0) : |y| ≤ |b| + 1 := by
  by_contra! h'
  rcases lt_abs.mp h' with l | l
  · apply h
    rw [gate,smoothTransition.one_of_one_le (by linarith [neg_le_abs b]),
      smoothTransition.one_of_one_le (by linarith [le_abs_self b]),sub_self]
  · apply h
    rw [gate,smoothTransition.zero_of_nonpos (by linarith [le_abs_self b]),
      smoothTransition.zero_of_nonpos (by linarith [neg_le_abs b]),sub_self]

def box (b : ℝ) (y : Space) := ∏ i, gate b (y i)

theorem box_smooth (b : ℝ) : ContDiff ℝ ∞ (box b) := by
  apply contDiff_prod (f:=fun i (y : Space) => gate b (y i))
  intro i _
  have s : ContDiff ℝ ∞ (fun y : Space => y i) :=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpaceAxis => ℝ) i).contDiff
  exact (smoothTransition.contDiff.comp (s.add contDiff_const)).sub
    (smoothTransition.contDiff.comp (s.sub contDiff_const))

theorem box_bound {b : ℝ} {y : Space} (h : box b y ≠ 0) (i : SpaceAxis) : |y i| ≤ |b|+1 :=
  gate_bound (fun e => h (Finset.prod_eq_zero (Finset.mem_univ i) e))

theorem box_support (b : ℝ) : HasCompactSupport (box b) := by
  let s := fun _ : SpaceAxis => closedBall (0:ℝ) (|b|+1)
  have hc := isCompact_univ_pi (s:=s) (fun _ => isCompact_closedBall _ _)
  apply HasCompactSupport.of_support_subset_isCompact (hc.image (PiLp.continuous_toLp 2 _))
  intro y hy
  exact ⟨y.ofLp,fun i _ => mem_closedBall_zero_iff.mpr (by
    simpa [Real.norm_eq_abs] using box_bound hy i),rfl⟩

def sheet (n : ℕ) : SchwartzMap Space ℂ :=
  ((box_support (n+1)).comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (box_smooth _))

theorem sheet_val (n : ℕ) (x : Space) : sheet n x = (box (n+1) x : ℂ) := rfl

theorem sheet_compact (n : ℕ) : HasCompactSupport ⇑(sheet n) :=
  (box_support (n+1)).comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)

theorem sheet_one (n : ℕ) : EqOn ⇑(sheet n) (fun _ => 1) (ball 0 n) := by
  intro x hx
  have g (i) := gate_one n ((coord x i).trans (mem_ball_zero_iff.mp hx).le)
  simp [sheet_val,box,g]

theorem sheet_axis (n : ℕ) {x : Space} (hx : x ∈ tsupport (sheet n)) :
    |x 0| ≤ n+2 := by
  have s : IsClosed {y : Space | |y 0| ≤ n+2} :=
    isClosed_le (PiLp.continuous_apply 2 _ _).abs continuous_const
  refine closure_minimal (s:=Function.support (sheet n)) ?_ s hx
  intro y hy
  have a : box (n+1) y ≠ 0 := by
    simpa [Function.mem_support,sheet_val] using hy
  have z := box_bound a 0
  rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at z
  exact (by linarith : |y 0| ≤ n+2)

def watch : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,one_lt_two⟩

def lens : SchwartzMap ℝ ℂ :=
  (watch.hasCompactSupport_normed (μ:=volume) |>.comp_left
    (show Complex.ofRealCLM 0 = 0 from map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp watch.contDiff_normed)

def shutter (s : ℝ) := compSubConstCLM ℂ s lens

theorem shutter_val (s x : ℝ) : shutter s x = ↑(watch.normed volume (x-s)) := rfl

theorem shutter_one (s : ℝ) : (∫ x, shutter s x) = 1 := by
  simp_rw [shutter_val]
  rw [integral_complex_ofReal,integral_sub_right_eq_self,ContDiffBump.integral_normed,
    Complex.ofReal_one]

theorem shutter_support (s : ℝ) : tsupport (shutter s) ⊆ closedBall s 2 := by
  have u : tsupport lens ⊆ closedBall (0:ℝ) 2 := by
    have e := tsupport_comp_subset (show Complex.ofRealCLM 0 = 0 from map_zero _)
      (watch.normed volume)
    rw [watch.tsupport_normed_eq] at e
    exact e
  intro y hy
  have h := u (tsupport_comp_subset_preimage lens (show Continuous (fun x : ℝ => x-s) by fun_prop)
    (a:=y) hy)
  rw [mem_closedBall,dist_eq_norm]
  exact mem_closedBall_zero_iff.mp h

theorem shutter_compact (s : ℝ) : HasCompactSupport ⇑(shutter s) :=
  (isCompact_closedBall s 2).of_isClosed_subset (isClosed_tsupport _) (shutter_support s)

def raw (x : Spacetime) : ℂ :=
  ↑(box (1/2) (YangMills.spatial x)) * lens (time x)

theorem raw_smooth : ContDiff ℝ ∞ raw := by
  have sp : ContDiff ℝ ∞ YangMills.spatial := by
    let L : Spacetime →L[ℝ] Space :=
      LinearMap.toContinuousLinearMap {
        toFun := YangMills.spatial
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact L.contDiff
  have t : ContDiff ℝ ∞ time := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Axis => ℝ) timeAxis).contDiff
  exact (Complex.ofRealCLM.contDiff.comp ((box_smooth _).comp sp)).mul ((lens.smooth ⊤).comp t)

theorem raw_compact : HasCompactSupport raw := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Spacetime) 4)
  intro x hx
  obtain ⟨hs,ht⟩ := mul_ne_zero_iff.mp (show raw x ≠ 0 from hx)
  have h i : |YangMills.spatial x i| ≤ 2 := by
    have s := box_bound (show box (1/2) (YangMills.spatial x) ≠ 0 by simpa using hs) i
    norm_num at s
    linarith
  have t : |time x| ≤ 2 := by
    have e : shutter 0 (time x) ≠ 0 := by simpa [shutter,compSubConstCLM_apply] using ht
    simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp
      (shutter_support 0 (subset_tsupport _ e))
  have b (i : Axis) : ‖x i‖ ^2 ≤ 4 := by
    have u : |x i| ≤ 2 := by
      fin_cases i
      · exact h 0
      · exact h 1
      · exact h 2
      · exact t
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x i)]
  rw [mem_closedBall_zero_iff]
  nlinarith [EuclideanSpace.norm_sq_eq x,show (∑ i, ‖x i‖^2) ≤ 16 by
    rw [Fin.sum_univ_four]; linarith [b 0,b 1,b 2,b 3]]

def sensor : TestFunction := raw_compact.toSchwartzMap raw_smooth

theorem sensor_real : conjugateTest sensor = sensor := by
  ext x
  change conj ((box (1/2) (YangMills.spatial x):ℂ) * ↑(watch.normed volume (time x))) = _
  rw [map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  rfl

abbrev Cell (n : ℕ) := SpaceAxis → Fin (2*n+2)

def off (n : ℕ) (j : Fin (2*n+2)) : ℝ := n+1/2-(j.val:ℝ)

def shift (n : ℕ) (j : Cell n) : Spacetime :=
  WithLp.toLp 2 ![off n (j 0),off n (j 1),off n (j 2),0]

theorem shift_at (n : ℕ) (j : Cell n) (i : SpaceAxis) : shift n j i.castSucc = off n (j i) := by
  fin_cases i <;> rfl

theorem univariate (n : ℕ) (y : ℝ) :
    (∑ j, gate (1/2) (y-off n j)) = gate (n+1) y := by
  let g (j : ℕ) := smoothTransition (y - (n+1) + j)
  have e (j : Fin (2*n+2)) : gate (1/2) (y-off n j) = g (j.val+1)-g j.val := by
    unfold gate g off
    push_cast
    ring_nf
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => g (j+1)-g j),Finset.sum_range_sub]
  unfold gate g
  push_cast
  ring_nf

theorem boxes (n : ℕ) (x : Spacetime) :
    (∑ j : Cell n, box (1/2) (YangMills.spatial (x-shift n j))) =
        box (n+1) (YangMills.spatial x) := by
  rw [show box (n+1) (YangMills.spatial x) =
    ∏ i : SpaceAxis, ∑ j : Fin (2*n+2), gate (1/2) (x i.castSucc - off n j) by
      simp only [univariate]; rfl]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← shift_at n j i]
  rfl

def wide (n : ℕ) (s : ℝ) : TestFunction :=
  ∑ j : Cell n, compSubConstCLM ℂ (clock s + shift n j) sensor

theorem wide_val (n : ℕ) (s : ℝ) (x : Spacetime) :
    wide n s x = sheet n (YangMills.spatial x) * shutter s (time x) := by
  rw [wide,sum_apply,sheet_val,← boxes,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : YangMills.spatial (x-(clock s + shift n j)) = YangMills.spatial (x-shift n j) := by
    ext i
    fin_cases i <;> simp [YangMills.spatial,clock,timeAxis]
  have z : time (x-(clock s + shift n j)) = time x - s := by
    simp [time,clock,timeAxis,shift]
  rw [compSubConstCLM_apply]
  change (box (1/2) (YangMills.spatial (x-(clock s+shift n j))):ℂ) *
    lens (time (x-(clock s+shift n j))) = _
  rw [e,z]
  rfl

theorem wide_limits (n : ℕ) (s : ℝ) {x : Spacetime} (h : x ∈ tsupport (wide n s)) :
    |x 0| ≤ n+2 ∧ |time x - s| ≤ 2 := by
  have e : ⇑(wide n s) = (sheet n ∘ YangMills.spatial) * (shutter s ∘ time) :=
    funext (wide_val n s)
  rw [e] at h
  have u := tsupport_comp_subset_preimage (sheet n) cs (tsupport_mul_subset_left h)
  have v := tsupport_comp_subset_preimage (shutter s) ct (tsupport_mul_subset_right h)
  refine ⟨sheet_axis n u,?_⟩
  have z := shutter_support s v
  rwa [mem_closedBall,dist_eq_norm,Real.norm_eq_abs] at z

end YMMassGap.Shift.OpenAI.Ward
