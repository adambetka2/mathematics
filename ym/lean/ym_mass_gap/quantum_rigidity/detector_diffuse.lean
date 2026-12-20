module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Matched spatial heat trial, detector-coupling.md, Retests

The two Laplace factors are the spatial Gamma(5/2,1) law and an optional
independent exponential internal energy. We use the quotient of diffuse
in ym/experiments/detector_coupling.py after cancelling the mass factor.
The hidden-energy upper bound holds at every nonnegative age.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
open scoped Topology
namespace YMMassGap.DetectorDiffuse

def laplace (a t : ℝ) :=
  (∫ x : ℝ in Ioi 0, x ^ (a-1) * exp (-x) * exp (-t*x)) / Gamma a

theorem transform {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    laplace a t = (1/(1+t)) ^ a := by
  have e (x : ℝ) : x ^ (a-1) * exp (-x) * exp (-t*x) =
      x ^ (a-1) * exp (-((1+t)*x)) := by
    rw [mul_assoc,← exp_add]
    ring_nf
  unfold laplace
  simp_rw [e]
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity),mul_div_cancel_right₀ _ (Gamma_pos_of_pos ha).ne']

def spatial (s : ℝ) := (1/(1+s)) ^ (5/2 : ℝ)

def moment (hidden : Bool) (t z : ℝ) :=
  spatial (t+z) / (if hidden then 1+t else 1)

theorem product {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    moment true t z = laplace (5/2) (t+z) * laplace 1 t := by
  rw [transform (by norm_num) (by positivity),transform one_pos ht,rpow_one]
  simp [moment,spatial,div_eq_mul_inv]

def difference (hidden : Bool) (m t z : ℝ) :=
  moment hidden t z - exp (-2*m) * moment hidden (t+2) z

def actual (hidden : Bool) (m s : ℝ) :=
  difference hidden m (2*s) 0 / moment hidden (2*s) 0

def trial (hidden : Bool) (m s : ℝ) :=
  difference hidden m s s ^ 2 / (difference hidden m 0 (2*s) * moment hidden (2*s) 0)

theorem matched (m s : ℝ) : trial false m s = actual false m s := by
  have e : difference false m s s = difference false m (2*s) 0 := by
    simp [difference,moment,show s+2+s = 2*s+2 by ring,← two_mul]
  have b : difference false m 0 (2*s) = difference false m (2*s) 0 := by
    simp [difference,moment,add_comm]
  unfold trial actual
  rw [e,b,sq]
  by_cases z : difference false m (2*s) 0 = 0
  · simp [z]
  rw [mul_div_mul_left _ _ z]

theorem spatial_pos {s : ℝ} (hs : 0 ≤ s) : 0 < spatial s := by
  unfold spatial
  positivity

theorem spatial_decay {s : ℝ} (hs : 0 ≤ s) : spatial (s+2) ≤ spatial s := by
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem loss_floor {m s : ℝ} (hs : 0 ≤ s) :
    1-exp (-2*m) ≤ actual true m s := by
  have a : 0 < moment true (2*s) 0 := by
    simp only [moment,ite_true,add_zero]
    exact div_pos (spatial_pos (by positivity)) (by positivity)
  have b : moment true (2*s+2) 0 ≤ moment true (2*s) 0 := by
    simp only [moment,ite_true,add_zero]
    exact div_le_div₀ (spatial_pos (by positivity)).le (spatial_decay (by positivity))
      (by positivity) (by linarith)
  rw [actual,difference,le_div_iff₀ a]
  linarith only [mul_le_mul_of_nonneg_left b (exp_pos (-2*m)).le]

theorem hidden_bound {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) :
    0 ≤ trial true m s ∧ trial true m s ≤ 3 / (1+s) := by
  let X := spatial (2*s)
  let Y := exp (-2*m) * spatial (2*s+2)
  have x : 0 < X := spatial_pos (by positivity)
  have y : 0 < Y := mul_pos (exp_pos _) (spatial_pos (by positivity))
  have h : Y ≤ X := (mul_le_of_le_one_left (spatial_pos (by positivity : 0 ≤ 2*s+2)).le
    (exp_le_one_iff.mpr (by linarith : -2*m ≤ 0))).trans (spatial_decay (by positivity))
  have a : difference true m s s = X/(1+s) - Y/(1+(s+2)) := by
    simp only [difference,moment,ite_true,← two_mul,
      show s+2+s = 2*s+2 by ring,X,Y,mul_div_assoc]
  have b : difference true m 0 (2*s) = X-Y/3 := by
    simp only [difference,moment,ite_true,zero_add,add_zero,div_one,
      show 2+2*s = 2*s+2 by ring,X,Y,mul_div_assoc]
    norm_num
  have c : moment true (2*s) 0 = X/(1+2*s) := by simp [moment,X]
  have l : 0 ≤ difference true m s s := by
    rw [a]
    exact sub_nonneg.mpr (div_le_div₀ x.le h (by positivity) (by linarith))
  have u : difference true m s s ≤ X/(1+s) := by
    rw [a]
    exact sub_le_self _ (by positivity)
  have k : 0 < X-Y/3 := by linarith
  rw [trial,b,c]
  refine ⟨by positivity,?_⟩
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ l u 2)
    (by positivity : 0 ≤ (X-Y/3)*(X/(1+2*s)))).trans
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (2*X/3)*(X/(1+2*s)))
    (mul_le_mul_of_nonneg_right (by linarith : 2*X/3 ≤ X-Y/3) (by positivity))).trans
  field_simp
  linarith

theorem vanishing_trial {m : ℝ} (hm : 0 ≤ m) :
    Tendsto (trial true m) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => 3/(1+s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := id) (by intro s; simp) tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h ((eventually_ge_atTop 0).mono fun _ hs => (hidden_bound hm hs).1)
    ((eventually_ge_atTop 0).mono fun _ hs => (hidden_bound hm hs).2)

theorem missed_loss {m : ℝ} (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ (∀ s : ℝ, 0 ≤ s → c ≤ actual true m s) ∧
      Tendsto (trial true m) atTop (𝓝 0) :=
  ⟨1-exp (-2*m),sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)),
    fun _ hs => loss_floor hs,vanishing_trial hm.le⟩

end YMMassGap.DetectorDiffuse
