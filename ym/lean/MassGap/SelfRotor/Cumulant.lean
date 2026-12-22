module

public import MassGap.SelfRotor.Pair

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

variable {H : Type*} [NormedAddCommGroup H]
  {R P : ℝ}

theorem center_error (x y : H) (hR : 0 ≤ R) (hx : ‖x‖ ≤ P)
    (he : ‖x-y‖ ≤ P*exp (-R)) :
    |‖x‖^2 - ‖y‖^2| ≤ 3*P^2*exp (-R) := by
  have hp := (norm_nonneg _).trans hx
  have hd := (abs_norm_sub_norm_le x y).trans he
  have hy : ‖y‖ ≤ 2*P := by
    have hu := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr hR)) hp
    linarith only [hx,(abs_le.mp hd).1,hu]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  have ht : ‖x‖ + ‖y‖ ≤ 3*P := by linarith only [hx,hy]
  exact (mul_le_mul ht hd (by positivity) (by positivity)).trans_eq (by ring)

theorem fourth_error (x y : H) (hR : 0 ≤ R) (hx : ‖x‖ ≤ P)
    (he : ‖x-y‖ ≤ P*exp (-R)) {a b k : ℝ}
    (four : ‖y‖^2 = k + a + b)
    (ha : |a| ≤ P^2*exp (-R)) (hb : |b| ≤ P^2*exp (-R)) :
    |‖x‖^2-k| ≤ 5*P^2*exp (-R) := by
  rw [show ‖x‖^2-k = (‖x‖^2-‖y‖^2)+(a+b) by rw [four]; ring]
  exact (abs_add_le _ _).trans
    ((add_le_add (center_error x y hR hx he)
      ((abs_add_le _ _).trans (add_le_add ha hb))).trans_eq (by ring))

structure Window (D K R P : ℝ) : Prop where
  nonneg : 0 ≤ R
  approx : ∃ x y a b : ℝ, D = x^2 ∧ |x| ≤ P ∧ |x-y| ≤ P*exp (-R) ∧
    y^2 = K+a+b ∧ |a| ≤ P^2*exp (-R) ∧ |b| ≤ P^2*exp (-R)

theorem of_vectors (x y : H) (hR : 0 ≤ R) (hx : ‖x‖ ≤ P)
    (he : ‖x-y‖ ≤ P*exp (-R)) {a b k : ℝ}
    (four : ‖y‖^2 = k + a + b)
    (ha : |a| ≤ P^2*exp (-R)) (hb : |b| ≤ P^2*exp (-R)) :
    Window (‖x‖^2) k R P :=
  ⟨hR,‖x‖,‖y‖,a,b,rfl,(abs_of_nonneg (norm_nonneg x)).le.trans hx,
    (abs_norm_sub_norm_le x y).trans he,four,ha,hb⟩

theorem window_error {D K : ℝ} (h : Window D K R P) :
    |D-K| ≤ 5*P^2*exp (-R) := by
  obtain ⟨x,y,a,b,rfl,hx,he,hk,ha,hb⟩ := h.approx
  simpa only [Real.norm_eq_abs,sq_abs] using
    fourth_error (a:=a) (b:=b) (k:=K) (P:=P) x y h.nonneg
      (by simpa) (by simpa) (by simpa) ha hb

structure Matches (K : ℕ → ℝ) (c : ℝ) : Prop where
  witness : ∃ (D R P : ℕ → ℝ) (C : ℝ) (m : ℕ),
    Tendsto D atTop (𝓝 c) ∧ Tendsto R atTop atTop ∧
    ∀ᶠ n in atTop, Window (D n) (K n) (R n) (P n) ∧ P n ^ 2 ≤ C * R n ^ m

theorem cumulant_limit {K : ℕ → ℝ} {c : ℝ} (h : Matches K c) :
    Tendsto K atTop (𝓝 c) := by
  obtain ⟨D,R,P,C,m,hd,hr,hw⟩ := h.witness
  have hb := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hr).const_mul (5*C)
  rw [mul_zero] at hb
  have he : Tendsto (fun n => |D n - K n|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hw] with n hn
    refine (window_error hn.1).trans ?_
    dsimp only [Function.comp_def]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn.2 (by norm_num : (0:ℝ) ≤ 5))
      (exp_pos _).le).trans_eq (by ring)
  have he' : Tendsto (fun n => D n - K n) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using he)
  simpa using hd.sub he'

end YMMassGap.SelfRotor
