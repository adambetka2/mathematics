module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Gromov.Physics.Einstein.SharpCost

abbrev State := Fin 10 → ℝ
abbrev Values := Fin 4 → ℝ

def physical (w : State) : Values := ![w 0, w 4, w 5, w 6]

def sample (t : ℝ) (w : State) : State :=
  ![-2*t*w 0 - 3*w 8 + t*w 9, -4*w 0 + t*w 8, -8*w 0 + w 4,
    -2*t*w 6, w 0 - t*w 2 + t*w 6, -t*w 1 - 3*w 2 - 2*w 5 + w 6,
    7*t*w 0/2 - w 5 + 3*w 7, 2*w 0 - 2*t*w 7, -2*t*w 3 - t*w 6/2,
    -3*w 3 + w 5 - w 6/2]

def augmented (t : ℝ) (w : State) : State :=
  ![sample t w 0, sample t w 1, sample t w 2, sample t w 5, sample t w 6, sample t w 9,
    (t^2 + 2)*w 0 + w 9 - 4*w 1, 6*w 0 - 2*w 4 - 8*w 1,
    2*w 5 + (t^2 + 3)*w 6 - 8*w 7 + 4*w 8 + 2*w 2,
    2*w 5 - 2*w 7 + 7*w 1*t/2]

def recoverN (t : ℝ) (a : State) : ℝ :=
  (a 3/4 + 2*t*a 6 + 3*a 7 - 3*a 8 + 2*t*a 9) / (7*t^2 + 6)

def decode (t : ℝ) (a : State) : Values :=
  ![t * recoverN t a, t * (a 2 + 8 * recoverN t a),
    t * a 9 + a 3/8 - 3*a 8/2, -a 3/2]

theorem recoverN_exact (t : ℝ) (w : State) : recoverN t (sample t w) = w 0 := by
  have hd : 0 < 7*t^2 + 6 := by positivity
  simp [recoverN, sample]
  field_simp
  ring

theorem decode_exact (t : ℝ) (w : State) : decode t (sample t w) = t • physical w := by
  unfold decode
  rw [recoverN_exact]
  funext i
  fin_cases i <;> simp [physical, sample] <;> ring

theorem decode_perturbed (t r : ℝ) (w b δ : State) (h : sample t w = b + r • δ) :
    decode t b + r • decode t δ = t • physical w := by
  rw [← decode_exact, h]
  funext i
  fin_cases i <;> simp [decode, recoverN] <;> ring

def visible : State := ![0,0,1/3,-1/6,0,0,1,0,0,0]

def invisible (t : ℝ) : State := ![0,1,-t/3,0,0,0,0,0,0,0]

theorem visible_sample (t : ℝ) :
    physical visible 3 = 1 ∧
    sample t visible = ![0,0,0,-2*t,2*t/3,0,0,0,-t/6,0] := by
  refine ⟨by simp [physical, visible], ?_⟩
  funext i
  fin_cases i <;> norm_num [sample, visible] <;> ring

theorem invisible_sample (t : ℝ) :
    invisible t 1 = 1 ∧ physical (invisible t) = 0 ∧
      sample t (invisible t) = ![0,0,0,0,t^2/3,0,0,0,0,0] := by
  refine ⟨by simp [invisible], ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [invisible, physical]
  · funext i
    fin_cases i <;> norm_num [sample, invisible] <;> ring

theorem augmented_kernel (t : ℝ) (w : State) (h : augmented t w = 0) : w = 0 := by
  have ha (i : Fin 10) : augmented t w i = 0 := congrFun h i
  have a := ha 0
  have b := ha 1
  have c := ha 2
  have d := ha 3
  have e := ha 4
  have f := ha 5
  have g := ha 6
  have j := ha 7
  have k := ha 8
  have m := ha 9
  simp [augmented, sample] at a b c d e f g j k m
  have n : w 0 = 0 := by
    apply (mul_eq_zero.mp (show (t^4 + 9*t^2 + 12) * w 0 = 0 from ?_)).resolve_left
      (by positivity)
    have hx : (t^4 + 9*t^2 + 12) * w 0 =
        t^2 * (augmented t w 6 - augmented t w 2 - augmented t w 7 / 2)
          - t * augmented t w 0 - 3 * augmented t w 1 := by
      simp [augmented, sample]
      ring
    rw [hx, ha, ha, ha, ha, ha]
    ring
  have yx : w 4 = 0 := by linarith only [c, n]
  have px : w 1 = 0 := by linarith only [j, yx, n]
  have yzrot : w 9 = 0 := by rw [n, px] at g; linarith only [g]
  have xzrot : w 8 = 0 := by rw [n, yzrot] at a; linarith only [a]
  rw [n] at e
  rw [px] at m d
  have xyrot : w 7 = 0 := by linarith only [e, m]
  have yy : w 5 = 0 := by linarith only [e, m]
  have yz : w 6 = 0 := by
    apply (mul_eq_zero.mp (show (3*t^2 + 11) * w 6 = 0 from ?_)).resolve_left (by positivity)
    linarith only [k, d, yy, xyrot, xzrot]
  have py : w 2 = 0 := by linarith only [d, yy, yz]
  have pz : w 3 = 0 := by linarith only [f, yy, yz]
  funext i
  fin_cases i <;> first
    | exact n
    | exact px
    | exact py
    | exact pz
    | exact yx
    | exact yy
    | exact yz
    | exact xyrot
    | exact xzrot
    | exact yzrot

theorem augmented_injective (t : ℝ) : Function.Injective (augmented t) := by
  intro u v h
  have he : augmented t (u-v) = augmented t u - augmented t v := by
    funext i
    fin_cases i <;> simp [augmented, sample] <;> ring
  exact sub_eq_zero.mp (augmented_kernel t _ (he.trans (sub_eq_zero.mpr h)))

private theorem coord_abs (a : State) (i : Fin 10) : |a i| ≤ ‖a‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i

theorem recoverN_bound {t : ℝ} (ht : |t| ≤ 1) (a : State) : |recoverN t a| ≤ 2 * ‖a‖ := by
  have hu (i : Fin 10) := abs_le.mp (coord_abs a i)
  have hv (i : Fin 10) : |t * a i| ≤ ‖a‖ := by
    rw [abs_mul]
    exact (mul_le_mul ht (coord_abs a i) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have hd : 0 < 7*t^2 + 6 := by positivity
  rw [recoverN, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  apply abs_le.mpr
  have hnn := mul_nonneg (sq_nonneg t) (norm_nonneg a)
  constructor <;> linarith only [hu 3, hu 7, hu 8, abs_le.mp (hv 6), abs_le.mp (hv 9),
    norm_nonneg a, hnn]

theorem decode_bound {t : ℝ} (ht : |t| ≤ 1) (a : State) : ‖decode t a‖ ≤ 17 * ‖a‖ := by
  have hu (i : Fin 10) := abs_le.mp (coord_abs a i)
  have hv (s : ℝ) : |t * s| ≤ |s| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg s)
  have hn := abs_le.mp (recoverN_bound ht a)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  fin_cases i <;> simp [decode, Real.norm_eq_abs]
  · rw [← abs_mul]
    apply (hv _).trans
    linarith only [recoverN_bound ht a, norm_nonneg a]
  · rw [← abs_mul]
    apply (hv _).trans
    apply abs_le.mpr
    constructor <;> linarith only [hu 2, hn]
  · apply abs_le.mpr
    have := abs_le.mp ((hv (a 9)).trans (coord_abs a 9))
    constructor <;> linarith only [this, hu 3, hu 8, norm_nonneg a]
  · linarith only [coord_abs a 3, norm_nonneg a]

theorem physical_bound {t : ℝ} (ht : |t| ≤ 1) (w : State) :
    |t| * ‖physical w‖ ≤ 17 * ‖sample t w‖ := by
  have h := decode_bound ht (sample t w)
  rwa [decode_exact, norm_smul, Real.norm_eq_abs] at h

theorem physical_necessary {t C : ℝ} (hc : 0 ≤ C)
    (h : ∀ w, ‖physical w‖ ≤ C * ‖sample t w‖) : 1 ≤ 2 * |t| * C := by
  have hl := norm_le_pi_norm (physical visible) 3
  rw [(visible_sample t).1, norm_one] at hl
  have hu : ‖sample t visible‖ ≤ 2 * |t| := by
    rw [(visible_sample t).2]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    fin_cases i <;> norm_num [Real.norm_eq_abs, abs_mul, abs_div] <;> linarith [abs_nonneg t]
  have h' := (hl.trans (h visible)).trans (mul_le_mul_of_nonneg_left hu hc)
  rwa [mul_comm C] at h'

end Gromov.Physics.Einstein.SharpCost
