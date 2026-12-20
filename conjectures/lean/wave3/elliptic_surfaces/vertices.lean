module
public import wave3.elliptic_surfaces.transition
public import Mathlib.Analysis.Convex.Contractible
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval ComplexConjugate Real

abbrev Disk := ↥(Metric.ball (0:ℂ) 1)
instance diskLocal : LocallyPathConnectedSpace Disk := Metric.isOpen_ball.locallyPathConnectedSpace
instance diskContract : ContractibleSpace Disk :=
  (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,Metric.mem_ball_self one_pos⟩

lemma inside (w : Disk) : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using w.property

def rho : ℂ := Complex.exp (↑(π/4) * Complex.I)
def corner (t : ℝ) : ℂ := t * Complex.exp (↑(π/8) * Complex.I)
def shift (t : ℝ) := 2 * (corner t).re / (1 + Complex.normSq (corner t))

lemma rho_unit : ‖rho‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma rho_four : rho^4 = -1 := by
  unfold rho
  rw [← Complex.exp_natCast_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

lemma next_corner (t : ℝ) : rho * conj (corner t) = corner t := by
  unfold rho corner
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  ring

variable {t : ℝ}
lemma corner_norm (ht : 0 < t) : ‖corner t‖ = t := by
  rw [corner,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

lemma corner_pos (ht : 0 < t) : 0 < (corner t).re ∧ 0 < (corner t).im := by
  have p := Real.pi_pos
  have hc := Real.cos_pos_of_mem_Ioo (show π/8 ∈ Set.Ioo (-(π/2)) (π/2) by
    constructor <;> linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/8 by linarith) (by linarith)
  simpa [corner,Complex.exp_re,Complex.exp_im] using And.intro (mul_pos ht hc) (mul_pos ht hs)

lemma shift_bounds (ht : 0 < t) (hu : t < 1) : 0 < shift t ∧ shift t < 1 := by
  unfold shift
  have hp := (corner_pos ht).1
  have hr := Complex.re_le_norm (corner t)
  rw [Complex.normSq_eq_norm_sq,corner_norm ht]
  rw [corner_norm ht] at hr
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩

def vertex (ht : 0 < t) (hu : t < 1) (i : Fin 8) : Disk :=
  ⟨rho ^ i.val * conj (corner t), by
    simpa [Metric.mem_ball,norm_mul,norm_pow,rho_unit,corner_norm ht] using hu⟩

lemma first (ht : 0 < t) (hu : t < 1) (i : Fin 4) :
    (vertex ht hu (Fin.castAdd 4 i) : ℂ) = rho^i.val * conj (corner t) := rfl
lemma second (ht : 0 < t) (hu : t < 1) (i : Fin 4) :
    (vertex ht hu (Fin.castAdd 4 i + 1) : ℂ) = rho^i.val * corner t := by
  change rho ^ (Fin.castAdd 4 i + 1 : Fin 8).val * _ = _
  rw [show (Fin.castAdd 4 i + 1 : Fin 8).val = i.val + 1 by fin_cases i <;> rfl,
    pow_succ,mul_assoc,next_corner]
lemma opposite (ht : 0 < t) (hu : t < 1) (i : Fin 4) :
    (vertex ht hu (Fin.natAdd 4 i) : ℂ) = -(rho^i.val * conj (corner t)) := by
  change rho ^ (4+i.val) * _ = _
  rw [pow_add,rho_four]; ring
lemma opposite_next (ht : 0 < t) (hu : t < 1) (i : Fin 4) :
    (vertex ht hu (Fin.natAdd 4 i + 1) : ℂ) = -(rho^i.val * corner t) := by
  have h : rho ^ (Fin.natAdd 4 i + 1 : Fin 8).val = rho ^ (4+(i.val+1)) := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change rho^0 = rho^(4+4)
      rw [pow_add,rho_four]; norm_num
  change rho ^ (Fin.natAdd 4 i + 1 : Fin 8).val * _ = _
  rw [h,pow_add,rho_four,pow_succ,neg_one_mul,neg_mul,mul_assoc,next_corner]

lemma cancel_axis {r : ℂ} (hr : ‖r‖ = 1) (w : ℂ) (a : ℝ) :
    (a:ℂ)*conj r*(r*w) = a*w := by
  have he : conj r * r = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hr]; norm_num
  rw [mul_assoc, ← mul_assoc (conj r),he,one_mul]

lemma endpoint_eq (w : ℂ) (a : ℝ) (ha : a * (1 + Complex.normSq w) = 2 * w.re)
    (r : ℂ) : r*w-a*r = -(r*conj w)*(1-a*w) := by
  have he : (a:ℂ) * (1+w*conj w) = w+conj w := by
    rw [Complex.mul_conj,Complex.add_conj]
    exact_mod_cast ha
  linear_combination -r * he

lemma endpoint_shift (t : ℝ) :
    shift t * (1 + Complex.normSq (corner t)) = 2 * (corner t).re := by
  have h := Complex.normSq_nonneg (corner t)
  exact div_mul_cancel₀ _ (by positivity)
end Wave3.Elliptic
