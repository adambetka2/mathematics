module

public import MassGap.ThermalBridge.Crossing
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real Set Gromov.Quantum.Thermal
namespace YMMassGap.ThermalBridge.Wilson

def attenuation (p : ℝ) := -log p
def cost (C p : ℝ) := p * (attenuation p + C * √(attenuation p))
def potential (C p : ℝ) := -2 * log (√(attenuation p) + C)

variable {C x b : ℝ} {n : ℕ} {Φ v : ℝ → ℝ}

def Control (n : ℕ) (b C : ℝ) (v : ℝ → ℝ) :=
  ∀ x ∈ Ioo (0:ℝ) b, P n x ∈ Ioo (exp (-(n:ℝ))) high →
    response n x ≤ v x * cost C (P n x)

theorem attenuation_pos {p : ℝ} (hp : 0 < p) (hu : p ≤ high) :
    0 < attenuation p :=
  neg_pos.mpr (log_neg hp (lt_of_le_of_lt hu (by unfold high; norm_num)))

theorem potential_deriv (hc : 0 ≤ C) (h : P n x ∈ Icc (exp (-(n:ℝ))) high) :
    HasDerivAt (fun z => potential C (P n z)) (response n x / cost C (P n x)) x := by
  have hp := (exp_pos _).trans_le h.1
  have hz := attenuation_pos hp h.2
  have hs := Real.sqrt_pos.mpr hz
  have hg : HasDerivAt (fun t => attenuation (P n t)) (-(response n x / P n x)) x :=
    ((P_deriv n x).log hp.ne').neg
  have hd := (((hg.sqrt hz.ne').add_const C).log
    (show √(attenuation (P n x))+C ≠ 0 by positivity)).const_mul (-2)
  convert hd using 1
  · rfl
  · simp only [cost]
    have he := Real.sq_sqrt hz.le
    have eq : attenuation (P n x) + C * √(attenuation (P n x)) =
        √(attenuation (P n x)) * (√(attenuation (P n x)) + C) := by
      rw [mul_add,←sq,he,mul_comm C]
    rw [eq]
    field_simp

theorem single_passage (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Icc 0 b))
    (hv : Control n b C v) (lo : exp (-(n:ℝ)) < high) (bad : high ≤ P n b) :
    log n + potential C high ≤ Φ b - Φ 0 := by
  have step : potential C high - potential C (exp (-(n:ℝ))) ≤ Φ b - Φ 0 := by
    refine gain_of_deriv lo hd hm (fun _ => potential_deriv hc) ?_ le_rfl hb le_rfl
      (by rw [zero];exact exp_pos _) bad
    intro x hx hx'
    have hp := (exp_pos _).trans hx'.1
    have hz := attenuation_pos hp hx'.2.le
    exact (div_le_iff₀ (show 0 < cost C (P n x) by unfold cost; positivity)).mpr (hv x hx hx')
  have hn : 0 < (n:ℝ) := by
    have hu := exp_lt_one_iff.mp (lo.trans (show high < 1 by unfold high;norm_num))
    linarith
  have hl := Real.log_le_log (Real.sqrt_pos.mpr hn)
    (le_add_of_nonneg_right hc : √(n:ℝ) ≤ √(n:ℝ) + C)
  rw [Real.log_sqrt hn.le] at hl
  have he : potential C (exp (-(n:ℝ))) = -2 * log (√(n:ℝ) + C) := by
    rw [potential,attenuation,log_exp,neg_neg]
  linarith only [step,he,hl]

theorem scale_constant (C B : ℝ) :
    ∃ A : ℕ, 3 ≤ A ∧ exp (-(A:ℝ)) < high ∧ B < log A + potential C high := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 3 (max (attenuation high) (exp (B - potential C high))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hA
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₂
  have hp : (0:ℝ) < A := by linarith
  refine ⟨A,by exact_mod_cast h₁.le,?_,?_⟩
  · rw [← lt_log_iff_exp_lt (show 0 < high by unfold high; norm_num)]
    unfold attenuation at h₃
    linarith only [h₃]
  · linarith only [(lt_log_iff_exp_lt hp).mpr h₄]

theorem one_box {Z : Table} (H : Tori Z) {k A D : ℕ} {B : ℝ}
    (matchZ : Matches Z k b) (hD : 0 < D)
    (hA : 3 ≤ A) (ha : exp (-(A:ℝ)) < high) (hs : B < log A + potential C high)
    (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Icc 0 b))
    (budget : Φ b - Φ 0 ≤ log D + B)
    (hv : Control (k*(A*D)) b C v) :
    defect Z (A*D) ≤ 1/1000 := by
  have ht := Nat.le_mul_of_pos_right A hD
  have hk := Nat.le_mul_of_pos_left (A*D) matchZ.1
  apply test H (hA.trans ht)
  rw [matches_pressure matchZ (hA.trans ht)]
  change P (k*(A*D)) b ≤ high
  by_contra! hbad
  have hL : (A:ℝ) ≤ ((k*(A*D):ℕ):ℝ) := by exact_mod_cast ht.trans hk
  have hlo := (exp_monotone (neg_le_neg hL)).trans_lt ha
  have result := single_passage hc hb hd hm hv hlo hbad.le
  have hA' : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hl := Real.log_le_log (mul_pos hA' hD')
    (show (A:ℝ)*D ≤ ((k*(A*D):ℕ):ℝ) by exact_mod_cast hk)
  rw [log_mul hA'.ne' hD'.ne'] at hl
  linarith only [hs,result,budget,hl]

end YMMassGap.ThermalBridge.Wilson
