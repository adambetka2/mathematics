module

public import MassGap.Turning.Rotor

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
open scoped RealInnerProductSpace
namespace YMMassGap.Turning

theorem link_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →ₗ[ℝ] H) (skew : ∀ a b, ⟪J a,b⟫ = -⟪a,J b⟫) (v y p q : H) :
    ⟪J v,J y⟫ + (⟪J v,p-q-J y⟫+⟪J p,v-y⟫) = ⟪J y,p⟫-⟪J v,q⟫ := by
  simp only [inner_sub_right,skew p v,skew p y]
  rw [real_inner_comm p (J v), real_inner_comm p (J y)]
  ring

structure LinkBudget (A d e z : ℝ) : Prop where
  curvature : 0 ≤ A
  mismatch : 0 ≤ d
  electric : 0 ≤ e
  score : z^2 ≤ 3*A+2*z*√e
  transport : 1-d ≤ √2*√e + z*√d/√2

variable {A d e z : ℝ}

theorem tradeoff (H : LinkBudget A d e z) :
    1-d ≤ √2*√e + (2*√e+√(3*A))*√d/√2 := by
  have ha := H.curvature
  have ht : z ≤ 2*√e+√(3*A) := by
    by_contra! h
    have hi := mul_pos (sub_pos.mpr h) (show 0 < z-2*√e+√(3*A) by
      linarith only [h,sqrt_nonneg (3*A)])
    nlinarith only [H.score,hi,sq_sqrt (show 0 ≤ 3*A by positivity),
      mul_nonneg (sqrt_nonneg e) (show 0 ≤ z-2*√e by linarith only [h,sqrt_nonneg (3*A)])]
  exact H.transport.trans (add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sqrt_nonneg d))
      (sqrt_nonneg _)) _)

theorem exact_parallel (H : LinkBudget A d e z) (hz : d = 0) : 1/2 ≤ e := by
  have he := H.transport
  rw [hz,Real.sqrt_zero,mul_zero,zero_div,add_zero,sub_zero] at he
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) he 2
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt H.electric] at hp
  linarith

theorem dichotomy (H : LinkBudget A d e z) :
    1/4 < e ∨ 1/(100*(1+A)) < d := by
  by_contra! h
  obtain ⟨he,hd⟩ := h
  have ha := H.curvature
  have hd' := H.mismatch
  have ht := (le_div_iff₀ (show 0 < 100*(1+A) by positivity)).mp hd
  have hu : √e ≤ 1/2 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  have hv : √d ≤ 1/10 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith only [ht,mul_nonneg ha hd']
  have hw : √(3*A)*√d ≤ 9/50 := by
    rw [← sqrt_mul (by positivity),Real.sqrt_le_iff]
    constructor <;> linarith only [ht,hd']
  have hw₁ : (2*√e+√(3*A))*√d ≤ 7/25 := by
    linarith only [hw,hv,mul_le_mul_of_nonneg_right hu (sqrt_nonneg d)]
  have hw₂ : (2*√e+√(3*A))*√d/√2 ≤ 21/100 := by
    rw [div_le_iff₀ (by positivity)]
    have hi : 4/3 ≤ √(2:ℝ) := by
      nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
    linarith only [hi,hw₁]
  have hw₃ : √2*√e ≤ 3/4 := by
    have hi : √(2:ℝ) ≤ 3/2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [hi,mul_le_mul_of_nonneg_left hu (sqrt_nonneg 2)]
  linarith only [hw₂,hw₃,tradeoff H,ht,mul_nonneg ha hd']

theorem probe (H : LinkBudget A d e z) {κ τ : ℝ} (hk : 0 < κ) (ht : 0 < τ) :
    0 < 6*min (κ/4) (τ/(100*(1+A))) ∧
    6*min (κ/4) (τ/(100*(1+A))) ≤ 6*(κ*e+τ*d) := by
  have ha := H.curvature
  constructor
  · positivity
  rcases dichotomy H with h|h
  · linarith only [min_le_left (κ/4) (τ/(100*(1+A))),
      mul_le_mul_of_nonneg_left h.le hk.le,mul_nonneg ht.le H.mismatch]
  · have hi : τ/(100*(1+A)) < τ*d := by
      simpa only [← mul_div_assoc,mul_one] using mul_lt_mul_of_pos_left h ht
    linarith only [hi,min_le_right (κ/4) (τ/(100*(1+A))),mul_nonneg hk.le H.electric]

theorem pure_price (H : LinkBudget A d e z) {κ V P N : ℝ}
    (hk : 0 < κ) (hn : 0 < N) (bochner : P = 6*κ*N*e+V)
    (parallel : d ≤ 1/(100*(1+A))) :
    V < P-(3/2)*κ*N := by
  have he := (dichotomy H).resolve_right (not_lt.mpr parallel)
  linarith only [bochner,mul_lt_mul_of_pos_left he (mul_pos hk hn)]

theorem parallel_price (H : LinkBudget A d e z) {κ V P N : ℝ}
    (hk : 0 < κ) (hn : 0 < N) (bochner : P = 6*κ*N*e+V)
    (parallel : d = 0) : V ≤ P-3*κ*N := by
  linarith only [bochner,mul_le_mul_of_nonneg_left (exact_parallel H parallel)
    (mul_pos hk hn).le]

end YMMassGap.Turning
