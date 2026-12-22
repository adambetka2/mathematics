module

public import MassGap.Feedback.Conditional
public import MassGap.Feedback.Infinite
public import MassGap.Lattice.Slab.Moments

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

variable (S : DiscreteOSSystem)

structure Window (Ω : Type*) (B : MeasurableSpace Ω) [m : MeasurableSpace Ω]
    (μ : Measure Ω) where
  left : OSHilbert S →ₗᵢ[ℝ] Lp ℝ 2 μ
  mid : OSHilbert S →ₗᵢ[ℝ] Lp ℝ 2 μ
  right : OSHilbert S →ₗᵢ[ℝ] Lp ℝ 2 μ
  lmem : ∀ x, left x ∈ lpMeas ℝ ℝ B 2 μ
  rmem : ∀ x, right x ∈ lpMeas ℝ ℝ B 2 μ
  lm : ∀ x, ⟪left x,mid x⟫ = ⟪x,osTransfer S x⟫
  rm : ∀ x, ⟪right x,mid x⟫ = ⟪x,osTransfer S x⟫
  lr : ∀ x, ⟪left x,right x⟫ = ‖osTransfer S x‖^2

variable {S} {Ω : Type*} {B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [Fact (B ≤ m)] (W : Window S Ω B μ) {η : ℝ}

def Window.Flexible (η : ℝ) : Prop :=
  ∀ x, ⟪x,osVac S⟫ = 0 → η * ‖x‖^2 ≤ residual B (W.mid x)

theorem Window.local_test (hf : W.Flexible η)
    {x : OSHilbert S} (hx : ⟪x,osVac S⟫ = 0) :
    2 * ⟪x,osTransfer S x⟫^2 ≤
      (1-η) * ‖x‖^2 * (‖x‖^2 + ‖osTransfer S x‖^2) := by
  have he := predictor (lpMeas ℝ ℝ B 2 μ) (x:=W.mid x)
    ((lpMeas ℝ ℝ B 2 μ).add_mem (W.lmem x) (W.rmem x))
  rw [inner_add_left,W.lm,W.rm,norm_add_sq_real,W.lr,
    LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map] at he
  have hl := hf x hx
  rw [residual_eq] at hl
  linarith only [he,mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ ‖x‖^2+‖osTransfer S x‖^2)]

def Squared (S : DiscreteOSSystem) (r : ℝ) : Prop :=
  ∀ x, ⟪x,osVac S⟫ = 0 → ‖osTransfer S x‖^2 ≤ r * ‖x‖^2

theorem norm_of_square {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ⟪x,osVac S⟫ = 0 → ⟪x,osTransfer S x⟫^2 ≤ r * (‖x‖^2)^2) :
    Squared S r := by
  intro x hx
  let y := osTransfer S x
  have hy : ⟪y,osVac S⟫ = 0 := by
    unfold y
    rw [osTransfer_symm,osTransfer_vac,hx]
  have hs : ‖y‖^2 * ‖y‖^2 ≤ ⟪x,osTransfer S x⟫ * ⟪y,osTransfer S y⟫ := by
    have hc := psdBilin_cauchy_schwarz (fun u v : OSHilbert S => ⟪u,osTransfer S v⟫)
      (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
      (fun u v => by rw [← osTransfer_symm,real_inner_comm]) (osTransfer_nonneg S) x y
    have he : ⟪x,osTransfer S y⟫ = ‖y‖^2 := by rw [← osTransfer_symm]; exact real_inner_self_eq_norm_sq _
    rw [he,sq] at hc
    exact hc
  change ‖y‖^2 ≤ _
  by_cases hn : y = 0
  · rw [hn,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have ht := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow (inner ℝ _ _)] at ht
  have hu := mul_le_mul (h x hx) (h y hy) (sq_nonneg _) (by positivity)
  have he : (‖y‖^2)^2 * (‖y‖^2)^2 ≤ (r * ‖x‖^2)^2 * (‖y‖^2)^2 := by
    linarith only [ht,hu]
  exact le_of_sq_le_sq (le_of_mul_le_mul_right he (by positivity)) (by positivity)

theorem Window.step (hf : W.Flexible η) (hl : η < 1)
    {q : ℝ} (hq : 0 ≤ q) (hb : Squared S q) :
    Squared S ((1-η)*(1+q)/2) := by
  have hh : 0 < 1-η := by linarith
  apply norm_of_square (by positivity)
  intro x hx
  linarith only [W.local_test hf hx,
    mul_le_mul_of_nonneg_left (hb x hx) (by positivity : 0 ≤ (1-η)*‖x‖^2)]

theorem Window.contraction (hf : W.Flexible η) (hi : 0 < η) (hl : η < 1) :
    Squared S ((1-η)/(1+η)) := by
  let q := (1-η)/(1+η)
  have hh : 0 < 1-η := by linarith
  have hq : 0 < q := by unfold q; positivity
  have fixed : (1-η)*(1+q)/2 = q := by unfold q; field_simp; ring
  have he (n : ℕ) : Squared S (q+(1/2:ℝ)^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      apply norm_of_square (by positivity)
      intro x _
      exact (pow_le_pow_left₀ (osTransfer_nonneg S x) (osTransfer_le_one S x) 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
    | succ n ih =>
      intro x hx
      refine (W.step hf hl (by positivity) ih x hx).trans
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [pow_succ]
      linarith only [fixed,mul_nonneg hi.le (by positivity : 0 ≤ (1/2:ℝ)^n)]
  intro x hx
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa only [add_zero] using ge_of_tendsto' ((ht.const_add q).mul_const (‖x‖^2))
    (fun n => he n x hx)

def energy (η : ℝ) := log ((1+η)/(1-η))/2

theorem energy_ge (hi : 0 < η) (hl : η < 1) : η ≤ energy η := by
  have hq := Slab.exp_trapezoid (show 0 ≤ 2*η by positivity)
  rw [energy,le_div_iff₀ (by norm_num),← exp_le_exp,exp_log (div_pos (by linarith) (by linarith)),
    le_div_iff₀ (by linarith)]
  rw [mul_comm η]
  linarith only [hq]

theorem Window.gap (hf : W.Flexible η) (hi : 0 < η) (hl : η < 1) :
    HasTransferGap (osTransfer S) (osVac S) (energy η) := by
  refine ⟨hi.trans_le (energy_ge hi hl),osVac_norm _,osTransfer_vac _,osTransfer_symm _,
    osTransfer_nonneg _,osTransfer_le_one _,?_⟩
  intro x hx
  have he : exp (-energy η)^2 = (1-η)/(1+η) := by
    rw [sq,← exp_add,energy,show - (log ((1+η)/(1-η))/2) + -(log ((1+η)/(1-η))/2)
      = -log ((1+η)/(1-η)) by ring,exp_neg,exp_log (div_pos (by linarith) (by linarith)),inv_div]
  have hnorm : ‖osTransfer S x‖ ≤ exp (-energy η)*‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he]
    exact W.contraction hf hi hl x hx
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans (le_of_eq (by ring))))

end YMMassGap.Feedback
