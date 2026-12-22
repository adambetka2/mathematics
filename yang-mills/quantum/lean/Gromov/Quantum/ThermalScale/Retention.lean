module

public import Gromov.Quantum.ThermalScale.Band

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Filter Topology Set
namespace Gromov.Quantum.ThermalScale

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

def cost (μ : Measure X) (H : X → X → ℝ) (l : ℝ) (u : X → ℝ) :=
  l*dot μ u u - weight μ H u

def mix (u v : X → ℝ) (s : ℝ) := fun x => v x + s*u x

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem mix_cont {u v : X → ℝ} (cu : Continuous u) (cv : Continuous v) (s : ℝ) :
    Continuous (mix u v s) := cv.add (continuous_const.mul cu)

theorem dot_mix {u v f : X → ℝ} (cu : Continuous u) (cv : Continuous v) (cf : Continuous f) (s : ℝ) :
    dot μ f (mix u v s) = dot μ f v + s*dot μ f u := by
  rw [swap,show mix u v s = fun z => v z - (-s)*u z by ext; simp [mix],
    residual cv cu cf,swap v f, swap u f]
  ring

theorem norm_mix {u v : X → ℝ} (cu : Continuous u) (cv : Continuous v)
    (orth : dot μ u v = 0) (s : ℝ) :
    dot μ (mix u v s) (mix u v s) = dot μ v v + s^2*dot μ u u := by
  rw [dot_mix cu cv (mix_cont cu cv s), swap _ v, swap (mix u v s) u,
    dot_mix cu cv cv,dot_mix cu cv cu,swap v u, orth]
  ring

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem homogeneous {f u : X → ℝ} {a : ℝ} :
    dot μ f (a • u) = a*dot μ f u := by
  unfold dot
  rw [← integral_const_mul]
  congr 1
  funext z
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem rescale {H : X → X → ℝ} (f : X → ℝ) {B l : ℝ}
    (unit : ∀ g : X → ℝ, Continuous g → dot μ g g = 1 → dot μ f g = 0 →
      B*weight μ H g ≤ l)
    [μ.IsOpenPosMeasure] (u : X → ℝ) (cu : Continuous u) (orth : dot μ f u = 0) :
    B*weight μ H u ≤ l*dot μ u u := by
  by_cases hu : ∀ z, u z = 0
  · simp [weight,dot,hu]
  push Not at hu
  obtain ⟨z,hz⟩ := hu
  have hp : 0 < dot μ u u := cp_pos (a := z) (cu.mul cu)
    (fun x => mul_self_nonneg (u x)) (mul_self_pos.mpr hz)
  let a := (Real.sqrt (dot μ u u))⁻¹
  have ha : a^2*dot μ u u = 1 := by
    rw [show a^2 = (dot μ u u)⁻¹ by unfold a; rw [inv_pow, Real.sq_sqrt hp.le]]
    exact inv_mul_cancel₀ hp.ne'
  have gn : dot μ (a • u) (a • u) = 1 := by
    rw [homogeneous,swap _ u,homogeneous,← mul_assoc,← sq,ha]
  have gg : dot μ f (a • u) = 0 := by rw [homogeneous,orth,mul_zero]
  have hs := unit (a • u) (continuous_const.mul cu) gn gg
  have eq : weight μ H (a • u) = a^2 * weight μ H u := by
    unfold weight
    simp_rw [homogeneous,mul_pow,integral_const_mul]
  rw [eq] at hs
  have ht := mul_le_mul_of_nonneg_right hs hp.le
  rwa [mul_assoc B, mul_assoc (a^2),mul_left_comm (a^2), ha, mul_one] at ht

variable {H : X → X → ℝ}

theorem weight_identity (ch : Continuous (fun p : X × X => H p.1 p.2))
    {u v : X → ℝ} (cu : Continuous u) (cv : Continuous v)
    {B ρ : ℝ} (balance : (2*B-1)*ρ = 1) :
    (B-1)*weight μ H (mix u v (-ρ)) - B*weight μ H (mix u v ρ) =
      (1-ρ^2)*weight μ H u - weight μ H (mix u v 1) := by
  have c (w : X → ℝ) (hw : Continuous w) : Continuous (fun x => dot μ (H x) w ^ 2) := by
    refine Continuous.pow (cp ?_) _
    exact ch.mul (hw.comp continuous_snd)
  unfold weight
  erw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (ci (continuous_const.mul (c _ (mix_cont cu cv (-ρ)))))
      (ci (continuous_const.mul (c _ (mix_cont cu cv ρ)))),
    ← integral_sub (ci (continuous_const.mul (c _ cu))) (ci (c _ (mix_cont cu cv 1)))]
  apply integral_congr_ae
  filter_upwards with x
  have cx : Continuous (H x) := ch.comp (continuous_const.prodMk continuous_id)
  simp only [Pi.mul_apply,dot_mix cu cv cx]
  linear_combination -2 * dot μ (H x) u * dot μ (H x) v * balance

theorem retention (ch : Continuous (fun p : X × X => H p.1 p.2))
    {u v : X → ℝ} (cu : Continuous u) (cv : Continuous v)
    (orth : dot μ u v = 0) {B ρ l : ℝ} (hb : 1 ≤ B) (balance : (2*B-1)*ρ = 1)
    (rate : B*weight μ H (mix u v ρ) ≤ l * dot μ (mix u v ρ) (mix u v ρ)) :
    (1-ρ^2)*cost μ H l u ≤ cost μ H l (fun z => u z + v z) := by
  have pos : 0 ≤ weight μ H (mix u v (-ρ)) := integral_nonneg fun _ => sq_nonneg _
  rw [show (fun z => u z + v z) = mix u v 1 by ext; simp [mix, add_comm]]
  unfold cost
  rw [norm_mix cu cv orth]
  rw [norm_mix cu cv orth] at rate
  linarith only [rate,weight_identity (μ := μ) ch cu cv balance,
    mul_nonneg (sub_nonneg.mpr hb) pos]

end Gromov.Quantum.ThermalScale
