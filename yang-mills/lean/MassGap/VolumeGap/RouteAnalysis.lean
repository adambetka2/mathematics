module

public import MassGap.VolumeGap.TransferOperator
public import MassGap.ThermalBridge.Trajectory
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
open Gromov.Quantum.Thermal

namespace YMMassGap.VolumeGap

def wilsonRun (k : ℕ) (β : ℕ → ℕ → ℝ) : ThermalBridge.Run :=
  fun p N => wilsonLogRect k (β p N)

lemma defect_wilsonLogRect_eq_rectDefect {k t : ℕ} (hk : 0 < k) (β : ℝ) :
    ThermalBridge.defect (wilsonLogRect k β) t = rectDefect (k * t) β := by
  by_cases ht : t = 0
  · subst ht
    simp [ThermalBridge.defect, rectDefect, wilsonLogRect]
  · have : NeZero t := ⟨ht⟩
    have hkt : NeZero (k * t) := ⟨Nat.mul_ne_zero hk.ne' ht⟩
    have : NeZero (3 * t) := ⟨Nat.mul_ne_zero (by decide) ht⟩
    have : NeZero (2 * t) := ⟨Nat.mul_ne_zero (by decide) ht⟩
    have : NeZero (3 * (k * t)) := ⟨Nat.mul_ne_zero (by decide) hkt.out⟩
    have : NeZero (2 * (k * t)) := ⟨Nat.mul_ne_zero (by decide) hkt.out⟩
    rw [ThermalBridge.defect, wilsonLogRect_apply hk, wilsonLogRect_apply hk, rectDefect_eq]
    have h3 : k * (3 * t) = 3 * (k * t) := by ring
    have h2 : k * (2 * t) = 2 * (k * t) := by ring
    simp only [h3, h2]

theorem wilson_calibrated_of_control
    {D : ℕ → ℕ} {k A : ℕ} {β : ℕ → ℕ → ℝ} {Φ v : ℝ → ℝ} {B C : ℝ}
    (hk : 0 < k) (hA : 3 ≤ A) (ha : Real.exp (-(A : ℝ)) < ThermalBridge.Wilson.high)
    (hs : B < Real.log A + ThermalBridge.Wilson.potential C ThermalBridge.Wilson.high)
    (hc : 0 ≤ C) (hd : ∀ x, HasDerivAt Φ (v x) x)
    (hrun : ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      0 < D N ∧ 0 ≤ β p N ∧ MonotoneOn Φ (Set.Icc 0 (β p N)) ∧
      Φ (β p N) - Φ 0 ≤ Real.log (D N) + B ∧
      ThermalBridge.Wilson.Control (k * (A * D N)) (β p N) C v) :
    ThermalBridge.Wilson.Calibrated D (wilsonRun k β) k A β Φ v B C := by
  refine ⟨hA, ha, hs, hc, hd, ?_⟩
  filter_upwards [hrun] with p hp
  exact hp.mono fun N ⟨hD, hβ, hm, hbud, hctrl⟩ =>
    ⟨hD, hβ, wilson_tori k hk (β p N) hβ, wilsonLogRect_matches k hk (β p N), hm, hbud, hctrl⟩

theorem volume_gap_of_wilson_control
    {k A D : ℕ} {β B C : ℝ} {Φ v : ℝ → ℝ}
    (hk : 0 < k) (hD : 0 < D) (hA : 3 ≤ A)
    (ha : Real.exp (-(A : ℝ)) < ThermalBridge.Wilson.high)
    (hs : B < Real.log A + ThermalBridge.Wilson.potential C ThermalBridge.Wilson.high)
    (hc : 0 ≤ C) (hβ : 0 ≤ β)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Set.Icc 0 β))
    (hbud : Φ β - Φ 0 ≤ Real.log D + B)
    (hctrl : ThermalBridge.Wilson.Control (k * (A * D)) β C v) :
    ∀ (n : ℕ) (hn : 3 * (k * (A * D)) ≤ n),
      have : NeZero n := ⟨by
        have := Nat.mul_pos hk (Nat.mul_pos (show 0 < A by omega) hD)
        omega⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) (1 / ((k * D : ℕ) : ℝ)) (Real.log (125 / 98) / (A : ℝ)) := by
  have H := wilsonTori k hk β hβ
  have hdef_k : ThermalBridge.defect (wilsonLogRect k β) (A * D) ≤ 1 / 1000 :=
    ThermalBridge.Wilson.one_box H (wilsonLogRect_matches k hk β) hD hA ha hs hc hβ hd hm hbud hctrl
  rw [defect_wilsonLogRect_eq_rectDefect hk] at hdef_k
  intro n hn
  have hAD : 3 ≤ A * D := by nlinarith
  have hkt3 : 3 ≤ k * (A * D) := by nlinarith
  have hkD_pos : (0 : ℝ) < ((k * D : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hD
  have ha_pos : (0 : ℝ) < 1 / ((k * D : ℕ) : ℝ) := one_div_pos.mpr hkD_pos
  have hgap := wilson_transferGap_of_defect hkt3 hn hβ ha_pos hdef_k
  have hmass_eq : Real.log (125 / 98) / (((k * (A * D) : ℕ) : ℝ) * (1 / ((k * D : ℕ) : ℝ))) =
      Real.log (125 / 98) / (A : ℝ) := by
    have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
    push_cast
    field_simp [hkD_pos.ne', hA_ne]
  simpa only [hmass_eq] using hgap

theorem spectral_entropy_control_bound {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (E E' : ι → ℝ) (hE : ∀ i ∈ F, 0 ≤ E i) (hscale : ∀ i ∈ F, -E' i ≤ v * E i) :
    let S : ℝ := ∑ i ∈ F, Real.exp (-t * E i)
    let X : ℝ := Real.log (1 + S)
    let p : ι → ℝ := fun i => Real.exp (-t * E i) / S
    let H : ℝ := -∑ i ∈ F, p i * Real.log (p i)
    (S / (1 + S)) * (∑ i ∈ F, p i * (-t * E' i)) ≤ v * X * (-Real.log X + H) := by
  intro S X p H
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => Real.exp_pos _) hF
  have h1S_pos : 0 < 1 + S := by linarith
  have hX_pos : 0 < X := Real.log_pos (by linarith)
  have hp_nn : ∀ i ∈ F, 0 ≤ p i := fun i _ => div_nonneg (Real.exp_pos _).le hS_pos.le
  have hp_sum : ∑ i ∈ F, p i = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div, div_self hS_pos.ne']
  have hshannon : ∑ i ∈ F, p i * (t * E i) = -Real.log S + H := by
    have hterm : ∀ i ∈ F, p i * Real.log (p i) = -p i * (t * E i) - p i * Real.log S := by
      intro i _
      dsimp only [p]
      rw [Real.log_div (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
      ring
    have hsum : ∑ i ∈ F, p i * Real.log (p i) =
        -(∑ i ∈ F, p i * (t * E i)) - Real.log S := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      simp only [neg_mul, Finset.sum_neg_distrib]
    dsimp only [H]
    linarith
  have hstep1 : ∑ i ∈ F, p i * (-t * E' i) ≤ v * (-Real.log S + H) := by
    calc ∑ i ∈ F, p i * (-t * E' i)
        = ∑ i ∈ F, (p i * t) * (-E' i) := Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ F, (p i * t) * (v * E i) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hscale i hi) (mul_nonneg (hp_nn i hi) ht.le)
      _ = v * ∑ i ∈ F, p i * (t * E i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = v * (-Real.log S + H) := by rw [hshannon]
  have hX_le_S : X ≤ S := by
    have h1 := Real.log_le_sub_one_of_pos h1S_pos
    dsimp only [X]; linarith
  have hlog_le : -Real.log S ≤ -Real.log X :=
    neg_le_neg (Real.log_le_log hX_pos hX_le_S)
  have hfrac_le_X : S / (1 + S) ≤ X := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1S_pos)
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + S)⁻¹ = S / (1 + S) := by field_simp [h1S_pos.ne']; ring
    dsimp only [X]; linarith
  have hshannon_nn : 0 ≤ -Real.log S + H := by
    rw [← hshannon]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hp_nn i hi) (mul_nonneg ht.le (hE i hi))
  have hrhs_nn : 0 ≤ -Real.log X + H := by linarith
  have h1 : (S / (1 + S)) * (∑ i ∈ F, p i * (-t * E' i)) ≤
      (S / (1 + S)) * (v * (-Real.log X + H)) :=
    mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) hv))
      (div_nonneg hS_pos.le h1S_pos.le)
  have h2 : (S / (1 + S)) * (v * (-Real.log X + H)) ≤ X * (v * (-Real.log X + H)) :=
    mul_le_mul_of_nonneg_right hfrac_le_X (mul_nonneg hv hrhs_nn)
  linarith

theorem slab_angle_length_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ : 0 ≤ β) (B B' : ℝ → H)
    (hB_ne : ∀ s ∈ Set.Icc 0 β, B s ≠ 0)
    (hderiv : ∀ s ∈ Set.Icc 0 β, HasDerivAt B (B' s) s)
    (hB'_cont : ContinuousOn B' (Set.Icc 0 β))
    (J : H) (hJ : ‖J‖ = 1) :
    let v : ℝ → H := fun s => ‖B s‖⁻¹ • B s
    let C : ℝ → ℝ := fun s =>
      (‖B' s‖ ^ 2 * ‖B s‖ ^ 2 - (inner ℝ (B' s) (B s)) ^ 2) / ‖B s‖ ^ 4
    (∀ s ∈ Set.Icc 0 β, 0 ≤ C s) ∧
    Real.arccos (inner ℝ J (v β)) ≤
      Real.arccos (inner ℝ J (v 0)) + ∫ s in (0 : ℝ)..β, Real.sqrt (C s) := by
  intro v C
  have hC_nn : ∀ s ∈ Set.Icc 0 β, 0 ≤ C s := by
    intro s hs
    dsimp only [C]
    refine div_nonneg ?_ (by positivity)
    have hcs : |inner ℝ (B' s) (B s)| ≤ ‖B' s‖ * ‖B s‖ := abs_real_inner_le_norm (B' s) (B s)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow] at hsq
    linarith
  refine ⟨hC_nn, ?_⟩

  have hB_cont : ContinuousOn B (Set.Icc 0 β) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hC_cont : ContinuousOn C (Set.Icc 0 β) := by
    refine (((hB'_cont.norm.pow 2).mul (hB_cont.norm.pow 2)).sub
      ((hB'_cont.inner hB_cont).pow 2)).div (hB_cont.norm.pow 4) ?_
    intro s hs
    exact pow_ne_zero 4 (norm_ne_zero_iff.mpr (hB_ne s hs))
  have hsqrtC_int : IntervalIntegrable (fun s => Real.sqrt (C s)) volume 0 β :=
    (hC_cont.sqrt).intervalIntegrable_of_Icc hβ

  let f : ℝ → ℝ := fun s => inner ℝ J (v s)
  let g : ℝ → ℝ := fun s => inner ℝ J (B s)
  let r : ℝ → ℝ := fun s => ‖B s‖ ^ 2
  have hg_deriv : ∀ s ∈ Set.Icc 0 β, HasDerivAt g (inner ℝ J (B' s)) s := fun s hs => by
    have h1 := (hasDerivAt_const s J).inner ℝ (hderiv s hs)
    simpa [g, inner_zero_left] using h1
  have hr_deriv : ∀ s ∈ Set.Icc 0 β, HasDerivAt r (2 * inner ℝ (B' s) (B s)) s := fun s hs => by
    have h1 := (hderiv s hs).inner ℝ (hderiv s hs)
    have h2 : (fun s => inner ℝ (B s) (B s)) = r := funext fun s => real_inner_self_eq_norm_sq (B s)
    rw [h2] at h1
    convert h1 using 1
    rw [real_inner_comm (B s) (B' s)]; ring
  have hnorm_deriv : ∀ s ∈ Set.Icc 0 β, HasDerivAt (fun t => ‖B t‖)
      (inner ℝ (B' s) (B s) / ‖B s‖) s := fun s hs => by
    have hpos : 0 < r s := sq_pos_of_pos (norm_pos_iff.mpr (hB_ne s hs))
    have h1 := (hr_deriv s hs).sqrt hpos.ne'
    have h2 : (fun t => Real.sqrt (r t)) = fun t => ‖B t‖ :=
      funext fun t => Real.sqrt_sq (norm_nonneg (B t))
    rw [h2] at h1
    convert h1 using 1
    rw [Real.sqrt_sq (norm_nonneg (B s))]
    field_simp [(norm_pos_iff.mpr (hB_ne s hs)).ne']
  let f' : ℝ → ℝ := fun s =>
    (inner ℝ J (B' s) * ‖B s‖ - inner ℝ J (B s) * (inner ℝ (B' s) (B s) / ‖B s‖)) / ‖B s‖ ^ 2
  have hf_deriv : ∀ s ∈ Set.Icc 0 β, HasDerivAt f (f' s) s := fun s hs => by
    have hne : ‖B s‖ ≠ 0 := norm_ne_zero_iff.mpr (hB_ne s hs)
    have hfeq : f = fun t => g t / ‖B t‖ := funext fun t => by
      dsimp only [f, g, v]
      rw [real_inner_smul_right, inv_mul_eq_div]
    rw [hfeq]
    exact (hg_deriv s hs).div (hnorm_deriv s hs) hne
  have hf_abs_le : ∀ s ∈ Set.Icc 0 β, |f s| ≤ 1 := fun s hs => by
    have hv_norm : ‖v s‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (hB_ne s hs)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hB_ne s hs))]
    have h1 := abs_real_inner_le_norm J (v s)
    rwa [hJ, hv_norm, mul_one] at h1

  have hf'_bound : ∀ s ∈ Set.Icc 0 β, |f' s| ≤ Real.sqrt (1 - f s ^ 2) * Real.sqrt (C s) := by
    intro s hs
    have hBn_pos : 0 < ‖B s‖ := norm_pos_iff.mpr (hB_ne s hs)
    let u : H := ‖B s‖⁻¹ • B' s - (inner ℝ (B' s) (B s) / ‖B s‖ ^ 3) • B s
    let w : H := J - f s • v s
    have hu_orth : inner ℝ (v s) u = 0 := by
      dsimp only [v, u]
      rw [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (B s) (B' s)]
      field_simp [hBn_pos.ne']
      ring
    have hu_norm_sq : ‖u‖ ^ 2 = C s := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [u, C]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (B s) (B' s)]
      field_simp [hBn_pos.ne']
      ring
    have hw_norm_sq : ‖w‖ ^ 2 = 1 - f s ^ 2 := by
      have hv_norm : ‖v s‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hBn_pos, inv_mul_cancel₀ hBn_pos.ne']
      dsimp only [w]
      rw [norm_sub_sq_real, hJ, one_pow, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right]
      change 1 - 2 * (f s * f s) + f s ^ 2 = 1 - f s ^ 2
      ring
    have hf'_eq : f' s = inner ℝ w u := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_smul_left, hu_orth, mul_zero, sub_zero]
      dsimp only [u, f']
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      field_simp [hBn_pos.ne']
    rw [hf'_eq]
    have hcs : |inner ℝ w u| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
    have hw_eq : ‖w‖ = Real.sqrt (1 - f s ^ 2) := by
      rw [← hw_norm_sq, Real.sqrt_sq (norm_nonneg w)]
    have hu_eq : ‖u‖ = Real.sqrt (C s) := by
      rw [← hu_norm_sq, Real.sqrt_sq (norm_nonneg u)]
    rwa [hw_eq, hu_eq] at hcs

  have hreg : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.arccos ((1 - ε) * f β) - Real.arccos ((1 - ε) * f 0) ≤
        ∫ s in (0 : ℝ)..β, Real.sqrt (C s) := by
    intro ε hε0 hε1
    have h1ε_pos : 0 < 1 - ε := by linarith
    have h1ε_lt1 : 1 - ε < 1 := by linarith
    let θ : ℝ → ℝ := fun s => Real.arccos ((1 - ε) * f s)
    let θ' : ℝ → ℝ := fun s =>
      -((1 - ε) * f' s) / Real.sqrt (1 - ((1 - ε) * f s) ^ 2)
    have hdenom_pos : ∀ s ∈ Set.Icc 0 β, 0 < 1 - ((1 - ε) * f s) ^ 2 := by
      intro s hs
      have hfs : f s ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf_abs_le s hs)
      have hmul : ((1 - ε) * f s) ^ 2 ≤ (1 - ε) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (1 - ε)]
      have hsq_lt : (1 - ε) ^ 2 < 1 := by nlinarith
      linarith
    have hθ_deriv : ∀ s ∈ Set.Icc 0 β, HasDerivAt θ (θ' s) s := by
      intro s hs
      have hne_pos : (1 - ε) * f s ≠ 1 := by
        intro h1; have := hdenom_pos s hs; rw [h1] at this; norm_num at this
      have hne_neg : (1 - ε) * f s ≠ -1 := by
        intro h1; have := hdenom_pos s hs; rw [h1] at this; norm_num at this
      have hcomp := (Real.hasDerivAt_arccos hne_neg hne_pos).comp s ((hf_deriv s hs).const_mul (1 - ε))
      have heq : -(1 / Real.sqrt (1 - ((1 - ε) * f s) ^ 2)) * ((1 - ε) * f' s) = θ' s := by
        dsimp only [θ']; ring
      exact heq ▸ hcomp
    have hf'_cont : ContinuousOn f' (Set.Icc 0 β) := by
      dsimp only [f']
      refine (((continuousOn_const.inner hB'_cont).mul hB_cont.norm).sub
        ((continuousOn_const.inner hB_cont).mul
          ((hB'_cont.inner hB_cont).div hB_cont.norm fun s hs => norm_ne_zero_iff.mpr (hB_ne s hs)))).div
        (hB_cont.norm.pow 2) fun s hs => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hB_ne s hs))
    have hf_cont : ContinuousOn f (Set.Icc 0 β) :=
      fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
    have hθ'_cont : ContinuousOn θ' (Set.Icc 0 β) := by
      dsimp only [θ']
      refine ((continuousOn_const.mul hf'_cont).neg).div
        ((continuousOn_const.sub ((continuousOn_const.mul hf_cont).pow 2)).sqrt) fun s hs =>
          (Real.sqrt_pos.mpr (hdenom_pos s hs)).ne'
    have hftc : (∫ s in (0 : ℝ)..β, θ' s) = θ β - θ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hβ
        (fun s hs => (hθ_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => hθ_deriv s ⟨hs.1.le, hs.2.le⟩)
        (hθ'_cont.intervalIntegrable_of_Icc hβ)
    rw [← hftc]
    refine intervalIntegral.integral_mono_on hβ (hθ'_cont.intervalIntegrable_of_Icc hβ) hsqrtC_int
      fun s hs => ?_
    have hden_gt : Real.sqrt (1 - f s ^ 2) ≤ Real.sqrt (1 - ((1 - ε) * f s) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow]
      have h1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (f s)]
    have hden_pos : 0 < Real.sqrt (1 - ((1 - ε) * f s) ^ 2) :=
      Real.sqrt_pos.mpr (hdenom_pos s hs)
    dsimp only [θ']
    rw [div_le_iff₀ hden_pos]
    have h1 : -((1 - ε) * f' s) ≤ (1 - ε) * |f' s| := by
      have := neg_le_abs (f' s)
      nlinarith
    have h2 : (1 - ε) * |f' s| ≤ (1 - ε) * (Real.sqrt (1 - f s ^ 2) * Real.sqrt (C s)) :=
      mul_le_mul_of_nonneg_left (hf'_bound s hs) h1ε_pos.le
    have h3 : (1 - ε) * (Real.sqrt (1 - f s ^ 2) * Real.sqrt (C s)) ≤
        Real.sqrt (C s) * Real.sqrt (1 - ((1 - ε) * f s) ^ 2) := by
      have h4 : Real.sqrt (1 - f s ^ 2) * Real.sqrt (C s) ≤
          Real.sqrt (1 - ((1 - ε) * f s) ^ 2) * Real.sqrt (C s) :=
        mul_le_mul_of_nonneg_right hden_gt (Real.sqrt_nonneg _)
      have h5 : 0 ≤ Real.sqrt (1 - ((1 - ε) * f s) ^ 2) * Real.sqrt (C s) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    linarith

  have hlim : Tendsto (fun ε : ℝ => Real.arccos ((1 - ε) * f β) - Real.arccos ((1 - ε) * f 0))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.arccos (f β) - Real.arccos (f 0))) := by
    have hc : Continuous (fun ε : ℝ => Real.arccos ((1 - ε) * f β) - Real.arccos ((1 - ε) * f 0)) :=
      (Real.continuous_arccos.comp ((continuous_const.sub continuous_id).mul continuous_const)).sub
        (Real.continuous_arccos.comp ((continuous_const.sub continuous_id).mul continuous_const))
    have h0 : Real.arccos ((1 - (0 : ℝ)) * f β) - Real.arccos ((1 - (0 : ℝ)) * f 0) =
        Real.arccos (f β) - Real.arccos (f 0) := by simp
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : Real.arccos (f β) - Real.arccos (f 0) ≤ ∫ s in (0 : ℝ)..β, Real.sqrt (C s) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hreg ε hε.1 hε.2
  linarith

theorem slab_angle_threshold {δ L c X Ψ : ℝ}
    (hδL_nn : 0 ≤ δ + L) (hδL : δ + L ≤ 223 / 10000)
    (hc_mem : c ∈ Set.Icc (-1 : ℝ) 1)
    (hangle : Real.arccos c ≤ δ + L)
    (hray : c ≤ Real.exp (-X / 2))
    (hΨ : Ψ ≤ 2 * X) :
    Ψ ≤ 1 / 1000 := by
  have hpi : δ + L ≤ Real.pi := hδL.trans (by linarith [Real.two_le_pi])
  have hcos_le : Real.cos (δ + L) ≤ c := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg c) hpi hangle
    rwa [Real.cos_arccos hc_mem.1 hc_mem.2] at h1
  have hcos_lb : (199950271 : ℝ) / 200000000 ≤ Real.cos (δ + L) := by
    have h1 : 1 - (δ + L) ^ 2 / 2 ≤ Real.cos (δ + L) := Real.one_sub_sq_div_two_le_cos
    have h2 : (δ + L) ^ 2 ≤ (223 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hδL_nn hδL 2
    linarith
  have hexp_lb : Real.exp (-(1 / 4000 : ℝ)) ≤ (199950271 : ℝ) / 200000000 := by
    have h1 : (1 : ℝ) + 1 / 4000 ≤ Real.exp (1 / 4000) := by
      have := Real.add_one_le_exp (1 / 4000 : ℝ); linarith
    have h2 : Real.exp (-(1 / 4000 : ℝ)) ≤ (1 + 1 / 4000 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) h1
    have h3 : (1 + 1 / 4000 : ℝ)⁻¹ ≤ (199950271 : ℝ) / 200000000 := by norm_num
    exact h2.trans h3
  have hexp_le : Real.exp (-(1 / 4000 : ℝ)) ≤ Real.exp (-X / 2) :=
    (hexp_lb.trans hcos_lb).trans (hcos_le.trans hray)
  have hX : X ≤ 1 / 2000 := by
    have := Real.exp_le_exp.mp hexp_le
    linarith
  linarith

theorem clock_loss_ruins_physical_mass {ε : ℝ} (hε : 0 < ε)
    (D : ℕ → ℕ) (hD_top : Tendsto D atTop atTop) :
    let Φ : ℝ → ℝ := fun b => b
    let v : ℝ → ℝ := fun _ => 1
    let m_lat : ℝ → ℝ := fun b => Real.exp (-(1 + ε) * b)
    let P_toy : ℕ → ℝ → ℝ := fun L b => Real.exp (-(L : ℝ) * m_lat b)
    (∀ b, HasDerivAt Φ (v b) b) ∧
    (∀ L b, HasDerivAt (P_toy L) ((1 + ε) * v b * P_toy L b * (-Real.log (P_toy L b))) b) ∧
    (∀ᶠ N in atTop, Φ (Real.log (D N)) - Φ 0 = Real.log (D N)) ∧
    Tendsto (fun N => (D N : ℝ) * m_lat (Real.log (D N))) atTop (nhds 0) := by
  intro Φ v m_lat P_toy
  refine ⟨fun b => hasDerivAt_id b, ?_, ?_, ?_⟩
  · intro L b
    have hm : HasDerivAt m_lat (-(1 + ε) * m_lat b) b := by
      have h1 : HasDerivAt m_lat (Real.exp (-(1 + ε) * b) * (-(1 + ε) * 1)) b :=
        ((hasDerivAt_id b).const_mul (-(1 + ε))).exp
      convert h1 using 1
      dsimp only [m_lat]; ring
    have hP := (hm.const_mul (-(L : ℝ))).exp
    convert hP using 1
    dsimp only [P_toy, v]
    rw [Real.log_exp]
    ring
  · exact Eventually.of_forall fun N => by simp [Φ]
  ·
    have hlim_rpow : Tendsto (fun x : ℝ => x ^ (-ε)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hε
    have hD_real : Tendsto (fun N => (D N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hD_top
    have hcomp := hlim_rpow.comp hD_real
    refine hcomp.congr' ?_
    filter_upwards [hD_top.eventually (eventually_ge_atTop 1)] with N hN
    have hDN_pos : (0 : ℝ) < (D N : ℝ) := by exact_mod_cast (show 0 < D N by omega)
    dsimp only [Function.comp_apply, m_lat]
    rw [Real.rpow_def_of_pos hDN_pos]
    have h1 : (D N : ℝ) = Real.exp (Real.log (D N : ℝ)) := (Real.exp_log hDN_pos).symm
    conv_rhs => arg 1; rw [h1]
    rw [← Real.exp_add]
    congr 1; ring

theorem clock_loss_empties_thermal {ε : ℝ} (hε : 0 < ε)
    {D : ℕ → ℕ} (hD_top : Tendsto D atTop atTop)
    {Z : ThermalBridge.Run}
    (hTori : ∀ p N, Gromov.Quantum.Thermal.Tori (Z p N))
    (hr : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t →
      ∃ i : ℕ, Real.exp (-((D N : ℝ) ^ (-(1 + ε)))) ≤ (hTori p N).r (3 * t) (3 * t) (3 * t) i) :
    ThermalBridge.thermal D Z = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro h ⟨hh_pos, hh_ev⟩
  have hD_real : Tendsto (fun N => (D N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hlim_exp : Tendsto (fun N => h * ((D N : ℝ) ^ (-ε))) atTop (nhds 0) := by
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop hε).comp hD_real).const_mul h
  have hsmall_N : ∀ᶠ N in atTop, 1 ≤ D N ∧ h * ((D N : ℝ) ^ (-ε)) < Real.log (1000 / 999) :=
    (hD_top.eventually (eventually_ge_atTop 1)).and
      (hlim_exp.eventually (gt_mem_nhds (Real.log_pos (by norm_num))))
  have hcomb := hh_ev.and hr
  obtain ⟨p, hp_freq, hp_hr⟩ := hcomb.exists
  have hbad := (hp_freq.and_eventually (hp_hr.and hsmall_N)).exists
  obtain ⟨N, ⟨t, ht3, ht_le, hdef⟩, hrN, hD1, hsmall⟩ := hbad
  obtain ⟨i, hi⟩ := hrN t ht3
  let H := hTori p N
  have hDN_pos : (0 : ℝ) < (D N : ℝ) := by exact_mod_cast (show 0 < D N by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hterm : (H.r (3 * t) (3 * t) (3 * t) i) ^ t ≤ Real.exp (seed H.thermal t) - 1 := by
    have htr := H.trace (3 * t) (3 * t) (3 * t) t (by omega) (by omega) (by omega) ht3
    exact (htr.summable.le_tsum i fun j _ =>
      pow_nonneg (H.ratios (3 * t) (3 * t) (3 * t) (by omega) (by omega) (by omega) j).1 t).trans_eq
      htr.tsum_eq
  have hpow_lb : Real.exp (-(h * (D N : ℝ) ^ (-ε))) ≤ (H.r (3 * t) (3 * t) (3 * t) i) ^ t := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hi t
    rw [← Real.exp_natCast_mul] at h1
    refine le_trans ?_ h1
    refine Real.exp_le_exp.mpr ?_
    have hmul : (t : ℝ) * ((D N : ℝ) ^ (-(1 + ε))) ≤ h * (D N : ℝ) ^ (-ε) := by
      have h2 := mul_le_mul_of_nonneg_right ht_le (Real.rpow_nonneg hDN_pos.le (-(1 + ε)))
      have h3 : (D N : ℝ) * (D N : ℝ) ^ (-(1 + ε)) = (D N : ℝ) ^ (-ε) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (D N : ℝ)]
        rw [← Real.rpow_add hDN_pos]
        congr 1; ring
      rw [mul_assoc, h3] at h2
      exact h2
    linarith
  have hseed_le : seed H.thermal t ≤ 1 / 1000 :=
    (ThermalBridge.partition H ht3).1.trans hdef
  have hexp_ub : Real.exp (seed H.thermal t) - 1 ≤ 2 / 1000 := by
    have h1 : Real.exp (seed H.thermal t) ≤ Real.exp (1 / 1000) := Real.exp_monotone hseed_le
    have h2 : Real.exp (1 / 1000 : ℝ) ≤ 1 + 2 / 1000 := by
      have h3 := Real.add_one_le_exp (-(1 / 1000 : ℝ))
      rw [Real.exp_neg] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (1 / 1000)).le
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h4
      linarith
    linarith
  have hlb_gt : 999 / 1000 < Real.exp (-(h * (D N : ℝ) ^ (-ε))) := by
    have h1 : -Real.log (1000 / 999) < -(h * (D N : ℝ) ^ (-ε)) := neg_lt_neg hsmall
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1000 / 999)] at h2
    linarith
  linarith

def vacMultTable (d₀ : ℕ) : ThermalBridge.Table :=
  fun _ _ _ _ => Real.log (d₀ : ℝ)

def vacMultTori {d₀ : ℕ} (hd : 1 ≤ d₀) : Gromov.Quantum.Thermal.Tori (vacMultTable d₀) where
  c _ _ _ := 0
  r _ _ _ i := if i < d₀ - 1 then 1 else 0
  ratios _ _ _ _ _ _ i := by split_ifs <;> norm_num
  trace a b d t _ _ _ ht := by
    have ht0 : t ≠ 0 := by omega
    have hsum : HasSum (fun i : ℕ => (if i < d₀ - 1 then (1 : ℝ) else 0) ^ t)
        (∑ i ∈ Finset.range (d₀ - 1), (if i < d₀ - 1 then (1 : ℝ) else 0) ^ t) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        simp only [Finset.mem_range, not_lt] at hi
        have hnot : ¬(i < d₀ - 1) := not_lt.mpr hi
        simp only [hnot, ↓reduceIte, zero_pow ht0]
    have heq_sum : (∑ i ∈ Finset.range (d₀ - 1), (if i < d₀ - 1 then (1 : ℝ) else 0) ^ t) =
        Real.exp (vacMultTable d₀ a b d t - (t : ℝ) * 0) - 1 := by
      have hterm : ∑ i ∈ Finset.range (d₀ - 1), (if i < d₀ - 1 then (1 : ℝ) else 0) ^ t =
          ∑ _i ∈ Finset.range (d₀ - 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by
          have hlt : i < d₀ - 1 := Finset.mem_range.mp hi
          simp only [hlt, ↓reduceIte, one_pow]
      rw [hterm]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, vacMultTable,
        mul_zero, sub_zero, Real.exp_log (by exact_mod_cast (show 0 < d₀ by omega) : (0 : ℝ) < d₀)]
      rw [Nat.cast_sub hd]; simp
    exact heq_sum ▸ hsum
  axes _ _ _ _ _ _ _ _ := ⟨rfl, rfl, rfl⟩

theorem vacuum_multiplicity_breaks_defect {d₀ : ℕ} (hd : 2 ≤ d₀) (D : ℕ → ℕ) :
    (∀ t, Real.log 2 ≤ ThermalBridge.defect (vacMultTable d₀) t ∧
      1 / 1000 < ThermalBridge.defect (vacMultTable d₀) t) ∧
    (∀ t, 80 * Real.log 2 ≤ ThermalBridge.pressure (vacMultTable d₀) t ∧
      3 / 2000 < ThermalBridge.pressure (vacMultTable d₀) t) ∧
    ThermalBridge.thermal D (fun _ _ => vacMultTable d₀) = ∅ := by
  have hd_le : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd
  have hlog2 : Real.log 2 ≤ Real.log (d₀ : ℝ) := Real.log_le_log (by norm_num) hd_le
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hdef : ∀ t, ThermalBridge.defect (vacMultTable d₀) t = Real.log (d₀ : ℝ) := fun t => by
    unfold ThermalBridge.defect vacMultTable; ring
  have hpres : ∀ t, ThermalBridge.pressure (vacMultTable d₀) t = 80 * Real.log (d₀ : ℝ) := fun t => by
    unfold ThermalBridge.pressure ThermalBridge.cube vacMultTable; ring
  refine ⟨fun t => ⟨by rw [hdef]; exact hlog2, by rw [hdef]; linarith⟩,
    fun t => ⟨by rw [hpres]; linarith, by rw [hpres]; linarith⟩, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro h ⟨_, hh⟩
  obtain ⟨p, hp⟩ := hh.exists
  obtain ⟨N, t, _, _, hle⟩ := hp.exists
  have := hdef t
  linarith

def chainTable (r : ℝ) : ThermalBridge.Table :=
  fun a b c t =>
    ((b * c * t : ℕ) : ℝ) * Real.log (1 + r ^ a) +
    ((a * c * t : ℕ) : ℝ) * Real.log (1 + r ^ b) +
    ((a * b * t : ℕ) : ℝ) * Real.log (1 + r ^ c) +
    ((a * b * c : ℕ) : ℝ) * Real.log (1 + r ^ t)

def chainTori {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Gromov.Quantum.Thermal.Tori (chainTable r) := by

  let emb (M : ℕ) : {S : Finset (Fin M) // S.Nonempty} → ℕ :=
    fun S => (Fintype.equivFin {S : Finset (Fin M) // S.Nonempty} S).val
  have hemb_inj : ∀ M, Function.Injective (emb M) := fun M S₁ S₂ h =>
    (Fintype.equivFin _).injective (Fin.ext h)
  refine
    { c := fun a b d =>
        ((b * d : ℕ) : ℝ) * Real.log (1 + r ^ a) +
        ((a * d : ℕ) : ℝ) * Real.log (1 + r ^ b) +
        ((a * b : ℕ) : ℝ) * Real.log (1 + r ^ d)
      r := fun a b d i =>
        if h : ∃ S : {S : Finset (Fin (a * b * d)) // S.Nonempty}, emb (a * b * d) S = i then
          r ^ (Classical.choose h).1.card
        else 0
      ratios := fun a b d _ _ _ i => by
        split_ifs with h
        · exact ⟨pow_nonneg hr0 _, pow_le_one₀ hr0 hr1⟩
        · simp
      trace := fun a b d t _ _ _ ht => by
        set M := a * b * d
        have hdiff : chainTable r a b d t -
            (t : ℝ) * (((b * d : ℕ) : ℝ) * Real.log (1 + r ^ a) +
              ((a * d : ℕ) : ℝ) * Real.log (1 + r ^ b) +
              ((a * b : ℕ) : ℝ) * Real.log (1 + r ^ d)) =
            (M : ℝ) * Real.log (1 + r ^ t) := by
          unfold chainTable
          simp only [M, Nat.cast_mul]; ring
        rw [hdiff, Real.exp_natCast_mul, Real.exp_log (by positivity : (0 : ℝ) < 1 + r ^ t)]

        have hbinom : (1 + r ^ t) ^ M - 1 =
            ∑ S : {S : Finset (Fin M) // S.Nonempty}, (r ^ S.1.card) ^ t := by
          have h1 : (1 + r ^ t) ^ M = ∑ S : Finset (Fin M), (r ^ t) ^ S.card := by
            have hprod : (1 + r ^ t) ^ M = ∏ _i : Fin M, (r ^ t + (1 : ℝ)) := by
              rw [add_comm]; simp [Finset.prod_const]
            rw [hprod, Fintype.prod_add]
            refine Finset.sum_congr rfl fun S _ => ?_
            simp [Finset.prod_const]
          rw [h1]
          have hsplit : ∑ S : Finset (Fin M), (r ^ t) ^ S.card =
              (r ^ t) ^ (∅ : Finset (Fin M)).card +
                ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin M)), (r ^ t) ^ S.card :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ ∅)).symm
          rw [hsplit, Finset.card_empty, pow_zero, add_sub_cancel_left]
          refine (Finset.sum_nbij (fun S : {S : Finset (Fin M) // S.Nonempty} => S.1)
            ?_ ?_ ?_ ?_).symm
          · intro S _; exact Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr S.2, Finset.mem_univ _⟩
          · intro S₁ _ S₂ _ h; exact Subtype.ext h
          · intro S hS
            have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1
            exact ⟨⟨S, hne⟩, Finset.mem_univ _, rfl⟩
          · intro S _; rw [← pow_mul, ← pow_mul, mul_comm]
        rw [hbinom]
        have hzero : ∀ i : ℕ, i ∉ Set.range (emb M) →
            (if h : ∃ S : {S : Finset (Fin M) // S.Nonempty}, emb M S = i then
              r ^ (Classical.choose h).1.card else 0) ^ t = 0 := by
          intro i hi
          split_ifs with h'
          · exact absurd h' hi
          · exact zero_pow (by omega)
        rw [← Function.Injective.hasSum_iff (hemb_inj M) hzero]
        refine (hasSum_fintype _).congr_fun fun S => ?_
        dsimp only [Function.comp_apply]
        split_ifs with h'
        · rw [hemb_inj M (Classical.choose_spec h')]
        · exact absurd ⟨S, rfl⟩ h'
      axes := fun a b d t _ _ _ _ => by
        unfold chainTable
        refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.cast_mul]; ring) }

theorem chainTori_uniform_gap {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a b d i : ℕ) : (chainTori hr0 hr1).r a b d i ≤ r := by
  dsimp only [chainTori]
  split_ifs with h
  · have hcard : 1 ≤ (Classical.choose h).1.card := Finset.Nonempty.card_pos (Classical.choose h).2
    simpa only [pow_one] using pow_le_pow_of_le_one hr0 hr1 hcard
  · exact hr0

theorem extensive_degeneracy_breaks_defect {D : ℕ → ℕ} (hD_top : Tendsto D atTop atTop) :
    let Z : ThermalBridge.Run := fun _ N => chainTable (Real.exp (-(1 / (D N : ℝ))))
    (∀ p N, ∃ H : Gromov.Quantum.Thermal.Tori (Z p N),
      ∀ a b d i, H.r a b d i ≤ Real.exp (-(1 / (D N : ℝ)))) ∧
    ThermalBridge.thermal D Z = ∅ := by
  intro Z
  refine ⟨fun p N => ⟨chainTori (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),
    fun a b d i => chainTori_uniform_gap _ _ a b d i⟩, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro h ⟨hh_pos, hh_ev⟩
  have hlog_pos : 0 < Real.log (1 + Real.exp (-h)) := Real.log_pos (by linarith [Real.exp_pos (-h)])

  have hD_big : ∀ᶠ N in atTop,
      1 ≤ D N ∧ 1 / 1000 < 27 * (D N : ℝ) ^ 3 * Real.log (1 + Real.exp (-h)) := by
    have hlim : Tendsto (fun N => 27 * (D N : ℝ) ^ 3 * Real.log (1 + Real.exp (-h))) atTop atTop :=
      ((Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp hD_top)).const_mul_atTop (by norm_num) |>.atTop_mul_const
        hlog_pos
    exact (hD_top.eventually (eventually_ge_atTop 1)).and
      (hlim.eventually (eventually_gt_atTop (1 / 1000)))
  obtain ⟨p, hp_freq⟩ := hh_ev.exists
  obtain ⟨N, ⟨t, ht3, ht_le, hdef⟩, hD1, hbig⟩ := (hp_freq.and_eventually hD_big).exists
  have hDN_pos : (0 : ℝ) < (D N : ℝ) := by exact_mod_cast (show 0 < D N by omega)

  set r := Real.exp (-(1 / (D N : ℝ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hdef_lb : 27 * (t : ℝ) ^ 3 * Real.log (1 + r ^ t) ≤ ThermalBridge.defect (Z p N) t := by
    have hdef_eq : ThermalBridge.defect (Z p N) t =
        27 * (t : ℝ) ^ 3 * (2 * Real.log (1 + r ^ t) - Real.log (1 + r ^ (2 * t))) := by
      unfold ThermalBridge.defect Z chainTable
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hdef_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)

    have hu0 : 0 ≤ r ^ t := pow_nonneg hr_pos.le t
    have hu1 : r ^ t ≤ 1 := pow_le_one₀ hr_pos.le hr_le
    have hsq : r ^ (2 * t) = (r ^ t) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hsq]
    have hle : Real.log (1 + (r ^ t) ^ 2) ≤ Real.log (1 + r ^ t) :=
      Real.log_le_log (by positivity) (by nlinarith)
    linarith

  by_cases hcase : (t : ℝ) ≤ (D N : ℝ)
  · have hrt_lb : Real.exp (-1) ≤ r ^ t := by
      dsimp only [r]
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (t : ℝ) / (D N : ℝ) ≤ 1 := (div_le_one hDN_pos).mpr hcase
      have heq : (t : ℝ) * -(1 / (D N : ℝ)) = -((t : ℝ) / (D N : ℝ)) := by ring
      linarith
    have hlog_lb : (1 / 4 : ℝ) ≤ Real.log (1 + r ^ t) := by
      have h1 : (1 : ℝ) + 1 / 3 ≤ 1 + Real.exp (-1) := by
        have h3 : (3 : ℝ)⁻¹ ≤ Real.exp (-1) := by
          rw [Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        linarith
      have h2 : Real.log (4 / 3 : ℝ) ≤ Real.log (1 + r ^ t) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h3 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
        have := Real.add_one_le_exp (1 / 4 : ℝ)
        have h4 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
          have hb := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 3) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at hb
          linarith
        have h5 := Real.log_le_log (Real.exp_pos _) h4
        rwa [Real.log_exp] at h5
      linarith
    have ht3_r : (27 : ℝ) ≤ (t : ℝ) ^ 3 := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      nlinarith [sq_nonneg ((t : ℝ) - 3)]
    nlinarith
  · push Not at hcase
    have hrt_lb : Real.exp (-h) ≤ r ^ t := by
      dsimp only [r]
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (t : ℝ) / (D N : ℝ) ≤ h := (div_le_iff₀ hDN_pos).mpr ht_le
      have heq : (t : ℝ) * -(1 / (D N : ℝ)) = -((t : ℝ) / (D N : ℝ)) := by ring
      linarith
    have hlog_lb : Real.log (1 + Real.exp (-h)) ≤ Real.log (1 + r ^ t) :=
      Real.log_le_log (by positivity) (by linarith)
    have hpow_lb : (D N : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 := pow_le_pow_left₀ hDN_pos.le hcase.le 3
    have hprod : 27 * (D N : ℝ) ^ 3 * Real.log (1 + Real.exp (-h)) ≤
        27 * (t : ℝ) ^ 3 * Real.log (1 + r ^ t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_lb (by norm_num)) hlog_lb hlog_pos.le (by positivity)
    linarith

theorem extensive_degeneracy_breaks_control (C : ℝ) (hC : 0 ≤ C) :
    let P_ch : ℕ → ℝ → ℝ := fun L b =>
      ThermalBridge.pressure (chainTable (Real.exp (-Real.exp (-b)))) L
    ∃ (L : ℕ) (b P' : ℝ), 3 ≤ L ∧ 0 < b ∧
      P_ch L b ∈ Set.Ioo (Real.exp (-(L : ℝ))) ThermalBridge.Wilson.high ∧
      HasDerivAt (P_ch L) P' b ∧
      ThermalBridge.Wilson.cost C (P_ch L b) < P' := by
  intro P_ch

  have hP_eq : ∀ L b, P_ch L b =
      108 * (L : ℝ) ^ 3 * (3 * Real.log (1 + Real.exp (-(L : ℝ) * Real.exp (-b))) -
        Real.log (1 + Real.exp (-(3 * (L : ℝ)) * Real.exp (-b)))) := by
    intro L b
    dsimp only [P_ch]
    unfold ThermalBridge.pressure ThermalBridge.cube chainTable
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have h1 : (L : ℝ) * -Real.exp (-b) = -(L : ℝ) * Real.exp (-b) := by ring
    have h2 : 3 * (L : ℝ) * -Real.exp (-b) = -(3 * (L : ℝ)) * Real.exp (-b) := by ring
    rw [h1, h2]
    ring

  let target : ℝ := 2 * (Real.log 10000 + C * Real.sqrt (Real.log 10000) + 1)
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (max (100 : ℝ) (Real.exp (target / 3)))
  have hL100 : (100 : ℝ) < (L : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL_gt
  have hL_exp : Real.exp (target / 3) < (L : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL_gt
  have hL3 : 3 ≤ L := by
    have : (3 : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this.le
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith

  set α : ℝ := Real.log ((1000000 : ℝ) * (L : ℝ) ^ 3)
  have hα_pos : 0 < α := by
    have hL3_ge : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    exact Real.log_pos (by linarith)
  have hα_lt_L : α < (L : ℝ) := by
    have hlog10 : Real.log 10 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h3]; nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
    have hlog16 : Real.log 16 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h3]; nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
    have hlogL : Real.log (L : ℝ) ≤ (L : ℝ) / 16 + 3 := by
      have h1 : Real.log ((L : ℝ) / 16) ≤ (L : ℝ) / 16 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
      linarith
    have hα_eq : α = 6 * Real.log 10 + 3 * Real.log (L : ℝ) := by
      dsimp only [α]
      rw [Real.log_mul (by norm_num) (pow_pos hL_pos 3).ne',
        show (1000000 : ℝ) = 10 ^ (6 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  let b : ℝ := Real.log ((L : ℝ) / α)
  have hb_pos : 0 < b := Real.log_pos ((one_lt_div hα_pos).mpr hα_lt_L)
  have hLeb : (L : ℝ) * Real.exp (-b) = α := by
    dsimp only [b]
    rw [Real.exp_neg, Real.exp_log (div_pos hL_pos hα_pos)]
    field_simp [hL_pos.ne', hα_pos.ne']
  set u : ℝ := Real.exp (-(L : ℝ) * Real.exp (-b))
  have hu_eq : u = 1 / ((1000000 : ℝ) * (L : ℝ) ^ 3) := by
    dsimp only [u]
    rw [show -(L : ℝ) * Real.exp (-b) = -((L : ℝ) * Real.exp (-b)) by ring, hLeb]
    dsimp only [α]
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_small : u ≤ 1 / 1000000 := by
    rw [hu_eq]
    have hL3_ge : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hu3_eq : Real.exp (-(3 * (L : ℝ)) * Real.exp (-b)) = u ^ 3 := by
    dsimp only [u]
    rw [← Real.exp_natCast_mul]
    congr 1; push_cast; ring

  have hP_val : P_ch L b = 108 * (L : ℝ) ^ 3 * (3 * Real.log (1 + u) - Real.log (1 + u ^ 3)) := by
    rw [hP_eq, hu3_eq]
  have hP_lo : (1 / 10000 : ℝ) < P_ch L b := by
    have h1 : u / (1 + u) ≤ Real.log (1 + u) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + u))
      rw [Real.log_inv] at this
      have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [(by linarith : (1 : ℝ) + u ≠ 0)]; ring
      linarith
    have h2 : Real.log (1 + u ^ 3) ≤ u ^ 3 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 3)
      linarith
    have h3 : (3 / 2 : ℝ) * u ≤ 3 * (u / (1 + u)) - u ^ 3 := by
      have hu1 : u ≤ 1 / 10 := hu_small.trans (by norm_num)
      have hdiv : (9 / 10 : ℝ) * u ≤ u / (1 + u) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      have hcub : u ^ 3 ≤ (1 / 100 : ℝ) * u := by nlinarith [sq_nonneg u]
      linarith
    have h4 : 108 * (L : ℝ) ^ 3 * ((3 / 2 : ℝ) * u) = 162 / 1000000 := by
      rw [hu_eq]; field_simp [hL_pos.ne']; norm_num
    rw [hP_val]
    have hbr : (3 / 2 : ℝ) * u ≤ 3 * Real.log (1 + u) - Real.log (1 + u ^ 3) := by linarith
    have h5 := mul_le_mul_of_nonneg_left hbr (by positivity : (0 : ℝ) ≤ 108 * (L : ℝ) ^ 3)
    linarith
  have hP_hi : P_ch L b < ThermalBridge.Wilson.high := by
    rw [hP_val]
    have h1 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u); linarith
    have h2 : 0 ≤ Real.log (1 + u ^ 3) := Real.log_nonneg (by nlinarith [pow_pos hu_pos 3])
    have h3 : 108 * (L : ℝ) ^ 3 * (3 * u) = 324 / 1000000 := by
      rw [hu_eq]; field_simp [hL_pos.ne']; norm_num
    have h4 := mul_le_mul_of_nonneg_left (show 3 * Real.log (1 + u) - Real.log (1 + u ^ 3) ≤ 3 * u by linarith)
      (by positivity : (0 : ℝ) ≤ 108 * (L : ℝ) ^ 3)
    unfold ThermalBridge.Wilson.high
    linarith
  have hexp_lt_P : Real.exp (-(L : ℝ)) < P_ch L b := by
    have h1 : Real.exp (-(L : ℝ)) < 1 / 10000 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have h2 : Real.exp 10 ≤ Real.exp (L : ℝ) := Real.exp_monotone (by linarith)
      have h3 : (10000 : ℝ) < (2.7 : ℝ) ^ 10 := by norm_num
      have h4 : (2.7 : ℝ) ^ 10 < Real.exp 10 := by
        have hg : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show Real.exp 10 = (Real.exp 1) ^ 10 by rw [← Real.exp_natCast_mul]; norm_num]
        exact pow_lt_pow_left₀ hg (by norm_num) (by decide)
      linarith
    exact h1.trans hP_lo

  let P' : ℝ := 108 * (L : ℝ) ^ 3 * (3 * (α * u / (1 + u)) - 3 * α * u ^ 3 / (1 + u ^ 3))
  have hderiv : HasDerivAt (P_ch L) P' b := by
    have hfun : P_ch L = fun x => 108 * (L : ℝ) ^ 3 *
        (3 * Real.log (1 + Real.exp (-(L : ℝ) * Real.exp (-x))) -
          Real.log (1 + Real.exp (-(3 * (L : ℝ)) * Real.exp (-x)))) := funext (hP_eq L)
    rw [hfun]
    have hexp_neg : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-b)) b := by
      simpa using ((hasDerivAt_id b).neg).exp
    have hu_d : HasDerivAt (fun x => Real.exp (-(L : ℝ) * Real.exp (-x))) (α * u) b := by
      have h1 := (hexp_neg.const_mul (-(L : ℝ))).exp
      convert h1 using 1
      dsimp only [u]; rw [← hLeb]; ring
    have hu3_d : HasDerivAt (fun x => Real.exp (-(3 * (L : ℝ)) * Real.exp (-x))) (3 * α * u ^ 3) b := by
      have h1 := (hexp_neg.const_mul (-(3 * (L : ℝ)))).exp
      convert h1 using 1
      rw [hu3_eq, ← hLeb]; ring
    have hl1 := ((hu_d.const_add 1).log (by linarith : (1 : ℝ) + u ≠ 0)).const_mul 3
    have hl3 := ((hu3_d.const_add 1).log (by positivity : (1 : ℝ) + Real.exp (-(3 * (L : ℝ)) * Real.exp (-b)) ≠ 0))
    rw [hu3_eq] at hl3
    have hsub := (hl1.sub hl3).const_mul (108 * (L : ℝ) ^ 3)
    convert hsub using 1

  refine ⟨L, b, P', hL3, hb_pos, ⟨hexp_lt_P, hP_hi⟩, hderiv, ?_⟩
  have hatt_le : ThermalBridge.Wilson.attenuation (P_ch L b) ≤ Real.log 10000 := by
    unfold ThermalBridge.Wilson.attenuation
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 10000) hP_lo.le
    rw [one_div, Real.log_inv] at h1
    linarith
  have hcost_le : ThermalBridge.Wilson.cost C (P_ch L b) ≤
      P_ch L b * (Real.log 10000 + C * Real.sqrt (Real.log 10000)) := by
    unfold ThermalBridge.Wilson.cost
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact add_le_add hatt_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hatt_le) hC)
  have hP'_lb : (1 / 2 : ℝ) * α * P_ch L b ≤ P' := by
    have hP_ub : P_ch L b ≤ 324 * (L : ℝ) ^ 3 * u := by
      rw [hP_val]
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
      have h2 : 0 ≤ Real.log (1 + u ^ 3) := Real.log_nonneg (by nlinarith [pow_pos hu_pos 3])
      have h3 := mul_le_mul_of_nonneg_left
        (show 3 * Real.log (1 + u) - Real.log (1 + u ^ 3) ≤ 3 * u by linarith)
        (by positivity : (0 : ℝ) ≤ 108 * (L : ℝ) ^ 3)
      linarith
    have hbr : (1 / 2 : ℝ) * u ≤ u / (1 + u) - u ^ 3 / (1 + u ^ 3) := by
      have hu1 : u ≤ 1 / 10 := hu_small.trans (by norm_num)
      have h1 : (9 / 10 : ℝ) * u ≤ u / (1 + u) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      have h2 : u ^ 3 / (1 + u ^ 3) ≤ u ^ 3 :=
        div_le_self (by positivity) (by nlinarith [pow_pos hu_pos 3])
      have h3 : u ^ 3 ≤ (1 / 100 : ℝ) * u := by nlinarith [sq_nonneg u]
      linarith
    have hP'_eq : P' = (324 * (L : ℝ) ^ 3 * α) * (u / (1 + u) - u ^ 3 / (1 + u ^ 3)) := by
      dsimp only [P']; ring
    rw [hP'_eq]
    have hmul := mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ 324 * (L : ℝ) ^ 3 * α)
    have hmul2 := mul_le_mul_of_nonneg_left hP_ub (by positivity : 0 ≤ (1 / 2 : ℝ) * α)
    linarith
  have hα_big : target < α := by
    have h1 : target / 3 < Real.log (L : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hL_exp
      rwa [Real.log_exp] at this
    have h2 : 3 * Real.log (L : ℝ) < α := by
      dsimp only [α]
      rw [Real.log_mul (by norm_num) (pow_pos hL_pos 3).ne', Real.log_pow]
      have : 0 < Real.log (1000000 : ℝ) := Real.log_pos (by norm_num)
      push_cast
      linarith
    linarith
  have hP_pos : 0 < P_ch L b := by linarith
  have hstrict : P_ch L b * (Real.log 10000 + C * Real.sqrt (Real.log 10000)) <
      (1 / 2 : ℝ) * α * P_ch L b := by
    have h1 : Real.log 10000 + C * Real.sqrt (Real.log 10000) < (1 / 2 : ℝ) * α := by
      dsimp only [target] at hα_big; linarith
    nlinarith
  linarith

theorem finite_transition_breaks_control {b_c C : ℝ} {Φ v : ℝ → ℝ}
    (hb : 0 ≤ b_c) (hC : 0 ≤ C)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Set.Icc 0 b_c))
    (hcross : ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ ThermalBridge.Wilson.high ≤ ThermalBridge.Wilson.P L b_c) :
    ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ ¬ ThermalBridge.Wilson.Control L b_c C v := by
  intro L₀
  obtain ⟨A, _, hA_lo, hA_hi⟩ :=
    ThermalBridge.Wilson.scale_constant C (Φ b_c - Φ 0)
  obtain ⟨L, hL_ge, hP_bad⟩ := hcross (max L₀ A)
  refine ⟨L, le_trans (le_max_left L₀ A) hL_ge, fun hctrl => ?_⟩
  have hLA : A ≤ L := le_trans (le_max_right L₀ A) hL_ge
  have hlo : Real.exp (-(L : ℝ)) < ThermalBridge.Wilson.high :=
    (Real.exp_monotone (neg_le_neg (by exact_mod_cast hLA))).trans_lt hA_lo
  have hpass := ThermalBridge.Wilson.single_passage hC hb hd hm hctrl hlo hP_bad
  have hA_pos : (0 : ℝ) < (A : ℝ) := by
    have : 0 < A := by
      by_contra h0
      have : A = 0 := by omega
      subst this
      simp only [Nat.cast_zero, neg_zero, Real.exp_zero] at hA_lo
      unfold ThermalBridge.Wilson.high at hA_lo
      norm_num at hA_lo
    exact_mod_cast this
  have hlog_le : Real.log (A : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log hA_pos (by exact_mod_cast hLA)
  linarith

end YMMassGap.VolumeGap
end
