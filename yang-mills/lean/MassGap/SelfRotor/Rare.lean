module

public import MassGap.SelfRotor.Control

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rare {q p : ℝ} (w v Ω : H) (hΩ : ‖Ω‖ = 1) (hv : ⟪v,Ω⟫ = 0)
    (hq : 0 ≤ q) (hl : q < 1) (hp : 0 ≤ p)
    (vac : |⟪Ω,w⟫| ≤ q*‖w‖) (packet : |⟪v,w⟫| ≤ p*‖w‖) :
    |⟪v,w-⟪Ω,w⟫ • Ω⟫| ≤ p / √(1-q^2) * ‖w-⟪Ω,w⟫ • Ω‖ := by
  have he : ‖w-⟪Ω,w⟫ • Ω‖^2 = ‖w‖^2 - ⟪Ω,w⟫^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hΩ,real_inner_comm w Ω]
    ring
  have hd : 0 < 1-q^2 := by nlinarith
  have hh : √(1-q^2)*‖w‖ ≤ ‖w-⟪Ω,w⟫ • Ω‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,sq_sqrt hd.le,he]
    have h := pow_le_pow_left₀ (abs_nonneg _) vac 2
    rw [sq_abs] at h
    linarith only [show ⟪Ω,w⟫^2 ≤ q^2*‖w‖^2 from h.trans_eq (mul_pow _ _ 2),
      show (1-q^2)*‖w‖^2=‖w‖^2-q^2*‖w‖^2 by ring]
  rw [inner_sub_right,real_inner_smul_right,hv,mul_zero,sub_zero]
  apply packet.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring : p*‖w‖ * √(1-q^2) = p*(√(1-q^2)*‖w‖)))
    (mul_le_mul_of_nonneg_left hh hp)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem upgrade (h : X → ℝ) (ν : Measure X) {ε δ t L : ℝ}
    (hm : Measurable h) (hi : Integrable h μ) (hi₂ : Integrable (fun x => (h x)^2) μ)
    (hL : 0 ≤ L) (patch : ∫ x, |h x| ∂μ ≤ ε)
    (conditional : ∀ A : Set X, MeasurableSet A → (∫ x in A, (h x)^2 ∂μ) ≤ ν.real A)
    (compare : ∀ A : Set X, MeasurableSet A → ν.real A ≤ t + L*(μ.real A + δ)) :
    ∫ x, (h x)^2 ∂μ ≤ ε + t + L*(ε+δ) := by
  let A := {x | 1 < |h x|}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  have hprob : μ.real A ≤ ε := by
    have hu := setIntegral_mono_on (integrable_const (1:ℝ) (μ:=μ)).integrableOn
      hi.abs.integrableOn ha (fun _ hx => (show (1:ℝ) < _ from hx).le)
    rw [setIntegral_const,smul_eq_mul,mul_one] at hu
    exact hu.trans ((setIntegral_le_integral hi.abs
      (Eventually.of_forall fun _ => abs_nonneg _)).trans patch)
  have hlo : (∫ x in Aᶜ, (h x)^2 ∂μ) ≤ ε := by
    refine le_trans (setIntegral_mono_on hi₂.integrableOn hi.abs.integrableOn ha.compl ?_)
      ((setIntegral_le_integral hi.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans patch)
    intro x hx
    have hx' : |h x| ≤ 1 := not_lt.mp hx
    simpa [sq] using mul_le_mul_of_nonneg_left hx' (abs_nonneg (h x))
  rw [← integral_add_compl ha hi₂]
  have hhi := (conditional A ha).trans ((compare A ha).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hprob δ) hL) t))
  linarith only [hlo,hhi]

theorem patch_event {packet outside inside volume gaussian vacuum δ t a b : ℝ}
    (split : packet ≤ outside + inside) (tail : outside ≤ t)
    (heat : inside ≤ a*volume) (chart : volume ≤ b*gaussian)
    (tv : gaussian ≤ vacuum+δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    packet ≤ t + a*b*(vacuum+δ) := by
  apply split.trans
  rw [mul_assoc]
  exact add_le_add tail (heat.trans (mul_le_mul_of_nonneg_left
    (chart.trans (mul_le_mul_of_nonneg_left tv hb)) ha))

theorem clip {u T : ℝ} (ht : 0 < T) :
    |u-max (-T) (min T u)| ≤ u^2/T := by
  rw [le_div_iff₀ ht]
  rcases le_total u (-T) with hu|hu
  · rw [max_eq_left ((min_le_right T u).trans hu),abs_of_nonpos (by linarith : u - -T ≤ 0)]
    nlinarith
  · rcases le_total u T with hv|hv
    · rw [min_eq_right hv,max_eq_right hu,sub_self,abs_zero,zero_mul]
      exact sq_nonneg _
    · rw [min_eq_left hv,max_eq_right (by linarith : -T ≤ T),abs_of_nonneg (sub_nonneg.mpr hv)]
      nlinarith

theorem leakage {m : ℝ} (v z : H) (hv : ⟪v,z⟫ = ‖v‖^2)
    (he : ∀ u : H, ‖u‖ = 1 → (∃ c : ℝ, u = c • v) → |⟪u,z⟫|^2 ≤ m)
    (hm : 0 ≤ m) : ‖v‖^2 ≤ m := by
  rcases eq_or_ne v 0 with hz|hz
  · simpa [hz] using hm
  have hn := norm_pos_iff.mpr hz
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),inv_mul_cancel₀ hn.ne']
  have h := he _ hu ⟨_,rfl⟩
  rw [real_inner_smul_left,hv,sq ‖v‖,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul,sq_abs] at h
  exact h

end YMMassGap.SelfRotor
