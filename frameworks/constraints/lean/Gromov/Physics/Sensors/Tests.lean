module

public import Gromov.Physics.Sensors.Projection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

open Projected.Transfer Projected.Bridge

variable {t r C δ : ℝ} {Γ : State →L[ℝ] Y} {E : Y →L[ℝ] State}

def At (t r C : ℝ) (E : Y →L[ℝ] State) :=
  ∃ (L₀ : X →L[ℝ] Y) (G : Y →L[ℝ] X) (B : State →L[ℝ] Y)
    (M : Y →L[ℝ] State) (U V : State →L[ℝ] X), Tests (L t r) L₀ G B M E U V (weights t) r C

lemma residual_mono {D : ℝ} (he : Residual t r C E) (hr : 0 < r)
    (h : C ≤ D) : Residual t r D E :=
  fun x i => (he x i).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (norm_nonneg x)) (scale_pos hr _).le)

theorem at_parameter (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) (hc : 1 ≤ C)
    (hs : ‖S‖ ≤ C) (hL : ‖L t r‖ ≤ C) (hl : ‖L t r - flat‖ ≤ C*r)
    (hΓ : ‖Γ‖ ≤ C) (hsmall : r*(3*C^3) ≤ 1/2)
    (he : ∀ z, E (Γ z) = r • z) (hres : Residual t r C E)
    {U V : State →L[ℝ] X} (hu : ‖U‖ ≤ C) (hv : ‖V‖ ≤ C)
    (h₃ : ∀ z, L t r (U z) = Γ (fun i => r^2 * weights t i * z i))
    (h₄ : ∀ z, L t r (V z) = Γ (fun i => r^3 * z i)) :
    At t r (2*C^2) E := by
  have hc' : 0 < C := lt_of_lt_of_le one_pos hc
  have hb := hres.bound hc'.le ht hr hr'
  obtain ⟨G,M,hG⟩ := remove_flat hr hr' _ hc hs hΓ hb hl hsmall
  have hh : C ≤ 2*C^2 := by nlinarith
  refine ⟨_,G,bumps,M,U,V,hG.split,hL.trans hh,?_,?_,hu.trans hh,hv.trans hh,
    fun z => remove_null hr he _ (h₃ z),fun z => remove_null hr he _ (h₄ z),
    residual_mono hres hr hh,?_,?_⟩
  · exact hG.cost.trans (by nlinarith)
  · exact (remove_bound hr _ hc'.le hΓ hb).trans
      (mul_le_mul_of_nonneg_left (by nlinarith : r^2 ≤ r) (by positivity))
  · intro z i
    rw [h₃,he,Pi.smul_apply,smul_eq_mul,show r * (r^2 * weights t i * z i) =
      r^3 * weights t i * z i by ring,sub_self,abs_zero]
    positivity
  · intro z i
    rw [h₄,he,Pi.smul_apply,smul_eq_mul,show r * (r^3 * z i) = r^4 * z i by ring,sub_self,abs_zero]
    positivity

theorem sufficient (φ : Bump) (F : ℝ → ℝ → Y →L[ℝ] State)
    (hd : 0 < δ) (he : ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      Calibrated t r (F t r) φ ∧ Residual t r C (F t r)) :
    ∃ ε K, 0 < ε ∧ 1 ≤ K ∧ HasTests L F ε K := by
  obtain ⟨a,ha⟩ := healthy
  obtain ⟨B,hb,hB⟩ := columns_bound φ
  obtain ⟨P,hp,hP⟩ := uniform_perturbation
  obtain ⟨U,hu,hU⟩ := lift ha φ true
  obtain ⟨V,hv,hV⟩ := lift ha φ false
  let D := 1 + ‖S‖ + ‖flat‖ + P + B + U + V + |C|
  have hD₁ : 1 ≤ D := by unfold D; linarith [norm_nonneg S,norm_nonneg flat,abs_nonneg C]
  have hD : 0 < D := by linarith
  let ε := min a (min δ ((1/2) / (3*D^3)))
  have hε : 0 < ε := lt_min ha.pos (lt_min hd (by positivity))
  refine ⟨ε,2*D^2,hε,by nlinarith,?_⟩
  intro s hs hs' t ht
  have hd' := le_min_iff.mp hs'
  have hs₁ : s ≤ 1 := hd'.1.trans (ha.small.trans (by norm_num))
  have hr : 0 < s^2 := by positivity
  have hr' : s^2 ≤ s := by nlinarith
  have h₁ := hr'.trans hd'.1
  have h₂ := le_min_iff.mp (hr'.trans hd'.2)
  have h₃ := hr'.trans hs₁
  obtain ⟨u,hn,h₄⟩ := hU t _ ht hr h₁
  obtain ⟨v,hm,h₅⟩ := hV t _ ht hr h₁
  obtain ⟨hΓ,hres⟩ := he t _ ht hr h₂.1
  have hl := hP t (s^2) ht ((abs_of_pos hr).le.trans (h₁.trans ha.small))
  rw [abs_of_pos hr] at hl
  have hnS := norm_nonneg S
  have hnf := norm_nonneg flat
  have hnC := abs_nonneg C
  have hl' : ‖L t (s^2)‖ ≤ D := by
    refine (norm_le_norm_sub_add (L t (s^2)) flat).trans ?_
    have hpp : P * s^2 ≤ P := mul_le_of_le_one_right (by linarith) h₃
    unfold D
    linarith
  apply at_parameter ht hr h₃ hD₁ (by unfold D;linarith) hl'
    (hl.trans (mul_le_mul_of_nonneg_right (by unfold D;linarith) hr.le))
    ((hB t _ ht hr.le h₃).trans (by unfold D;linarith))
    ((le_div_iff₀ (by positivity : 0 < 3*D^3)).mp h₂.2) hΓ
    (residual_mono hres hr (by unfold D;linarith [le_abs_self C]))
    (hn.trans (by unfold D;linarith)) (hm.trans (by unfold D;linarith))
  · exact h₄
  · simpa only [factor,Bool.false_eq_true,↓reduceIte,mul_one] using h₅

end Gromov.Physics.Sensors
