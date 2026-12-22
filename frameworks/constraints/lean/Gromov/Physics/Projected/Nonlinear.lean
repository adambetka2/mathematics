module

public import Gromov.Physics.Projected.Probe
public import Gromov.Physics.Einstein.SharpCost.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Gromov.Physics.Einstein.SharpCost

def Quadratic (N : X → Y) (A s : ℝ) : Prop :=
  N 0 = 0 ∧ ∀ x y, s * ‖x‖ ≤ 1 → s * ‖y‖ ≤ 1 →
    ‖N x - N y‖ ≤ A * s * (‖x‖ + ‖y‖) * ‖x - y‖

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem Quadratic.at_origin {N : X → Y} {A s : ℝ} (hn : Quadratic N A s)
    (x : X) (hx : s * ‖x‖ ≤ 1) : ‖N x‖ ≤ A * s * ‖x‖ ^ 2 := by
  have h := hn.2 x 0 hx (by simp)
  rw [hn.1, sub_zero, sub_zero, norm_zero, add_zero, mul_assoc (A*s), ← sq] at h
  exact h

theorem measured_nonlinear [CompleteSpace X] (L : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (P : Y →L[ℝ] Y) (N : X → Y) (f : Y) {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hR : ∀ y, L (R y) = y)
    (hn : Quadratic N A s) (h0 : 2 * s * ‖R f‖ ≤ 1)
    (hsmall : 8 * A * s * ‖R.comp P‖ * ‖R f‖ ≤ 1) :
    ∃ x, L x + P (N x) = f ∧ ‖x‖ ≤ 2 * ‖R f‖ ∧ s * ‖x‖ ≤ 1 ∧
      ‖N x‖ ≤ 4 * A * s * ‖R f‖ ^ 2 := by
  let T := R.comp P
  let F : X → X := fun x => R f - T (N x)
  let ρ := 2 * ‖R f‖
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have had (x : X) (hx : ‖x‖ ≤ ρ) : s * ‖x‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx hs).trans (by unfold ρ; linarith only [h0])
  have hc : ‖F 0‖ ≤ ρ / 2 := by
    simp only [F, hn.1, map_zero, sub_zero, ρ]
    linarith
  have ht (x y : X) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
      ‖F x - F y‖ ≤ ‖x-y‖ / 2 := by
    unfold F
    rw [sub_sub_sub_cancel_left, ← map_sub]
    calc
      _ ≤ ‖T‖ * ‖N y - N x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (A * s * (‖y‖ + ‖x‖) * ‖y-x‖) :=
        mul_le_mul_of_nonneg_left (hn.2 _ _ (had y hy) (had x hx)) (norm_nonneg _)
      _ ≤ ‖T‖ * (A * s * (ρ + ρ) * ‖y-x‖) := by gcongr
      _ = (8 * A * s * ‖R.comp P‖ * ‖R f‖) * ‖x-y‖ / 2 := by
        rw [norm_sub_rev]
        unfold ρ T
        ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x-y))]
  obtain ⟨x, hx, hb, _⟩ := half_fixed F hρ hc ht
  refine ⟨x, ?_, hb, had x hb, (hn.at_origin x (had x hb)).trans ?_⟩
  · have h := congrArg L hx
    change L (R f - R (P (N x))) = L x at h
    rw [map_sub, hR, hR] at h
    exact (eq_sub_iff_add_eq.mp h.symm)
  · calc
      _ ≤ A * s * ρ ^ 2 := by gcongr
      _ = _ := by unfold ρ; ring

theorem measured_necessary (L : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (P : Y →L[ℝ] Y) (N : X → Y) (f : Y) {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hn : Quadratic N A s)
    (h0 : 2 * s * ‖R f‖ ≤ 1)
    (hsmall : 8 * A * s * ‖R.comp P‖ * ‖R f‖ ≤ 1)
    (x : X) (hx : L x + P (N x) = f) :
    ‖R f‖ ≤ (‖R.comp L‖ + 1) * ‖x‖ := by
  by_cases hb : ‖R f‖ ≤ ‖x‖
  · rw [add_mul, one_mul]
    exact hb.trans (le_add_of_nonneg_left (by positivity))
  have hl := le_of_not_ge hb
  have hc : s * ‖x‖ ≤ 1 := (mul_le_mul_of_nonneg_left hl hs).trans
    (by linarith only [h0, mul_nonneg hs (norm_nonneg (R f))])
  calc
    ‖R f‖ = ‖(R.comp L) x + (R.comp P) (N x)‖ := by
      conv_lhs => rw [← hx, map_add]
      rfl
    _ ≤ ‖R.comp L‖ * ‖x‖ + ‖R.comp P‖ * ‖N x‖ :=
      (norm_add_le _ _).trans (add_le_add ((R.comp L).le_opNorm _) ((R.comp P).le_opNorm _))
    _ ≤ ‖R.comp L‖ * ‖x‖ + ‖R.comp P‖ * (A * s * ‖x‖ ^ 2) := by
      gcongr
      exact hn.at_origin x hc
    _ = ‖R.comp L‖ * ‖x‖ + 8 * A * s * ‖R.comp P‖ * ‖x‖ * ‖x‖ / 8 := by ring
    _ ≤ ‖R.comp L‖ * ‖x‖ + 8 * A * s * ‖R.comp P‖ * ‖R f‖ * ‖x‖ / 8 := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall (norm_nonneg x), norm_nonneg x]

theorem mixed_scales [CompleteSpace X] (L : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (P : Y →L[ℝ] Y) (N : X → Y) (f : Y) {A s d e D : ℝ}
    (hA : 1 ≤ A) (hs : 0 ≤ s) (hD : 1 ≤ D)
    (hd : 0 < d) (hd' : d ≤ 2) (he : 0 < e)
    (hR : ∀ y, L (R y) = y) (hn : Quadratic N A s)
    (hfull : d * ‖R.comp P‖ ≤ D) (hc : e * ‖R f‖ ≤ D * ‖f‖)
    (hf : 8 * A * s * D^2 * ‖f‖ ≤ d * e) :
    (∃ x, L x + P (N x) = f ∧ e * ‖x‖ ≤ 2 * D * ‖f‖ ∧
      s * ‖x‖ ≤ 1 ∧ e^2 * ‖N x‖ ≤ 4 * A * s * D^2 * ‖f‖^2) ∧
    (∀ x, L x + P (N x) = f → ‖R f‖ ≤ (‖R.comp L‖ + 1) * ‖x‖) := by
  have ha : 0 < A := by linarith
  have hb : 0 < D := by linarith
  have h0 : 2 * s * ‖R f‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ he
    calc
      _ = 2*s*(e*‖R f‖) := by ring
      _ ≤ 2*s*(D*‖f‖) := by gcongr
      _ ≤ 2*s*(D*‖f‖) * (A * D) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hA hD)
      _ ≤ _ := by linarith only [hf, mul_le_mul_of_nonneg_right hd' he.le, he]
  have hsmall : 8*A*s*‖R.comp P‖*‖R f‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos hd he)
    calc
      _ = 8*A*s*(d*‖R.comp P‖)*(e*‖R f‖) := by ring
      _ ≤ 8*A*s*D*(D*‖f‖) := by gcongr
      _ ≤ _ := by linarith only [hf]
  obtain ⟨x,hx,hb',hs',ht⟩ := measured_nonlinear L R P N f ha.le hs hR hn h0 hsmall
  refine ⟨⟨x,hx,?_,hs',?_⟩, measured_necessary L R P N f ha.le hs hn h0 hsmall⟩
  · linarith only [hc, mul_le_mul_of_nonneg_left hb' he.le]
  · calc
      _ ≤ e^2 * (4*A*s*‖R f‖^2) := by gcongr
      _ = 4*A*s*(e*‖R f‖)^2 := by ring
      _ ≤ 4*A*s*(D*‖f‖)^2 := by gcongr
      _ = _ := by ring

theorem discarded_charge {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Z →L[ℝ] Y) (M : Y →L[ℝ] Z) (hB : ∀ z, M (B z) = z)
    (L : X →L[ℝ] Y) (N : X → Y) (x : X) (f : Y) (hf : M f = 0)
    (hx : L x + (ContinuousLinearMap.id ℝ Y - B.comp M) (N x) = f) :
    L x + N x = f + B (M (N x)) ∧ M (L x) = 0 ∧
    ‖M (N x)‖ ≤ ‖M‖ * ‖N x‖ := by
  change L x + (N x - B (M (N x))) = f at hx
  rw [← add_sub_assoc] at hx
  have he := sub_eq_iff_eq_add.mp hx
  refine ⟨he, ?_, M.le_opNorm _⟩
  have hh := congrArg M he
  rw [map_add, map_add, hB, hf] at hh
  exact add_right_cancel hh

end Gromov.Physics.Projected
