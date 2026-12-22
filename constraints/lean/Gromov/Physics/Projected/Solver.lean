module

public import Gromov.Physics.Projected.Blend

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Transfer
open Gromov.Physics.Einstein.SharpCost

variable {ι : Type*} [Fintype ι]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r C : ℝ} {w : ι → ℝ}

structure Tests (L L₀ : X →L[ℝ] Y) (S : Y →L[ℝ] X) (B : (ι → ℝ) →L[ℝ] Y)
    (M E : Y →L[ℝ] (ι → ℝ)) (U V : (ι → ℝ) →L[ℝ] X) (w : ι → ℝ)
    (r C : ℝ) : Prop where
  flat : ∀ f, L₀ (S f) = f - B (M f)
  bounded : ‖L‖ ≤ C
  solver : ‖S‖ ≤ C
  perturb : ‖L - L₀‖ ≤ C*r
  cubic : ‖U‖ ≤ C
  quartic : ‖V‖ ≤ C
  nullU : ∀ z, L₀ (U z) = 0
  nullV : ∀ z, L₀ (V z) = 0
  residual : ∀ x i, |E (L x) i| ≤ scale r (w i) * (C * ‖x‖)
  order3 : ∀ z i, |E (L (U z)) i - r^3 * w i * z i| ≤ C * r^5 * ‖z‖
  order4 : ∀ z i, |E (L (V z)) i - r^4 * z i| ≤ C * r^5 * ‖z‖

structure Solves (L : X →L[ℝ] Y) (Q : Y →L[ℝ] (ι → ℝ))
    (R : Y →L[ℝ] X) (C : ℝ) : Prop where
  right : ∀ f, L (R f) = f
  upper : ∀ f, ‖R f‖ ≤ 14*C^3*(‖f‖+‖Q f‖)
  lower : ∀ x, ‖L x‖+‖Q (L x)‖ ≤ 2*C*‖x‖
  retract : ‖R.comp L‖ ≤ 28*C^4

variable {L L₀ : X →L[ℝ] Y} {S : Y →L[ℝ] X} {B : (ι → ℝ) →L[ℝ] Y}
  {M E : Y →L[ℝ] (ι → ℝ)} {U V : (ι → ℝ) →L[ℝ] X}

theorem Tests.small_lift (h : Tests L L₀ S B M E U V w r C)
    (hc : 0 ≤ C) (hr : 0 < r) : ‖L.comp (combine w U V)‖ ≤ 2*C^2*r := by
  have he : L.comp (combine w U V) = (L-L₀).comp (combine w U V) := by
    ext z
    change L (U (direction w z) + V z) = L (U (direction w z) + V z) -
      L₀ (U (direction w z) + V z)
    rw [map_add L₀,h.nullU,h.nullV,add_zero,sub_zero]
  rw [he]
  refine ((L-L₀).opNorm_comp_le _).trans ?_
  calc
    _ ≤ (C*r)*(2*C) := mul_le_mul h.perturb (combine_bound w U V h.cubic h.quartic)
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem Tests.solve [CompleteSpace Y] (h : Tests L L₀ S B M E U V w r C)
    (hc : 1 ≤ C) (hr : 0 < r) (hr' : 12*C^4*r ≤ 1) :
    ∃ R : Y →L[ℝ] X, Solves L (normalized r w E) R C := by
  let Q := normalized r w E
  let K := combine w U V
  have hc0 : 0 < C := by linarith
  have h2 : C^2*r ≤ C^4*r := by gcongr; norm_num
  have h1 : C*r ≤ C^4*r := by
    simpa only [pow_one] using (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hc (by decide : 1 ≤ 4)) hr.le)
  have h3 : C^3*r ≤ C^4*r := by gcongr; norm_num
  have hs : ‖L-L₀‖ * ‖S‖ ≤ 1/2 := by
    calc
      _ ≤ C*r*C := mul_le_mul h.perturb h.solver (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith only [h2,hr']
  obtain ⟨G,hG,hres⟩ := flat_correct L L₀ S B M h.flat hs
  have hg := hG.trans (mul_le_mul_of_nonneg_left h.solver (by norm_num : (0:ℝ) ≤ 2))
  have hq : ‖Q.comp L‖ ≤ C := by
    exact (Q.comp L).opNorm_le_bound hc0.le (fun x =>
      (normalized_bound hr w E (L x) (by positivity : 0 ≤ C*‖x‖)).mpr (h.residual x))
  have hk : ‖K‖ ≤ 2*C := combine_bound w U V h.cubic h.quartic
  have hl : ‖L.comp K‖ ≤ 2*C^2*r := h.small_lift hc0.le hr
  have he : ‖(Q.comp L).comp K - ContinuousLinearMap.id ℝ (ι → ℝ)‖ +
      ‖Q.comp L‖*‖G‖*‖L.comp K‖ ≤ 1/2 := by
    have hu := combine_error hr hc0.le w L E U V h.order3 h.order4
    calc
      _ ≤ 2*C*r + C*(2*C)*(2*C^2*r) := by
        exact add_le_add hu (mul_le_mul (mul_le_mul hq hg (norm_nonneg _) hc0.le) hl
          (norm_nonneg _) (by positivity))
      _ ≤ _ := by linarith only [hr', h1]
  obtain ⟨R,hi,hb⟩ := probe_repair L B G Q K hres he
  have hp : ‖K‖ + ‖G‖ * ‖L.comp K‖ ≤ 3*C := by
    calc
      _ ≤ 2*C + 2*C*(2*C^2*r) := by gcongr
      _ ≤ _ := by linarith only [hr', h3, hc]
  have upper (f : Y) : ‖R f‖ ≤ 14*C^3*(‖f‖+‖Q f‖) := by
    apply (hb f).trans
    calc
      _ ≤ 2*C*‖f‖ + 3*C * (2*(‖Q f‖+C*(2*C*‖f‖))) := by gcongr
      _ ≤ _ := by
        have hpow : C ≤ C^3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
        linarith only [mul_le_mul_of_nonneg_right hpow (norm_nonneg f),
          mul_le_mul_of_nonneg_right hpow (norm_nonneg (Q f)),
          show 0 ≤ C*‖Q f‖ by positivity]
  have lower (x : X) : ‖L x‖ + ‖Q (L x)‖ ≤ 2*C*‖x‖ := by
    apply (measured_lower L Q x).trans
    rw [two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add h.bounded hq) (norm_nonneg _)
  refine ⟨R,hi,upper,lower,(R.comp L).opNorm_le_bound (by positivity) ?_⟩
  intro x
  exact (upper (L x)).trans ((mul_le_mul_of_nonneg_left (lower x)
    (by positivity : 0 ≤ 14*C^3)).trans (le_of_eq (by ring)))

end Gromov.Physics.Projected.Transfer
