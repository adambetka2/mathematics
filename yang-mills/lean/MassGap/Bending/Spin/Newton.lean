module

public import MassGap.Bending.Spin.Casimir
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Bending.YM.Newton
variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

theorem ball (F : X → X) {R q : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) (hl : q < 1)
    (stay : ∀ x, ‖x‖ ≤ R → ‖F x‖ ≤ R)
    (lip : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x-F y‖ ≤ q*‖x-y‖) :
    ∃ x, ‖x‖ ≤ R ∧ F x = x ∧ ∀ y, ‖y‖ ≤ R → F y = y → x = y := by
  let u := fun n : ℕ => F^[n] 0
  have step (n : ℕ) : u (n+1) = F (u n) := Function.iterate_succ_apply' F n 0
  have bound (n : ℕ) : ‖u n‖ ≤ R := by
    induction n with
    | zero => simpa [u] using hR
    | succ n ih => rw [step]; exact stay _ ih
  have diff (n : ℕ) : dist (u n) (u (n+1)) ≤ ‖F 0‖*q^n := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [step n,step (n+1),dist_eq_norm]
      rw [dist_eq_norm] at ih
      rw [pow_succ]
      linarith only [lip _ _ (bound n) (bound (n+1)),mul_le_mul_of_nonneg_left ih hq]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q ‖F 0‖ hl diff)
  have he := le_of_tendsto hx.norm (Eventually.of_forall bound)
  have hn : Tendsto (fun n => u (n+1)) atTop (𝓝 x) := hx.comp (tendsto_add_atTop_nat 1)
  have hf : ‖F x-x‖ ≤ q*‖x-x‖ := by
    refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hn).norm)
      ((tendsto_const_nhds.sub hx).norm.const_mul q) ?_
    exact Eventually.of_forall fun n => by
      change ‖F x-u (n+1)‖ ≤ _
      rw [step]
      exact lip _ _ he (bound n)
  have hfix : F x = x := by simpa [sub_eq_zero] using hf
  refine ⟨x,he,hfix,?_⟩
  intro y hy hfy
  have hh := lip _ _ he hy
  rw [hfix,hfy] at hh
  by_contra hne
  linarith only [hh,mul_pos (sub_pos.mpr hl) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

variable [NormedSpace ℝ X]
def residual (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (v x : X) := v+B x x-x

def linear (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (w y : X) := y-(B w y+B y w)

def update (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (P : X →ₗ[ℝ] X) (v w y : X) :=
  P (residual B v w)+(y-P (linear B w y))+P (B y y)

omit [CompleteSpace X] in
theorem expansion (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (P : X →ₗ[ℝ] X) (v w y : X) :
    update B P v w y = y + P (residual B v (w+y)) := by
  simp only [update,residual,linear,map_sub,map_add,LinearMap.add_apply]
  abel

omit [CompleteSpace X] in
theorem difference (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (P : X →ₗ[ℝ] X) (v w x y : X) :
    update B P v w x - update B P v w y =
      (x-y-P (linear B w (x-y)))+P (B x (x-y))+P (B (x-y) y) := by
  simp only [update,linear,map_sub,map_add,LinearMap.sub_apply]
  abel

theorem solve (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (P : X →ₗ[ℝ] X) (v w : X)
    {r e c R : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hR : 0 ≤ R)
    (inj : Function.Injective P)
    (err : ‖P (residual B v w)‖ ≤ r)
    (defect : ∀ x, ‖x-P (linear B w x)‖ ≤ e*‖x‖)
    (quad : ∀ x y, ‖P (B x y)‖ ≤ c*‖x‖*‖y‖)
    (fits : r+e*R+c*R^2 ≤ R) (contract : e+2*c*R < 1) :
    ∃ z, ‖z-w‖ ≤ R ∧ v+B z z = z := by
  have stay (x : X) (hx : ‖x‖ ≤ R) : ‖update B P v w x‖ ≤ R := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (quad x x)).trans ?_)
    linarith only [err,defect x,mul_le_mul_of_nonneg_left hx he,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hc,fits]
  have lip (x y : X) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖update B P v w x - update B P v w y‖ ≤ (e+2*c*R)*‖x-y‖ := by
    rw [difference]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (quad (x-y) y)).trans ?_)
    have hh : 0 ≤ c*‖x-y‖ := by positivity
    linarith only [defect (x-y),quad x (x-y),mul_le_mul_of_nonneg_left hx hh,
      mul_le_mul_of_nonneg_left hy hh]
  obtain ⟨x,hx,hf,_⟩ := ball _ hR (by positivity) contract stay lip
  rw [expansion,add_eq_left] at hf
  have hh := inj (show P (residual B v (w+x)) = P 0 by rw [map_zero,hf])
  refine ⟨w+x,by simpa using hx,sub_eq_zero.mp hh⟩

end YMMassGap.Bending.YM.Newton
