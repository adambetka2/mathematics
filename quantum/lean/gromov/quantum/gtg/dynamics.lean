module

public import gromov.quantum.gtg.collective
public import gromov.quantum.odd

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {ι : Type*} [Fintype ι] {L : ℝ} {w : ι → K} {j : ι → H}
open Transfer
variable {T : H →L[ℝ] H} {Ω : H}

/-- Joint testing includes all mixed terms in the trial covariance. -/
def Tests (T : H →L[ℝ] H) (w : ι → K) (j : ι → H) : Prop :=
  ∀ c, Current T (mix j c) (‖mix w c‖^2/2)

theorem from_odd (B : Block T Ω) (W : ℕ → ι → K)
    (trace : ∀ c, OddTrace (fun n => mix (W n) c)
      (fun k => ⟪mix j c,T^[2*k] (mix j c)⟫)) :
    Tests T (W 0) j := fun c => B.odd (trace c)

/-- A second construction uses only the two endpoints of a reversible step. -/
theorem from_endpoints (d : H → K)
    (cost : ∀ x, ‖d x‖^2 = 2 * (‖x‖^2 - ‖T x‖^2))
    (pair : ∀ i x, ⟪w i,d x⟫ = 2 * ⟪j i,x⟫) : Tests T w j := by
  intro c x
  have he : ⟪mix w c,d x⟫ = 2 * ⟪mix j c,x⟫ := by
    simp only [mix, sum_inner, real_inner_smul_left, pair, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (mix w c) (d x)) 2
  rw [sq_abs, he, mul_pow, mul_pow, cost] at hs
  linarith only [hs]

/-- Subtract arbitrary nuisance directions invisible to all endpoint differences. -/
theorem clean {U : Submodule ℝ K} {u : ι → K} (d : H → K)
    (cost : ∀ x, ‖d x‖^2 = 2 * (‖x‖^2 - ‖T x‖^2))
    (pair : ∀ i x, ⟪w i,d x⟫ = 2 * ⟪j i,x⟫)
    (null : ∀ y ∈ U, ∀ x, ⟪y,d x⟫ = 0) (fit : ∀ i, Best U (w i) (u i)) :
    Tests T (fun i => w i-u i) j ∧
      ∀ c, ‖mix w c‖^2 = ‖mix (fun i => w i-u i) c‖^2 + ‖mix u c‖^2 := by
  constructor
  · apply from_endpoints d cost
    intro i x
    rw [inner_sub_left, pair, null _ (fit i).mem, sub_zero]
  intro c
  have hm : mix u c ∈ U := Submodule.sum_mem _ fun i _ => U.smul_mem _ (fit i).mem
  have he : mix w c = mix (fun i => w i-u i) c + mix u c := by
    simp only [mix, smul_sub, sum_sub_distrib, sub_add_cancel]
  rw [he, norm_add_sq_real]
  have hz : ⟪mix (fun i => w i-u i) c,mix u c⟫ = 0 := by
    rw [mix, sum_inner]
    exact sum_eq_zero fun i _ => by rw [real_inner_smul_left, (fit i).normal _ hm, mul_zero]
  rw [hz]
  ring

theorem Tests.loss (h : Tests T w j) (B : Block T Ω) (hw : Overlap w L)
    (hL : 0 < L) (x : H) :
    2 * power (response j x) ≤ L * (‖x‖^2 - ‖T x‖^2) := by
  let c := response j x
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (B.contract x) 2)
  have hc := h c x
  rw [matched] at hc
  have hb : power c ≤ L * (‖x‖^2 - ‖T x‖^2)/2 := by
    apply cancel_power (by positivity)
    refine hc.trans ?_
    have he := mul_le_mul_of_nonneg_right (hw c) hd
    change (‖mix w c‖^2/2) * _ ≤ power c * _
    linarith only [he]
  change 2 * power c ≤ _
  linarith

theorem Tests.coercive (h : Tests T w j) (B : Block T Ω) (hw : Overlap w L)
    (hL : 0 < L) {a : ℝ}
    (cover : ∀ x, ⟪x,Ω⟫ = 0 → a * ‖x‖^2 ≤ power (response j x)) :
    Coercive T Ω (a/L) := by
  intro x hx
  rw [div_mul_eq_mul_div, div_le_iff₀ hL]
  have he := sq_nonneg ‖x - T x‖
  rw [norm_sub_sq_real] at he
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [h.loss B hw hL x, cover x hx, mul_nonneg hL.le he]

end Gromov.Quantum.GTG
