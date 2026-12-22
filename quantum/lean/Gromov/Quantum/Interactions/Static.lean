module

public import Gromov.Quantum.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped RealInnerProductSpace
open Filter Topology
namespace Gromov.Quantum.Interactions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} {E : H → ℝ} {x : ι → H} {V : ι → H → ℝ} {v r : ι → ℝ} {m : ℝ}

def DropAtMost (E : H → ℝ) (x : H) (V : H → ℝ) (t p : ℝ) : Prop :=
  ∀ (a : ℝ) (w : H), 2*t*a*⟪x,w⟫ + t*V w - E w ≤ p*(a^2 + ‖w‖^2)

def StaticBound (E : H → ℝ) (x : ι → H) (V : ι → H → ℝ) (v r : ι → ℝ) (m : ℝ) : Prop :=
  ∀ i t p, 0 < t → t < r i → 0 < p → t^2 * ‖x i‖^2 ≤ p*(m - t*v i + p) →
    DropAtMost E (x i) (V i) t p

theorem static_of_gap (upper : ∀ i w, V i w ≤ v i * ‖w‖^2)
    (floorBound : ∀ w, m * ‖w‖^2 ≤ E w) : StaticBound E x V v r m := by
  intro i t p ht _ hp price a w
  have hc : ⟪x i,w⟫^2 ≤ ‖x i‖^2 * ‖w‖^2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (x i) w) 2
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg (p*a-t*⟪x i,w⟫),
    mul_le_mul_of_nonneg_left hc (sq_nonneg t),
    mul_le_mul_of_nonneg_right price (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_left (upper i w) (mul_pos hp ht).le,
    mul_le_mul_of_nonneg_left (floorBound w) hp.le]

theorem missed_direction (hm : 0 < m) (hr : ∀ i, 0 < r i)
    (h : StaticBound E x V v r m) (i : ι) (w : H) :
    m * (m * ‖w‖^2 - E w) ≤ ‖m • w - x i‖^2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm.le, real_inner_smul_left,
    real_inner_comm (x i) w]
  by_contra! hbad
  have hlt : ‖x i‖^2 / m < 2 * ⟪x i,w⟫ - E w := by
    rw [div_lt_iff₀ hm]
    linarith only [hbad]
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  have hp := lt_of_le_of_lt (by positivity : 0 ≤ ‖x i‖^2 / m) hc
  rw [div_lt_iff₀ hm] at hc
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, ‖x i‖^2 < c*(m - t*v i + t^2*c) := by
    apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    simpa using hc
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, c*(1 + t^2*‖w‖^2) < 2*⟪x i,w⟫ + t*V i w - E w := by
    apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    simpa using hc'
  have h₃ : ∀ᶠ t : ℝ in 𝓝 0, t < r i := gt_mem_nhds (hr i)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hpos, ha, hb, hs⟩ :=
    (ht.and ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  have ht' : t^2 * ‖x i‖^2 ≤ t^2*c * (m - t*v i + t^2*c) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha.le (sq_nonneg t)
  have hd := h i t (t^2*c) hpos hs (by positivity) ht' (1/t) w
  rw [show 2*t*(1/t) = 2 by field_simp,
      show t^2*c*((1/t)^2 + ‖w‖^2) = c*(1+t^2*‖w‖^2) by field_simp] at hd
  exact hb.not_ge hd

theorem gap_iff_static (hm : 0 < m) (hr : ∀ i, 0 < r i)
    (upper : ∀ i w, V i w ≤ v i * ‖w‖^2) (dense : DenseRange x) :
    (∀ w, m * ‖w‖^2 ≤ E w) ↔ StaticBound E x V v r m := by
  refine ⟨static_of_gap upper, fun h w => ?_⟩
  by_contra! hbad
  have he := mul_pos hm (sub_pos.mpr hbad)
  obtain ⟨i,hi⟩ := dense.exists_dist_lt (m • w) (Real.sqrt_pos.mpr he)
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt he.le] at hi
  exact hi.not_ge (missed_direction hm hr h i w)

end Gromov.Quantum.Interactions
