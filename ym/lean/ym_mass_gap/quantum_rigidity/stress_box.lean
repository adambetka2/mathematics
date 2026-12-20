module

public import ym_mass_gap.quantum_rigidity.stress_tiling
public import ym_mass_gap.quantum_rigidity.stress_form
public import ym_mass_gap.quantum_rigidity.stress_sum
public import ym_mass_gap.quantum_rigidity.stress_limit

/-!
Finite-box inequality in stress-innovation.md §1 for a normalized trial.
Only the detector vectors through q are used. The auxiliary trial vectors
extend through q+2K. The hypotheses are stated in terms of their Gram data.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexInnerProductSpace Fin.NatCast
open Real Filter
namespace YMMassGap.StressBox
open StressSum StressForm StressLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : ℕ → E} {q K : ℕ}

private theorem root {x y : ℝ} (h : 2*x^2 ≤ y) : √2*x ≤ √y := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by nlinarith : 0 ≤ y)]
  exact h

theorem finite_box (hK : 0 < K) (hq : 0 < q)
    (hu : StressForm.Hankel q u u)
    (hv : StressSum.Hankel (q+2*K) v v)
    (hm : StressSum.Rect (q+2*K) q v u)
    (budget : ∑ i ∈ Finset.range (q+2*K+1), ‖v i‖^2 ≤ 1/2) :
    √2 * ‖⟪v 0,u 0⟫‖ ≤ rhs K q (‖u 0‖^2) (‖u 1‖^2) (‖u q‖^2) := by
  obtain ⟨k,_,hk,small⟩ := StressSum.select hK budget
  have hp : 0 < (q:ℝ) := by positivity
  have hkp : 0 < (K:ℝ) := by positivity
  have hyy := hankel_yy hv hk
  have hn := norm_le hk budget
  have hQ : (Q q (y v k) (y v k)).re ≤ (1+(K:ℝ)/q)/2 := by
    rw [StressForm.diagonal]
    have h := diagonal_le hv hk budget
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact (add_le_add h (div_le_div_of_nonneg_right hn hp.le)).trans_eq (by ring)
  have first : √2 * ‖Q q (y v k) u‖ ≤
      √((1+(K:ℝ)/q)*(‖u 0‖^2-‖u 1‖^2+‖u q‖^2/q)) := by
    rw [← StressForm.diagonal]
    apply root
    have cs := StressForm.cauchy hq hyy (hankel_yu hm hk) (hankel_uy hm hk) hu
    linarith only [cs, mul_le_mul_of_nonneg_right hQ (StressForm.positive hq hu)]
  have second : √2 * ‖⟪v (2*k),u 0⟫‖ ≤ √(‖u 0‖^2/K) := by
    apply root
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (v (2*k)) (u 0)) 2
    rw [mul_pow] at h
    calc
      _ ≤ 2*(1/(2*(K:ℝ))*‖u 0‖^2) := by
        linarith only [h,mul_le_mul_of_nonneg_right small (sq_nonneg ‖u 0‖)]
      _ = _ := by field_simp
  have third : √2 * ‖(q:ℂ)⁻¹ * ⟪y v k q,u q⟫‖ ≤ √(K*‖u q‖^2)/q := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    apply root
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (y v k q) (u q)) 2
    rw [mul_pow] at h
    linarith only [h,mul_le_mul_of_nonneg_right hn (sq_nonneg ‖u q‖)]
  have e : ⟪v 0,u 0⟫ = Q q (y v k) u + ⟪v (2*k),u 0⟫ -
      (q:ℂ)⁻¹ * ⟪y v k q,u q⟫ := by
    rw [Q, mixed hq hm hk, inner_sub_left]
    ring
  rw [e]
  apply le_trans _ (add_le_add (add_le_add first second) third)
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) (sqrt_nonneg _)

/-- A finite collection of actual Gram data for a normalized odd trial.
The ambient space, circumference and vectors can change with the box. -/
def Witness (K q : ℕ) (a b c s : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (J : ℕ) (_ : NeZero J) (W : Fin J → H) (u v : ℕ → H),
    ‖W 0‖ = 1 ∧
    (∀ i j : Fin J, (⟪W i,W (i+j)⟫).re = (⟪W 0,W j⟫).re) ∧
    (∀ i ≠ (0 : Fin J), (⟪W 0,W i⟫).re ≤ 0) ∧
    2*(q+2*K+1) < J ∧
    (∀ i < q+2*K+1, ‖v i‖^2 = StressTiling.cost W ((i+1 : ℕ) : Fin J)) ∧
    StressForm.Hankel q u u ∧ StressSum.Hankel (q+2*K) v v ∧
    StressSum.Rect (q+2*K) q v u ∧
    a = ‖u 0‖^2 ∧ b = ‖u 1‖^2 ∧ c = ‖u q‖^2 ∧ s = 2*‖⟪v 0,u 0⟫‖^2

theorem score {a b c s : ℝ} (hK : 0 < K) (hq : 0 < q)
    (h : s = 0 ∨ Witness K q a b c s) :
    s ≤ (rhs K q a b c)^2 := by
  rcases h with rfl | ⟨H,n,g,J,z,W,U,V,hw,stat,off,size,d,hu,hv,hm,rfl,rfl,rfl,rfl⟩
  · exact sq_nonneg _
  have half := StressTiling.half_budget W hw stat off size V d
  have t := pow_le_pow_left₀ (by positivity) (finite_box hK hq hu hv hm half) 2
  rwa [mul_pow, sq_sqrt (by norm_num)] at t

theorem estimate {ι : Type*} {l : Filter ι} {A B : ι → ℝ} {C : ℕ → ι → ℝ} {S : ι → ℝ}
    (box : ∀ K : ℕ, 0 < K → ∀ᶠ i in l, S i = 0 ∨
      Witness K (K^2) (A i) (B i) (C (K^2) i) (S i)) : Estimate l A B C S := by
  intro K hK
  filter_upwards [box K hK] with i h
  simpa only [Nat.cast_pow] using score hK (by positivity) h

end YMMassGap.StressBox
