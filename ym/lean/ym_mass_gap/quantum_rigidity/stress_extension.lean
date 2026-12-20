module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import ym_mass_gap.quantum_rigidity.stress_innovation

/-!
stress-divergence.md §2. P and Q retain all links outside each integrated
block. The projected opposite half is still in the retained space by
locality. Smooth attainment of the scalar optimum is a separate issue.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexInnerProductSpace
namespace YMMassGap.StressExtension
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem split (x y : E) (h : ⟪x,y⟫ = 0) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

section Blocks
variable (P Q : Submodule ℂ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

theorem even (U V : E) (v : V ∈ P) (u : P.starProjection U ∈ Q) :
    ‖U+V‖^2 = ‖P.starProjection U + Q.starProjection V‖^2 +
      ‖U-P.starProjection U‖^2 + ‖V-Q.starProjection V‖^2 := by
  have a := split (U-P.starProjection U) (P.starProjection U+V)
    (Submodule.starProjection_inner_eq_zero U _ (P.add_mem (P.starProjection_apply_mem U) v))
  have b := split (V-Q.starProjection V) (P.starProjection U+Q.starProjection V)
    (Submodule.starProjection_inner_eq_zero V _ (Q.add_mem u (Q.starProjection_apply_mem V)))
  rw [show U - P.starProjection U + (P.starProjection U + V) = U + V by abel] at a
  rw [show V - Q.starProjection V + (P.starProjection U + Q.starProjection V) =
    P.starProjection U + V by abel] at b
  linarith only [a,b]

theorem odd (U V : E) (v : V ∈ P) (u : P.starProjection U ∈ Q) :
    ‖U-V‖^2 = ‖P.starProjection U - Q.starProjection V‖^2 +
      ‖U-P.starProjection U‖^2 + ‖V-Q.starProjection V‖^2 := by
  simpa only [map_neg, ← sub_eq_add_neg, neg_sub_neg, norm_sub_rev V] using
    even P Q U (-V) (P.neg_mem v) u

theorem unique (U V : E) (v : V ∈ P) (u : P.starProjection U ∈ Q) :
    ‖U+V‖^2 ≤ ‖P.starProjection U + Q.starProjection V‖^2 ↔
      U = P.starProjection U ∧ V = Q.starProjection V := by
  rw [even P Q U V v u]
  constructor
  · intro h
    have a : ‖U-P.starProjection U‖ = 0 := by nlinarith [sq_nonneg ‖V-Q.starProjection V‖]
    have b : ‖V-Q.starProjection V‖ = 0 := by nlinarith [sq_nonneg ‖U-P.starProjection U‖]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp a),sub_eq_zero.mp (norm_eq_zero.mp b)⟩
  rintro ⟨a,b⟩
  simp [sub_eq_zero.mpr a,sub_eq_zero.mpr b]

theorem extension (R W : E) (h : W ∈ Pᗮ) :
    P.starProjection (R+W) = P.starProjection R := by
  rw [← P.ker_starProjection] at h
  have a : P.starProjection W = 0 := h
  rw [map_add, a, add_zero]

theorem minimum (U V : E) (D : Set (E × E))
    (cross : P.starProjection U ∈ Q)
    (keep : ∀ z ∈ D, z.1 ∈ Pᗮ ∧ z.2 ∈ Qᗮ ∧ V+z.2 ∈ P)
    (attain : (P.starProjection U - U, Q.starProjection V - V) ∈ D) :
    IsLeast ((fun z : E × E => ‖(U+z.1)+(V+z.2)‖^2) '' D)
      (‖P.starProjection U + Q.starProjection V‖^2) := by
  constructor
  · exact ⟨_,attain,by simp⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,b,c⟩ := keep z hz
  have e := extension P U z.1 a
  have f := extension Q V z.2 b
  dsimp only
  rw [even P Q (U+z.1) _ c (by rw [e]; exact cross),e,f]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

end Blocks

theorem fisher (f a b : E) (ha : ⟪f,a⟫ = 0) (hb : ⟪f,b⟫ = 0)
    (ab : ⟪a,b⟫ = 0) (sym : ‖a‖ = ‖b‖) :
    ‖((2:ℂ)⁻¹ • f - a) + ((2:ℂ)⁻¹ • f - b)‖^2 = ‖f‖^2 + 2*‖b‖^2 := by
  have e : (2:ℂ)⁻¹ • f + (2:ℂ)⁻¹ • f = f := by rw [← add_smul]; norm_num
  have g : ((2:ℂ)⁻¹ • f - a) + ((2:ℂ)⁻¹ • f - b) = f + -(a+b) := by
    calc
      _ = (2:ℂ)⁻¹ • f + (2:ℂ)⁻¹ • f + -(a+b) := by abel
      _ = _ := by rw [e]
  rw [g,split f _ (by rw [inner_neg_right, inner_add_right, ha,hb]; simp),norm_neg,
    split a b ab,sym,two_mul]

theorem fraction {B N I R c C : ℝ} (p : 0 < B) (q : 0 < N) (i : 0 ≤ I)
    (h : 0 ≤ c) (overlap : c*(B*N) ≤ R) (info : I ≤ C*N) :
    c/(1+2*C) ≤ R/(B*(N+2*I)) := by
  have a : 0 ≤ C := nonneg_of_mul_nonneg_left (i.trans info) q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left info (mul_nonneg h p.le),
    mul_le_mul_of_nonneg_right overlap (by positivity : 0 ≤ 1+2*C)]

theorem variance (P : Submodule ℂ E) [P.HasOrthogonalProjection] (U V g : E)
    (a : P.starProjection U = g) (b : P.starProjection V = g)
    (cross : ⟪U-g,V-g⟫ = 0) :
    ‖U-V‖^2 = ‖U+V‖^2 - ‖P.starProjection (U+V)‖^2 := by
  have x : ⟪U-g,g⟫ = 0 := by
    rw [← a]
    exact Submodule.starProjection_inner_eq_zero U _ (P.starProjection_apply_mem U)
  have y : ⟪V-g,g⟫ = 0 := by
    rw [← b]
    exact Submodule.starProjection_inner_eq_zero V _ (P.starProjection_apply_mem V)
  have e : ⟪U,V⟫ = ⟪g,g⟫ := by
    have t : ⟪g,V-g⟫ = 0 := by rw [← inner_conj_symm, y, map_zero]
    rw [inner_sub_left] at x
    rw [inner_sub_right] at t
    rw [inner_sub_left, inner_sub_right,inner_sub_right,sub_eq_zero.mp x,sub_eq_zero.mp t,
      sub_self,sub_zero] at cross
    exact sub_eq_zero.mp cross
  rw [map_add,a,b,norm_add_sq (𝕜 := ℂ) U V,norm_sub_sq (𝕜 := ℂ) U V,
    norm_add_sq (𝕜 := ℂ) g g,e,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]
  ring

theorem improvement (F Z W C : E) {a : ℝ} (pos : 0 < ‖F‖^2)
    (pins : ⟪F,C⟫ = ⟪F,Z⟫) (cost : ‖W‖^2 = ‖Z‖^2 - ‖C‖^2)
    (trial : a*(‖F‖^2*‖Z‖^2) ≤ ‖⟪F,Z⟫‖^2) : ‖W‖^2 ≤ (1-a)*‖Z‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) F C) 2
  rw [pins,mul_pow] at h
  rw [cost]
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,trial]

open Real in
theorem gaussian_rate (rate : ℝ) :
    let r := exp (-rate)
    let a := (1-r^2)/(1+r^2)
    1/2 * log ((1+a)/(1-a)) = rate := by
  intro r a
  have h : 0 < r := exp_pos _
  have g : (1+a)/(1-a) = (r^2)⁻¹ := by
    unfold a
    have d : 0 < 1+r^2 := by positivity
    rw [one_add_div (ne_of_gt d),one_sub_div (ne_of_gt d),div_div_div_cancel_right₀ d.ne']
    field_simp
    ring
  rw [g,log_inv,log_pow,show log r = -rate from log_exp _]
  norm_num
  ring

open Real in
theorem gaussian_fraction (rate : ℝ) (p : 0 < rate) :
    let r := exp (-rate)
    let I := r^2/(1-r^2)
    1/(1+2*I) = (1-r^2)/(1+r^2) ∧ (1-r^2)/(1+r^2) = tanh rate := by
  intro r I
  have a : 0 < r := exp_pos _
  have b : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have c : 0 < 1-r^2 := by nlinarith
  constructor
  · unfold I
    rw [← mul_div_assoc,one_add_div c.ne',one_div, inv_div]
    ring_nf
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
    show exp rate = r⁻¹ by simp [r, exp_neg]]
  change _ = (r⁻¹-r)/(r⁻¹+r)
  field_simp

end YMMassGap.StressExtension
