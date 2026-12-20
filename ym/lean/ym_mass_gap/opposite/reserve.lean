module

public import ym_mass_gap.opposite.flip

/-! A uniform Haar component after any nonnegative continuous history
that does not read the fresh link or the auxiliary temporal link. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {L T : ℕ} [NeZero L] [NeZero T]
  {I : Type} [Fintype I] (M : Observation SU2 I) (b : ℝ) (e : Link4 L T)

def reserve (b : ℝ) := exp (-(36*|b|))/2

lemma reserve_bounds (b : ℝ) : 0 < reserve b ∧ reserve b < 1 := by
  unfold reserve
  have h : exp (-(36*|b|)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact ⟨by positivity,by linarith⟩

def guess (U : Config4 L T) := reading M (external b e U)

lemma paired_margin (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) (hb : 3 ≤ |b|)
    (l : StrongDual ℝ (I → ℝ)) {c : ℝ} (bd : ∀ a, l (reading M (axis (6*|b|) a)) ≤ c)
    (U : Config4 L T) :
    let gain := fun V => (c-l (guess M b e V))*wilsonWeight4 b V
    2*reserve b*(c-l (reading M 0))*wilsonWeight4 b U ≤ gain U + gain (flip e U) := by
  let R := 6*|b|
  have sub : convexHull ℝ (range fun a => reading M (axis R a)) ⊆ {x | l x ≤ c} := by
    refine convexHull_min ?_ (convex_halfSpace_le l.toLinearMap.isLinear c)
    rintro _ ⟨x,rfl⟩
    exact bd x
  have n0 : 0 ≤ c-l (reading M 0) := sub_nonneg.mpr (sub (shell M
    (show len 0 ≤ R by simp [len,qnormSq,qdot,R])))
  have n (V) : 0 ≤ (c-l (guess M b e V))*wilsonWeight4 b V :=
    mul_nonneg (sub_nonneg.mpr (sub (shell M (radius b e V)))) (exp_pos _).le
  have good (V) (le : len (external b e V)+2 ≤ R)
      (w : exp (-(12*|b|))*wilsonWeight4 b U ≤ wilsonWeight4 b V) :
      2*reserve b*(c-l (reading M 0))*wilsonWeight4 b U ≤
        (c-l (guess M b e V))*wilsonWeight4 b V := by
    have d := support_margin M le l bd
    have u : exp (-(4*R))*(c-l (reading M 0)) ≤ c-l (guess M b e V) := by
      unfold guess
      linarith
    have a : 2*reserve b = exp (-(4*R))*exp (-(12*|b|)) := by
      rw [← exp_add]
      unfold R reserve
      rw [show -(4*(6*|b|)) + -(12*|b|) = -(36*|b|) by ring]
      ring
    rw [a,mul_right_comm _ (exp _),mul_assoc]
    exact mul_le_mul u w (mul_nonneg (exp_pos _).le (exp_pos _).le)
      ((mul_nonneg (exp_pos _).le n0).trans u)
  rcases alternative e U hL hT sp hb with h|h
  · have w : exp (-(12*|b|))*wilsonWeight4 b U ≤ wilsonWeight4 b U :=
      mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact (good U h w).trans (le_add_of_nonneg_right (n _))
  · exact (good _ h (flip_weight e U hL hT b)).trans (le_add_of_nonneg_left (n _))

lemma guess_cont : Continuous (guess M b e) :=
  continuous_pi fun i => (cont_reading M i).comp (cont_external _ _)

omit [NeZero L] [NeZero T] in
lemma flip_cont : Continuous (flip e) := by
  apply continuous_pi
  intro i
  unfold flip singleLinkMul
  split <;> fun_prop


variable {F : Config4 L T → ℝ}

theorem averaged_margin (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) (hb : 3 ≤ |b|)
    (cf : Continuous F) (nn : ∀ U, 0 ≤ F U) (fixed : ∀ U, F (flip e U) = F U)
    (l : StrongDual ℝ (I → ℝ)) {c : ℝ} (bd : ∀ a, l (reading M (axis (6*|b|) a)) ≤ c) :
    let W := fun U => F U * wilsonWeight4 b U
    (∫ U, W U * l (guess M b e U) ∂configHaar4 L T) ≤
      (∫ U, W U ∂configHaar4 L T) * (c-reserve b*(c-l (reading M 0))) := by
  let W := fun U => F U * wilsonWeight4 b U
  let g := fun U => W U*(c-l (guess M b e U))
  have cw : Continuous W := cf.mul (continuous_exp.comp (continuous_wilsonAction4 b))
  have cg : Continuous g := cw.mul (continuous_const.sub (l.continuous.comp (guess_cont M b e)))
  let d := 2*reserve b*(c-l (reading M 0))
  have p (U) : d*W U ≤ g U+g (flip e U) := by
    have r := mul_le_mul_of_nonneg_left (paired_margin M b e hL hT sp hb l bd U) (nn U)
    dsimp only at r
    unfold g W d
    rw [fixed]
    linarith only [r]
  have z : (∫ U, d*W U ∂configHaar4 L T) ≤ ∫ U, g U+g (flip e U) ∂configHaar4 L T :=
    integral_mono (ci (cw.const_mul _)) (ci (cg.add (cg.comp (flip_cont e)))) p
  have int : Integrable (fun U => g (flip e U)) (configHaar4 L T) :=
    ci (cg.comp (flip_cont e))
  rw [integral_const_mul,integral_add (ci cg) int,flip_integral] at z
  have eq : (∫ U, g U ∂configHaar4 L T) = (∫ U, W U ∂configHaar4 L T)*c -
      (∫ U, W U * l (guess M b e U) ∂configHaar4 L T) := by
    unfold g
    simp_rw [mul_sub]
    rw [integral_sub ((ci cw).mul_const _)
      (ci (show Continuous (fun U => W U * l (guess M b e U)) from
        cw.mul (l.continuous.comp (guess_cont M b e)))),integral_mul_const]
  rw [eq] at z
  unfold d at z
  change (∫ U, W U * l (guess M b e U) ∂configHaar4 L T) ≤
    (∫ U, W U ∂configHaar4 L T) * (c-reserve b*(c-l (reading M 0)))
  linarith only [z]

theorem fresh_reserve (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) (hb : 3 ≤ |b|)
    (cf : Continuous F) (nn : ∀ U, 0 ≤ F U) (fixed : ∀ U, F (flip e U) = F U)
    (off : Blind e F) :
    ∃ p ∈ convexHull ℝ (range fun a => reading M (axis (6*|b|) a)), ∀ i,
      wilsonExpect4 L T b (fun U => M.mask i (U e)*F U) =
        wilsonExpect4 L T b F * ((1-reserve b)*p i+reserve b*reading M 0 i) := by
  let W := fun U => F U * wilsonWeight4 b U
  let μ := configHaar4 L T
  let Z := ∫ U, W U ∂μ
  have cw : Continuous W := cf.mul (continuous_exp.comp (continuous_wilsonAction4 b))
  have nz : 0 ≤ Z := integral_nonneg fun U => mul_nonneg (nn U) (exp_pos _).le
  rcases nz.eq_or_lt with h|h
  · obtain ⟨p,hp,r⟩ := fresh_shell b e hL hT M cf nn off
    have z : wilsonExpect4 L T b F = 0 := by
      change _ * Z = 0
      rw [← h,mul_zero]
    refine ⟨p,hp,fun i => ?_⟩
    rw [r,z,zero_mul,zero_mul]
  let ψ := fun U => W U • guess M b e U
  have int : Integrable ψ μ :=
    (cw.smul (guess_cont M b e)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let q := Z⁻¹ • (∫ U, ψ U ∂μ)
  let p := (1-reserve b)⁻¹ • (q-reserve b • reading M 0)
  have pos := sub_pos.mpr (reserve_bounds b).2
  refine ⟨p,?_,fun i => ?_⟩
  · have c : Continuous (fun a => reading M (axis (6*|b|) a)) :=
      continuous_pi fun i => (cont_reading M i).comp
        (cont_axis.comp (continuous_const.prodMk continuous_id'))
    by_contra disjoint
    obtain ⟨l,u,bound,gt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (hull_compact c).isClosed disjoint
    have r : (∫ U, l (ψ U) ∂μ) ≤ Z*(u-reserve b*(u-l (reading M 0))) := by
      unfold ψ
      simp only [map_smul,smul_eq_mul]
      exact averaged_margin M b e hL hT sp hb cf nn fixed l
        (fun a => (bound _ (subset_convexHull ℝ _ (mem_range_self a))).le)
    rw [l.integral_comp_comm int] at r
    have a : l q ≤ u-reserve b*(u-l (reading M 0)) := by
      unfold q
      rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ h]
      exact r
    unfold p at gt
    rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,lt_inv_mul_iff₀ pos] at gt
    rw [map_smul,smul_eq_mul] at gt
    unfold q at a
    rw [map_smul,smul_eq_mul] at a
    linarith only [gt,a]
  · have k := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i).integral_comp_comm int
    change (∫ U, W U * guess M b e U i ∂μ) = (∫ U, ψ U ∂μ) i at k
    have eq : (1-reserve b)*p i+reserve b*reading M 0 i = q i := by
      simp only [p,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_inv_cancel_left₀ pos.ne',sub_add_cancel]
    rw [eq,fresh b e hL hT M cf off]
    unfold wilsonExpect4
    have t (U) : reading M (external b e U) i*F U*wilsonWeight4 b U = W U*guess M b e U i := by
      unfold W guess
      ring
    simp_rw [t]
    change _ * (∫ U, W U * guess M b e U i ∂μ) = _ * Z * q i
    rw [k]
    simp only [q,Pi.smul_apply,smul_eq_mul]
    rw [mul_assoc,mul_inv_cancel_left₀ h.ne']

end YMMassGap.Opposite.Field
