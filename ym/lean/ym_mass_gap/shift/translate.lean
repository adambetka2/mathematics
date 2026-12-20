module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiating a translated compact Schwartz test

Use the second derivative bound on each derivative of the test.
Induction is uniform in the target Banach space, so the step only
needs symmetry of the second Fréchet derivative.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open SchwartzMap Filter Set Metric LineDeriv
open scoped Topology ContDiff

namespace YMMassGap.Shift.Charge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def change (f : 𝓢(E,F)) (v : E) (t : ℝ) :=
  t⁻¹ • (compSubConstCLM ℝ (t • v) f - f)

def changeErr (f : 𝓢(E,F)) (v : E) (t : ℝ) :=
  change f v t - lineDerivOp (-v) f

theorem err_eq (f : 𝓢(E,F)) (v x : E) (t : ℝ) :
    changeErr f v t x = t⁻¹ • (f (x-t • v) - f x) - fderiv ℝ f x (-v) := rfl

theorem err_fderiv (f : 𝓢(E,F)) (v : E) (t : ℝ) :
    fderiv ℝ (changeErr f v t) = ⇑(changeErr (fderivCLM ℝ E F f) v t) := by
  funext x
  have g : Differentiable ℝ (fderiv ℝ f) := (fderivCLM ℝ E F f).differentiable
  have d : Differentiable ℝ (fun y => f (y-t • v)) :=
    f.differentiable.comp (differentiable_id.sub_const _)
  have e : fderiv ℝ (fun y => fderiv ℝ f y (-v)) x =
      fderiv ℝ (fderiv ℝ f) x (-v) := by
    rw [fderiv_clm_apply (g x) (differentiableAt_const (-v)),fderiv_const_apply]
    have h := (f.smooth ⊤).contDiffAt (x:=x) |>.isSymmSndFDerivAt (by simp)
    ext w
    simpa using h w (-v)
  change fderiv ℝ (fun y => (t⁻¹ • (fun z => f (z-t • v) - f z)) y -
    fderiv ℝ f y (-v)) x = _
  erw [fderiv_fun_sub (((d x).sub (f.differentiable x)).const_smul t⁻¹)
    ((g x).clm_apply (differentiableAt_const (-v))),fderiv_const_smul_field,
    Pi.smul_apply,fderiv_fun_sub (d x) (f.differentiable x),fderiv_comp_sub,e]
  rfl

theorem taylor (f : 𝓢(E,F)) (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤
      (SchwartzMap.seminorm ℝ 0 2 f * ‖y-x‖) * ‖y-x‖ := by
  let d := fderivCLM ℝ E F f
  have b (z) : ‖fderiv ℝ d z‖ ≤ SchwartzMap.seminorm ℝ 0 2 f := by
    change ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ _
    simpa only [← norm_iteratedFDeriv_fderiv (n:=1),← norm_iteratedFDeriv_fderiv (n:=0),
      norm_iteratedFDeriv_zero] using f.norm_iteratedFDeriv_le_seminorm ℝ 2 z
  have h (z) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ SchwartzMap.seminorm ℝ 0 2 f * ‖y-x‖ := by
    have s := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => d.differentiable z) (fun z _ => b z) (mem_univ x) (mem_univ z)
    refine s.trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _))
    simpa [mem_closedBall,dist_eq_norm] using hz
  exact (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => f.differentiable z) h (mem_closedBall_self (norm_nonneg _))
    (by rw [mem_closedBall,dist_eq_norm])

theorem err_le (f : 𝓢(E,F)) (v x : E) {t : ℝ} (ht : t ≠ 0) :
    ‖changeErr f v t x‖ ≤ SchwartzMap.seminorm ℝ 0 2 f * ‖v‖^2 * ‖t‖ := by
  have e := taylor f x (x-t • v)
  have a : x-t • v-x = t • (-v) := by rw [smul_neg]; abel
  rw [a,map_smul,norm_smul,norm_neg] at e
  have p := norm_pos_iff.mpr ht
  rw [err_eq,← inv_smul_smul₀ ht (fderiv ℝ f x (-v)),← smul_sub,norm_smul,norm_inv,
    inv_mul_le_iff₀ p]
  exact e.trans_eq (by ring)

theorem err_weighted (n k : ℕ) (f : 𝓢(E,F)) (hf : HasCompactSupport ⇑f) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → ‖t‖ ≤ 1 → ∀ x : E,
      ‖x‖^k * ‖iteratedFDeriv ℝ n (changeErr f v t) x‖ ≤ C*‖t‖ := by
  induction n generalizing F with
  | zero =>
    obtain ⟨R,b⟩ := hf.isCompact.isBounded.exists_norm_le
    let B := |R|+‖v‖
    have pb : 0 ≤ B := by unfold B; positivity
    have hp : 0 ≤ SchwartzMap.seminorm ℝ 0 2 f := apply_nonneg _ _
    refine ⟨B^k*(SchwartzMap.seminorm ℝ 0 2 f * ‖v‖^2),by positivity,?_⟩
    intro t ht h1 x
    rw [norm_iteratedFDeriv_zero,mul_assoc]
    by_cases h : ‖x‖ ≤ B
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h k) (err_le f v x ht) (norm_nonneg _)
        (pow_nonneg pb _)
    have a : x ∉ tsupport f := fun hx => h (by unfold B; linarith [b x hx,le_abs_self R,norm_nonneg v])
    have e : x-t • v ∉ tsupport f := by
      intro hx
      have l := norm_le_norm_sub_add x (t • v)
      rw [norm_smul] at l
      apply h
      unfold B
      linarith [b _ hx,le_abs_self R,mul_le_of_le_one_left (norm_nonneg v) h1]
    have d : x ∉ tsupport (lineDerivOp (-v) f : E → F) :=
      fun hx => a (tsupport_lineDerivOp_subset _ f hx)
    have z : changeErr f v t x = 0 := by
      rw [changeErr,sub_apply,change,smul_apply,sub_apply,compSubConstCLM_apply,
        image_eq_zero_of_notMem_tsupport a,image_eq_zero_of_notMem_tsupport d,
        image_eq_zero_of_notMem_tsupport e]
      simp
    rw [z,norm_zero,mul_zero]
    positivity
  | succ n ih =>
    have c := hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderivCLM_subset ℝ f)
    obtain ⟨C,p,b⟩ := ih (fderivCLM ℝ E F f) c
    refine ⟨C,p,fun t ht h1 x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,err_fderiv]
    exact b t ht h1 x

theorem change_limit (f : 𝓢(E,F)) (hf : HasCompactSupport ⇑f) (v : E) :
    Tendsto (change f v) (𝓝[≠] (0:ℝ)) (𝓝 (lineDerivOp (-v) f)) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k,n⟩ δ hδ
  obtain ⟨C,p,b⟩ := err_weighted n k f hf v
  have t : Tendsto (fun t : ℝ => C*‖t‖) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [Pi.mul_apply,norm_zero,mul_zero] using! (continuous_const.mul continuous_norm :
      Continuous (fun t : ℝ => C*‖t‖)).continuousWithinAt (x:=0) (s:={0}ᶜ) |>.tendsto
  filter_upwards [t.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0:ℝ) one_pos)] with x hx hn hc
  exact lt_of_le_of_lt (seminorm_le_bound ℝ k n (changeErr f v x) (by positivity)
    (b x hn (mem_closedBall_zero_iff.mp hc))) hx

end YMMassGap.Shift.Charge
