module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace YMMassGap.AxisContinuum

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def errorTerm (f : SchwartzMap E F) (v : E) (t : ℝ) (x : E) :=
  t⁻¹ • (f (x + t • v) - f x) - fderiv ℝ f x v

theorem error_fderiv (f : SchwartzMap E F) (v : E) (t : ℝ) :
    fderiv ℝ (errorTerm f v t) = errorTerm (SchwartzMap.fderivCLM ℝ E F f) v t := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have ht : Differentiable ℝ (fun x => f (x + t • v)) :=
    fun x => f.differentiableAt.comp x (differentiableAt_id.add_const _)
  have he : ⇑(SchwartzMap.fderivCLM ℝ E F f) = fderiv ℝ f := rfl
  funext x
  change fderiv ℝ (t⁻¹ • ((fun y => f (y + t • v)) - ⇑f)
      - (fun y => fderiv ℝ f y v)) x = _
  rw [fderiv_sub (((ht x).sub f.differentiableAt).const_smul _)
      ((hd x).clm_apply (differentiableAt_const _)),
    fderiv_const_smul ((ht x).sub f.differentiableAt),
    fderiv_sub (ht x) f.differentiableAt, fderiv_comp_add_right,
    fderiv_clm_apply (hd x) (differentiableAt_const v)]
  simp only [errorTerm,he, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero,zero_add]
  have hs : IsSymmSndFDerivAt ℝ f x :=
    (f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)
  congr 1
  exact ContinuousLinearMap.ext fun y => hs y v

theorem second_bound (f : SchwartzMap E F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖y - x‖ ≤ 1 →
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C / (1 + ‖x‖)^k := by
  let L : Seminorm ℝ (SchwartzMap E F) := (Finset.Iic (k,2)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)
  have hL : 0 ≤ L f := apply_nonneg L f
  refine ⟨2^k * (2^k * L f),by positivity,fun x y h => ?_⟩
  have hu : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
    rw [norm_sub_rev] at h
    linarith only [norm_le_norm_sub_add x y, h, norm_nonneg y]
  rw [le_div_iff₀ (by positivity),mul_comm]
  calc
    _ ≤ (2 * (1 + ‖y‖))^k * ‖fderiv ℝ (fderiv ℝ f) y‖ := by gcongr
    _ = 2^k * ((1+‖y‖)^k * ‖iteratedFDeriv ℝ 2 f y‖) := by
      rw [mul_pow,mul_assoc]
      have he : ‖fderiv ℝ (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ 2 f y‖ := by
        rw [← norm_iteratedFDeriv_fderiv (n := 1),
          ← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero]
      rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (k,2)) le_rfl le_rfl f y) (by positivity)

theorem base_bound (f : SchwartzMap E F) (k : ℕ) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), t ≠ 0 → ‖t • v‖ ≤ 1 → ∀ x : E,
      ‖x‖^k * ‖errorTerm f v t x‖ ≤ C * ‖t‖ := by
  obtain ⟨C,hC,hb⟩ := second_bound f k
  refine ⟨C * ‖v‖^2,by positivity,fun t ht hv x => ?_⟩
  let K := C / (1 + ‖x‖)^k
  let r := ‖t • v‖
  let D := Metric.closedBall x r
  have hx : x ∈ D := Metric.mem_closedBall_self (norm_nonneg _)
  have hy : x + t • v ∈ D := by simp [D,r,Metric.mem_closedBall,dist_eq_norm]
  have hK : 0 ≤ K := by unfold K; positivity
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hL : ∀ y ∈ D, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * r := by
    intro y h
    have H (z : E) (hz : z ∈ D) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K := by
      apply hb
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hz).trans hv
    refine ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) H hx h).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp h
  have he := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ _ => f.differentiableAt) hL hx hy
  rw [add_sub_cancel_left, map_smul] at he
  have hr : ‖t‖ * ‖errorTerm f v t x‖ ≤ K * r * r := by
    rw [← norm_smul,errorTerm,smul_sub,smul_inv_smul₀ ht]
    exact he
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  have hw : ‖x‖^k * K ≤ C := by
    unfold K
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    gcongr
    linarith
  calc
    _ = (‖x‖^k * K) * (‖t‖ * ‖v‖)^2 := by rw [← norm_smul]; unfold r; ring
    _ ≤ C * (‖t‖ * ‖v‖)^2 := by gcongr
    _ = _ := by ring

theorem all_orders (f : SchwartzMap E F) (k n : ℕ) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), t ≠ 0 → ‖t • v‖ ≤ 1 → ∀ x : E,
      ‖x‖^k * ‖iteratedFDeriv ℝ n (errorTerm f v t) x‖ ≤ C * ‖t‖ := by
  induction n generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero] using base_bound f k v
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih (SchwartzMap.fderivCLM ℝ E F f)
    exact ⟨C,hC,fun t ht hv x => by
      rw [← norm_iteratedFDeriv_fderiv, error_fderiv]
      exact h t ht hv x⟩

def move (f : SchwartzMap E F) (a : E) : SchwartzMap E F :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (g := fun z => z + a)
    (by fun_prop) (isometry_add_right a).antilipschitzWith f

theorem move_apply (f : SchwartzMap E F) (a x : E) : move f a x = f (x+a) := rfl

theorem move_zero (f : SchwartzMap E F) : move f 0 = f := by
  ext x
  simp [move_apply]

theorem move_limit (f g : SchwartzMap E F) (v : E)
    (hg : ∀ x, g x = fderiv ℝ f x v) :
    Tendsto (fun t : ℝ => t⁻¹ • (move f (t • v) - f)) (𝓝[≠] 0) (𝓝 g) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k,n⟩ δ hδ
  obtain ⟨C,hC,h⟩ := all_orders f k n v
  have hc : Tendsto (fun t : ℝ => C * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_norm_zero (E := ℝ)).const_mul C).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hv : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h0.smul_const v).norm
  filter_upwards [self_mem_nhdsWithin,hc.eventually (gt_mem_nhds hδ),
    hv.eventually (gt_mem_nhds zero_lt_one)] with t ht hu hw
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) ?_) hu
  have he : ⇑(t⁻¹ • (move f (t • v) - f) - g) = errorTerm f v t := by
    funext x
    simp only [sub_apply,smul_apply,move_apply,errorTerm,hg]
  rw [he]
  exact h t ht hw.le

theorem distribution_derivative (W : SchwartzMap E ℂ →L[ℂ] ℂ)
    (f g : SchwartzMap E ℂ) (v : E) (hg : ∀ x, g x = fderiv ℝ f x v) :
    HasDerivAt (fun t : ℝ => W (move f (t • v))) (W g) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((W.continuous.tendsto g).comp (move_limit f g v hg)).congr fun t => ?_
  simp only [Function.comp_apply,W.map_smul_of_tower,map_sub,zero_add,zero_smul,move_zero]

end YMMassGap.AxisContinuum
