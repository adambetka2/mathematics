module

public import gromov.lifting.family

@[expose] public section

/-! The smoothing step is continuous from the uniform norm to every spatial derivative. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

open scoped Convolution
open MeasureTheory ContinuousLinearMap

lemma tube {a : P} {K : Set Q} (hK : IsCompact K) {U : P × Q → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (a,x), U z) : ∀ᶠ b in 𝓝 a, ∀ x ∈ K, U (b,x) := by
  have H : ({a} : Set P) ×ˢ K ⊆ interior {z | U z} := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    change b = a at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨u,v,hu,_,ha,hv,he⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior H
  exact (hu.eventually_mem (ha rfl)).mono fun _ hb x hx => interior_subset (he ⟨hb,hv hx⟩)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : R n → F}

lemma avg_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    avg (f-g) = avg f - avg g := by
  funext x
  have H {v : R n → F} (hv : ContDiff ℝ ∞ v) :=
    (bump n).hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) ((bump n).integrable_normed (μ := volume)).locallyIntegrable hv.continuous x
  simp only [avg,convolution_def,Pi.sub_apply,map_sub]
  exact integral_sub (H hf) (H hg)

lemma rest_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ℕ) :
    rest i (f-g) = rest i f - rest i g := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rest,rest,rest,ih,avg_sub (rest_smooth hf _) (rest_smooth hg _)]
    abel

lemma smooth_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) (i : ℕ) :
    smooth t i (f-g) = smooth t i f - smooth t i g := by
  unfold smooth
  rw [show scale t⁻¹ (f-g) = scale t⁻¹ f - scale t⁻¹ g from rfl,
    rest_sub (scale_smooth hf _) (scale_smooth hg _)]
  funext x
  simp only [scale,Pi.sub_apply]
  abel

theorem smooth_family {K : Set (R n)} (hK : IsCompact K) {V : P → R n → F}
    (hr : ∀ a, ContDiff ℝ ∞ (V a)) (ho : ∀ a, Off K (V a))
    (h : ∀ a, ∀ x ∈ K, ContinuousAt (fun z : P × R n => V z.1 z.2) (a,x))
    {t : ℝ} (ht : 0 < t) (i : ℕ) (p : P) (x : R n) :
    Family (fun a => smooth t i (V a)) p x := by
  have H (a : P) := smooth_reg (hr a) t i
  refine ⟨Eventually.of_forall fun z => (H z.1).contDiffAt,fun j => ?_⟩
  obtain ⟨C,hC,hb⟩ := smooth_high n F j
  let A := C * t^j * 2^i
  have ha : 0 ≤ A := by unfold A; positivity
  have small : Tendsto (fun z : P × R n => iteratedFDeriv ℝ j (smooth t i (V z.1)) z.2 -
      iteratedFDeriv ℝ j (smooth t i (V p)) z.2) (𝓝 (p,x)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (A+1)
    have hd : 0 < δ := by unfold δ; positivity
    have hu : ∀ᶠ a in 𝓝 p, ∀ y ∈ K, ‖V a y - V p y‖ < δ := by
      apply tube (U := fun z => ‖V z.1 z.2 - V p z.2‖ < δ) hK
      intro y hy
      exact ((h p y hy).sub ((hr p).continuous.continuousAt.comp continuousAt_snd)).norm.eventually
        (gt_mem_nhds (by simpa))
    filter_upwards [continuousAt_fst.eventually hu] with z hz
    have h₀ : Bound 0 (V z.1 - V p) δ := by
      refine bound_zero.mpr fun y => ?_
      by_cases hy : y ∈ K
      · exact (hz y hy).le
      · simp only [Pi.sub_apply,ho z.1 y hy,ho p y hy,sub_zero,norm_zero,hd.le]
    have h₁ := hb (g := V z.1 - V p) ((hr z.1).sub (hr p)) (((ho z.1).compact hK).sub ((ho p).compact hK))
      h₀ ht i z.2
    rw [smooth_sub (hr z.1) (hr p),iteratedFDeriv_sub_apply
      ((H z.1).contDiffAt.of_le (by simp)) ((H p).contDiffAt.of_le (by simp))] at h₁
    rw [dist_zero_right]
    refine lt_of_le_of_lt h₁ (show A * δ < ε from ?_)
    rw [show A * δ = A * ε / (A+1) by rw [mul_div_assoc]]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have fixed : ContinuousAt (fun z : P × R n => iteratedFDeriv ℝ j
      (smooth t i (V p)) z.2) (p,x) :=
    ((H p).contDiffAt.continuousAt_iteratedFDeriv (by simp)).comp continuousAt_snd
  have Hf := small.add fixed.tendsto
  simp only [sub_add_cancel,zero_add] at Hf
  exact Hf

end Gromov.Lifting
end
