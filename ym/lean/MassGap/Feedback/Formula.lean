module

public import MassGap.Feedback.Edge

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real YMMassGap.Bending
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

variable (S : Spectrum) {t : ℝ}

def readings (F : ℝ → ℝ → ℝ) (t : ℝ) := (fun h => F t h/h) '' Set.Ioi (0:ℝ)

theorem peak {F : ℝ → ℝ → ℝ} (ht : S.cut < t)
    (hu : ∀ h > 0, F t h ≤ trial S t h)
    (hs : Tendsto (fun h => F t h/h) (𝓝[>] (0:ℝ)) (𝓝 (S.M t))) :
    IsLUB (readings F t) (S.M t) := by
  constructor
  · rintro _ ⟨h,hh,rfl⟩
    exact (div_le_iff₀ hh).mpr ((hu h hh).trans (by rw [mul_comm]; exact trial_upper S ht hh))
  · intro y hy
    apply le_of_tendsto hs
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hy ⟨h,hh,rfl⟩

theorem formula {F : ℝ → ℝ → ℝ}
    (hu : ∀ t, S.cut < t → ∀ h > 0, F t h ≤ trial S t h)
    (hs : ∀ t, S.cut < t → Tendsto (fun h => F t h/h) (𝓝[>] (0:ℝ)) (𝓝 (S.M t))) :
    IsGLB ((fun t => sSup (readings F t)) '' Set.Ioi S.cut) S.edge := by
  have he (t : ℝ) (ht : S.cut < t) : sSup (readings F t) = S.M t :=
    (peak S ht (hu t ht) (hs t ht)).sSup_eq
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact (S.le_mean ht).trans (he t ht).ge
  · intro y hy
    apply ge_of_tendsto S.mean_limit
    filter_upwards [eventually_gt_atTop S.cut] with t ht
    exact (show y ≤ sSup (readings F t) from hy ⟨t,ht,rfl⟩).trans (he t ht).le

theorem adaptive_sector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Submodule ℝ H} [K.HasOrthogonalProjection] {m δ : ℝ}
    (hp : Descent.Completion.HasPackets V m S.edge)
    (test : ∃ᶠ t in atTop, ∃ h > 0, ∃ B : Slice H K (corr S h t) (corr S (2*h) t),
      δ*h ≤ flexibility K B.mid) :
    δ ≤ S.edge ∧ δ/2 ≤ m := by
  have he : δ ≤ S.edge := by
    refine adaptive S (test.mono ?_)
    rintro t ⟨h,hh,B,hb⟩
    exact ⟨h,hh,hb.trans (residual_trial S B)⟩
  exact ⟨he,by linarith only [he,Descent.Completion.threshold hp]⟩

theorem exchange_formula {F J α R : ℝ → ℝ → ℝ}
    (hu : ∀ t, S.cut < t → ∀ h > 0, J t h ≤ 4*F t h ∧ F t h ≤ trial S t h)
    (ha : ∀ t, S.cut < t → Tendsto (α t) (𝓝[>] 0) (𝓝 1))
    (hr : ∀ t, S.cut < t → Tendsto (fun h => R t h/h) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hl : ∀ t, S.cut < t → ∀ᶠ h in 𝓝[>] (0:ℝ), 4*α t h*trial S t h ≤ J t h+R t h) :
    IsGLB ((fun t => sSup (readings F t)) '' Set.Ioi S.cut) S.edge ∧
    IsGLB ((fun t => sSup (readings (fun t h => J t h/4) t)) '' Set.Ioi S.cut) S.edge := by
  have both (t : ℝ) (ht : S.cut < t) :
      Tendsto (fun h => J t h/(4*h)) (𝓝[>] (0:ℝ)) (𝓝 (S.M t)) ∧
      Tendsto (fun h => F t h/h) (𝓝[>] (0:ℝ)) (𝓝 (S.M t)) := by
    refine saturation (tilted_cost S ht) (ha t ht) (hr t ht) ?_
    have he : tilted S t 0 = 1 := by rw [tilted,add_zero,div_self (S.pos ht).ne']
    filter_upwards [self_mem_nhdsWithin,hl t ht] with h hh hc
    rw [he,mul_one]
    exact ⟨hc,hu t ht h hh⟩
  refine ⟨formula S (fun t ht h hh => (hu t ht h hh).2) (fun t ht => (both t ht).2),
    formula S ?_ ?_⟩
  · intro t ht h hh
    obtain ⟨h₁,h₂⟩ := hu t ht h hh
    linarith only [h₁,h₂]
  · intro t ht
    exact (both t ht).1.congr' (Eventually.of_forall fun h => by ring)

end YMMassGap.Feedback
