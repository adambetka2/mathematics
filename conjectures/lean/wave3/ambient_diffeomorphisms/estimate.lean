module
public import wave3.ambient_diffeomorphisms.patch
@[expose] public section
noncomputable section
namespace Wave3.Ambient
open Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold NNReal
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable {X Y : M → R q}

lemma first_jet {f g : R n → R q} {x : R n} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) {ε : ℝ} (h : ‖jet 1 f x - jet 1 g x‖ < ε) :
    ‖(g-f) x‖ ≤ ε ∧ ‖fderiv ℝ (g-f) x‖ ≤ ε := by
  rw [norm_sub_rev] at h
  have b (j : Fin 2) : ‖iteratedFDeriv ℝ j.val (g-f) x‖ ≤ ε := by
    rw [iteratedFDeriv_sub_apply (hg.of_le (by simp)) (hf.of_le (by simp))]
    exact (norm_le_pi_norm (jet 1 g x - jet 1 f x) j).trans h.le
  exact ⟨by simpa only [Fin.val_zero,norm_iteratedFDeriv_zero] using b 0,
    by simpa only [Fin.val_one,norm_iteratedFDeriv_one] using b 1⟩

def part (P : Patch n X) (φ : R q → ℝ) (Y : M → R q) :=
  fun y => φ y • (localMap Y P.c - localMap X P.c) (P.r y)

lemma estimate (P : Patch n X) {φ : R q → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ P.V) (hx : SmoothMap n X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Set M) (ε : ℝ), IsCompact K ∧ K ⊆ P.c.val.source ∧ 0 < ε ∧
      ∀ Y : M → R q, SmoothMap n Y →
        (∀ x ∈ K, ‖jet 1 (localMap X P.c) (P.c.val x) -
          jet 1 (localMap Y P.c) (P.c.val x)‖ < ε) →
        ContDiff ℝ ∞ (part P φ Y) ∧ HasCompactSupport (part P φ Y) ∧
          ∀ y, ‖fderiv ℝ (part P φ Y) y‖ ≤ δ := by
  have hK := P.bounded.of_isClosed_subset (isClosed_tsupport φ) (hs.trans subset_closure)
  let B := fun y => ‖φ y‖ * ‖fderiv ℝ P.r y‖ + ‖fderiv ℝ φ y‖
  have hc : ContinuousOn B (tsupport φ) := by
    intro y hy
    exact ((hφ.continuous.continuousAt.norm.mul
      ((P.smooth y (hs hy)).fderiv_right (m := 1) (by simp)).continuousAt.norm).add
      (hφ.contDiffAt.fderiv_right (m := 1) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  let ε := δ / (|C|+1)
  have he : 0 < ε := by unfold ε; positivity
  have ht := hs.trans (show P.V ⊆ P.r ⁻¹' P.c.val.target from P.inside)
  have hk := hK.image_of_continuousOn (f := P.r)
    (fun y hy => (P.smooth y (hs hy)).continuousAt.continuousWithinAt)
  have hi : P.r '' tsupport φ ⊆ P.c.val.target := image_subset_iff.mpr ht
  refine ⟨P.c.val.symm '' (P.r '' tsupport φ),ε,
    hk.image_of_continuousOn (P.c.val.symm.continuousOn.mono hi),
    image_subset_iff.mpr (fun _ hy => P.c.val.map_target (hi hy)),he,?_⟩
  intro Y hy hd
  let g := localMap Y P.c - localMap X P.c
  have local_smooth (y) (h : y ∈ tsupport φ) : ContDiffAt ℝ ∞ g (P.r y) :=
    ((hy P.c).sub (hx P.c)).contDiffAt (P.c.val.open_target.mem_nhds (ht h))
  have outside (y) (h : y ∉ tsupport φ) : part P φ Y =ᶠ[𝓝 y] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [part,hz]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun y => ?_),?_,fun y => ?_⟩
  · by_cases h : y ∈ tsupport φ
    · exact hφ.contDiffAt.smul ((local_smooth y h).comp y (P.smooth y (hs h)))
    · exact contDiffAt_const.congr_of_eventuallyEq (outside y h)
  · apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact fun y => not_imp_not.mp fun h => notMem_tsupport_iff_eventuallyEq.mpr (outside y h)
  by_cases h : y ∈ tsupport φ
  · have H := hd (P.c.val.symm (P.r y)) (mem_image_of_mem _ (mem_image_of_mem _ h))
    rw [P.c.val.right_inv (ht h)] at H
    have hh := P.c.val.open_target.mem_nhds (ht h)
    obtain ⟨ha,hb⟩ := first_jet ((hx P.c).contDiffAt hh) ((hy P.c).contDiffAt hh) H
    have hg := (local_smooth y h).differentiableAt (by simp)
    have hr := (P.smooth y (hs h)).differentiableAt (by simp)
    change ‖fderiv ℝ (φ • (g ∘ P.r)) y‖ ≤ δ
    rw [((hφ.differentiable (by simp) y).hasFDerivAt.smul
      (hg.hasFDerivAt.comp y hr.hasFDerivAt)).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    have hB : B y ≤ |C|+1 := by linarith [(le_abs_self (B y)).trans (hC y h),le_abs_self C]
    calc
      _ ≤ ‖φ y‖ * (ε * ‖fderiv ℝ P.r y‖) + ‖fderiv ℝ φ y‖ * ε :=
        add_le_add (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      _ = ε * B y := by unfold B; ring
      _ ≤ ε * (|C|+1) := mul_le_mul_of_nonneg_left hB he.le
      _ = δ := div_mul_cancel₀ _ (by positivity)
  · rw [(outside y h).fderiv_eq]
    simpa using hδ.le
end Wave3.Ambient
