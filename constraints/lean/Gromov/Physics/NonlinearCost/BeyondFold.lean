module

public import Gromov.Physics.NonlinearCost.SecondVariation
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.NonlinearCost

open Finset MeasureTheory Set Filter
open Metric hiding ball
open Gromov.Physics Einstein Einstein.FlatCorrection Einstein.Augmented ScalarCurvature
open scoped ContDiff RealInnerProductSpace Topology Matrix
open Shrinking WeakConstraint Obstruction Sensors Frames
open Gromov.Physics.Dilation Sobolev Projected CostLaw Einstein.SharpCost

def quadErr {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : V → W) (a₀ a z : V) : W :=
  Dilation.residual F a z - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) a₀ z z

theorem taylor_quad_lip {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} {F : V → W} {a₀ : V}
    (hU : IsOpen U) (ha₀ : a₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 1 ≤ M ∧ closedBall a₀ (2 * ρ) ⊆ U ∧
      ∀ a ∈ closedBall a₀ ρ, ∀ z w : V, ‖z‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖quadErr F a₀ a z - quadErr F a₀ a w‖ ≤
          M * (‖a - a₀‖ * max ‖z‖ ‖w‖ + (max ‖z‖ ‖w‖) ^ 2) * ‖z - w‖ := by
  have hF0 : ContDiffAt ℝ ∞ F a₀ := hF.contDiffAt (hU.mem_nhds ha₀)
  have hD2_0 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ F)) a₀ :=
    (((hF0.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).of_le (by simp))
  obtain ⟨K_lip, t_lip, ht_nhds, hLip⟩ := hD2_0.exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hsub1⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds ha₀) ht_nhds)
  let ρ : ℝ := r₁ / 3
  have hρ : 0 < ρ := by positivity
  have hcb_both : closedBall a₀ (2 * ρ) ⊆ U ∩ t_lip :=
    (closedBall_subset_ball (by unfold ρ; linarith)).trans hsub1
  have hcb_sub : closedBall a₀ (2 * ρ) ⊆ U := hcb_both.trans Set.inter_subset_left
  have hcb_lip : closedBall a₀ (2 * ρ) ⊆ t_lip := hcb_both.trans Set.inter_subset_right
  have hd0 {x : V} (hx : x ∈ closedBall a₀ (2 * ρ)) : ContDiffAt ℝ ∞ F x :=
    hF.contDiffAt (hU.mem_nhds (hcb_sub hx))
  have hd1 {x : V} (hx : x ∈ closedBall a₀ (2 * ρ)) : ContDiffAt ℝ ∞ (fderiv ℝ F) x :=
    (hd0 hx).fderiv_right (m := ∞) (by simp)
  let M : ℝ := max (K_lip : ℝ) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hsymm : IsSymmSndFDerivAt ℝ F a₀ :=
    (hd0 (mem_closedBall_self (by positivity))).isSymmSndFDerivAt (by simp)
  refine ⟨ρ, M, hρ, hM1, hcb_sub, fun a ha z w hz hw => ?_⟩
  let d : ℝ := max ‖z‖ ‖w‖
  have hd_le : d ≤ ρ := max_le hz hw
  have hd_nn : 0 ≤ d := le_trans (norm_nonneg z) (le_max_left _ _)
  have ha_norm : ‖a - a₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using ha
  have hball_in : ∀ y ∈ closedBall (0 : V) d, a + y ∈ closedBall a₀ (2 * ρ) := fun y hy => by
    have hy' : ‖y‖ ≤ d := by simpa [mem_closedBall, dist_zero_right] using hy
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖a + y - a₀‖ ≤ ‖a - a₀‖ + ‖y‖ := by
      have : a + y - a₀ = (a - a₀) + y := by abel
      rw [this]; exact norm_add_le _ _
    linarith

  have hD2_lip {x y : V} (hx : x ∈ closedBall a₀ (2 * ρ)) (hy : y ∈ closedBall a₀ (2 * ρ)) :
      ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) y‖ ≤ M * ‖x - y‖ := by
    have h1 := hLip.norm_sub_le (hcb_lip hx) (hcb_lip hy)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left (K_lip : ℝ) 1) (norm_nonneg _))

  have hD1_quad {y : V} (hy : y ∈ closedBall (0 : V) d) :
      ‖fderiv ℝ F (a + y) - fderiv ℝ F a - fderiv ℝ (fderiv ℝ F) a y‖ ≤ M * d ^ 2 := by
    have hy' : ‖y‖ ≤ d := by simpa [mem_closedBall, dist_zero_right] using hy
    have hsub_ball : closedBall a d ⊆ closedBall a₀ (2 * ρ) := fun ξ hξ => by
      have hξ' : ‖ξ - a‖ ≤ d := by simpa [mem_closedBall, dist_eq_norm] using hξ
      rw [mem_closedBall, dist_eq_norm]
      have : ξ - a₀ = (ξ - a) + (a - a₀) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have hfd_bd (ξ : V) (hξ : ξ ∈ closedBall a d) :
        ‖fderiv ℝ (fderiv ℝ F) ξ - fderiv ℝ (fderiv ℝ F) a‖ ≤ M * d := by
      have h1 := hD2_lip (hsub_ball hξ) (hsub_ball (mem_closedBall_self hd_nn))
      have h2 : ‖ξ - a‖ ≤ d := by simpa [mem_closedBall, dist_eq_norm] using hξ
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have hay : a + y ∈ closedBall a d := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hy'
    have H := (convex_closedBall a d).norm_image_sub_le_of_norm_fderiv_le'
      (fun ξ hξ => (hd1 (hsub_ball hξ)).differentiableAt (by simp))
      hfd_bd (mem_closedBall_self hd_nn) hay
    rw [add_sub_cancel_left] at H
    calc ‖fderiv ℝ F (a + y) - fderiv ℝ F a - fderiv ℝ (fderiv ℝ F) a y‖
        ≤ M * d * ‖y‖ := H
      _ ≤ M * d * d := mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = M * d ^ 2 := by ring

  have hquad_deriv (y : V) (hy : y ∈ closedBall (0 : V) d) :
      HasFDerivAt (fun x : V => quadErr F a₀ a x)
        (fderiv ℝ F (a + y) - fderiv ℝ F a - fderiv ℝ (fderiv ℝ F) a₀ y) y := by
    have h1 : HasFDerivAt (fun x : V => F (a + x)) (fderiv ℝ F (a + y)) y := by
      have hc := ((hd0 (hball_in y hy)).differentiableAt (by simp)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_add a)
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    have h2 : HasFDerivAt (fun x : V => Dilation.residual F a x)
        (fderiv ℝ F (a + y) - fderiv ℝ F a) y :=
      (h1.sub_const (F a)).sub (fderiv ℝ F a).hasFDerivAt
    let B : V →L[ℝ] V →L[ℝ] W := fderiv ℝ (fderiv ℝ F) a₀
    have h3 : HasFDerivAt (fun x : V => (1 / 2 : ℝ) • B x x) (B y) y := by
      have hbil := B.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)
      have hlin : (1 / 2 : ℝ) •
          (B.precompR V y (ContinuousLinearMap.id ℝ V) +
            B.precompL V (ContinuousLinearMap.id ℝ V) y) = B y := by
        ext u
        change (1 / 2 : ℝ) • (B y u + B u y) = B y u
        have hs : B u y = B y u := hsymm u y
        rw [hs, ← two_smul ℝ (B y u), smul_smul]
        norm_num
      rw [← hlin]
      exact hbil.const_smul (1 / 2 : ℝ)
    exact h2.sub h3
  have hderiv_bd (y : V) (hy : y ∈ closedBall (0 : V) d) :
      ‖fderiv ℝ (fun x : V => quadErr F a₀ a x) y‖ ≤ M * (‖a - a₀‖ * d + d ^ 2) := by
    rw [(hquad_deriv y hy).fderiv]
    have hsplit : fderiv ℝ F (a + y) - fderiv ℝ F a - fderiv ℝ (fderiv ℝ F) a₀ y =
        (fderiv ℝ F (a + y) - fderiv ℝ F a - fderiv ℝ (fderiv ℝ F) a y) +
          (fderiv ℝ (fderiv ℝ F) a - fderiv ℝ (fderiv ℝ F) a₀) y := by
      ext u; simp
    rw [hsplit]
    have hterm2 : ‖(fderiv ℝ (fderiv ℝ F) a - fderiv ℝ (fderiv ℝ F) a₀) y‖ ≤ M * ‖a - a₀‖ * d := by
      have ha_in : a ∈ closedBall a₀ (2 * ρ) :=
        closedBall_subset_closedBall (by linarith) ha
      have hlip := hD2_lip ha_in (mem_closedBall_self (by positivity))
      have hy' : ‖y‖ ≤ d := by simpa [mem_closedBall, dist_zero_right] using hy
      calc ‖(fderiv ℝ (fderiv ℝ F) a - fderiv ℝ (fderiv ℝ F) a₀) y‖
          ≤ ‖fderiv ℝ (fderiv ℝ F) a - fderiv ℝ (fderiv ℝ F) a₀‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ y
        _ ≤ (M * ‖a - a₀‖) * d :=
            mul_le_mul hlip hy' (norm_nonneg y) (by positivity)
        _ = M * ‖a - a₀‖ * d := by ring
    calc ‖(fderiv ℝ F (a + y) - fderiv ℝ F a - fderiv ℝ (fderiv ℝ F) a y) +
            (fderiv ℝ (fderiv ℝ F) a - fderiv ℝ (fderiv ℝ F) a₀) y‖
        ≤ ‖fderiv ℝ F (a + y) - fderiv ℝ F a - fderiv ℝ (fderiv ℝ F) a y‖ +
            ‖(fderiv ℝ (fderiv ℝ F) a - fderiv ℝ (fderiv ℝ F) a₀) y‖ := norm_add_le _ _
      _ ≤ M * d ^ 2 + M * ‖a - a₀‖ * d := add_le_add (hD1_quad hy) hterm2
      _ = M * (‖a - a₀‖ * d + d ^ 2) := by ring

  have hz_mem : z ∈ closedBall (0 : V) d := by
    rw [mem_closedBall, dist_zero_right]; exact le_max_left ‖z‖ ‖w‖
  have hw_mem : w ∈ closedBall (0 : V) d := by
    rw [mem_closedBall, dist_zero_right]; exact le_max_right ‖z‖ ‖w‖
  have hMVT := (convex_closedBall (0 : V) d).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hquad_deriv y hy).differentiableAt)
    hderiv_bd hw_mem hz_mem
  simpa [dist_eq_norm] using hMVT

lemma stretch_baseFlat (u : ℝ) : stretch u 2 baseFlat = baseFlat := by
  have h0 : (0 : Vec 3) ∈ ball := by simp [Shrinking.ball, closedBallE, euclNorm, euclNormSq]
  have hu := base_shift 0 u (r := 0) (by norm_num) h0
  have h1 := base_shift 0 1 (r := 0) (by norm_num) h0
  rw [base_zero_eq_baseFlat] at hu h1
  have hs1 : stretch (1 : ℝ) 2 baseFlat = baseFlat := by
    funext i; apply ContinuousMultilinearMap.ext; intro v
    rw [stretch_apply]
    have hsnd : (baseFlat i v).2 = 0 := by
      have h2 := congrArg (fun z : Gromov.Targets.Tower 3 2 (SMat 3) => z i v)
        (sndJet_jet 2 (flatMetric_isMetric.atPt 0).contDiffAt (second_smooth 0 (r := 0) (by norm_num) h0))
      have hz : second 0 0 = 0 := by funext y a b; simp [second]
      change ((sndJet 2 baseFlat) i v) = 0
      rw [baseFlat, base, h2, hz]
      simp [Gromov.Targets.jet, iteratedFDeriv_zero]
    split
    · simp
    · apply Prod.ext <;> simp [hsnd]
  rw [hs1, mul_zero] at h1
  rw [mul_zero] at hu
  exact hu.trans h1.symm

lemma sndFDeriv_stretch (u : ℝ) (z w : Data 3) :
    fderiv ℝ (fderiv ℝ Φ) baseFlat (stretch u 2 z) (stretch u 2 w) =
      u ^ 2 • fderiv ℝ (fderiv ℝ Φ) baseFlat z w := by
  have hΦ : ContDiffAt ℝ ∞ Φ baseFlat :=
    (einsteinOp 3).smooth.contDiffAt ((einsteinOp 3).isOpen.mem_nhds baseFlat_mem_dom)
  have hopen : ∀ᶠ a in 𝓝 baseFlat, a ∈ domain3 :=
    (einsteinOp 3).isOpen.mem_nhds baseFlat_mem_dom
  have hev : (fun a : Data 3 => fderiv ℝ Φ (stretch u 2 a) (stretch u 2 w)) =ᶠ[𝓝 baseFlat]
      fun a : Data 3 => u ^ 2 • fderiv ℝ Φ a w := by
    filter_upwards [hopen] with a ha
    exact Dilation.linear u ha w
  have hd_lhs : HasFDerivAt (fun a : Data 3 => fderiv ℝ Φ (stretch u 2 a) (stretch u 2 w))
      ((ContinuousLinearMap.apply ℝ (ℝ × Vec 3) (stretch u 2 w)).comp
        ((fderiv ℝ (fderiv ℝ Φ) baseFlat).comp (stretch u 2))) baseFlat := by
    have hd1 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) baseFlat) (stretch u 2 baseFlat) := by
      rw [stretch_baseFlat]
      exact ((hΦ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ (ℝ × Vec 3) (stretch u 2 w)).hasFDerivAt.comp baseFlat
      (hd1.comp baseFlat (stretch u 2).hasFDerivAt)
  have hd_rhs : HasFDerivAt (fun a : Data 3 => u ^ 2 • fderiv ℝ Φ a w)
      (u ^ 2 • ((ContinuousLinearMap.apply ℝ (ℝ × Vec 3) w).comp (fderiv ℝ (fderiv ℝ Φ) baseFlat)))
      baseFlat :=
    ((ContinuousLinearMap.apply ℝ (ℝ × Vec 3) w).hasFDerivAt.comp baseFlat
      ((hΦ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).const_smul (u ^ 2)
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  exact DFunLike.congr_fun huniq z

lemma scale_quadErr (u : ℝ) {a z : Data 3} (ha : a ∈ domain3) (hz : a + z ∈ domain3) :
    quadErr Φ baseFlat (stretch u 2 a) (stretch u 2 z) = u ^ 2 • quadErr Φ baseFlat a z := by
  unfold quadErr
  rw [Dilation.scale_residual u ha hz, sndFDeriv_stretch u z z, smul_sub, smul_comm]

theorem stretch_base_sub_baseFlat :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ t r u : ℝ, |t| ≤ 1 → |r| ≤ 1 / 2 → u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ x ∈ ball, ‖stretch u 2 (base t r x) - baseFlat‖ ≤ C_b * |r| := by
  let P (w : Box) : Scaling.Q := ((w.1, w.2.1), w.2.2)
  have hc : ContinuousOn (fun w : Box => Transition.jets 2 (P w)) Shrinking.patch := by
    intro w hw
    have hh : Transition.point (P w) ∈ vacPatch3 :=
      in_chart (r := w.2.1) (abs_le.mpr hw.2.1) hw.2.2
    exact (Transition.jets_smooth 2 hh).continuousAt.comp_continuousWithinAt
      (show ContinuousAt P w by unfold P; fun_prop).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := Shrinking.patch_compact.exists_bound_of_continuousOn hc
  let C_b : ℝ := max M₀ 0 + 1
  refine ⟨C_b, by positivity, fun t r u ht hr hu x hx => ?_⟩
  rw [base_shift t u hr hx]
  have hw_mem : (t, r, x) ∈ Shrinking.patch := ⟨abs_le.mp ht, abs_le.mp hr, hx⟩
  have hJ_bd : ‖Transition.jets 2 (P (t, r, x))‖ ≤ max M₀ 0 :=
    (hM₀ (t, r, x) hw_mem).trans (le_max_left _ _)

  have hbase_eq : baseFlat = stretch 0 2 (Transition.jets 2 (P (t, r, x))) := by
    have h0 := base_shift t 0 hr hx
    rw [zero_mul] at h0
    have hs0 : stretch 0 2 (base t r x) = baseFlat := by
      conv_rhs => rw [← stretch_baseFlat 0, ← base_zero_eq_baseFlat 0 x]
      funext i; apply ContinuousMultilinearMap.ext; intro v
      rw [stretch_apply, stretch_apply]
      have hfst : (base t r x i v).1 = (base 0 0 x i v).1 := by
        have h1 := congrArg (fun z : Gromov.Targets.Tower 3 2 (SMat 3) => z i v)
          (fstJet_jet 2 (flatMetric_isMetric.atPt x).contDiffAt (second_smooth t hr hx))
        have h2 := congrArg (fun z : Gromov.Targets.Tower 3 2 (SMat 3) => z i v)
          (fstJet_jet 2 (flatMetric_isMetric.atPt x).contDiffAt (second_smooth 0 (r := 0) (by norm_num) hx))
        exact h1.trans h2.symm
      split <;> simp [hfst]
    exact hs0.symm.trans h0
  rw [hbase_eq]
  have hur : |u * r| ≤ |r| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg r) hu.2
  have hur1 : |u * r| ≤ 1 := hur.trans (hr.trans (by norm_num))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  change ‖stretch (u * r) 2 (Transition.jets 2 (P (t, r, x))) i v -
      stretch 0 2 (Transition.jets 2 (P (t, r, x))) i v‖ ≤ C_b * |r| * ∏ j, ‖v j‖
  have hJi : ‖Transition.jets 2 (P (t, r, x)) i v‖ ≤ max M₀ 0 * ∏ j, ‖v j‖ :=
    (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ i).trans hJ_bd) (by positivity))
  have h0_le : 0 ≤ C_b * |r| * ∏ j, ‖v j‖ := by positivity
  have hflat_d (hk : i.val ≠ 0) : (Transition.jets 2 (P (t, r, x)) i v).1 = 0 := by
    have hm := congrArg (fun z : Gromov.Targets.Tower 3 2 (SMat 3) => z i v)
      (fstJet_jet 2 (vacMetric3_isMetric.atPt (r • x)).contDiffAt
        (vacK3_contDiffAt_patch t (in_chart hr hx)))
    change ((fstJet 2) (Gromov.Targets.jet 2 (fun y => (vacMetric3 y, vacK3 t y)) (r • x)) i) v = 0
    rw [hm]
    change iteratedFDeriv ℝ i.val (fun _ : Vec 3 => matOne 3) (r • x) v = 0
    rw [iteratedFDeriv_const_of_ne hk]; rfl
  rw [stretch_apply, stretch_apply, Prod.norm_def]
  fin_cases i
  ·
    simp only [Fin.zero_eta, Fin.val_zero, pow_zero, one_smul, zero_add, pow_one, zero_smul,
      Nat.zero_lt_two, ↓reduceIte, Prod.mk_sub_mk, sub_self, sub_zero, norm_zero]
    refine max_le h0_le ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |u * r| * ‖(Transition.jets 2 (P (t, r, x)) 0 v).2‖
        ≤ |r| * ‖Transition.jets 2 (P (t, r, x)) 0 v‖ :=
          mul_le_mul hur (norm_snd_le _) (norm_nonneg _) (abs_nonneg r)
      _ ≤ |r| * (max M₀ 0 * ∏ j, ‖v j‖) := mul_le_mul_of_nonneg_left hJi (abs_nonneg r)
      _ ≤ C_b * |r| * ∏ j, ‖v j‖ := by
          have : max M₀ 0 ≤ C_b := le_add_of_nonneg_right zero_le_one
          calc |r| * (max M₀ 0 * ∏ j, ‖v j‖) = max M₀ 0 * |r| * ∏ j, ‖v j‖ := by ring
            _ ≤ C_b * |r| * ∏ j, ‖v j‖ := by gcongr
  ·
    have hfd1 : (Transition.jets 2 (P (t, r, x)) ⟨1, by decide⟩ v).1 = 0 := hflat_d (by decide)
    simp only [hfd1, smul_zero, sub_self, norm_zero, show (1 : ℕ) < 2 by decide, ↓reduceIte,
      zero_pow (by decide : 1 + 1 ≠ 0), zero_smul, Prod.mk_sub_mk, sub_zero]
    refine max_le h0_le ?_
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hsq : |u * r| ^ 2 ≤ |r| := by
      calc |u * r| ^ 2 = |u * r| * |u * r| := sq _
        _ ≤ 1 * |r| := mul_le_mul hur1 hur (abs_nonneg _) zero_le_one
        _ = |r| := one_mul _
    calc |u * r| ^ 2 * ‖(Transition.jets 2 (P (t, r, x)) ⟨1, by decide⟩ v).2‖
        ≤ |r| * ‖Transition.jets 2 (P (t, r, x)) ⟨1, by decide⟩ v‖ :=
          mul_le_mul hsq (norm_snd_le _) (norm_nonneg _) (abs_nonneg r)
      _ ≤ |r| * (max M₀ 0 * ∏ j, ‖v j‖) := mul_le_mul_of_nonneg_left hJi (abs_nonneg r)
      _ ≤ C_b * |r| * ∏ j, ‖v j‖ := by
          have : max M₀ 0 ≤ C_b := le_add_of_nonneg_right zero_le_one
          calc |r| * (max M₀ 0 * ∏ j, ‖v j‖) = max M₀ 0 * |r| * ∏ j, ‖v j‖ := by ring
            _ ≤ C_b * |r| * ∏ j, ‖v j‖ := by gcongr
  ·
    have hfd2 : (Transition.jets 2 (P (t, r, x)) ⟨2, by decide⟩ v).1 = 0 := hflat_d (by decide)
    simp only [hfd2, smul_zero, lt_self_iff_false, ↓reduceIte, sub_self, Prod.fst_zero,
      Prod.snd_zero, norm_zero]
    exact max_le h0_le h0_le

theorem quadErr_pointwise :
    ∃ r₀ δ₀ K₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧ 0 < K₀ ∧
      ∀ t r u : ℝ, |t| ≤ 1 → |r| ≤ r₀ → u ∈ Set.Icc (0 : ℝ) 1 → ∀ x ∈ ball,
        ∀ z w : Data 3, ‖stretch u 2 z‖ ≤ δ₀ → ‖stretch u 2 w‖ ≤ δ₀ →
          base t r x + z ∈ domain3 ∧
          u ^ 2 * ‖quadErr Φ baseFlat (base t r x) z - quadErr Φ baseFlat (base t r x) w‖ ≤
            K₀ * (|r| * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ +
              (max ‖stretch u 2 z‖ ‖stretch u 2 w‖) ^ 2) * ‖stretch u 2 (z - w)‖ := by
  let : ProperSpace (Data 3) := FiniteDimensional.proper ℝ _
  obtain ⟨ρ, M, hρ, hM1, hsub, hlip⟩ :=
    taylor_quad_lip (einsteinOp 3).isOpen baseFlat_mem_dom (einsteinOp 3).smooth
  obtain ⟨C_b, hCb, hbase⟩ := stretch_base_sub_baseFlat
  let r₀ : ℝ := min (1 / 2) (ρ / C_b)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  let K₀ : ℝ := M * max C_b 1
  refine ⟨r₀, ρ, K₀, hr₀_pos, hr₀_half, hρ, by positivity, fun t r u ht hr hu x hx z w hz hw => ?_⟩
  have hr_half : |r| ≤ 1 / 2 := hr.trans hr₀_half
  have hdist : ‖stretch u 2 (base t r x) - baseFlat‖ ≤ C_b * |r| := hbase t r u ht hr_half hu x hx
  have ha_mem : stretch u 2 (base t r x) ∈ closedBall baseFlat ρ := by
    rw [mem_closedBall, dist_eq_norm]
    exact hdist.trans ((mul_le_mul_of_nonneg_left (hr.trans (min_le_right _ _)) hCb.le).trans_eq
      (mul_div_cancel₀ ρ hCb.ne'))
  have hdom {v : Data 3} (hv : ‖stretch u 2 v‖ ≤ ρ) : base t r x + v ∈ domain3 := by
    apply (stretch_dom u _).mp
    rw [map_add]
    refine hsub ?_
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖stretch u 2 (base t r x) + stretch u 2 v - baseFlat‖ ≤
        ‖stretch u 2 (base t r x) - baseFlat‖ + ‖stretch u 2 v‖ := by
      have : stretch u 2 (base t r x) + stretch u 2 v - baseFlat =
          (stretch u 2 (base t r x) - baseFlat) + stretch u 2 v := by abel
      rw [this]; exact norm_add_le _ _
    have h1 : ‖stretch u 2 (base t r x) - baseFlat‖ ≤ ρ := by
      simpa [mem_closedBall, dist_eq_norm] using ha_mem
    linarith
  refine ⟨hdom hz, ?_⟩
  have h1 := hlip (stretch u 2 (base t r x)) ha_mem (stretch u 2 z) (stretch u 2 w) hz hw
  rw [scale_quadErr u (base_dom t hr_half hx) (hdom hz),
      scale_quadErr u (base_dom t hr_half hx) (hdom hw),
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u), ← map_sub] at h1
  refine h1.trans ?_
  have hMpos : 0 ≤ M := by linarith
  have hmax_nn : 0 ≤ max ‖stretch u 2 z‖ ‖stretch u 2 w‖ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hstep : ‖stretch u 2 (base t r x) - baseFlat‖ * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ +
      (max ‖stretch u 2 z‖ ‖stretch u 2 w‖) ^ 2 ≤
      max C_b 1 * (|r| * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ +
        (max ‖stretch u 2 z‖ ‖stretch u 2 w‖) ^ 2) := by
    have h1' : ‖stretch u 2 (base t r x) - baseFlat‖ ≤ max C_b 1 * |r| :=
      hdist.trans (mul_le_mul_of_nonneg_right (le_max_left C_b 1) (abs_nonneg r))
    have h2' : 1 ≤ max C_b 1 := le_max_right C_b 1
    nlinarith [mul_nonneg (abs_nonneg r) hmax_nn, sq_nonneg (max ‖stretch u 2 z‖ ‖stretch u 2 w‖)]
  calc M * (‖stretch u 2 (base t r x) - baseFlat‖ * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ +
        (max ‖stretch u 2 z‖ ‖stretch u 2 w‖) ^ 2) * ‖stretch u 2 (z - w)‖
      ≤ M * (max C_b 1 * (|r| * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ +
        (max ‖stretch u 2 z‖ ‖stretch u 2 w‖) ^ 2)) * ‖stretch u 2 (z - w)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hMpos) (norm_nonneg _)
    _ = K₀ * (|r| * max ‖stretch u 2 z‖ ‖stretch u 2 w‖ +
        (max ‖stretch u 2 z‖ ‖stretch u 2 w‖) ^ 2) * ‖stretch u 2 (z - w)‖ := by unfold K₀; ring

def flatBilinTest (v w : Tests) : Y :=
  Sobolev.sample (fun x => (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (perturb v x) (perturb w x))

def flatQuadTest (v : Tests) : Y := flatBilinTest v v

private lemma flatBilinTest_src_cont (v w : Tests) :
    ContinuousOn (fun x => (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x)) ball := by
  have hpv : Continuous (Dilation.perturb v) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Gromov.Targets.jet_smooth (smooth_pair v).contDiffAt 2).continuousAt
  have hpw : Continuous (Dilation.perturb w) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Gromov.Targets.jet_smooth (smooth_pair w).contDiffAt 2).continuousAt
  have hB : Continuous (fun p : Data 3 × Data 3 => (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat p.1 p.2) :=
    (continuous_const (y := (1 / 2 : ℝ))).smul ((fderiv ℝ (fderiv ℝ Φ) baseFlat).isBoundedBilinearMap.continuous)
  exact (hB.comp (hpv.prodMk hpw)).continuousOn

lemma perturb_add (v w : Tests) (x : Vec 3) :
    Dilation.perturb (v + w) x = Dilation.perturb v x + Dilation.perturb w x := by
  have he : pair (v + w) = pair v + pair w := by
    funext y
    change (Sym2Tensor.toSMatCLM (v.1.1 y + w.1.1 y), Sym2Tensor.toSMatCLM (v.2.1 y + w.2.1 y)) = _
    rw [map_add, map_add]; rfl
  unfold Dilation.perturb; rw [he]
  funext i
  exact iteratedFDeriv_add_apply ((smooth_pair v).contDiffAt.of_le (by simp))
    ((smooth_pair w).contDiffAt.of_le (by simp))

lemma perturb_smul (c : ℝ) (v : Tests) (x : Vec 3) :
    Dilation.perturb (c • v) x = c • Dilation.perturb v x := by
  have he : pair (c • v) = c • pair v := by
    funext y
    change (Sym2Tensor.toSMatCLM (c • v.1.1 y), Sym2Tensor.toSMatCLM (c • v.2.1 y)) = _
    rw [map_smul, map_smul]; rfl
  unfold Dilation.perturb; rw [he]
  funext i
  exact iteratedFDeriv_const_smul_apply ((smooth_pair v).contDiffAt.of_le (by simp))

lemma insert_add (v w : Tests) : Dilation.insert (v + w) = Dilation.insert v + Dilation.insert w := by
  simp [Dilation.insert, Shrinking.test]

lemma insert_smul (c : ℝ) (v : Tests) : Dilation.insert (c • v) = c • Dilation.insert v := by
  simp [Dilation.insert, Shrinking.test]

private lemma sample_ext {f g : Source} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (heq : ∀ x ∈ ball, f x = g x) : Sobolev.sample f = Sobolev.sample g := by
  obtain ⟨h1f, h2f⟩ := Sobolev.represents_sample hf
  obtain ⟨h1g, h2g⟩ := Sobolev.represents_sample hg
  apply Prod.ext
  · refine Lp.ext ?_
    filter_upwards [h1f, h1g, ae_restrict_mem unitBall_measurableSet] with x hx1 hx2 hx
    rw [hx1, hx2, heq x (unitBall_subset_closedBallE_one hx)]
  · refine Lp.ext ?_
    filter_upwards [h2f, h2g, ae_restrict_mem unitBall_measurableSet] with x hx1 hx2 hx
    rw [hx1, hx2, heq x (unitBall_subset_closedBallE_one hx)]

private lemma sample_add {f g : Source} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) :
    Sobolev.sample (fun x => f x + g x) = Sobolev.sample f + Sobolev.sample g := by
  obtain ⟨h1f, h2f⟩ := Sobolev.represents_sample hf
  obtain ⟨h1g, h2g⟩ := Sobolev.represents_sample hg
  obtain ⟨h1s, h2s⟩ := Sobolev.represents_sample (show ContinuousOn (fun x => f x + g x) ball from hf.add hg)
  apply Prod.ext
  · refine Lp.ext ?_
    filter_upwards [h1s, Lp.coeFn_add (Sobolev.sample f).1 (Sobolev.sample g).1, h1f, h1g]
      with x hs hadd hfx hgx
    rw [hs, Prod.fst_add, Prod.fst_add, hadd, Pi.add_apply, hfx, hgx]
  · refine Lp.ext ?_
    filter_upwards [h2s, Lp.coeFn_add (Sobolev.sample f).2 (Sobolev.sample g).2, h2f, h2g]
      with x hs hadd hfx hgx
    rw [hs, Prod.snd_add, Prod.snd_add, hadd, Pi.add_apply, hfx, hgx, map_add]

private lemma sample_sub {f g : Source} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) :
    Sobolev.sample (fun x => f x - g x) = Sobolev.sample f - Sobolev.sample g := by
  obtain ⟨h1f, h2f⟩ := Sobolev.represents_sample hf
  obtain ⟨h1g, h2g⟩ := Sobolev.represents_sample hg
  obtain ⟨h1s, h2s⟩ := Sobolev.represents_sample (show ContinuousOn (fun x => f x - g x) ball from hf.sub hg)
  apply Prod.ext
  · refine Lp.ext ?_
    filter_upwards [h1s, Lp.coeFn_sub (Sobolev.sample f).1 (Sobolev.sample g).1, h1f, h1g]
      with x hs hsub hfx hgx
    rw [hs, Prod.fst_sub, Prod.fst_sub, hsub, Pi.sub_apply, hfx, hgx]
  · refine Lp.ext ?_
    filter_upwards [h2s, Lp.coeFn_sub (Sobolev.sample f).2 (Sobolev.sample g).2, h2f, h2g]
      with x hs hsub hfx hgx
    rw [hs, Prod.snd_sub, Prod.snd_sub, hsub, Pi.sub_apply, hfx, hgx, map_sub]

private lemma sample_smul (c : ℝ) {f : Source} (hf : ContinuousOn f ball) :
    Sobolev.sample (fun x => c • f x) = c • Sobolev.sample f := by
  obtain ⟨h1f, h2f⟩ := Sobolev.represents_sample hf
  obtain ⟨h1s, h2s⟩ := Sobolev.represents_sample
    (show ContinuousOn (fun x => c • f x) ball from (continuousOn_const (c := c)).smul hf)
  apply Prod.ext
  · refine Lp.ext ?_
    filter_upwards [h1s, Lp.coeFn_smul c (Sobolev.sample f).1, h1f] with x hs hsm hfx
    rw [hs, Prod.smul_fst, Prod.smul_fst, hsm, Pi.smul_apply, hfx]
  · refine Lp.ext ?_
    filter_upwards [h2s, Lp.coeFn_smul c (Sobolev.sample f).2, h2f] with x hs hsm hfx
    rw [hs, Prod.smul_snd, Prod.smul_snd, hsm, Pi.smul_apply, hfx, map_smul]

private lemma sample_zero : Sobolev.sample (fun _ => (0 : ℝ × Vec 3)) = 0 := by
  obtain ⟨h1, h2⟩ := Sobolev.represents_sample (f := fun _ => (0 : ℝ × Vec 3)) continuousOn_const
  apply Prod.ext
  · exact Lp.ext (h1.trans (Lp.coeFn_zero ℝ 2 μB).symm)
  · have hz : (fun _ : Vec 3 => toE3 0) =ᵐ[μB] fun _ => (0 : EuclVec) :=
      Filter.Eventually.of_forall fun _ => map_zero toE3
    exact Lp.ext (h2.trans (hz.trans (Lp.coeFn_zero EuclVec 2 μB).symm))

lemma flatBilinTest_symm (v w : Tests) : flatBilinTest v w = flatBilinTest w v := by
  have hsymm : IsSymmSndFDerivAt ℝ Φ baseFlat :=
    ((einsteinOp 3).smooth.contDiffAt ((einsteinOp 3).isOpen.mem_nhds baseFlat_mem_dom)).isSymmSndFDerivAt
      (by simp)
  exact sample_ext (flatBilinTest_src_cont v w) (flatBilinTest_src_cont w v) fun x _ => by
    rw [hsymm]

lemma flatBilinTest_add_left (v₁ v₂ w : Tests) :
    flatBilinTest (v₁ + v₂) w = flatBilinTest v₁ w + flatBilinTest v₂ w := by
  unfold flatBilinTest
  rw [← sample_add (flatBilinTest_src_cont v₁ w) (flatBilinTest_src_cont v₂ w)]
  refine sample_ext (flatBilinTest_src_cont (v₁ + v₂) w)
    (show ContinuousOn _ ball from (flatBilinTest_src_cont v₁ w).add (flatBilinTest_src_cont v₂ w)) fun x _ => ?_
  rw [perturb_add, map_add]
  change (1 / 2 : ℝ) •
      (((fderiv ℝ (fderiv ℝ Φ) baseFlat) (Dilation.perturb v₁ x)) (Dilation.perturb w x) +
       ((fderiv ℝ (fderiv ℝ Φ) baseFlat) (Dilation.perturb v₂ x)) (Dilation.perturb w x)) = _
  rw [smul_add]

lemma flatBilinTest_smul_left (c : ℝ) (v w : Tests) :
    flatBilinTest (c • v) w = c • flatBilinTest v w := by
  unfold flatBilinTest
  rw [← sample_smul c (flatBilinTest_src_cont v w)]
  refine sample_ext (flatBilinTest_src_cont (c • v) w)
    (show ContinuousOn _ ball from (continuousOn_const (c := c)).smul (flatBilinTest_src_cont v w)) fun x _ => ?_
  rw [perturb_smul, map_smul]
  change (1 / 2 : ℝ) • (c • ((fderiv ℝ (fderiv ℝ Φ) baseFlat) (Dilation.perturb v x)) (Dilation.perturb w x)) = _
  rw [smul_comm]

theorem flatBilinTest_bound :
    ∃ C_Q : ℝ, 1 ≤ C_Q ∧ ∀ v w : Tests,
      ‖flatBilinTest v w‖ ≤ C_Q * ‖Dilation.insert v‖ * ‖Dilation.insert w‖ := by
  obtain ⟨B₂, hB₂_pos, hB₂⟩ := (fderiv ℝ (fderiv ℝ Φ) baseFlat).isBoundedBilinearMap.bound
  let M₂ : ℝ := (1 / 2 : ℝ) * B₂
  have hM₂ : 0 ≤ M₂ := by unfold M₂; positivity
  let C_Q : ℝ := max 1 (max ‖Sobolev.left‖ ‖Sobolev.right‖ * Sobolev.total * (M₂ * Sobolev.C ^ 2))
  refine ⟨C_Q, le_max_left _ _, fun v w => ?_⟩
  obtain ⟨W, hW, hu⟩ := Sobolev.triple v w
  have hpt (x : Vec 3) (hx : x ∈ ball) :
      ‖((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x)) - 0‖ ≤
        (M₂ * Sobolev.C ^ 2 * ‖Dilation.insert v‖ * ‖Dilation.insert w‖) * W x := by
    rw [sub_zero]
    obtain ⟨u, _, hp, hv', hw', _⟩ := hu x hx
    have hscal : u ^ 2 * ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x)‖ ≤
        M₂ * (Sobolev.C * ‖Dilation.insert v‖) * (Sobolev.C * ‖Dilation.insert w‖) := by
      have h1 : u ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x)) =
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (stretch u 2 (Dilation.perturb v x))
            (stretch u 2 (Dilation.perturb w x)) := by
        rw [sndFDeriv_stretch u, smul_comm]
      calc u ^ 2 * ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x)‖
          = ‖u ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x))‖ := by
            conv_rhs => rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
        _ = ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (stretch u 2 (Dilation.perturb v x))
              (stretch u 2 (Dilation.perturb w x))‖ := by rw [h1]
        _ ≤ M₂ * ‖stretch u 2 (Dilation.perturb v x)‖ * ‖stretch u 2 (Dilation.perturb w x)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hle := hB₂ (stretch u 2 (Dilation.perturb v x)) (stretch u 2 (Dilation.perturb w x))
            calc (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ Φ) baseFlat (stretch u 2 (Dilation.perturb v x))
                    (stretch u 2 (Dilation.perturb w x))‖
                ≤ (1 / 2 : ℝ) * (B₂ * ‖stretch u 2 (Dilation.perturb v x)‖ *
                    ‖stretch u 2 (Dilation.perturb w x)‖) :=
                  mul_le_mul_of_nonneg_left hle (by norm_num)
              _ = M₂ * ‖stretch u 2 (Dilation.perturb v x)‖ * ‖stretch u 2 (Dilation.perturb w x)‖ := by
                  unfold M₂; ring
        _ ≤ M₂ * (Sobolev.C * ‖Dilation.insert v‖) * (Sobolev.C * ‖Dilation.insert w‖) := by
            have hCnn : 0 ≤ Sobolev.C := Sobolev.C_pos.le
            gcongr
    calc ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x)‖
        = W x * (u ^ 2 * ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb w x)‖) := by
          rw [← mul_assoc, hp, one_mul]
      _ ≤ W x * (M₂ * (Sobolev.C * ‖Dilation.insert v‖) * (Sobolev.C * ‖Dilation.insert w‖)) :=
          mul_le_mul_of_nonneg_left hscal (hW.pos x)
      _ = (M₂ * Sobolev.C ^ 2 * ‖Dilation.insert v‖ * ‖Dilation.insert w‖) * W x := by ring
  have hCnn : 0 ≤ Sobolev.C := Sobolev.C_pos.le
  have hsb := Sobolev.sample_bound (flatBilinTest_src_cont v w) continuousOn_const hW
    (a := M₂ * Sobolev.C ^ 2 * ‖Dilation.insert v‖ * ‖Dilation.insert w‖)
    (by positivity) hpt
  rw [sample_zero, sub_zero] at hsb
  refine hsb.trans ?_
  have hle : max ‖Sobolev.left‖ ‖Sobolev.right‖ * Sobolev.total * (M₂ * Sobolev.C ^ 2) ≤ C_Q :=
    le_max_right _ _
  have hnn : 0 ≤ ‖Dilation.insert v‖ * ‖Dilation.insert w‖ := by positivity
  calc max ‖Sobolev.left‖ ‖Sobolev.right‖ * Sobolev.total *
        (M₂ * Sobolev.C ^ 2 * ‖Dilation.insert v‖ * ‖Dilation.insert w‖)
      = (max ‖Sobolev.left‖ ‖Sobolev.right‖ * Sobolev.total * (M₂ * Sobolev.C ^ 2)) *
        (‖Dilation.insert v‖ * ‖Dilation.insert w‖) := by ring
    _ ≤ C_Q * (‖Dilation.insert v‖ * ‖Dilation.insert w‖) := mul_le_mul_of_nonneg_right hle hnn
    _ = C_Q * ‖Dilation.insert v‖ * ‖Dilation.insert w‖ := by ring

lemma flatQuadTest_estimate :
    ∃ A_Q : ℝ, 1 ≤ A_Q ∧ ∀ v w : Tests,
      ‖flatQuadTest v - flatQuadTest w‖ ≤
        A_Q * max ‖Dilation.insert v‖ ‖Dilation.insert w‖ * ‖Dilation.insert v - Dilation.insert w‖ := by
  obtain ⟨C_Q, hCQ, hbd⟩ := flatBilinTest_bound
  refine ⟨2 * C_Q, by linarith, fun v w => ?_⟩
  have hdiff : flatQuadTest v - flatQuadTest w = flatBilinTest (v - w) (v + w) := by
    unfold flatQuadTest
    have h1 : flatBilinTest (v - w) (v + w) =
        flatBilinTest v (v + w) - flatBilinTest w (v + w) := by
      have hsub : v - w = v + (-1 : ℝ) • w := by ext <;> simp [sub_eq_add_neg]
      rw [hsub, flatBilinTest_add_left, flatBilinTest_smul_left]; simp [sub_eq_add_neg]
    have h2 (u : Tests) : flatBilinTest u (v + w) = flatBilinTest u v + flatBilinTest u w := by
      rw [flatBilinTest_symm, flatBilinTest_add_left, flatBilinTest_symm v u, flatBilinTest_symm w u]
    rw [h1, h2 v, h2 w, flatBilinTest_symm w v]; abel
  rw [hdiff]
  calc ‖flatBilinTest (v - w) (v + w)‖
      ≤ C_Q * ‖Dilation.insert (v - w)‖ * ‖Dilation.insert (v + w)‖ := hbd (v - w) (v + w)
    _ = C_Q * ‖Dilation.insert v - Dilation.insert w‖ * ‖Dilation.insert v + Dilation.insert w‖ := by
        rw [Dilation.insert_sub, insert_add]
    _ ≤ C_Q * ‖Dilation.insert v - Dilation.insert w‖ * (‖Dilation.insert v‖ + ‖Dilation.insert w‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ C_Q * ‖Dilation.insert v - Dilation.insert w‖ *
          (2 * max ‖Dilation.insert v‖ ‖Dilation.insert w‖) := by
        gcongr
        linarith [le_max_left ‖Dilation.insert v‖ ‖Dilation.insert w‖,
          le_max_right ‖Dilation.insert v‖ ‖Dilation.insert w‖]
    _ = (2 * C_Q) * max ‖Dilation.insert v‖ ‖Dilation.insert w‖ *
          ‖Dilation.insert v - Dilation.insert w‖ := by ring

def flatQuad : X → Y := WeakConstraint.extend Dilation.insert flatQuadTest

def flatBilin (x y : X) : Y := (1 / 2 : ℝ) • (flatQuad (x + y) - flatQuad x - flatQuad y)

lemma flatQuad_graph (x : X) : WeakConstraint.Graph Dilation.insert flatQuadTest x (flatQuad x) := by
  obtain ⟨A_Q, hAQ, hest⟩ := flatQuadTest_estimate
  exact WeakConstraint.graph (by linarith) WeakConstraint.dense
    (fun v w _ _ => hest v w) x (lt_add_one ‖x‖)

lemma flatQuad_insert (v : Tests) : flatQuad (Dilation.insert v) = flatQuadTest v := by
  obtain ⟨A_Q, _, hest⟩ := flatQuadTest_estimate
  exact WeakConstraint.Graph.unique (fun a b _ _ => hest a b) (lt_add_one _)
    (flatQuad_graph (Dilation.insert v)) (WeakConstraint.Graph.test v)

lemma flatQuad_diff :
    ∃ A_Q : ℝ, 1 ≤ A_Q ∧ ∀ x y : X, ‖flatQuad x - flatQuad y‖ ≤ A_Q * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  obtain ⟨A_Q, hAQ, hest⟩ := flatQuadTest_estimate
  refine ⟨A_Q, hAQ, fun x y => ?_⟩
  let δ : ℝ := max ‖x‖ ‖y‖ + 1
  exact WeakConstraint.Graph.compare (fun a b _ _ => hest a b)
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
    (flatQuad_graph x) (flatQuad_graph y)

lemma flatQuad_continuous : Continuous flatQuad := by
  obtain ⟨A_Q, _, hdiff⟩ := flatQuad_diff
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun z => A_Q * max ‖z‖ ‖x‖ * ‖z - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z => A_Q * max ‖z‖ ‖x‖ * ‖z - x‖) := by fun_prop
    simpa using hc.tendsto x
  exact squeeze_zero (fun _ => norm_nonneg _) (fun z => hdiff z x) hb

lemma flatQuad_smul (c : ℝ) (x : X) : flatQuad (c • x) = c ^ 2 • flatQuad x := by
  obtain ⟨u, hu⟩ := WeakConstraint.approximation WeakConstraint.dense x
  have h1 : Tendsto (fun n => flatQuad (Dilation.insert (c • u n))) atTop (𝓝 (flatQuad (c • x))) := by
    have hcu : Tendsto (fun n => Dilation.insert (c • u n)) atTop (𝓝 (c • x)) := by
      simp_rw [insert_smul]; exact hu.const_smul c
    exact flatQuad_continuous.continuousAt.tendsto.comp hcu
  have h2 : Tendsto (fun n => c ^ 2 • flatQuad (Dilation.insert (u n))) atTop (𝓝 (c ^ 2 • flatQuad x)) :=
    (flatQuad_continuous.continuousAt.tendsto.comp hu).const_smul (c ^ 2)
  have heq : (fun n => flatQuad (Dilation.insert (c • u n))) =
      fun n => c ^ 2 • flatQuad (Dilation.insert (u n)) := funext fun n => by
    rw [flatQuad_insert, flatQuad_insert]
    unfold flatQuadTest
    rw [flatBilinTest_smul_left, flatBilinTest_symm, flatBilinTest_smul_left,
      flatBilinTest_symm, smul_smul, sq]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma flatBilin_insert (v w : Tests) :
    flatBilin (Dilation.insert v) (Dilation.insert w) = flatBilinTest v w := by
  unfold flatBilin
  rw [← insert_add, flatQuad_insert, flatQuad_insert, flatQuad_insert]
  unfold flatQuadTest
  have h1 : flatBilinTest (v + w) (v + w) =
      flatBilinTest v v + 2 • flatBilinTest v w + flatBilinTest w w := by
    rw [flatBilinTest_add_left, flatBilinTest_symm v (v + w), flatBilinTest_symm w (v + w),
      flatBilinTest_add_left, flatBilinTest_add_left, flatBilinTest_symm w v, two_smul]
    abel
  rw [h1]
  have h2 : flatBilinTest v v + 2 • flatBilinTest v w + flatBilinTest w w -
      flatBilinTest v v - flatBilinTest w w = (2 : ℝ) • flatBilinTest v w := by
    rw [two_smul, two_smul]; abel
  rw [h2, smul_smul]; norm_num

lemma flatBilin_continuous : Continuous (fun p : X × X => flatBilin p.1 p.2) := by
  unfold flatBilin
  exact (continuous_const (y := (1 / 2 : ℝ))).smul
    (((flatQuad_continuous.comp (continuous_fst.add continuous_snd)).sub
      (flatQuad_continuous.comp continuous_fst)).sub
      (flatQuad_continuous.comp continuous_snd))

lemma flatBilin_symm (x y : X) : flatBilin x y = flatBilin y x := by
  unfold flatBilin; rw [add_comm x y, sub_sub, add_comm (flatQuad x) (flatQuad y), ← sub_sub]

private lemma flatQuad_norm_tendsto {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖flatQuad (u n) - flatQuad x‖) atTop (𝓝 0) := by
  obtain ⟨A_Q, hAQ, hdiff⟩ := flatQuad_diff
  have hAQ0 : 0 ≤ A_Q := by linarith
  have hb : ∀ n, ‖flatQuad (u n) - flatQuad x‖ ≤ A_Q * (‖x‖ + ‖u n - x‖) * ‖u n - x‖ := fun n => by
    have hmax : max ‖u n‖ ‖x‖ ≤ ‖x‖ + ‖u n - x‖ := by
      refine max_le ?_ (le_add_of_nonneg_right (norm_nonneg _))
      calc ‖u n‖ = ‖x + (u n - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖u n - x‖ := norm_add_le _ _
    exact (hdiff (u n) x).trans (by gcongr)
  have hlim : Tendsto (fun n => A_Q * (‖x‖ + ‖u n - x‖) * ‖u n - x‖) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := A_Q)).mul
      ((tendsto_const_nhds (x := ‖x‖)).add hu)).mul hu
    simpa only [add_zero, mul_zero] using h
  exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

private lemma flatBilin_norm_tendsto {u v : ℕ → X} {x y : X}
    (hu : Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖v n - y‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖flatBilin (u n) (v n) - flatBilin x y‖) atTop (𝓝 0) := by
  have huv : Tendsto (fun n => ‖(u n + v n) - (x + y)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa only [add_zero] using hu.add hv)
    have hre : (u n + v n) - (x + y) = (u n - x) + (v n - y) := by abel
    rw [hre]; exact norm_add_le _ _
  have h1 := flatQuad_norm_tendsto huv
  have h2 := flatQuad_norm_tendsto hu
  have h3 := flatQuad_norm_tendsto hv
  have hsum : Tendsto (fun n => (1 / 2 : ℝ) *
      (‖flatQuad (u n + v n) - flatQuad (x + y)‖ +
       ‖flatQuad (u n) - flatQuad x‖ +
       ‖flatQuad (v n) - flatQuad y‖)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((h1.add h2).add h3)
    simpa only [add_zero, mul_zero] using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
  unfold flatBilin
  have hre : (1 / 2 : ℝ) • (flatQuad (u n + v n) - flatQuad (u n) - flatQuad (v n)) -
      (1 / 2 : ℝ) • (flatQuad (x + y) - flatQuad x - flatQuad y) =
      (1 / 2 : ℝ) • ((flatQuad (u n + v n) - flatQuad (x + y)) -
        (flatQuad (u n) - flatQuad x) - (flatQuad (v n) - flatQuad y)) := by
    rw [← smul_sub]; congr 1; abel
  rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri : ‖(flatQuad (u n + v n) - flatQuad (x + y)) -
        (flatQuad (u n) - flatQuad x) - (flatQuad (v n) - flatQuad y)‖ ≤
      ‖flatQuad (u n + v n) - flatQuad (x + y)‖ + ‖flatQuad (u n) - flatQuad x‖ +
        ‖flatQuad (v n) - flatQuad y‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  exact mul_le_mul_of_nonneg_left htri (by norm_num)

lemma flatBilin_add_left (x₁ x₂ y : X) : flatBilin (x₁ + x₂) y = flatBilin x₁ y + flatBilin x₂ y := by
  obtain ⟨u₁, hu₁⟩ := WeakConstraint.approximation WeakConstraint.dense x₁
  obtain ⟨u₂, hu₂⟩ := WeakConstraint.approximation WeakConstraint.dense x₂
  obtain ⟨v, hv⟩ := WeakConstraint.approximation WeakConstraint.dense y
  have hn1 : Tendsto (fun n => ‖Dilation.insert (u₁ n) - x₁‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu₁
  have hn2 : Tendsto (fun n => ‖Dilation.insert (u₂ n) - x₂‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu₂
  have hnv : Tendsto (fun n => ‖Dilation.insert (v n) - y‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hnsum : Tendsto (fun n => ‖Dilation.insert (u₁ n + u₂ n) - (x₁ + x₂)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa only [add_zero] using hn1.add hn2)
    rw [insert_add]
    have hre : Dilation.insert (u₁ n) + Dilation.insert (u₂ n) - (x₁ + x₂) =
        (Dilation.insert (u₁ n) - x₁) + (Dilation.insert (u₂ n) - x₂) := by abel
    rw [hre]; exact norm_add_le _ _
  have hL := flatBilin_norm_tendsto hnsum hnv
  have hR1 := flatBilin_norm_tendsto hn1 hnv
  have hR2 := flatBilin_norm_tendsto hn2 hnv
  have hlim : Tendsto (fun n =>
      ‖flatBilin (Dilation.insert (u₁ n + u₂ n)) (Dilation.insert (v n)) - flatBilin (x₁ + x₂) y‖ +
      ‖flatBilin (Dilation.insert (u₁ n)) (Dilation.insert (v n)) - flatBilin x₁ y‖ +
      ‖flatBilin (Dilation.insert (u₂ n)) (Dilation.insert (v n)) - flatBilin x₂ y‖) atTop (𝓝 0) := by
    simpa only [add_zero] using (hL.add hR1).add hR2
  have hle : ‖flatBilin (x₁ + x₂) y - (flatBilin x₁ y + flatBilin x₂ y)‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall fun n => ?_)
    have hsplit : flatBilin (x₁ + x₂) y - (flatBilin x₁ y + flatBilin x₂ y) =
        -(flatBilin (Dilation.insert (u₁ n + u₂ n)) (Dilation.insert (v n)) - flatBilin (x₁ + x₂) y) +
        (flatBilin (Dilation.insert (u₁ n)) (Dilation.insert (v n)) - flatBilin x₁ y) +
        (flatBilin (Dilation.insert (u₂ n)) (Dilation.insert (v n)) - flatBilin x₂ y) := by
      rw [flatBilin_insert, flatBilin_insert, flatBilin_insert, flatBilinTest_add_left]; abel
    rw [hsplit]
    calc ‖-(flatBilin (Dilation.insert (u₁ n + u₂ n)) (Dilation.insert (v n)) - flatBilin (x₁ + x₂) y) +
            (flatBilin (Dilation.insert (u₁ n)) (Dilation.insert (v n)) - flatBilin x₁ y) +
            (flatBilin (Dilation.insert (u₂ n)) (Dilation.insert (v n)) - flatBilin x₂ y)‖
        ≤ ‖-(flatBilin (Dilation.insert (u₁ n + u₂ n)) (Dilation.insert (v n)) - flatBilin (x₁ + x₂) y)‖ +
            ‖flatBilin (Dilation.insert (u₁ n)) (Dilation.insert (v n)) - flatBilin x₁ y‖ +
            ‖flatBilin (Dilation.insert (u₂ n)) (Dilation.insert (v n)) - flatBilin x₂ y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = _ := by rw [norm_neg]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

lemma flatBilin_sub_left (x₁ x₂ y : X) : flatBilin (x₁ - x₂) y = flatBilin x₁ y - flatBilin x₂ y := by
  have h := flatBilin_add_left (x₁ - x₂) x₂ y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma flatBilin_bound : ∃ C_Q : ℝ, 1 ≤ C_Q ∧ ∀ x y : X, ‖flatBilin x y‖ ≤ C_Q * ‖x‖ * ‖y‖ := by
  obtain ⟨C_Q, hCQ, hbd⟩ := flatBilinTest_bound
  refine ⟨C_Q, hCQ, fun x y => ?_⟩
  obtain ⟨u, hu⟩ := WeakConstraint.approximation WeakConstraint.dense x
  obtain ⟨v, hv⟩ := WeakConstraint.approximation WeakConstraint.dense y
  have hl : Tendsto (fun n => ‖flatBilin (Dilation.insert (u n)) (Dilation.insert (v n))‖)
      atTop (𝓝 ‖flatBilin x y‖) :=
    (flatBilin_continuous.continuousAt.tendsto.comp (hu.prodMk_nhds hv)).norm
  have hr : Tendsto (fun n => C_Q * ‖Dilation.insert (u n)‖ * ‖Dilation.insert (v n)‖)
      atTop (𝓝 (C_Q * ‖x‖ * ‖y‖)) :=
    (tendsto_const_nhds.mul hu.norm).mul hv.norm
  exact le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall fun n => by
    dsimp only; rw [flatBilin_insert]; exact hbd (u n) (v n))

lemma flatQuad_add_sub (x y : X) :
    flatQuad (x + y) - flatQuad x = (2 : ℝ) • flatBilin x y + flatQuad y := by
  unfold flatBilin
  rw [smul_smul]
  norm_num

private lemma flatQuad_eq_flatBilin (z : X) : flatQuad z = flatBilin z z := by
  have hq := flatQuad_add_sub z z
  have h2z : z + z = (2 : ℝ) • z := by rw [two_smul]
  rw [h2z, flatQuad_smul] at hq
  have h4 : ((2 : ℝ) ^ 2 : ℝ) • flatQuad z - flatQuad z = (3 : ℝ) • flatQuad z := by
    norm_num; rw [show (4 : ℝ) = 3 + 1 by norm_num, add_smul, one_smul]; abel
  rw [h4] at hq
  have h2f : (2 : ℝ) • flatQuad z = (2 : ℝ) • flatBilin z z := by
    have : (3 : ℝ) • flatQuad z - flatQuad z = (2 : ℝ) • flatQuad z := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, one_smul]; abel
    rw [← this, hq]; abel
  have := congrArg ((2 : ℝ)⁻¹ • ·) h2f
  simpa [smul_smul] using this

private lemma flatQuad_sub (x y : X) : flatQuad x - flatQuad y = flatBilin (x - y) (x + y) := by
  rw [flatQuad_eq_flatBilin x, flatQuad_eq_flatBilin y, flatBilin_sub_left,
    flatBilin_symm x (x + y), flatBilin_symm y (x + y), flatBilin_add_left,
    flatBilin_add_left, flatBilin_symm y x]
  abel

theorem cubic_remainder_lip :
    ∃ r₁ δ₁ C₃ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 / 2 ∧ 0 < δ₁ ∧ 1 ≤ C₃ ∧
      ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ r₁ → ∀ x y : X, ‖x‖ < δ₁ → ‖y‖ < δ₁ →
        ‖(WeakConstraint.remainder t r x - flatQuad x) -
          (WeakConstraint.remainder t r y - flatQuad y)‖ ≤
          C₃ * (|r| * max ‖x‖ ‖y‖ + (max ‖x‖ ‖y‖) ^ 2) * ‖x - y‖ := by
  obtain ⟨r₀, δ₀, K₀, hr₀, hr₀_half, hδ₀, hK₀, hpt⟩ := quadErr_pointwise
  obtain ⟨δ_r, A_r, hδ_r, _, hreg⟩ := WeakConstraint.uniform
  let δ₁ : ℝ := min (δ₀ / Sobolev.C) δ_r
  have hδ₁ : 0 < δ₁ := lt_min (div_pos hδ₀ Sobolev.C_pos) hδ_r
  let C_sm : ℝ := max ‖Sobolev.left‖ ‖Sobolev.right‖ * Sobolev.total * K₀ * max (Sobolev.C ^ 2) (Sobolev.C ^ 3)
  let C₃ : ℝ := max 1 C_sm
  refine ⟨r₀, δ₁, C₃, hr₀, hr₀_half, hδ₁, le_max_left _ _, fun t r ht hr x y hx hy => ?_⟩
  have hr_half : |r| ≤ 1 / 2 := hr.trans hr₀_half
  have hreg_tr : WeakConstraint.Regular t r δ_r A_r := hreg t r ht hr_half

  have htest (v w : Tests) (hv : ‖Dilation.insert v‖ ≤ δ₁) (hw : ‖Dilation.insert w‖ ≤ δ₁) :
      ‖(Sobolev.error t r v - flatQuadTest v) - (Sobolev.error t r w - flatQuadTest w)‖ ≤
        C₃ * (|r| * max ‖Dilation.insert v‖ ‖Dilation.insert w‖ +
          (max ‖Dilation.insert v‖ ‖Dilation.insert w‖) ^ 2) *
          ‖Dilation.insert v - Dilation.insert w‖ := by
    let a := ‖Dilation.insert v‖
    let b := ‖Dilation.insert w‖
    let d := ‖Dilation.insert v - Dilation.insert w‖
    have ha : Sobolev.C * a ≤ δ₀ := (le_div_iff₀' Sobolev.C_pos).mp (hv.trans (min_le_left _ _))
    have hb : Sobolev.C * b ≤ δ₀ := (le_div_iff₀' Sobolev.C_pos).mp (hw.trans (min_le_left _ _))
    obtain ⟨W, hW, hu⟩ := Sobolev.triple v w
    have hv_val : Valid t r v := fun x hx_b => by
      obtain ⟨u, hn, _, hv', _, _⟩ := hu x hx_b
      exact (hpt t r u ht hr hn x hx_b _ _ (hv'.trans ha) (hv'.trans ha)).1
    have hw_val : Valid t r w := fun x hx_b => by
      obtain ⟨u, hn, _, _, hw', _⟩ := hu x hx_b
      exact (hpt t r u ht hr hn x hx_b _ _ (hw'.trans hb) (hw'.trans hb)).1
    let fv : Source := fun x => quadErr Φ baseFlat (base t r x) (Dilation.perturb v x)
    let fw : Source := fun x => quadErr Φ baseFlat (base t r x) (Dilation.perturb w x)
    have hfv_eq : Sobolev.error t r v - flatQuadTest v = Sobolev.sample fv := by
      unfold Sobolev.error flatQuadTest flatBilinTest fv quadErr Sobolev.rem
      exact (sample_sub (Sobolev.rem_continuous hr_half hv_val) (flatBilinTest_src_cont v v)).symm
    have hfw_eq : Sobolev.error t r w - flatQuadTest w = Sobolev.sample fw := by
      unfold Sobolev.error flatQuadTest flatBilinTest fw quadErr Sobolev.rem
      exact (sample_sub (Sobolev.rem_continuous hr_half hw_val) (flatBilinTest_src_cont w w)).symm
    have hfv_cont : ContinuousOn fv ball :=
      show ContinuousOn (fun x => Sobolev.rem t r v x -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb v x) (Dilation.perturb v x)) ball from
        (Sobolev.rem_continuous hr_half hv_val).sub (flatBilinTest_src_cont v v)
    have hfw_cont : ContinuousOn fw ball :=
      show ContinuousOn (fun x => Sobolev.rem t r w x -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) baseFlat (Dilation.perturb w x) (Dilation.perturb w x)) ball from
        (Sobolev.rem_continuous hr_half hw_val).sub (flatBilinTest_src_cont w w)
    have hpt_bd (x : Vec 3) (hx_b : x ∈ ball) :
        ‖fv x - fw x‖ ≤
          (K₀ * max (Sobolev.C ^ 2) (Sobolev.C ^ 3) *
            (|r| * max a b + (max a b) ^ 2) * d) * W x := by
      obtain ⟨u, hn, hp, hv', hw', hd'⟩ := hu x hx_b
      have h1 := (hpt t r u ht hr hn x hx_b _ _ (hv'.trans ha) (hw'.trans hb)).2
      have hmax : max ‖stretch u 2 (perturb v x)‖ ‖stretch u 2 (perturb w x)‖ ≤ Sobolev.C * max a b :=
        max_le (hv'.trans (mul_le_mul_of_nonneg_left (le_max_left a b) Sobolev.C_pos.le))
          (hw'.trans (mul_le_mul_of_nonneg_left (le_max_right a b) Sobolev.C_pos.le))
      have hd'' : ‖stretch u 2 (perturb v x - perturb w x)‖ ≤ Sobolev.C * d := hd'
      have hC_nn : 0 ≤ Sobolev.C := Sobolev.C_pos.le
      have hmax_nn : 0 ≤ max a b := le_trans (norm_nonneg _) (le_max_left a b)
      have hmid : (|r| * max ‖stretch u 2 (perturb v x)‖ ‖stretch u 2 (perturb w x)‖ +
          (max ‖stretch u 2 (perturb v x)‖ ‖stretch u 2 (perturb w x)‖) ^ 2) *
          ‖stretch u 2 (perturb v x - perturb w x)‖ ≤
          max (Sobolev.C ^ 2) (Sobolev.C ^ 3) * (|r| * max a b + (max a b) ^ 2) * d := by
        have hsq : (max ‖stretch u 2 (perturb v x)‖ ‖stretch u 2 (perturb w x)‖) ^ 2 ≤
            (Sobolev.C * max a b) ^ 2 := by
          gcongr
        have hmul1 : |r| * max ‖stretch u 2 (perturb v x)‖ ‖stretch u 2 (perturb w x)‖ ≤
            |r| * (Sobolev.C * max a b) := by gcongr
        have hsum : |r| * max ‖stretch u 2 (perturb v x)‖ ‖stretch u 2 (perturb w x)‖ +
            (max ‖stretch u 2 (perturb v x)‖ ‖stretch u 2 (perturb w x)‖) ^ 2 ≤
            |r| * (Sobolev.C * max a b) + (Sobolev.C * max a b) ^ 2 := add_le_add hmul1 hsq
        have hprod := mul_le_mul hsum hd'' (norm_nonneg _) (by positivity)
        refine hprod.trans ?_
        have hle2 : Sobolev.C ^ 2 ≤ max (Sobolev.C ^ 2) (Sobolev.C ^ 3) := le_max_left _ _
        have hle3 : Sobolev.C ^ 3 ≤ max (Sobolev.C ^ 2) (Sobolev.C ^ 3) := le_max_right _ _
        have h0 : 0 ≤ |r| * max a b * d := by positivity
        have h0' : 0 ≤ (max a b) ^ 2 * d := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hle2 h0, mul_le_mul_of_nonneg_right hle3 h0']
      calc ‖fv x - fw x‖
          = W x * (u ^ 2 * ‖fv x - fw x‖) := by rw [← mul_assoc, hp, one_mul]
        _ ≤ W x * (K₀ * (max (Sobolev.C ^ 2) (Sobolev.C ^ 3) *
              (|r| * max a b + (max a b) ^ 2) * d)) := by
            apply mul_le_mul_of_nonneg_left _ (hW.pos x)
            exact h1.trans (by
              rw [mul_assoc K₀]
              exact mul_le_mul_of_nonneg_left hmid hK₀.le)
        _ = (K₀ * max (Sobolev.C ^ 2) (Sobolev.C ^ 3) *
              (|r| * max a b + (max a b) ^ 2) * d) * W x := by ring
    rw [hfv_eq, hfw_eq]
    have hsb := Sobolev.sample_bound hfv_cont hfw_cont hW
      (a := K₀ * max (Sobolev.C ^ 2) (Sobolev.C ^ 3) * (|r| * max a b + (max a b) ^ 2) * d) (by
      have : 0 ≤ max a b := le_trans (norm_nonneg _) (le_max_left a b)
      have : 0 ≤ Sobolev.C := Sobolev.C_pos.le
      positivity) hpt_bd
    refine hsb.trans ?_
    have hleC : C_sm ≤ C₃ := le_max_right _ _
    have hnn : 0 ≤ (|r| * max a b + (max a b) ^ 2) * d := by
      have : 0 ≤ max a b := le_trans (norm_nonneg _) (le_max_left a b)
      positivity
    calc max ‖Sobolev.left‖ ‖Sobolev.right‖ * Sobolev.total *
          (K₀ * max (Sobolev.C ^ 2) (Sobolev.C ^ 3) * (|r| * max a b + (max a b) ^ 2) * d)
        = C_sm * ((|r| * max a b + (max a b) ^ 2) * d) := by unfold C_sm; ring
      _ ≤ C₃ * ((|r| * max a b + (max a b) ^ 2) * d) := mul_le_mul_of_nonneg_right hleC hnn
      _ = C₃ * (|r| * max a b + (max a b) ^ 2) * d := by ring

  obtain ⟨u, hu_x, hu_r⟩ := hreg_tr.limit (lt_of_lt_of_le hx (min_le_right _ _))
  obtain ⟨w, hw_y, hw_r⟩ := hreg_tr.limit (lt_of_lt_of_le hy (min_le_right _ _))
  have hu_q : Tendsto (fun n => flatQuadTest (u n)) atTop (𝓝 (flatQuad x)) := by
    simp_rw [← flatQuad_insert]
    exact flatQuad_continuous.continuousAt.tendsto.comp hu_x
  have hw_q : Tendsto (fun n => flatQuadTest (w n)) atTop (𝓝 (flatQuad y)) := by
    simp_rw [← flatQuad_insert]
    exact flatQuad_continuous.continuousAt.tendsto.comp hw_y
  have hl : Tendsto (fun n => ‖(Sobolev.error t r (u n) - flatQuadTest (u n)) -
        (Sobolev.error t r (w n) - flatQuadTest (w n))‖) atTop
      (𝓝 ‖(WeakConstraint.remainder t r x - flatQuad x) -
        (WeakConstraint.remainder t r y - flatQuad y)‖) :=
    ((hu_r.sub hu_q).sub (hw_r.sub hw_q)).norm
  have hr_lim : Tendsto (fun n => C₃ * (|r| * max ‖Dilation.insert (u n)‖ ‖Dilation.insert (w n)‖ +
        (max ‖Dilation.insert (u n)‖ ‖Dilation.insert (w n)‖) ^ 2) *
        ‖Dilation.insert (u n) - Dilation.insert (w n)‖) atTop
      (𝓝 (C₃ * (|r| * max ‖x‖ ‖y‖ + (max ‖x‖ ‖y‖) ^ 2) * ‖x - y‖)) :=
    (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hu_x.norm.max hw_y.norm)).add
        ((hu_x.norm.max hw_y.norm).pow 2))).mul (hu_x.sub hw_y).norm
  refine le_of_tendsto_of_tendsto hl hr_lim ?_
  filter_upwards [hu_x.norm.eventually (gt_mem_nhds hx), hw_y.norm.eventually (gt_mem_nhds hy)]
    with n hn hm
  exact htest (u n) (w n) hn.le hm.le

lemma transverseMeans_sample {f : Source} (hf : ContinuousOn f ball) :
    transverseMeans (Sobolev.sample f) 0 = ∫ x in unitBall, (f x).2 1 ∧
    transverseMeans (Sobolev.sample f) 1 = ∫ x in unitBall, (f x).2 2 := by
  obtain ⟨h1, h2⟩ := Sobolev.represents_sample hf
  constructor
  · rw [transverseMeans_zero, Sensors.measure_integral continuous_const continuous_const h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [euclInner, Fin.sum_univ_three]
  · rw [transverseMeans_one, Sensors.measure_integral continuous_const continuous_const h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [euclInner, Fin.sum_univ_three]

lemma transverseMeans_flatQuad_insert (h p : Test) :
    transverseMeans (flatQuad (Dilation.insert (h, p))) 0 =
      ∫ x in unitBall, secondVarMom (field h) (field p) x 1 ∧
    transverseMeans (flatQuad (Dilation.insert (h, p))) 1 =
      ∫ x in unitBall, secondVarMom (field h) (field p) x 2 := by
  rw [flatQuad_insert]
  unfold flatQuadTest flatBilinTest
  obtain ⟨h0, h1⟩ := transverseMeans_sample (flatBilinTest_src_cont (h, p) (h, p))
  constructor
  · rw [h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact sndFDeriv_einsteinOp_mom h p x 1
  · rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact sndFDeriv_einsteinOp_mom h p x 2

private lemma secondVarMom_integrable (H₁ P₁ : Test) (j : Fin 3) :
    Integrable (fun x => secondVarMom (field H₁) (field P₁) x j) volume := by
  have hH := smooth_field H₁; have hP := smooth_field P₁
  have hcd : ContDiff ℝ ∞ (fun x => secondVarMom (field H₁) (field P₁) x j) := by
    unfold secondVarMom linChristoffel
    have hHc (a b : Fin 3) := contDiff_pi.mp (contDiff_pi.mp hH a) b
    have hPc (a b : Fin 3) := contDiff_pi.mp (contDiff_pi.mp hP a) b
    have hdH (k a b : Fin 3) := pderiv_contDiff k (hHc a b)
    have hdP (k a b : Fin 3) := pderiv_contDiff k (hPc a b)
    fun_prop
  have hcs : HasCompactSupport (fun x => secondVarMom (field H₁) (field P₁) x j) := by
    refine hcs_of_subset (CcInfB.hasCompactSupport H₁) ?_
    refine closure_minimal ?_ (isClosed_tsupport H₁.1)
    intro x hx; by_contra hnot; exact hx (secondVarMom_zero_of_notMem hnot)
  exact hcd.continuous.integrable_of_hasCompactSupport hcs

def centerR (m : Fin 21) : Vec 3 := ![1 / 4 + (m.val : ℝ) / 40, 0, 0]

def centerL (m : Fin 21) : Vec 3 := ![-(1 / 4 + (m.val : ℝ) / 40), 0, 0]

lemma centerR_norm_le (m : Fin 21) : euclNorm (centerR m) ≤ 9 / 10 := by
  have hm : (m.val : ℝ) ≤ 20 := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
  unfold euclNorm euclNormSq centerR
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · simp [Fin.sum_univ_three]; nlinarith

lemma centerL_norm_le (m : Fin 21) : euclNorm (centerL m) ≤ 9 / 10 := by
  have hm : (m.val : ℝ) ≤ 20 := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
  unfold euclNorm euclNormSq centerL
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · simp [Fin.sum_univ_three]; nlinarith

def bumpR (m : Fin 21) : Bump := stdBump (centerR m) (centerR_norm_le m)
def bumpL (m : Fin 21) : Bump := stdBump (centerL m) (centerL_norm_le m)

private lemma coord0_dist_disjoint {c₁ c₂ : Vec 3} (hc₁ : euclNorm c₁ ≤ 9 / 10)
    (hc₂ : euclNorm c₂ ≤ 9 / 10) (hsep : 1 / 40 ≤ |c₁ 0 - c₂ 0|) :
    Disjoint (tsupport (stdBump c₁ hc₁).1) (tsupport (stdBump c₂ hc₂).1) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 : |x 0 - c₁ 0| ≤ 1 / 100 :=
    (coord_abs_le_euclNorm (x - c₁) 0).trans (stdBumpFun_support_subset c₁ hx1)
  have h2 : |x 0 - c₂ 0| ≤ 1 / 100 :=
    (coord_abs_le_euclNorm (x - c₂) 0).trans (stdBumpFun_support_subset c₂ hx2)
  have htri : |c₁ 0 - c₂ 0| ≤ |x 0 - c₁ 0| + |x 0 - c₂ 0| := by
    have : c₁ 0 - c₂ 0 = (x 0 - c₂ 0) - (x 0 - c₁ 0) := by ring
    rw [this]
    calc |(x 0 - c₂ 0) - (x 0 - c₁ 0)| ≤ |x 0 - c₂ 0| + |x 0 - c₁ 0| := abs_sub _ _
      _ = |x 0 - c₁ 0| + |x 0 - c₂ 0| := add_comm _ _
  linarith

lemma bumpR_disjoint {m k : Fin 21} (hne : m ≠ k) :
    Disjoint (tsupport (bumpR m).1) (tsupport (bumpR k).1) := by
  refine coord0_dist_disjoint (centerR_norm_le m) (centerR_norm_le k) ?_
  have hne' : (m.val : ℝ) ≠ (k.val : ℝ) := by
    intro h; exact hne (Fin.ext (Nat.cast_injective h))
  have hge1 : (1 : ℝ) ≤ |(m.val : ℝ) - (k.val : ℝ)| := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : m.val + 1 ≤ k.val := Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
      have : (m.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast this
      rw [abs_of_neg (by linarith)]; linarith
    · have : k.val + 1 ≤ m.val := Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
      have : (k.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast this
      rw [abs_of_pos (by linarith)]; linarith
  change (1 / 40 : ℝ) ≤ |(1 / 4 + (m.val : ℝ) / 40) - (1 / 4 + (k.val : ℝ) / 40)|
  have heq : (1 / 4 + (m.val : ℝ) / 40) - (1 / 4 + (k.val : ℝ) / 40) =
      ((m.val : ℝ) - (k.val : ℝ)) / 40 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
  linarith

lemma bumpL_disjoint {m k : Fin 21} (hne : m ≠ k) :
    Disjoint (tsupport (bumpL m).1) (tsupport (bumpL k).1) := by
  refine coord0_dist_disjoint (centerL_norm_le m) (centerL_norm_le k) ?_
  have hne' : (m.val : ℝ) ≠ (k.val : ℝ) := by
    intro h; exact hne (Fin.ext (Nat.cast_injective h))
  have hge1 : (1 : ℝ) ≤ |(m.val : ℝ) - (k.val : ℝ)| := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : m.val + 1 ≤ k.val := Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
      have : (m.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast this
      rw [abs_of_neg (by linarith)]; linarith
    · have : k.val + 1 ≤ m.val := Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
      have : (k.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast this
      rw [abs_of_pos (by linarith)]; linarith
  change (1 / 40 : ℝ) ≤ |-(1 / 4 + (m.val : ℝ) / 40) - -(1 / 4 + (k.val : ℝ) / 40)|
  have heq : -(1 / 4 + (m.val : ℝ) / 40) - -(1 / 4 + (k.val : ℝ) / 40) =
      -((m.val : ℝ) - (k.val : ℝ)) / 40 := by ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
  linarith

lemma bumpR_bumpL_disjoint (m k : Fin 21) :
    Disjoint (tsupport (bumpR m).1) (tsupport (bumpL k).1) := by
  refine coord0_dist_disjoint (centerR_norm_le m) (centerL_norm_le k) ?_
  change (1 / 40 : ℝ) ≤ |(1 / 4 + (m.val : ℝ) / 40) - -(1 / 4 + (k.val : ℝ) / 40)|
  have hm : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  rw [abs_of_pos (by linarith)]; linarith

private lemma secondVarMom_of_eventually_smul {H P H₁ P₁ : Test} {cH cP : ℝ} {x : Vec 3} {j : Fin 3}
    (hHev : field H =ᶠ[𝓝 x] cH • field H₁) (hPev : field P =ᶠ[𝓝 x] cP • field P₁) :
    secondVarMom (field H) (field P) x j = cH * cP * secondVarMom (field H₁) (field P₁) x j := by
  have hHx (a b : Fin 3) : field H x a b = cH * field H₁ x a b := by
    rw [hHev.self_of_nhds]; rfl
  have hPx (a b : Fin 3) : field P x a b = cP * field P₁ x a b := by
    rw [hPev.self_of_nhds]; rfl
  have hH_pd (k a b : Fin 3) : pderiv k (fun y => field H y a b) x =
      cH * pderiv k (fun y => field H₁ y a b) x := by
    have hev : (fun y => field H y a b) =ᶠ[𝓝 x] fun y => cH * field H₁ y a b :=
      hHev.mono fun y hy => by dsimp only; rw [hy]; rfl
    rw [pderiv_congr k hev]
    exact pderiv_const_mul k cH
      ((contDiff_pi.mp (contDiff_pi.mp (smooth_field H₁) a) b).differentiable (by simp) x)
  have hP_pd (k a b : Fin 3) : pderiv k (fun y => field P y a b) x =
      cP * pderiv k (fun y => field P₁ y a b) x := by
    have hev : (fun y => field P y a b) =ᶠ[𝓝 x] fun y => cP * field P₁ y a b :=
      hPev.mono fun y hy => by dsimp only; rw [hy]; rfl
    rw [pderiv_congr k hev]
    exact pderiv_const_mul k cP
      ((contDiff_pi.mp (contDiff_pi.mp (smooth_field P₁) a) b).differentiable (by simp) x)
  have hlc (m a b : Fin 3) : linChristoffel (field H) x m a b =
      cH * linChristoffel (field H₁) x m a b := by
    unfold linChristoffel; simp only [hH_pd]; ring
  have hfactor (f : Fin 3 → Fin 3 → ℝ) :
      (∑ i : Fin 3, ∑ k : Fin 3, (cH * cP) * f i k) =
        (cH * cP) * ∑ i : Fin 3, ∑ k : Fin 3, f i k := by
    simp only [← Finset.mul_sum]
  unfold secondVarMom
  simp only [hHx, hPx, hP_pd, hlc]
  have hs1 : ∑ i : Fin 3, ∑ k : Fin 3,
      -(cH * field H₁ x i k) * (cP * pderiv k (fun y => field P₁ y i j) x) =
      (cH * cP) * ∑ i : Fin 3, ∑ k : Fin 3,
      -field H₁ x i k * pderiv k (fun y => field P₁ y i j) x := by
    rw [← hfactor]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hs2 : ∑ i : Fin 3, ∑ m : Fin 3,
      (cH * linChristoffel (field H₁) x m i i * (cP * field P₁ x m j) +
       cH * linChristoffel (field H₁) x m i j * (cP * field P₁ x i m)) =
      (cH * cP) * ∑ i : Fin 3, ∑ m : Fin 3,
      (linChristoffel (field H₁) x m i i * field P₁ x m j +
       linChristoffel (field H₁) x m i j * field P₁ x i m) := by
    rw [← hfactor]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  have hs3 : ∑ a : Fin 3, ∑ b : Fin 3,
      -(cH * field H₁ x a b) * (cP * pderiv j (fun y => field P₁ y a b) x) =
      (cH * cP) * ∑ a : Fin 3, ∑ b : Fin 3,
      -field H₁ x a b * pderiv j (fun y => field P₁ y a b) x := by
    rw [← hfactor]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hs4 : ∑ a : Fin 3, ∑ m : Fin 3,
      (cH * linChristoffel (field H₁) x m j a * (cP * field P₁ x m a) +
       cH * linChristoffel (field H₁) x m j a * (cP * field P₁ x a m)) =
      (cH * cP) * ∑ a : Fin 3, ∑ m : Fin 3,
      (linChristoffel (field H₁) x m j a * field P₁ x m a +
       linChristoffel (field H₁) x m j a * field P₁ x a m) := by
    rw [← hfactor]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hs1, hs2, hs3, hs4]; ring

private lemma field_sum {ι : Type*} (s : Finset ι) (f : ι → Test) (y : Vec 3) :
    field (∑ m ∈ s, f m) y = ∑ m ∈ s, field (f m) y := by
  induction s using Finset.cons_induction with
  | empty => simp [field]; rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hadd : field (f a + ∑ m ∈ s, f m) y = field (f a) y + field (∑ m ∈ s, f m) y := rfl
    rw [hadd, ih]

private lemma field_smul (c : ℝ) (f : Test) (y : Vec 3) :
    field (c • f) y = c • field f y := rfl

private lemma field_add (f g : Test) (y : Vec 3) :
    field (f + g) y = field f y + field g y := rfl

private lemma eventually_finset_forall {α ι : Type*} {l : Filter α} (s : Finset ι)
    {P : ι → α → Prop} (h : ∀ m ∈ s, ∀ᶠ y in l, P m y) :
    ∀ᶠ y in l, ∀ m ∈ s, P m y := by
  induction s using Finset.cons_induction with
  | empty => exact Filter.Eventually.of_forall fun _ _ hm => absurd hm (Finset.notMem_empty _)
  | cons a s ha ih =>
    have h1 : ∀ᶠ y in l, P a y := h a (Finset.mem_cons_self a s)
    have h2 : ∀ᶠ y in l, ∀ m ∈ s, P m y := ih fun m hm => h m (Finset.mem_cons_of_mem hm)
    filter_upwards [h1, h2] with y hy1 hy2 m hm
    rcases Finset.mem_cons.mp hm with rfl | hms
    · exact hy1
    · exact hy2 m hms

theorem transverseMeans_flatQuad_42 (cR cL : Fin 21 → ℝ)
    (hcR : ∑ m : Fin 21, (cR m) ^ 2 = 1) (hcL : ∑ m : Fin 21, (cL m) ^ 2 = 1)
    (β : Fin 2 → ℝ) :
    let H : Test := (∑ m : Fin 21, cR m • airyY (bumpR m)) + (∑ m : Fin 21, cL m • airyZ (bumpL m))
    let P₁ : Test := ∑ m : Fin 21, cR m • momY (bumpR m)
    let P₂ : Test := ∑ m : Fin 21, cL m • momZ (bumpL m)
    transverseMeans (flatQuad (Dilation.insert (H, 0) +
        β 0 • Dilation.insert (0, P₁) + β 1 • Dilation.insert (0, P₂))) =
      (-gammaZero) • β := by
  intro H P₁ P₂
  let P : Test := β 0 • P₁ + β 1 • P₂
  have hins : Dilation.insert (H, 0) + β 0 • Dilation.insert (0, P₁) + β 1 • Dilation.insert (0, P₂) =
      Dilation.insert (H, P) := by
    rw [← insert_smul, ← insert_smul, ← insert_add, ← insert_add]
    congr 1; ext <;> simp [P]
  rw [hins]

  have hpt (j : Fin 3) (x : Vec 3) :
      secondVarMom (field H) (field P) x j =
        (∑ m : Fin 21, (cR m ^ 2 * β 0) * secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x j) +
        (∑ m : Fin 21, (cL m ^ 2 * β 1) * secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x j) := by

    have hvanR (m : Fin 21) (hx : x ∉ tsupport (bumpR m).1) :
        (∀ᶠ y in 𝓝 x, field (airyY (bumpR m)) y = 0) ∧
        (∀ᶠ y in 𝓝 x, field (momY (bumpR m)) y = 0) := by
      constructor <;> filter_upwards [(isClosed_tsupport (bumpR m).1).isOpen_compl.mem_nhds hx] with y hy
      · have h0 : (airyY (bumpR m)).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (airyY_tsupport _ hm)
        change ((airyY (bumpR m)).1 y).val = 0; rw [h0]; rfl
      · have h0 : (momY (bumpR m)).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (momY_tsupport _ hm)
        change ((momY (bumpR m)).1 y).val = 0; rw [h0]; rfl
    have hvanL (m : Fin 21) (hx : x ∉ tsupport (bumpL m).1) :
        (∀ᶠ y in 𝓝 x, field (airyZ (bumpL m)) y = 0) ∧
        (∀ᶠ y in 𝓝 x, field (momZ (bumpL m)) y = 0) := by
      constructor <;> filter_upwards [(isClosed_tsupport (bumpL m).1).isOpen_compl.mem_nhds hx] with y hy
      · have h0 : (airyZ (bumpL m)).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (airyZ_tsupport _ hm)
        change ((airyZ (bumpL m)).1 y).val = 0; rw [h0]; rfl
      · have h0 : (momZ (bumpL m)).1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (momZ_tsupport _ hm)
        change ((momZ (bumpL m)).1 y).val = 0; rw [h0]; rfl
    by_cases hR : ∃ m₀ : Fin 21, x ∈ tsupport (bumpR m₀).1
    · obtain ⟨m₀, hm₀⟩ := hR
      have hnotR : ∀ m : Fin 21, m ≠ m₀ → x ∉ tsupport (bumpR m).1 := fun m hne =>
        Set.disjoint_left.mp (bumpR_disjoint hne.symm) hm₀
      have hnotL : ∀ m : Fin 21, x ∉ tsupport (bumpL m).1 := fun m =>
        Set.disjoint_left.mp (bumpR_bumpL_disjoint m₀ m) hm₀
      have hevH : field H =ᶠ[𝓝 x] cR m₀ • field (airyY (bumpR m₀)) := by
        have h1 : ∀ᶠ y in 𝓝 x, ∀ m ∈ Finset.univ.erase m₀, field (airyY (bumpR m)) y = 0 :=
          eventually_finset_forall _ fun m hm => (hvanR m (hnotR m (Finset.ne_of_mem_erase hm))).1
        have h2 : ∀ᶠ y in 𝓝 x, ∀ m ∈ (Finset.univ : Finset (Fin 21)), field (airyZ (bumpL m)) y = 0 :=
          eventually_finset_forall _ fun m _ => (hvanL m (hnotL m)).1
        filter_upwards [h1, h2] with y hy1 hy2
        change field ((∑ m : Fin 21, cR m • airyY (bumpR m)) + (∑ m : Fin 21, cL m • airyZ (bumpL m))) y = _
        rw [field_add, field_sum, field_sum]
        have hsR : ∑ m : Fin 21, field (cR m • airyY (bumpR m)) y = cR m₀ • field (airyY (bumpR m₀)) y := by
          rw [Finset.sum_eq_single m₀]
          · rfl
          · intro m _ hne; rw [field_smul, hy1 m (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsL : ∑ m : Fin 21, field (cL m • airyZ (bumpL m)) y = 0 :=
          Finset.sum_eq_zero fun m _ => by rw [field_smul, hy2 m (Finset.mem_univ _), smul_zero]
        rw [hsR, hsL, add_zero]; rfl
      have hevP : field P =ᶠ[𝓝 x] (β 0 * cR m₀) • field (momY (bumpR m₀)) := by
        have h1 : ∀ᶠ y in 𝓝 x, ∀ m ∈ Finset.univ.erase m₀, field (momY (bumpR m)) y = 0 :=
          eventually_finset_forall _ fun m hm => (hvanR m (hnotR m (Finset.ne_of_mem_erase hm))).2
        have h2 : ∀ᶠ y in 𝓝 x, ∀ m ∈ (Finset.univ : Finset (Fin 21)), field (momZ (bumpL m)) y = 0 :=
          eventually_finset_forall _ fun m _ => (hvanL m (hnotL m)).2
        filter_upwards [h1, h2] with y hy1 hy2
        change field (β 0 • (∑ m : Fin 21, cR m • momY (bumpR m)) +
          β 1 • (∑ m : Fin 21, cL m • momZ (bumpL m))) y = _
        rw [field_add, field_smul, field_smul, field_sum, field_sum]
        have hsR : ∑ m : Fin 21, field (cR m • momY (bumpR m)) y = cR m₀ • field (momY (bumpR m₀)) y := by
          rw [Finset.sum_eq_single m₀]
          · rfl
          · intro m _ hne; rw [field_smul, hy1 m (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsL : ∑ m : Fin 21, field (cL m • momZ (bumpL m)) y = 0 :=
          Finset.sum_eq_zero fun m _ => by rw [field_smul, hy2 m (Finset.mem_univ _), smul_zero]
        rw [hsR, hsL, smul_zero, add_zero, smul_smul]; rfl
      rw [secondVarMom_of_eventually_smul hevH hevP]
      have hsumR : ∑ m : Fin 21, (cR m ^ 2 * β 0) *
          secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x j =
          (cR m₀ ^ 2 * β 0) * secondVarMom (field (airyY (bumpR m₀))) (field (momY (bumpR m₀))) x j := by
        rw [Finset.sum_eq_single m₀]
        · intro m _ hne
          rw [secondVarMom_zero_of_notMem fun hm => hnotR m hne (airyY_tsupport _ hm), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsumL : ∑ m : Fin 21, (cL m ^ 2 * β 1) *
          secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x j = 0 :=
        Finset.sum_eq_zero fun m _ => by
          rw [secondVarMom_zero_of_notMem fun hm => hnotL m (airyZ_tsupport _ hm), mul_zero]
      rw [hsumR, hsumL, add_zero]; ring
    · push Not at hR
      by_cases hL : ∃ m₀ : Fin 21, x ∈ tsupport (bumpL m₀).1
      · obtain ⟨m₀, hm₀⟩ := hL
        have hnotL : ∀ m : Fin 21, m ≠ m₀ → x ∉ tsupport (bumpL m).1 := fun m hne =>
          Set.disjoint_left.mp (bumpL_disjoint hne.symm) hm₀
        have hevH : field H =ᶠ[𝓝 x] cL m₀ • field (airyZ (bumpL m₀)) := by
          have h1 : ∀ᶠ y in 𝓝 x, ∀ m ∈ (Finset.univ : Finset (Fin 21)), field (airyY (bumpR m)) y = 0 :=
            eventually_finset_forall _ fun m _ => (hvanR m (hR m)).1
          have h2 : ∀ᶠ y in 𝓝 x, ∀ m ∈ Finset.univ.erase m₀, field (airyZ (bumpL m)) y = 0 :=
            eventually_finset_forall _ fun m hm => (hvanL m (hnotL m (Finset.ne_of_mem_erase hm))).1
          filter_upwards [h1, h2] with y hy1 hy2
          change field ((∑ m : Fin 21, cR m • airyY (bumpR m)) + (∑ m : Fin 21, cL m • airyZ (bumpL m))) y = _
          rw [field_add, field_sum, field_sum]
          have hsR : ∑ m : Fin 21, field (cR m • airyY (bumpR m)) y = 0 :=
            Finset.sum_eq_zero fun m _ => by rw [field_smul, hy1 m (Finset.mem_univ _), smul_zero]
          have hsL : ∑ m : Fin 21, field (cL m • airyZ (bumpL m)) y = cL m₀ • field (airyZ (bumpL m₀)) y := by
            rw [Finset.sum_eq_single m₀]
            · rfl
            · intro m _ hne; rw [field_smul, hy2 m (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), smul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsR, hsL, zero_add]; rfl
        have hevP : field P =ᶠ[𝓝 x] (β 1 * cL m₀) • field (momZ (bumpL m₀)) := by
          have h1 : ∀ᶠ y in 𝓝 x, ∀ m ∈ (Finset.univ : Finset (Fin 21)), field (momY (bumpR m)) y = 0 :=
            eventually_finset_forall _ fun m _ => (hvanR m (hR m)).2
          have h2 : ∀ᶠ y in 𝓝 x, ∀ m ∈ Finset.univ.erase m₀, field (momZ (bumpL m)) y = 0 :=
            eventually_finset_forall _ fun m hm => (hvanL m (hnotL m (Finset.ne_of_mem_erase hm))).2
          filter_upwards [h1, h2] with y hy1 hy2
          change field (β 0 • (∑ m : Fin 21, cR m • momY (bumpR m)) +
            β 1 • (∑ m : Fin 21, cL m • momZ (bumpL m))) y = _
          rw [field_add, field_smul, field_smul, field_sum, field_sum]
          have hsR : ∑ m : Fin 21, field (cR m • momY (bumpR m)) y = 0 :=
            Finset.sum_eq_zero fun m _ => by rw [field_smul, hy1 m (Finset.mem_univ _), smul_zero]
          have hsL : ∑ m : Fin 21, field (cL m • momZ (bumpL m)) y = cL m₀ • field (momZ (bumpL m₀)) y := by
            rw [Finset.sum_eq_single m₀]
            · rfl
            · intro m _ hne; rw [field_smul, hy2 m (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), smul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsR, hsL, smul_zero, zero_add, smul_smul]; rfl
        rw [secondVarMom_of_eventually_smul hevH hevP]
        have hsumR : ∑ m : Fin 21, (cR m ^ 2 * β 0) *
            secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            rw [secondVarMom_zero_of_notMem fun hm => hR m (airyY_tsupport _ hm), mul_zero]
        have hsumL : ∑ m : Fin 21, (cL m ^ 2 * β 1) *
            secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x j =
            (cL m₀ ^ 2 * β 1) * secondVarMom (field (airyZ (bumpL m₀))) (field (momZ (bumpL m₀))) x j := by
          rw [Finset.sum_eq_single m₀]
          · intro m _ hne
            rw [secondVarMom_zero_of_notMem fun hm => hnotL m hne (airyZ_tsupport _ hm), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsumR, hsumL, zero_add]; ring
      · push Not at hL

        have hevH : field H =ᶠ[𝓝 x] (0 : ℝ) • field H := by
          have h1 : ∀ᶠ y in 𝓝 x, ∀ m ∈ (Finset.univ : Finset (Fin 21)), field (airyY (bumpR m)) y = 0 :=
            eventually_finset_forall _ fun m _ => (hvanR m (hR m)).1
          have h2 : ∀ᶠ y in 𝓝 x, ∀ m ∈ (Finset.univ : Finset (Fin 21)), field (airyZ (bumpL m)) y = 0 :=
            eventually_finset_forall _ fun m _ => (hvanL m (hL m)).1
          filter_upwards [h1, h2] with y hy1 hy2
          change field ((∑ m : Fin 21, cR m • airyY (bumpR m)) + (∑ m : Fin 21, cL m • airyZ (bumpL m))) y = _
          rw [field_add, field_sum, field_sum]
          have hsR : ∑ m : Fin 21, field (cR m • airyY (bumpR m)) y = 0 :=
            Finset.sum_eq_zero fun m _ => by rw [field_smul, hy1 m (Finset.mem_univ _), smul_zero]
          have hsL : ∑ m : Fin 21, field (cL m • airyZ (bumpL m)) y = 0 :=
            Finset.sum_eq_zero fun m _ => by rw [field_smul, hy2 m (Finset.mem_univ _), smul_zero]
          rw [hsR, hsL, add_zero, zero_smul]; rfl
        have hevP : field P =ᶠ[𝓝 x] (1 : ℝ) • field P := by
          filter_upwards with y; simp
        rw [secondVarMom_of_eventually_smul hevH hevP, zero_mul, zero_mul]
        have hsumR : ∑ m : Fin 21, (cR m ^ 2 * β 0) *
            secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            rw [secondVarMom_zero_of_notMem fun hm => hR m (airyY_tsupport _ hm), mul_zero]
        have hsumL : ∑ m : Fin 21, (cL m ^ 2 * β 1) *
            secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            rw [secondVarMom_zero_of_notMem fun hm => hL m (airyZ_tsupport _ hm), mul_zero]
        rw [hsumR, hsumL, add_zero]

  have hint_ball (j : Fin 3) :
      ∫ x in unitBall, secondVarMom (field H) (field P) x j =
        (∑ m : Fin 21, (cR m ^ 2 * β 0) *
          ∫ x, secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x j) +
        (∑ m : Fin 21, (cL m ^ 2 * β 1) *
          ∫ x, secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x j) := by
    simp_rw [hpt j]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have hiR : Integrable (fun x => ∑ m : Fin 21, (cR m ^ 2 * β 0) *
          secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x j) volume :=
        integrable_finsetSum _ fun m _ => (secondVarMom_integrable _ _ j).const_mul _
      have hiL : Integrable (fun x => ∑ m : Fin 21, (cL m ^ 2 * β 1) *
          secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x j) volume :=
        integrable_finsetSum _ fun m _ => (secondVarMom_integrable _ _ j).const_mul _
      rw [integral_add hiR hiL,
        integral_finsetSum _ fun m _ => (secondVarMom_integrable _ _ j).const_mul _,
        integral_finsetSum _ fun m _ => (secondVarMom_integrable _ _ j).const_mul _]
      congr 1 <;> exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    · intro x hx
      have hsumR : ∑ m : Fin 21, (cR m ^ 2 * β 0) *
          secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x j = 0 :=
        Finset.sum_eq_zero fun m _ => by
          have hn : x ∉ tsupport (bumpR m).1 := fun hm => hx (CcInfB.tsupport_subset (bumpR m) hm)
          rw [secondVarMom_zero_of_notMem fun hm => hn (airyY_tsupport _ hm), mul_zero]
      have hsumL : ∑ m : Fin 21, (cL m ^ 2 * β 1) *
          secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x j = 0 :=
        Finset.sum_eq_zero fun m _ => by
          have hn : x ∉ tsupport (bumpL m).1 := fun hm => hx (CcInfB.tsupport_subset (bumpL m) hm)
          rw [secondVarMom_zero_of_notMem fun hm => hn (airyZ_tsupport _ hm), mul_zero]
      rw [hsumR, hsumL, add_zero]
  obtain ⟨ht0, ht1⟩ := transverseMeans_flatQuad_insert H P
  funext i; fin_cases i <;> dsimp
  · rw [ht0, hint_ball 1]
    have hR_val (m : Fin 21) :
        ∫ x, secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x 1 = -gammaZero := by
      rw [integral_secondVarMom_airyY_one, bumpR, airyY_energy_eq_airyZ_stdBump, neg_mul]; rfl
    have hL_val (m : Fin 21) :
        ∫ x, secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x 1 = 0 :=
      integral_secondVarMom_airyZ_one_of_even _ (stdBump_even_two (centerL_norm_le m) rfl)
    simp_rw [hR_val, hL_val, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
    rw [hcR]; simp [mul_comm]
  · rw [ht1, hint_ball 2]
    have hR_val (m : Fin 21) :
        ∫ x, secondVarMom (field (airyY (bumpR m))) (field (momY (bumpR m))) x 2 = 0 :=
      integral_secondVarMom_airyY_two_of_even _ (stdBump_even_one (centerR_norm_le m) rfl)
    have hL_val (m : Fin 21) :
        ∫ x, secondVarMom (field (airyZ (bumpL m))) (field (momZ (bumpL m))) x 2 = -gammaZero := by
      rw [integral_secondVarMom_airyZ_two, bumpL, airyZ_energy_eq_stdBump, neg_mul]; rfl
    simp_rw [hR_val, hL_val, mul_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_mul]
    rw [hcL]; simp [mul_comm]

private lemma exists_unit_ker_21
    (T : (Fin 21 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ) × (Fin 10 → ℝ)) :
    ∃ c : Fin 21 → ℝ, (∑ m : Fin 21, (c m) ^ 2 = 1) ∧ T c = 0 := by
  have hlt : Module.finrank ℝ ((Fin 10 → ℝ) × (Fin 10 → ℝ)) < Module.finrank ℝ (Fin 21 → ℝ) := by
    simp [Module.finrank_prod]
  have hne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hss_pos : 0 < ∑ m : Fin 21, (c₀ m) ^ 2 := by
    have hnn : 0 ≤ ∑ m : Fin 21, (c₀ m) ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg (c₀ m)
    rcases hnn.lt_or_eq with hp | hz
    · exact hp
    · exfalso; apply hc₀_ne; funext m
      have h0 : (c₀ m) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (c₀ k)).mp hz.symm m (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp h0
  let s : ℝ := Real.sqrt (∑ m : Fin 21, (c₀ m) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hss_pos
  refine ⟨s⁻¹ • c₀, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hsq : s ^ 2 = ∑ m : Fin 21, (c₀ m) ^ 2 := Real.sq_sqrt hss_pos.le
    rw [← hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne')]
  · rw [map_smul, LinearMap.mem_ker.mp hc₀_mem, smul_zero]

theorem exists_kernel_modes :
    ∃ C₀ C₁ η_k : ℝ, 1 ≤ C₀ ∧ 1 ≤ C₁ ∧ 0 < η_k ∧ η_k ≤ 1 / 2 ∧
      ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η_k →
        ∃ (H₀ P₁₀ P₂₀ : Tests) (h p₁ p₂ : X),
          L t r h = 0 ∧ L t r p₁ = 0 ∧ L t r p₂ = 0 ∧
          ‖Dilation.insert H₀‖ ≤ C₀ ∧ ‖Dilation.insert P₁₀‖ ≤ C₀ ∧ ‖Dilation.insert P₂₀‖ ≤ C₀ ∧
          ‖h - Dilation.insert H₀‖ ≤ C₁ * r ∧
          ‖p₁ - Dilation.insert P₁₀‖ ≤ C₁ * r ∧
          ‖p₂ - Dilation.insert P₂₀‖ ≤ C₁ * r ∧
          ∀ β : Fin 2 → ℝ,
            transverseMeans (flatQuad (Dilation.insert H₀ +
              β 0 • Dilation.insert P₁₀ + β 1 • Dilation.insert P₂₀)) = (-gammaZero) • β := by
  obtain ⟨C_ri, δ_ri, hCri, hδri, hδri_half, hri⟩ := CostLaw.right_inverse
  obtain ⟨C_p, hCp, hpert⟩ := Shrinking.uniform_perturbation
  let M_HR : ℝ := ∑ m : Fin 21, ‖Dilation.insert (airyY (bumpR m), 0)‖
  let M_HL : ℝ := ∑ m : Fin 21, ‖Dilation.insert (airyZ (bumpL m), 0)‖
  let M_PR : ℝ := ∑ m : Fin 21, ‖Dilation.insert (0, momY (bumpR m))‖
  let M_PL : ℝ := ∑ m : Fin 21, ‖Dilation.insert (0, momZ (bumpL m))‖
  let C₀ : ℝ := max 1 (max (M_HR + M_HL) (max M_PR M_PL))
  let C₁ : ℝ := max 1 (14 * C_ri ^ 3 * C_p * C₀)
  refine ⟨C₀, C₁, δ_ri, le_max_left _ _, le_max_left _ _, hδri, hδri_half, fun t r ht hr hr' => ?_⟩
  have hr_half : |r| ≤ 1 / 2 := by rw [abs_of_pos hr]; exact hr'.trans hδri_half
  obtain ⟨R, hR⟩ := hri t r ht hr hr'

  let TR : (Fin 21 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ) × (Fin 10 → ℝ) :=
    { toFun := fun c =>
        (Frames.system t r (L t r (∑ m : Fin 21, c m • Dilation.insert (airyY (bumpR m), 0))),
         Frames.system t r (L t r (∑ m : Fin 21, c m • Dilation.insert (0, momY (bumpR m)))))
      map_add' := fun a b =>
        Prod.ext
          (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, Prod.fst_add])
          (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, Prod.snd_add])
      map_smul' := fun s a =>
        Prod.ext
          (by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            RingHom.id_apply]; rfl)
          (by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            RingHom.id_apply]; rfl) }
  let TL : (Fin 21 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ) × (Fin 10 → ℝ) :=
    { toFun := fun c =>
        (Frames.system t r (L t r (∑ m : Fin 21, c m • Dilation.insert (airyZ (bumpL m), 0))),
         Frames.system t r (L t r (∑ m : Fin 21, c m • Dilation.insert (0, momZ (bumpL m)))))
      map_add' := fun a b =>
        Prod.ext
          (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, Prod.fst_add])
          (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, Prod.snd_add])
      map_smul' := fun s a =>
        Prod.ext
          (by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            RingHom.id_apply]; rfl)
          (by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            RingHom.id_apply]; rfl) }
  obtain ⟨cR, hcR_sq, hcR_ker⟩ := exists_unit_ker_21 TR
  obtain ⟨cL, hcL_sq, hcL_ker⟩ := exists_unit_ker_21 TL
  have hcR_le (m : Fin 21) : |cR m| ≤ 1 := by
    have h1 : (cR m) ^ 2 ≤ 1 := by
      rw [← hcR_sq]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (cR k)) (Finset.mem_univ m)
    nlinarith [sq_abs (cR m), abs_nonneg (cR m)]
  have hcL_le (m : Fin 21) : |cL m| ≤ 1 := by
    have h1 : (cL m) ^ 2 ≤ 1 := by
      rw [← hcL_sq]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (cL k)) (Finset.mem_univ m)
    nlinarith [sq_abs (cL m), abs_nonneg (cL m)]
  let HR : Test := ∑ m : Fin 21, cR m • airyY (bumpR m)
  let HL : Test := ∑ m : Fin 21, cL m • airyZ (bumpL m)
  let P₁ : Test := ∑ m : Fin 21, cR m • momY (bumpR m)
  let P₂ : Test := ∑ m : Fin 21, cL m • momZ (bumpL m)
  let H₀ : Tests := (HR + HL, 0)
  let P₁₀ : Tests := (0, P₁)
  let P₂₀ : Tests := (0, P₂)
  let h : X := Dilation.insert H₀ - R (L t r (Dilation.insert H₀))
  let p₁ : X := Dilation.insert P₁₀ - R (L t r (Dilation.insert P₁₀))
  let p₂ : X := Dilation.insert P₂₀ - R (L t r (Dilation.insert P₂₀))

  have hins_sumL {f : Fin 21 → Test} (a : Fin 21 → ℝ) :
      Dilation.insert (∑ m : Fin 21, a m • f m, 0) =
        ∑ m : Fin 21, a m • Dilation.insert (f m, 0) := by
    have h0 : ∀ s : Finset (Fin 21),
        Dilation.insert (∑ m ∈ s, a m • f m, 0) = ∑ m ∈ s, a m • Dilation.insert (f m, 0) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp [Dilation.insert, Shrinking.test]
      | cons k s hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        simp [Dilation.insert, Shrinking.test]
    exact h0 Finset.univ
  have hins_sumR {f : Fin 21 → Test} (a : Fin 21 → ℝ) :
      Dilation.insert (0, ∑ m : Fin 21, a m • f m) =
        ∑ m : Fin 21, a m • Dilation.insert (0, f m) := by
    have h0 : ∀ s : Finset (Fin 21),
        Dilation.insert (0, ∑ m ∈ s, a m • f m) = ∑ m ∈ s, a m • Dilation.insert (0, f m) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp [Dilation.insert, Shrinking.test]
      | cons k s hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        simp [Dilation.insert, Shrinking.test]
    exact h0 Finset.univ
  have hins_H₀ : Dilation.insert H₀ =
      (∑ m : Fin 21, cR m • Dilation.insert (airyY (bumpR m), 0)) +
      (∑ m : Fin 21, cL m • Dilation.insert (airyZ (bumpL m), 0)) := by
    have hsplit : H₀ = (HR, 0) + (HL, 0) := by ext <;> simp [H₀]
    rw [hsplit, insert_add, hins_sumL, hins_sumL]
  have hins_P₁₀ : Dilation.insert P₁₀ = ∑ m : Fin 21, cR m • Dilation.insert (0, momY (bumpR m)) :=
    hins_sumR cR
  have hins_P₂₀ : Dilation.insert P₂₀ = ∑ m : Fin 21, cL m • Dilation.insert (0, momZ (bumpL m)) :=
    hins_sumR cL

  have hnorm_H₀ : ‖Dilation.insert H₀‖ ≤ C₀ := by
    rw [hins_H₀]
    have h1 : ‖∑ m : Fin 21, cR m • Dilation.insert (airyY (bumpR m), 0)‖ ≤ M_HR :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hcR_le m))
    have h2 : ‖∑ m : Fin 21, cL m • Dilation.insert (airyZ (bumpL m), 0)‖ ≤ M_HL :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hcL_le m))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hnorm_P₁₀ : ‖Dilation.insert P₁₀‖ ≤ C₀ := by
    rw [hins_P₁₀]
    have h1 : ‖∑ m : Fin 21, cR m • Dilation.insert (0, momY (bumpR m))‖ ≤ M_PR :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hcR_le m))
    exact h1.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hnorm_P₂₀ : ‖Dilation.insert P₂₀‖ ≤ C₀ := by
    rw [hins_P₂₀]
    have h1 : ‖∑ m : Fin 21, cL m • Dilation.insert (0, momZ (bumpL m))‖ ≤ M_PL :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hcL_le m))
    exact h1.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

  have hflat_H₀ : Shrinking.flat (Dilation.insert H₀) = 0 := by
    rw [hins_H₀, map_add, map_sum, map_sum]
    rw [Finset.sum_eq_zero fun m _ => by rw [map_smul, flat_airyY_zero, smul_zero],
      Finset.sum_eq_zero fun m _ => by rw [map_smul, flat_airyZ_zero, smul_zero], add_zero]
  have hflat_P₁₀ : Shrinking.flat (Dilation.insert P₁₀) = 0 := by
    rw [hins_P₁₀, map_sum]
    exact Finset.sum_eq_zero fun m _ => by rw [map_smul, flat_momY_zero, smul_zero]
  have hflat_P₂₀ : Shrinking.flat (Dilation.insert P₂₀) = 0 := by
    rw [hins_P₂₀, map_sum]
    exact Finset.sum_eq_zero fun m _ => by rw [map_smul, flat_momZ_zero, smul_zero]

  have hQ_zero {z : X} (hsys : Frames.system t r (L t r z) = 0) : CostLaw.Q t r (L t r z) = 0 := by
    funext k
    rw [CostLaw.read_Q]
    have hk : Frames.pairing (Frames.frame k) t r (L t r z) = 0 := congrFun hsys k
    rw [hk, zero_div]; rfl
  have hsys_H₀ : Frames.system t r (L t r (Dilation.insert H₀)) = 0 := by
    rw [hins_H₀, map_add, map_add]
    have h1 : Frames.system t r (L t r (∑ m : Fin 21, cR m • Dilation.insert (airyY (bumpR m), 0))) = 0 :=
      congrArg Prod.fst hcR_ker
    have h2 : Frames.system t r (L t r (∑ m : Fin 21, cL m • Dilation.insert (airyZ (bumpL m), 0))) = 0 :=
      congrArg Prod.fst hcL_ker
    rw [h1, h2, add_zero]
  have hsys_P₁₀ : Frames.system t r (L t r (Dilation.insert P₁₀)) = 0 := by
    rw [hins_P₁₀]; exact congrArg Prod.snd hcR_ker
  have hsys_P₂₀ : Frames.system t r (L t r (Dilation.insert P₂₀)) = 0 := by
    rw [hins_P₂₀]; exact congrArg Prod.snd hcL_ker

  have hproj_bd {z : X} (hfz : Shrinking.flat z = 0) (hsz : Frames.system t r (L t r z) = 0)
      (hnz : ‖z‖ ≤ C₀) : ‖(z - R (L t r z)) - z‖ ≤ C₁ * r := by
    rw [sub_sub_cancel_left, norm_neg]
    have hLz : ‖L t r z‖ ≤ C_p * r * C₀ := by
      have heq : L t r z = (L t r - Shrinking.flat) z := by simp [hfz]
      rw [heq]
      calc ‖(L t r - Shrinking.flat) z‖
          ≤ ‖L t r - Shrinking.flat‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
        _ ≤ (C_p * |r|) * C₀ := mul_le_mul (hpert t r ht hr_half) hnz (norm_nonneg z) (by positivity)
        _ = C_p * r * C₀ := by rw [abs_of_pos hr]
    calc ‖R (L t r z)‖
        ≤ 14 * C_ri ^ 3 * (‖L t r z‖ + ‖CostLaw.Q t r (L t r z)‖) := hR.upper _
      _ = 14 * C_ri ^ 3 * ‖L t r z‖ := by rw [hQ_zero hsz, norm_zero, add_zero]
      _ ≤ 14 * C_ri ^ 3 * (C_p * r * C₀) := mul_le_mul_of_nonneg_left hLz (by positivity)
      _ = (14 * C_ri ^ 3 * C_p * C₀) * r := by ring
      _ ≤ C₁ * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
  refine ⟨H₀, P₁₀, P₂₀, h, p₁, p₂,
    by simp [h, hR.right], by simp [p₁, hR.right], by simp [p₂, hR.right],
    hnorm_H₀, hnorm_P₁₀, hnorm_P₂₀,
    hproj_bd hflat_H₀ hsys_H₀ hnorm_H₀,
    hproj_bd hflat_P₁₀ hsys_P₁₀ hnorm_P₁₀,
    hproj_bd hflat_P₂₀ hsys_P₂₀ hnorm_P₂₀,
    fun β => transverseMeans_flatQuad_42 cR cL hcR_sq hcL_sq β⟩

private lemma repair_T1_zero
    {M : Y →L[ℝ] (Fin 2 → ℝ)} {N E : X → Y} {v₀ : (Fin 2 → ℝ) → X} {δu u : (Fin 2 → ℝ) × X → X}
    {f : Y} {C_Q C₃ C₀ C_δ Cv Cu Λ_β C_lip_u C_T1 r s a ε_f δ₁ : ℝ}
    (hCQ_pos : 0 < C_Q) (hC₃_pos : 0 < C₃) (hC₀_pos : 0 < C₀) (hCδ_pos : 0 < C_δ)
    (hCv_pos : 0 < Cv) (hCu_pos : 0 < Cu) (hΛβ_pos : 0 < Λ_β) (hClipu_pos : 0 < C_lip_u)
    (hCT1_pos : 0 < C_T1) (hr : 0 < r) (hs_pos : 0 < s) (ha_pos : 0 < a) (hεf_pos : 0 < ε_f)
    (hδ₁ : 0 < δ₁)
    (hΛβ_eq : Λ_β = 4 * ‖M‖ / gammaZero + 1)
    (hCu_eq : Cu = Cv + 1)
    (hCT1_eq : C_T1 = (‖M‖ / (gammaZero * Λ_β)) *
      (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2 + 2 * Cu * C_δ) +
        C₃ * (Cu + Cu ^ 2) * (Cu + C_lip_u)) + 1)
    (hsa2 : s * a ^ 2 = ‖f‖)
    (hr_CT1 : r ≤ 1 / (8 * C_T1)) (hεf_CT1 : ε_f ≤ 1 / (8 * C_T1))
    (hsa_le_εf : s * a ≤ ε_f) (hCδ_small : C_δ * (r + ε_f) ≤ 1)
    (hB_bd : ∀ x y : X, ‖flatBilin x y‖ ≤ C_Q * ‖x‖ * ‖y‖)
    (hN_split : ∀ x, N x = s • flatQuad x + E x)
    (hu_split : u 0 = v₀ 0 + δu 0)
    (hu0_lt : ‖s • u 0‖ < δ₁)
    (hv0 : ‖v₀ 0‖ ≤ Cv * a) (hδ0 : ‖δu 0‖ ≤ C_δ * (r + ε_f) * a) (hu0 : ‖u 0‖ ≤ Cu * a)
    (hE_zero : E 0 = 0)
    (hE_lip : ∀ {x y : X}, ‖s • x‖ < δ₁ → ‖s • y‖ < δ₁ →
      ‖E x - E y‖ ≤ C₃ * (r * max ‖x‖ ‖y‖ + s * (max ‖x‖ ‖y‖) ^ 2) * s * ‖x - y‖) :
    ‖(s * gammaZero * Λ_β * a ^ 2)⁻¹ • (M (N (u 0) - s • flatQuad (v₀ 0)) - M f)‖ ≤ 1 / 2 := by
  have hγ : 0 < gammaZero := gammaZero_pos
  have hden : 0 < s * gammaZero * Λ_β * a ^ 2 := by positivity
  have hdiff0 : N (u 0) - s • flatQuad (v₀ 0) =
      s • ((2 : ℝ) • flatBilin (v₀ 0) (δu 0) + flatQuad (δu 0)) + E (u 0) := by
    rw [hN_split (u 0), hu_split]
    have h2 := flatQuad_add_sub (v₀ 0) (δu 0)
    rw [show flatQuad (v₀ 0 + δu 0) = flatQuad (v₀ 0) + ((2 : ℝ) • flatBilin (v₀ 0) (δu 0) + flatQuad (δu 0)) by
      rw [← h2]; abel, smul_add]
    abel
  have hflat_sq (z : X) : ‖flatQuad z‖ ≤ C_Q * ‖z‖ ^ 2 := by
    rw [flatQuad_eq_flatBilin, sq, ← mul_assoc]; exact hB_bd z z
  have hE0 : ‖E (u 0)‖ ≤ C₃ * (r * (Cu * a) + s * (Cu * a) ^ 2) * s * (Cu * a) := by
    have h1 := hE_lip hu0_lt (by rw [smul_zero, norm_zero]; exact hδ₁)
    rw [hE_zero, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _)] at h1
    exact h1.trans (by gcongr)
  have hB0_bd : ‖(2 : ℝ) • flatBilin (v₀ 0) (δu 0) + flatQuad (δu 0)‖ ≤
      C_Q * (2 * Cu * C_δ) * (r + ε_f) * a ^ 2 := by
    have h1 : ‖(2 : ℝ) • flatBilin (v₀ 0) (δu 0)‖ ≤ 2 * C_Q * (Cv * a) * (C_δ * (r + ε_f) * a) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * ‖flatBilin (v₀ 0) (δu 0)‖ ≤ 2 * (C_Q * ‖v₀ 0‖ * ‖δu 0‖) :=
            mul_le_mul_of_nonneg_left (hB_bd _ _) (by norm_num)
        _ ≤ 2 * (C_Q * (Cv * a) * (C_δ * (r + ε_f) * a)) := by gcongr
        _ = 2 * C_Q * (Cv * a) * (C_δ * (r + ε_f) * a) := by ring
    have h2 : ‖flatQuad (δu 0)‖ ≤ C_Q * (C_δ * (r + ε_f) * a) ^ 2 :=
      (hflat_sq _).trans (by gcongr)
    calc ‖(2 : ℝ) • flatBilin (v₀ 0) (δu 0) + flatQuad (δu 0)‖
        ≤ ‖(2 : ℝ) • flatBilin (v₀ 0) (δu 0)‖ + ‖flatQuad (δu 0)‖ := norm_add_le _ _
      _ ≤ 2 * C_Q * (Cv * a) * (C_δ * (r + ε_f) * a) + C_Q * (C_δ * (r + ε_f) * a) ^ 2 :=
          add_le_add h1 h2
      _ ≤ C_Q * (2 * Cu * C_δ) * (r + ε_f) * a ^ 2 := by
          have hCδ_sq : (C_δ * (r + ε_f)) ^ 2 ≤ C_δ * (r + ε_f) := by
            rw [sq]; exact mul_le_of_le_one_left (by positivity) hCδ_small
          have h2' : C_Q * (C_δ * (r + ε_f) * a) ^ 2 ≤ C_Q * (C_δ * (r + ε_f)) * a ^ 2 := by
            calc C_Q * (C_δ * (r + ε_f) * a) ^ 2
                = C_Q * (C_δ * (r + ε_f)) ^ 2 * a ^ 2 := by ring
              _ ≤ C_Q * (C_δ * (r + ε_f)) * a ^ 2 := by gcongr
          have hCvCu : 2 * Cv + 1 ≤ 2 * Cu := by linarith only [hCu_eq]
          calc 2 * C_Q * (Cv * a) * (C_δ * (r + ε_f) * a) + C_Q * (C_δ * (r + ε_f) * a) ^ 2
              ≤ 2 * C_Q * (Cv * a) * (C_δ * (r + ε_f) * a) + C_Q * (C_δ * (r + ε_f)) * a ^ 2 :=
                add_le_add le_rfl h2'
            _ = (2 * Cv + 1) * (C_Q * C_δ * (r + ε_f) * a ^ 2) := by ring
            _ ≤ (2 * Cu) * (C_Q * C_δ * (r + ε_f) * a ^ 2) :=
                mul_le_mul_of_nonneg_right hCvCu (by positivity)
            _ = C_Q * (2 * Cu * C_δ) * (r + ε_f) * a ^ 2 := by ring
  have hres0 : ‖N (u 0) - s • flatQuad (v₀ 0)‖ ≤
      (C_Q * (2 * Cu * C_δ) + C₃ * (Cu + Cu ^ 2) * Cu) * (r + ε_f) * (s * a ^ 2) := by
    rw [hdiff0]
    calc ‖s • ((2 : ℝ) • flatBilin (v₀ 0) (δu 0) + flatQuad (δu 0)) + E (u 0)‖
        ≤ ‖s • ((2 : ℝ) • flatBilin (v₀ 0) (δu 0) + flatQuad (δu 0))‖ + ‖E (u 0)‖ :=
          norm_add_le _ _
      _ ≤ s * (C_Q * (2 * Cu * C_δ) * (r + ε_f) * a ^ 2) +
            C₃ * (r * (Cu * a) + s * (Cu * a) ^ 2) * s * (Cu * a) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          exact add_le_add (mul_le_mul_of_nonneg_left hB0_bd hs_pos.le) hE0
      _ ≤ (C_Q * (2 * Cu * C_δ) + C₃ * (Cu + Cu ^ 2) * Cu) * (r + ε_f) * (s * a ^ 2) := by
          have hsa_eq : C₃ * (r * (Cu * a) + s * (Cu * a) ^ 2) * s * (Cu * a) =
              C₃ * (r * Cu + (s * a) * Cu ^ 2) * Cu * (s * a ^ 2) := by ring
          rw [hsa_eq]
          have hstep : r * Cu + (s * a) * Cu ^ 2 ≤ (Cu + Cu ^ 2) * (r + ε_f) := by
            have h1 : r * Cu ≤ r * (Cu + Cu ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Cu)) hr.le
            have h2 : (s * a) * Cu ^ 2 ≤ ε_f * (Cu + Cu ^ 2) :=
              mul_le_mul hsa_le_εf (le_add_of_nonneg_left hCu_pos.le) (sq_nonneg Cu) hεf_pos.le
            exact (add_le_add h1 h2).trans_eq (by ring)
          have hE' : C₃ * (r * Cu + (s * a) * Cu ^ 2) * Cu * (s * a ^ 2) ≤
              C₃ * ((Cu + Cu ^ 2) * (r + ε_f)) * Cu * (s * a ^ 2) := by gcongr
          calc s * (C_Q * (2 * Cu * C_δ) * (r + ε_f) * a ^ 2) +
                C₃ * (r * Cu + (s * a) * Cu ^ 2) * Cu * (s * a ^ 2)
              ≤ s * (C_Q * (2 * Cu * C_δ) * (r + ε_f) * a ^ 2) +
                C₃ * ((Cu + Cu ^ 2) * (r + ε_f)) * Cu * (s * a ^ 2) := add_le_add le_rfl hE'
            _ = (C_Q * (2 * Cu * C_δ) + C₃ * (Cu + Cu ^ 2) * Cu) * (r + ε_f) * (s * a ^ 2) := by ring
  have hterm_f : (s * gammaZero * Λ_β * a ^ 2)⁻¹ * ‖M f‖ ≤ 1 / 4 := by
    have h1 : ‖M f‖ ≤ ‖M‖ * (s * a ^ 2) := by rw [hsa2]; exact M.le_opNorm f
    have h2 : 4 * ‖M‖ ≤ gammaZero * Λ_β := by
      rw [hΛβ_eq, mul_add, mul_div_cancel₀ _ hγ.ne', mul_one]; linarith only [hγ]
    rw [inv_mul_le_iff₀ hden]
    calc ‖M f‖ ≤ ‖M‖ * (s * a ^ 2) := h1
      _ ≤ (gammaZero * Λ_β / 4) * (s * a ^ 2) := by gcongr; linarith only [h2]
      _ = s * gammaZero * Λ_β * a ^ 2 * (1 / 4) := by ring
  have hterm_r : (s * gammaZero * Λ_β * a ^ 2)⁻¹ * ‖M (N (u 0) - s • flatQuad (v₀ 0))‖ ≤ 1 / 4 := by
    have hle_CT1 : (‖M‖ / (gammaZero * Λ_β)) *
        (C_Q * (2 * Cu * C_δ) + C₃ * (Cu + Cu ^ 2) * Cu) ≤ C_T1 := by
      rw [hCT1_eq]
      have h1 : C_Q * (2 * Cu * C_δ) ≤
          C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2 + 2 * Cu * C_δ) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hCQ_pos.le
      have h2 : C₃ * (Cu + Cu ^ 2) * Cu ≤ C₃ * (Cu + Cu ^ 2) * (Cu + C_lip_u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hClipu_pos.le) (by positivity)
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans
        (le_add_of_nonneg_right zero_le_one)
    have hsum_small : C_T1 * (r + ε_f) ≤ 1 / 4 := by
      have h1 : C_T1 * r ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hr_CT1 hCT1_pos.le).trans_eq (by field_simp)
      have h2 : C_T1 * ε_f ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hεf_CT1 hCT1_pos.le).trans_eq (by field_simp)
      linarith
    calc (s * gammaZero * Λ_β * a ^ 2)⁻¹ * ‖M (N (u 0) - s • flatQuad (v₀ 0))‖
        ≤ (s * gammaZero * Λ_β * a ^ 2)⁻¹ * (‖M‖ * ‖N (u 0) - s • flatQuad (v₀ 0)‖) :=
          mul_le_mul_of_nonneg_left (M.le_opNorm _) (by positivity)
      _ ≤ (s * gammaZero * Λ_β * a ^ 2)⁻¹ *
            (‖M‖ * ((C_Q * (2 * Cu * C_δ) + C₃ * (Cu + Cu ^ 2) * Cu) * (r + ε_f) * (s * a ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres0 (norm_nonneg M)) (by positivity)
      _ = (‖M‖ / (gammaZero * Λ_β)) * (C_Q * (2 * Cu * C_δ) + C₃ * (Cu + Cu ^ 2) * Cu) * (r + ε_f) := by
          field_simp
      _ ≤ C_T1 * (r + ε_f) := mul_le_mul_of_nonneg_right hle_CT1 (by positivity)
      _ ≤ 1 / 4 := hsum_small
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
  calc (s * gammaZero * Λ_β * a ^ 2)⁻¹ * ‖M (N (u 0) - s • flatQuad (v₀ 0)) - M f‖
      ≤ (s * gammaZero * Λ_β * a ^ 2)⁻¹ * (‖M (N (u 0) - s • flatQuad (v₀ 0))‖ + ‖M f‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = (s * gammaZero * Λ_β * a ^ 2)⁻¹ * ‖M (N (u 0) - s • flatQuad (v₀ 0))‖ +
        (s * gammaZero * Λ_β * a ^ 2)⁻¹ * ‖M f‖ := by ring
    _ ≤ 1 / 4 + 1 / 4 := add_le_add hterm_r hterm_f
    _ = 1 / 2 := by norm_num

private lemma repair_T1_lip
    {M : Y →L[ℝ] (Fin 2 → ℝ)} {N E : X → Y} {v₀ : (Fin 2 → ℝ) → X} {δu u : (Fin 2 → ℝ) × X → X}
    {f : Y} {C_Q C₃ C₀ C_δ Cv Cu Λ_β C_lip_u C_T1 r s a ε_f δ₁ : ℝ}
    {w w' : (Fin 2 → ℝ) × X}
    (hCQ_pos : 0 < C_Q) (hC₃_pos : 0 < C₃) (hC₀_pos : 0 < C₀) (hCδ_pos : 0 < C_δ)
    (hCδ_ge : 1 ≤ C_δ) (hCv_pos : 0 < Cv) (hCu_pos : 0 < Cu) (hΛβ_pos : 0 < Λ_β)
    (hClipu_pos : 0 < C_lip_u) (hCT1_pos : 0 < C_T1)
    (hr : 0 < r) (hs_pos : 0 < s) (ha_pos : 0 < a) (hεf_pos : 0 < ε_f)
    (hCT1_eq : C_T1 = (‖M‖ / (gammaZero * Λ_β)) *
      (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2 + 2 * Cu * C_δ) +
        C₃ * (Cu + Cu ^ 2) * (Cu + C_lip_u)) + 1)
    (hr_CT1 : r ≤ 1 / (8 * C_T1)) (hεf_CT1 : ε_f ≤ 1 / (8 * C_T1))
    (hsa_le_εf : s * a ≤ ε_f) (hCδ_small : C_δ * (r + ε_f) ≤ 1)
    (hB_bd : ∀ x y : X, ‖flatBilin x y‖ ≤ C_Q * ‖x‖ * ‖y‖)
    (hN_split : ∀ x, N x = s • flatQuad x + E x)
    (hu_split : ∀ z, u z = v₀ z.1 + δu z)
    (hsu_w : ‖s • u w‖ < δ₁) (hsu_w' : ‖s • u w'‖ < δ₁)
    (hv_w' : ‖v₀ w'.1‖ ≤ Cv * a)
    (hδ_w : ‖δu w‖ ≤ C_δ * (r + ε_f) * a) (hδ_w' : ‖δu w'‖ ≤ C_δ * (r + ε_f) * a)
    (hu_w : ‖u w‖ ≤ Cu * a) (hu_w' : ‖u w'‖ ≤ Cu * a)
    (hv_lip : ‖v₀ w.1 - v₀ w'.1‖ ≤ 2 * C₀ * Λ_β * a * ‖w - w'‖)
    (hδ_lip : ‖δu w - δu w'‖ ≤ C_δ * (r + ε_f) * a * ‖w - w'‖)
    (hu_lip : ‖u w - u w'‖ ≤ C_lip_u * a * ‖w - w'‖)
    (hE_lip : ∀ {x y : X}, ‖s • x‖ < δ₁ → ‖s • y‖ < δ₁ →
      ‖E x - E y‖ ≤ C₃ * (r * max ‖x‖ ‖y‖ + s * (max ‖x‖ ‖y‖) ^ 2) * s * ‖x - y‖) :
    ‖(s * gammaZero * Λ_β * a ^ 2)⁻¹ • (M (N (u w) - s • flatQuad (v₀ w.1)) - M f) -
      (s * gammaZero * Λ_β * a ^ 2)⁻¹ • (M (N (u w') - s • flatQuad (v₀ w'.1)) - M f)‖ ≤
      ‖w - w'‖ / 2 := by
  have hγ : 0 < gammaZero := gammaZero_pos
  have hden : 0 < s * gammaZero * Λ_β * a ^ 2 := by positivity
  have hsplit_N (z : (Fin 2 → ℝ) × X) :
      N (u z) - s • flatQuad (v₀ z.1) =
        s • ((2 : ℝ) • flatBilin (v₀ z.1) (δu z) + flatQuad (δu z)) + E (u z) := by
    rw [hN_split (u z), hu_split z]
    have h2 := flatQuad_add_sub (v₀ z.1) (δu z)
    rw [show flatQuad (v₀ z.1 + δu z) =
        flatQuad (v₀ z.1) + ((2 : ℝ) • flatBilin (v₀ z.1) (δu z) + flatQuad (δu z)) by
      rw [← h2]; abel, smul_add]
    abel
  have hB_diff :
      ((2 : ℝ) • flatBilin (v₀ w.1) (δu w) + flatQuad (δu w)) -
      ((2 : ℝ) • flatBilin (v₀ w'.1) (δu w') + flatQuad (δu w')) =
      (2 : ℝ) • flatBilin (v₀ w.1 - v₀ w'.1) (δu w) +
      (2 : ℝ) • flatBilin (v₀ w'.1) (δu w - δu w') +
      flatBilin (δu w - δu w') (δu w + δu w') := by
    have h1 : flatBilin (v₀ w.1) (δu w) - flatBilin (v₀ w'.1) (δu w') =
        flatBilin (v₀ w.1 - v₀ w'.1) (δu w) + flatBilin (v₀ w'.1) (δu w - δu w') := by
      rw [flatBilin_sub_left, flatBilin_symm (v₀ w'.1) (δu w - δu w'), flatBilin_sub_left,
        flatBilin_symm (δu w) (v₀ w'.1), flatBilin_symm (δu w') (v₀ w'.1)]
      abel
    rw [show ((2 : ℝ) • flatBilin (v₀ w.1) (δu w) + flatQuad (δu w)) -
          ((2 : ℝ) • flatBilin (v₀ w'.1) (δu w') + flatQuad (δu w')) =
        (2 : ℝ) • (flatBilin (v₀ w.1) (δu w) - flatBilin (v₀ w'.1) (δu w')) +
          (flatQuad (δu w) - flatQuad (δu w')) by rw [smul_sub]; abel,
      h1, smul_add, flatQuad_sub]
  have hB_norm :
      ‖((2 : ℝ) • flatBilin (v₀ w.1) (δu w) + flatQuad (δu w)) -
        ((2 : ℝ) • flatBilin (v₀ w'.1) (δu w') + flatQuad (δu w'))‖ ≤
        C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := by
    rw [hB_diff]
    have ht1 : ‖(2 : ℝ) • flatBilin (v₀ w.1 - v₀ w'.1) (δu w)‖ ≤
        C_Q * (4 * C₀ * Λ_β * C_δ) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * ‖flatBilin (v₀ w.1 - v₀ w'.1) (δu w)‖
          ≤ 2 * (C_Q * ‖v₀ w.1 - v₀ w'.1‖ * ‖δu w‖) :=
            mul_le_mul_of_nonneg_left (hB_bd _ _) (by norm_num)
        _ ≤ 2 * (C_Q * (2 * C₀ * Λ_β * a * ‖w - w'‖) * (C_δ * (r + ε_f) * a)) := by gcongr
        _ = C_Q * (4 * C₀ * Λ_β * C_δ) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := by ring
    have ht2 : ‖(2 : ℝ) • flatBilin (v₀ w'.1) (δu w - δu w')‖ ≤
        C_Q * (2 * Cv * C_δ) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * ‖flatBilin (v₀ w'.1) (δu w - δu w')‖
          ≤ 2 * (C_Q * ‖v₀ w'.1‖ * ‖δu w - δu w'‖) :=
            mul_le_mul_of_nonneg_left (hB_bd _ _) (by norm_num)
        _ ≤ 2 * (C_Q * (Cv * a) * (C_δ * (r + ε_f) * a * ‖w - w'‖)) := by gcongr
        _ = C_Q * (2 * Cv * C_δ) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := by ring
    have ht3 : ‖flatBilin (δu w - δu w') (δu w + δu w')‖ ≤
        C_Q * (2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := by
      have h2 : ‖δu w + δu w'‖ ≤ 2 * C_δ * (r + ε_f) * a := by
        calc ‖δu w + δu w'‖ ≤ ‖δu w‖ + ‖δu w'‖ := norm_add_le _ _
          _ ≤ C_δ * (r + ε_f) * a + C_δ * (r + ε_f) * a := add_le_add hδ_w hδ_w'
          _ = 2 * C_δ * (r + ε_f) * a := by ring
      have hrε1 : r + ε_f ≤ 1 := by
        have h1 : 1 * (r + ε_f) ≤ C_δ * (r + ε_f) := mul_le_mul_of_nonneg_right hCδ_ge (by positivity)
        linarith only [h1, hCδ_small]
      calc ‖flatBilin (δu w - δu w') (δu w + δu w')‖
          ≤ C_Q * ‖δu w - δu w'‖ * ‖δu w + δu w'‖ := hB_bd _ _
        _ ≤ C_Q * (C_δ * (r + ε_f) * a * ‖w - w'‖) * (2 * C_δ * (r + ε_f) * a) := by gcongr
        _ = (r + ε_f) * (C_Q * (2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖) := by ring
        _ ≤ 1 * (C_Q * (2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖) :=
            mul_le_mul_of_nonneg_right hrε1 (by positivity)
        _ = C_Q * (2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := one_mul _
    calc ‖(2 : ℝ) • flatBilin (v₀ w.1 - v₀ w'.1) (δu w) +
            (2 : ℝ) • flatBilin (v₀ w'.1) (δu w - δu w') +
            flatBilin (δu w - δu w') (δu w + δu w')‖
        ≤ ‖(2 : ℝ) • flatBilin (v₀ w.1 - v₀ w'.1) (δu w)‖ +
            ‖(2 : ℝ) • flatBilin (v₀ w'.1) (δu w - δu w')‖ +
            ‖flatBilin (δu w - δu w') (δu w + δu w')‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C_Q * (4 * C₀ * Λ_β * C_δ) * (r + ε_f) * a ^ 2 * ‖w - w'‖ +
            C_Q * (2 * Cv * C_δ) * (r + ε_f) * a ^ 2 * ‖w - w'‖ +
            C_Q * (2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖ :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖ := by
          ring
  have hE_diff : ‖E (u w) - E (u w')‖ ≤
      C₃ * (Cu + Cu ^ 2) * C_lip_u * (r + ε_f) * (s * a ^ 2) * ‖w - w'‖ := by
    have h1 := hE_lip hsu_w hsu_w'
    have hmax : max ‖u w‖ ‖u w'‖ ≤ Cu * a := max_le hu_w hu_w'
    have hmax_nn : 0 ≤ max ‖u w‖ ‖u w'‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    calc ‖E (u w) - E (u w')‖
        ≤ C₃ * (r * max ‖u w‖ ‖u w'‖ + s * (max ‖u w‖ ‖u w'‖) ^ 2) * s * ‖u w - u w'‖ := h1
      _ ≤ C₃ * (r * (Cu * a) + s * (Cu * a) ^ 2) * s * (C_lip_u * a * ‖w - w'‖) := by gcongr
      _ = C₃ * (r * Cu + (s * a) * Cu ^ 2) * C_lip_u * (s * a ^ 2) * ‖w - w'‖ := by ring
      _ ≤ C₃ * ((Cu + Cu ^ 2) * (r + ε_f)) * C_lip_u * (s * a ^ 2) * ‖w - w'‖ := by
          have hstep : r * Cu + (s * a) * Cu ^ 2 ≤ (Cu + Cu ^ 2) * (r + ε_f) := by
            have h1 : r * Cu ≤ r * (Cu + Cu ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Cu)) hr.le
            have h2 : (s * a) * Cu ^ 2 ≤ ε_f * (Cu + Cu ^ 2) :=
              mul_le_mul hsa_le_εf (le_add_of_nonneg_left hCu_pos.le) (sq_nonneg Cu) hεf_pos.le
            exact (add_le_add h1 h2).trans_eq (by ring)
          gcongr
      _ = C₃ * (Cu + Cu ^ 2) * C_lip_u * (r + ε_f) * (s * a ^ 2) * ‖w - w'‖ := by ring
  have htot_diff :
      ‖(N (u w) - s • flatQuad (v₀ w.1)) - (N (u w') - s • flatQuad (v₀ w'.1))‖ ≤
        (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) +
          C₃ * (Cu + Cu ^ 2) * C_lip_u) * (r + ε_f) * (s * a ^ 2) * ‖w - w'‖ := by
    rw [hsplit_N w, hsplit_N w']
    have hre : (s • ((2 : ℝ) • flatBilin (v₀ w.1) (δu w) + flatQuad (δu w)) + E (u w)) -
        (s • ((2 : ℝ) • flatBilin (v₀ w'.1) (δu w') + flatQuad (δu w')) + E (u w')) =
        s • (((2 : ℝ) • flatBilin (v₀ w.1) (δu w) + flatQuad (δu w)) -
          ((2 : ℝ) • flatBilin (v₀ w'.1) (δu w') + flatQuad (δu w'))) + (E (u w) - E (u w')) := by
      rw [smul_sub]; abel
    rw [hre]
    calc ‖s • (((2 : ℝ) • flatBilin (v₀ w.1) (δu w) + flatQuad (δu w)) -
            ((2 : ℝ) • flatBilin (v₀ w'.1) (δu w') + flatQuad (δu w'))) + (E (u w) - E (u w'))‖
        ≤ ‖s • (((2 : ℝ) • flatBilin (v₀ w.1) (δu w) + flatQuad (δu w)) -
            ((2 : ℝ) • flatBilin (v₀ w'.1) (δu w') + flatQuad (δu w')))‖ + ‖E (u w) - E (u w')‖ :=
          norm_add_le _ _
      _ ≤ s * (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) * (r + ε_f) * a ^ 2 * ‖w - w'‖) +
            C₃ * (Cu + Cu ^ 2) * C_lip_u * (r + ε_f) * (s * a ^ 2) * ‖w - w'‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          exact add_le_add (mul_le_mul_of_nonneg_left hB_norm hs_pos.le) hE_diff
      _ = (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) +
            C₃ * (Cu + Cu ^ 2) * C_lip_u) * (r + ε_f) * (s * a ^ 2) * ‖w - w'‖ := by ring
  have hle_CT1 : (‖M‖ / (gammaZero * Λ_β)) *
      (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) +
        C₃ * (Cu + Cu ^ 2) * C_lip_u) ≤ C_T1 := by
    rw [hCT1_eq]
    have h1 : C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) ≤
        C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2 + 2 * Cu * C_δ) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hCQ_pos.le
    have h2 : C₃ * (Cu + Cu ^ 2) * C_lip_u ≤ C₃ * (Cu + Cu ^ 2) * (Cu + C_lip_u) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hCu_pos.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hsum_small : C_T1 * (r + ε_f) ≤ 1 / 4 := by
    have h1 : C_T1 * r ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hr_CT1 hCT1_pos.le).trans_eq (by field_simp)
    have h2 : C_T1 * ε_f ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hεf_CT1 hCT1_pos.le).trans_eq (by field_simp)
    linarith
  have hsub :
      (s * gammaZero * Λ_β * a ^ 2)⁻¹ • (M (N (u w) - s • flatQuad (v₀ w.1)) - M f) -
      (s * gammaZero * Λ_β * a ^ 2)⁻¹ • (M (N (u w') - s • flatQuad (v₀ w'.1)) - M f) =
      (s * gammaZero * Λ_β * a ^ 2)⁻¹ •
        M ((N (u w) - s • flatQuad (v₀ w.1)) - (N (u w') - s • flatQuad (v₀ w'.1))) := by
    rw [← smul_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
  calc (s * gammaZero * Λ_β * a ^ 2)⁻¹ *
        ‖M ((N (u w) - s • flatQuad (v₀ w.1)) - (N (u w') - s • flatQuad (v₀ w'.1)))‖
      ≤ (s * gammaZero * Λ_β * a ^ 2)⁻¹ *
          (‖M‖ * ‖(N (u w) - s • flatQuad (v₀ w.1)) - (N (u w') - s • flatQuad (v₀ w'.1))‖) :=
        mul_le_mul_of_nonneg_left (M.le_opNorm _) (by positivity)
    _ ≤ (s * gammaZero * Λ_β * a ^ 2)⁻¹ *
          (‖M‖ * ((C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) +
            C₃ * (Cu + Cu ^ 2) * C_lip_u) * (r + ε_f) * (s * a ^ 2) * ‖w - w'‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot_diff (norm_nonneg M)) (by positivity)
    _ = (‖M‖ / (gammaZero * Λ_β)) *
          (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2) +
            C₃ * (Cu + Cu ^ 2) * C_lip_u) * (r + ε_f) * ‖w - w'‖ := by field_simp
    _ ≤ C_T1 * (r + ε_f) * ‖w - w'‖ := by gcongr
    _ ≤ (1 / 4) * ‖w - w'‖ := mul_le_mul_of_nonneg_right hsum_small (norm_nonneg _)
    _ ≤ ‖w - w'‖ / 2 := by linarith [norm_nonneg (w - w')]

private lemma repair_T2_lip
    {R : Y →L[ℝ] X} {P : Y →L[ℝ] Y} {u : (Fin 2 → ℝ) × X → X}
    {f : Y} {t r s a ε_f δ_r A_r A_eff K₀ G Cu C₀ C₁ Λ_β Λ_x : ℝ}
    {w w' : (Fin 2 → ℝ) × X}
    (hreg_tr : WeakConstraint.Regular t r δ_r A_r)
    (hr : 0 < r) (hs_pos : 0 < s) (ha_pos : 0 < a) (hεf_pos : 0 < ε_f)
    (hAr_le : A_r ≤ A_eff) (hAeff_pos : 0 < A_eff)
    (hK₀_pos : 0 < K₀) (hG_pos : 0 < G) (hCu_pos : 0 < Cu)
    (hC₀_pos : 0 < C₀) (hC₁_pos : 0 < C₁) (hΛβ_pos : 0 < Λ_β) (hΛx_pos : 0 < Λ_x)
    (hΛx_2 : 16 * K₀ * G * A_eff * Cu * ((C₀ + C₁) * Λ_β) ≤ Λ_x)
    (hεf_T2 : 8 * K₀ * G * A_eff * Cu * ε_f ≤ 1)
    (hRP_bd : ∀ y : Y, r ^ 3 * ‖R (P y)‖ ≤ K₀ * G * ‖y‖)
    (hsu_w : ‖s • u w‖ < δ_r) (hsu_w' : ‖s • u w'‖ < δ_r)
    (hu_w : ‖u w‖ ≤ Cu * a) (hu_w' : ‖u w'‖ ≤ Cu * a)
    (hu_lip_split : ‖u w - u w'‖ ≤ (2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f) * a * ‖w - w'‖) :
    ‖(r ^ 3 / (Λ_x * s * a ^ 2)) • R (P (f - WeakConstraint.nonlinear t r s (u w))) -
      (r ^ 3 / (Λ_x * s * a ^ 2)) • R (P (f - WeakConstraint.nonlinear t r s (u w')))‖ ≤
      ‖w - w'‖ / 2 := by
  have hT2_sub :
      (r ^ 3 / (Λ_x * s * a ^ 2)) • R (P (f - WeakConstraint.nonlinear t r s (u w))) -
      (r ^ 3 / (Λ_x * s * a ^ 2)) • R (P (f - WeakConstraint.nonlinear t r s (u w'))) =
      (r ^ 3 / (Λ_x * s * a ^ 2)) •
        R (P (WeakConstraint.nonlinear t r s (u w') - WeakConstraint.nonlinear t r s (u w))) := by
    rw [← smul_sub, ← map_sub, ← map_sub, sub_sub_sub_cancel_left]
  have hN_lip : ‖WeakConstraint.nonlinear t r s (u w') - WeakConstraint.nonlinear t r s (u w)‖ ≤
      A_eff * Cu * (2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f) * (s * a ^ 2) * ‖w - w'‖ := by
    unfold WeakConstraint.nonlinear
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
    have h1 := hreg_tr.diff hsu_w' hsu_w
    rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
      ← mul_max_of_nonneg _ _ hs_pos.le, norm_sub_rev (u w') (u w)] at h1
    have hmax : max ‖u w'‖ ‖u w‖ ≤ Cu * a := max_le hu_w' hu_w
    have hmax_nn : 0 ≤ max ‖u w'‖ ‖u w‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    calc s⁻¹ * ‖WeakConstraint.remainder t r (s • u w') - WeakConstraint.remainder t r (s • u w)‖
        ≤ s⁻¹ * (A_r * (s * max ‖u w'‖ ‖u w‖) * (s * ‖u w - u w'‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A_r * max ‖u w'‖ ‖u w‖ * s * ‖u w - u w'‖ := by field_simp
      _ ≤ A_eff * (Cu * a) * s * ((2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f) * a * ‖w - w'‖) := by
          gcongr
      _ = A_eff * Cu * (2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f) * (s * a ^ 2) * ‖w - w'‖ := by ring
  rw [hT2_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc r ^ 3 / (Λ_x * s * a ^ 2) *
        ‖R (P (WeakConstraint.nonlinear t r s (u w') - WeakConstraint.nonlinear t r s (u w)))‖
      = (Λ_x * s * a ^ 2)⁻¹ *
          (r ^ 3 * ‖R (P (WeakConstraint.nonlinear t r s (u w') - WeakConstraint.nonlinear t r s (u w)))‖) := by
        ring
    _ ≤ (Λ_x * s * a ^ 2)⁻¹ *
          (K₀ * G * (A_eff * Cu * (2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f) * (s * a ^ 2) * ‖w - w'‖)) :=
        mul_le_mul_of_nonneg_left ((hRP_bd _).trans
          (mul_le_mul_of_nonneg_left hN_lip (by positivity))) (by positivity)
    _ = (2 * K₀ * G * A_eff * Cu * ((C₀ + C₁) * Λ_β) / Λ_x + K₀ * G * A_eff * Cu * ε_f) * ‖w - w'‖ := by
        field_simp
    _ ≤ (1 / 8 + 1 / 8) * ‖w - w'‖ := by
        have hp1 : 2 * K₀ * G * A_eff * Cu * ((C₀ + C₁) * Λ_β) / Λ_x ≤ 1 / 8 := by
          rw [div_le_iff₀ hΛx_pos]; linarith only [hΛx_2]
        have hp2 : K₀ * G * A_eff * Cu * ε_f ≤ 1 / 8 := by linarith only [hεf_T2]
        gcongr
    _ ≤ ‖w - w'‖ / 2 := by linarith only [norm_nonneg (w - w')]

theorem einstein_unconditional_r11_2_repair :
    ∃ D K η : ℝ, 0 < D ∧ 0 < K ∧ 0 < η ∧
      ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∀ f : Y, D * Real.sqrt r * ‖f‖ ≤ r ^ 6 →
          ∃ x : X, Solves t r (Real.sqrt r) x f ∧
            ‖x‖ ≤ K * Real.sqrt (‖f‖ / Real.sqrt r) := by
  obtain ⟨φ, hφ⟩ := Moments.centred
  let B := transverseBump φ
  obtain ⟨hBM, _⟩ := transverseBump_centred hφ
  let M : Y →L[ℝ] (Fin 2 → ℝ) := transverseMeans
  let P : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - B.comp M
  have hP0 (y : Y) : M (P y) = 0 := by
    change M (y - B (M y)) = 0; rw [map_sub, hBM, sub_self]
  let G : ℝ := max 1 ‖P‖
  have hG1 : 1 ≤ G := le_max_left _ _
  have hGP : ‖P‖ ≤ G := le_max_right _ _
  obtain ⟨δ_r, A_r, hδ_r, hA_r, hreg⟩ := WeakConstraint.uniform
  obtain ⟨_, K₀, η_s, _, hK₀, hη_s, hη_s_half, hsol⟩ := transverse_linear_solver
  obtain ⟨C_Q, hCQ, hB_bd⟩ := flatBilin_bound
  obtain ⟨r₁, δ₁, C₃, hr₁, _, hδ₁, hC₃, hcub⟩ := cubic_remainder_lip
  obtain ⟨C₀, C₁, η_k, hC₀, hC₁, hη_k, _, hker⟩ := exists_kernel_modes
  have hγ : 0 < gammaZero := gammaZero_pos
  have hK₀_pos : 0 < K₀ := by linarith
  have hG_pos : 0 < G := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  have hCQ_pos : 0 < C_Q := by linarith
  have hC₃_pos : 0 < C₃ := by linarith

  obtain ⟨Λ_β, hΛβ_eq⟩ : ∃ x : ℝ, x = 4 * ‖M‖ / gammaZero + 1 := ⟨_, rfl⟩
  have hΛβ_pos : 0 < Λ_β := by rw [hΛβ_eq]; positivity
  have hΛβ_ge : 1 ≤ Λ_β := by rw [hΛβ_eq]; exact le_add_of_nonneg_left (by positivity)

  obtain ⟨Cv, hCv_eq⟩ : ∃ x : ℝ, x = C₀ * (1 + 2 * Λ_β) := ⟨_, rfl⟩
  obtain ⟨Cu, hCu_eq⟩ : ∃ x : ℝ, x = Cv + 1 := ⟨_, rfl⟩
  have hCv_pos : 0 < Cv := by rw [hCv_eq]; positivity
  have hCu_pos : 0 < Cu := by rw [hCu_eq]; positivity
  obtain ⟨A_eff, hAeff_eq⟩ : ∃ x : ℝ, x = max A_r 1 := ⟨_, rfl⟩
  have hAeff_pos : 0 < A_eff := by rw [hAeff_eq]; positivity

  obtain ⟨Λ_x, hΛx_eq⟩ : ∃ x : ℝ, x = max 1 (max (2 * K₀ * G * (1 + A_eff * Cu ^ 2))
      (16 * K₀ * G * A_eff * Cu * ((C₀ + C₁) * Λ_β))) := ⟨_, rfl⟩
  have hΛx_ge : 1 ≤ Λ_x := by rw [hΛx_eq]; exact le_max_left _ _
  have hΛx_pos : 0 < Λ_x := by linarith

  obtain ⟨C_δ, hCδ_eq⟩ : ∃ x : ℝ, x = C₁ * (1 + 2 * Λ_β) + Λ_x := ⟨_, rfl⟩
  have hCδ_pos : 0 < C_δ := by rw [hCδ_eq]; positivity
  obtain ⟨C_lip_u, hClipu_eq⟩ : ∃ x : ℝ, x = 2 * (C₀ + C₁) * Λ_β + Λ_x := ⟨_, rfl⟩
  have hClipu_pos : 0 < C_lip_u := by rw [hClipu_eq]; positivity
  obtain ⟨C_T1, hCT1_eq⟩ : ∃ x : ℝ, x = (‖M‖ / (gammaZero * Λ_β)) *
      (C_Q * (4 * C₀ * Λ_β * C_δ + 2 * Cv * C_δ + 2 * C_δ ^ 2 + 2 * Cu * C_δ) +
        C₃ * (Cu + Cu ^ 2) * (Cu + C_lip_u)) + 1 := ⟨_, rfl⟩
  have hCT1_pos : 0 < C_T1 := by rw [hCT1_eq]; positivity

  obtain ⟨δ_min, hδmin_eq⟩ : ∃ x : ℝ, x = min δ_r δ₁ := ⟨_, rfl⟩
  have hδmin_pos : 0 < δ_min := by rw [hδmin_eq]; exact lt_min hδ_r hδ₁
  obtain ⟨η, hη_eq⟩ : ∃ x : ℝ, x = min (min η_s η_k) (min r₁ (min (1 / (2 * C_δ)) (1 / (8 * C_T1)))) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨S_D, hSD_eq⟩ : ∃ x : ℝ, x = max (2 * C_δ) (max (8 * C_T1) (max (8 * K₀ * G * A_eff * Cu) (2 * Cu / δ_min))) := ⟨_, rfl⟩
  have hSD_pos : 0 < S_D := by rw [hSD_eq]; positivity
  obtain ⟨D, hD_eq⟩ : ∃ x : ℝ, x = S_D ^ 2 + 1 := ⟨_, rfl⟩
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  refine ⟨D, Cu, η, hD_pos, hCu_pos, hη_pos, fun t r ht hr hr' f hsmall => ?_⟩
  have hr_ηs : r ≤ η_s := by rw [hη_eq] at hr'; exact hr'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_ηk : r ≤ η_k := by rw [hη_eq] at hr'; exact hr'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_r1 : r ≤ r₁ := by rw [hη_eq] at hr'; exact hr'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_Cδ : r ≤ 1 / (2 * C_δ) := by
    rw [hη_eq] at hr'; exact hr'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_CT1 : r ≤ 1 / (8 * C_T1) := by
    rw [hη_eq] at hr'; exact hr'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr_half : |r| ≤ 1 / 2 := by rw [abs_of_pos hr]; exact hr_ηs.trans hη_s_half
  have hreg_tr : WeakConstraint.Regular t r δ_r A_r := hreg t r ht hr_half
  obtain ⟨s, hs_eq⟩ : ∃ x : ℝ, x = Real.sqrt r := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hs_eq]; exact Real.sqrt_pos.mpr hr

  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨0, ?_, by simp⟩
    rw [← hs_eq, hreg_tr.iff hs_pos (by simp [hδ_r]), WeakConstraint.split t r hs_pos]
    simp [WeakConstraint.nonlinear, hreg_tr.zero]
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0

  obtain ⟨a, ha_eq⟩ : ∃ x : ℝ, x = Real.sqrt (‖f‖ / s) := ⟨_, rfl⟩
  have ha_pos : 0 < a := by rw [ha_eq]; exact Real.sqrt_pos.mpr (div_pos hfnorm_pos hs_pos)
  have hsa2 : s * a ^ 2 = ‖f‖ := by
    rw [ha_eq, Real.sq_sqrt (div_pos hfnorm_pos hs_pos).le, mul_div_cancel₀ _ hs_pos.ne']
  obtain ⟨ε_f, hεf_eq⟩ : ∃ x : ℝ, x = s * a / r ^ 3 := ⟨_, rfl⟩
  have hεf_pos : 0 < ε_f := by rw [hεf_eq]; positivity
  have hεf_sq : ε_f ^ 2 ≤ 1 / D := by
    have h1 : ε_f ^ 2 = s * ‖f‖ / r ^ 6 := by
      rw [hεf_eq, div_pow, mul_pow, show (r ^ 3) ^ 2 = r ^ 6 by ring,
        show s ^ 2 * a ^ 2 = s * (s * a ^ 2) by ring, hsa2]
    rw [h1, div_le_div_iff₀ (pow_pos hr 6) hD_pos, one_mul, mul_comm (s * ‖f‖) D, ← mul_assoc, hs_eq]
    exact hsmall
  have hεf_le_invSD : ε_f ≤ 1 / S_D := by
    have h1 : ε_f ^ 2 ≤ (1 / S_D) ^ 2 := hεf_sq.trans (by
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hSD_pos) (by rw [hD_eq]; linarith))
    have h2 : |ε_f| ≤ |1 / S_D| := sq_le_sq.mp h1
    rwa [abs_of_pos hεf_pos, abs_of_pos (by positivity)] at h2
  have hεf_Cδ : ε_f ≤ 1 / (2 * C_δ) :=
    hεf_le_invSD.trans (one_div_le_one_div_of_le (by positivity) (by rw [hSD_eq]; exact le_max_left _ _))
  have hεf_CT1 : ε_f ≤ 1 / (8 * C_T1) :=
    hεf_le_invSD.trans (one_div_le_one_div_of_le (by positivity) (by rw [hSD_eq]; exact (le_max_left _ _).trans (le_max_right _ _)))
  have hεf_T2 : 8 * K₀ * G * A_eff * Cu * ε_f ≤ 1 := by
    have h1 : ε_f ≤ 1 / (8 * K₀ * G * A_eff * Cu) :=
      hεf_le_invSD.trans (one_div_le_one_div_of_le (by positivity)
        (by rw [hSD_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp)
  have hr_le1 : r ≤ 1 := (hr_ηs.trans hη_s_half).trans (by norm_num)
  have hsa_le_εf : s * a ≤ ε_f := by
    rw [hεf_eq, le_div_iff₀ (pow_pos hr 3)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr_le1)
  have hsa_dom : s * (Cu * a) < δ_min := by
    have h1 : ε_f ≤ δ_min / (2 * Cu) := by
      have h2 : ε_f ≤ 1 / (2 * Cu / δ_min) :=
        hεf_le_invSD.trans (one_div_le_one_div_of_le (by positivity)
          (by rw [hSD_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
      rwa [one_div_div] at h2
    calc s * (Cu * a) = Cu * (s * a) := by ring
      _ ≤ Cu * ε_f := mul_le_mul_of_nonneg_left hsa_le_εf hCu_pos.le
      _ ≤ Cu * (δ_min / (2 * Cu)) := mul_le_mul_of_nonneg_left h1 hCu_pos.le
      _ = δ_min / 2 := by field_simp
      _ < δ_min := half_lt_self hδmin_pos

  obtain ⟨R, hR, _, hneut⟩ := hsol t r ht hr hr_ηs
  have hRP_bd : ∀ y : Y, r ^ 3 * ‖R (P y)‖ ≤ K₀ * G * ‖y‖ := fun y => by
    rw [mul_assoc K₀]
    exact (hneut (P y) (hP0 y)).trans (mul_le_mul_of_nonneg_left
      ((P.le_opNorm y).trans (mul_le_mul_of_nonneg_right hGP (norm_nonneg y))) hK₀_pos.le)
  obtain ⟨H₀, P₁₀, P₂₀, h, p₁, p₂, hLh, hLp₁, hLp₂, hH₀_bd, hP₁₀_bd, hP₂₀_bd,
    hδh_bd, hδp₁_bd, hδp₂_bd, hquad_M⟩ := hker t r ht hr hr_ηk

  let v₀ : (Fin 2 → ℝ) → X := fun w₁ =>
    a • Dilation.insert H₀ + (Λ_β * a * w₁ 0) • Dilation.insert P₁₀ +
      (Λ_β * a * w₁ 1) • Dilation.insert P₂₀
  let δu : (Fin 2 → ℝ) × X → X := fun w =>
    a • (h - Dilation.insert H₀) + (Λ_β * a * w.1 0) • (p₁ - Dilation.insert P₁₀) +
      (Λ_β * a * w.1 1) • (p₂ - Dilation.insert P₂₀) + (Λ_x * ε_f * a) • w.2
  let u : (Fin 2 → ℝ) × X → X := fun w =>
    a • h + (Λ_β * a * w.1 0) • p₁ + (Λ_β * a * w.1 1) • p₂ + (Λ_x * ε_f * a) • w.2
  have hu_split (w : (Fin 2 → ℝ) × X) : u w = v₀ w.1 + δu w := by
    simp only [u, v₀, δu, smul_sub]; abel

  have hMv₀ (w₁ : Fin 2 → ℝ) : M (s • flatQuad (v₀ w₁)) = (-(s * gammaZero * Λ_β * a ^ 2)) • w₁ := by
    have hv_eq : v₀ w₁ = a • (Dilation.insert H₀ + (Λ_β * w₁ 0) • Dilation.insert P₁₀ +
        (Λ_β * w₁ 1) • Dilation.insert P₂₀) := by
      simp only [v₀, smul_add, smul_smul]; ring_nf
    rw [hv_eq, flatQuad_smul, smul_smul, map_smul]
    have hq := hquad_M (Λ_β • w₁)
    simp only [Pi.smul_apply, smul_eq_mul] at hq
    rw [hq, smul_smul, smul_smul]
    congr 1; ring

  have hv₀_bd {w₁ : Fin 2 → ℝ} (hw₁ : ‖w₁‖ ≤ 1) : ‖v₀ w₁‖ ≤ Cv * a := by
    have h0 : |w₁ 0| ≤ 1 := (norm_le_pi_norm w₁ 0).trans hw₁
    have h1 : |w₁ 1| ≤ 1 := (norm_le_pi_norm w₁ 1).trans hw₁
    unfold v₀
    calc ‖a • Dilation.insert H₀ + (Λ_β * a * w₁ 0) • Dilation.insert P₁₀ +
            (Λ_β * a * w₁ 1) • Dilation.insert P₂₀‖
        ≤ ‖a • Dilation.insert H₀‖ + ‖(Λ_β * a * w₁ 0) • Dilation.insert P₁₀‖ +
            ‖(Λ_β * a * w₁ 1) • Dilation.insert P₂₀‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ a * C₀ + (Λ_β * a * 1) * C₀ + (Λ_β * a * 1) * C₀ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos, abs_of_pos hΛβ_pos]
          gcongr
      _ = Cv * a := by rw [hCv_eq]; ring
  have hδu_bd {w : (Fin 2 → ℝ) × X} (hw : ‖w‖ ≤ 1) : ‖δu w‖ ≤ C_δ * (r + ε_f) * a := by
    have hw1 : ‖w.1‖ ≤ 1 := (norm_fst_le w).trans hw
    have hw2 : ‖w.2‖ ≤ 1 := (norm_snd_le w).trans hw
    have h0 : |w.1 0| ≤ 1 := (norm_le_pi_norm w.1 0).trans hw1
    have h1 : |w.1 1| ≤ 1 := (norm_le_pi_norm w.1 1).trans hw1
    unfold δu
    calc ‖a • (h - Dilation.insert H₀) + (Λ_β * a * w.1 0) • (p₁ - Dilation.insert P₁₀) +
            (Λ_β * a * w.1 1) • (p₂ - Dilation.insert P₂₀) + (Λ_x * ε_f * a) • w.2‖
        ≤ ‖a • (h - Dilation.insert H₀)‖ + ‖(Λ_β * a * w.1 0) • (p₁ - Dilation.insert P₁₀)‖ +
            ‖(Λ_β * a * w.1 1) • (p₂ - Dilation.insert P₂₀)‖ + ‖(Λ_x * ε_f * a) • w.2‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ a * (C₁ * r) + (Λ_β * a * 1) * (C₁ * r) + (Λ_β * a * 1) * (C₁ * r) +
            (Λ_x * ε_f * a) * 1 := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos,
            abs_of_pos hΛβ_pos, abs_of_pos hΛx_pos, abs_of_pos hεf_pos]
          gcongr
      _ = (C₁ * (1 + 2 * Λ_β) * r + Λ_x * ε_f) * a := by ring
      _ ≤ C_δ * (r + ε_f) * a := by
          have h1 : C₁ * (1 + 2 * Λ_β) ≤ C_δ := by rw [hCδ_eq]; exact le_add_of_nonneg_right hΛx_pos.le
          have h2 : Λ_x ≤ C_δ := by rw [hCδ_eq]; exact le_add_of_nonneg_left (by positivity)
          have hsum : C₁ * (1 + 2 * Λ_β) * r + Λ_x * ε_f ≤ C_δ * (r + ε_f) :=
            (add_le_add (mul_le_mul_of_nonneg_right h1 hr.le)
              (mul_le_mul_of_nonneg_right h2 hεf_pos.le)).trans_eq (by ring)
          exact mul_le_mul_of_nonneg_right hsum ha_pos.le
  have hCδ_small : C_δ * (r + ε_f) ≤ 1 := by
    have h1 : C_δ * r ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hr_Cδ hCδ_pos.le
      calc C_δ * r ≤ C_δ * (1 / (2 * C_δ)) := this
        _ = 1 / 2 := by field_simp
    have h2 : C_δ * ε_f ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hεf_Cδ hCδ_pos.le
      calc C_δ * ε_f ≤ C_δ * (1 / (2 * C_δ)) := this
        _ = 1 / 2 := by field_simp
    linarith
  have hu_bd {w : (Fin 2 → ℝ) × X} (hw : ‖w‖ ≤ 1) : ‖u w‖ ≤ Cu * a := by
    rw [hu_split]
    calc ‖v₀ w.1 + δu w‖ ≤ ‖v₀ w.1‖ + ‖δu w‖ := norm_add_le _ _
      _ ≤ Cv * a + C_δ * (r + ε_f) * a := add_le_add (hv₀_bd ((norm_fst_le w).trans hw)) (hδu_bd hw)
      _ ≤ Cv * a + 1 * a := add_le_add le_rfl (mul_le_mul_of_nonneg_right hCδ_small ha_pos.le)
      _ = Cu * a := by rw [hCu_eq]; ring
  have hsu_lt {w : (Fin 2 → ℝ) × X} (hw : ‖w‖ ≤ 1) : ‖s • u w‖ < δ_min := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    exact (mul_le_mul_of_nonneg_left (hu_bd hw) hs_pos.le).trans_lt hsa_dom
  have hv₀_lip (w w' : (Fin 2 → ℝ) × X) : ‖v₀ w.1 - v₀ w'.1‖ ≤ 2 * C₀ * Λ_β * a * ‖w - w'‖ := by
    have hdiff : v₀ w.1 - v₀ w'.1 =
        (Λ_β * a * (w.1 0 - w'.1 0)) • Dilation.insert P₁₀ +
        (Λ_β * a * (w.1 1 - w'.1 1)) • Dilation.insert P₂₀ := by
      simp only [v₀, mul_sub, sub_smul]; abel
    have h0 : |w.1 0 - w'.1 0| ≤ ‖w - w'‖ :=
      (norm_le_pi_norm (w.1 - w'.1) 0).trans (norm_fst_le (w - w'))
    have h1 : |w.1 1 - w'.1 1| ≤ ‖w - w'‖ :=
      (norm_le_pi_norm (w.1 - w'.1) 1).trans (norm_fst_le (w - w'))
    rw [hdiff]
    calc ‖(Λ_β * a * (w.1 0 - w'.1 0)) • Dilation.insert P₁₀ +
            (Λ_β * a * (w.1 1 - w'.1 1)) • Dilation.insert P₂₀‖
        ≤ ‖(Λ_β * a * (w.1 0 - w'.1 0)) • Dilation.insert P₁₀‖ +
            ‖(Λ_β * a * (w.1 1 - w'.1 1)) • Dilation.insert P₂₀‖ := norm_add_le _ _
      _ ≤ (Λ_β * a * ‖w - w'‖) * C₀ + (Λ_β * a * ‖w - w'‖) * C₀ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos, abs_of_pos hΛβ_pos]
          gcongr
      _ = 2 * C₀ * Λ_β * a * ‖w - w'‖ := by ring
  have hδu_lip (w w' : (Fin 2 → ℝ) × X) : ‖δu w - δu w'‖ ≤ C_δ * (r + ε_f) * a * ‖w - w'‖ := by
    have hdiff : δu w - δu w' =
        (Λ_β * a * (w.1 0 - w'.1 0)) • (p₁ - Dilation.insert P₁₀) +
        (Λ_β * a * (w.1 1 - w'.1 1)) • (p₂ - Dilation.insert P₂₀) +
        (Λ_x * ε_f * a) • (w.2 - w'.2) := by
      simp only [δu, mul_sub, sub_smul, smul_sub]; abel
    have h0 : |w.1 0 - w'.1 0| ≤ ‖w - w'‖ :=
      (norm_le_pi_norm (w.1 - w'.1) 0).trans (norm_fst_le (w - w'))
    have h1 : |w.1 1 - w'.1 1| ≤ ‖w - w'‖ :=
      (norm_le_pi_norm (w.1 - w'.1) 1).trans (norm_fst_le (w - w'))
    have h2 : ‖w.2 - w'.2‖ ≤ ‖w - w'‖ := norm_snd_le (w - w')
    rw [hdiff]
    calc ‖(Λ_β * a * (w.1 0 - w'.1 0)) • (p₁ - Dilation.insert P₁₀) +
            (Λ_β * a * (w.1 1 - w'.1 1)) • (p₂ - Dilation.insert P₂₀) +
            (Λ_x * ε_f * a) • (w.2 - w'.2)‖
        ≤ ‖(Λ_β * a * (w.1 0 - w'.1 0)) • (p₁ - Dilation.insert P₁₀)‖ +
            ‖(Λ_β * a * (w.1 1 - w'.1 1)) • (p₂ - Dilation.insert P₂₀)‖ +
            ‖(Λ_x * ε_f * a) • (w.2 - w'.2)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (Λ_β * a * ‖w - w'‖) * (C₁ * r) + (Λ_β * a * ‖w - w'‖) * (C₁ * r) +
            (Λ_x * ε_f * a) * ‖w - w'‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos,
            abs_of_pos hΛβ_pos, abs_of_pos hΛx_pos, abs_of_pos hεf_pos]
          gcongr
      _ = (2 * C₁ * Λ_β * r + Λ_x * ε_f) * a * ‖w - w'‖ := by ring
      _ ≤ C_δ * (r + ε_f) * a * ‖w - w'‖ := by
          have h1 : 2 * C₁ * Λ_β ≤ C_δ := by
            rw [hCδ_eq]
            have : 2 * C₁ * Λ_β ≤ C₁ * (1 + 2 * Λ_β) := by
              have : (0 : ℝ) ≤ C₁ := hC₁_pos.le; linarith only [this]
            exact this.trans (le_add_of_nonneg_right hΛx_pos.le)
          have h2 : Λ_x ≤ C_δ := by rw [hCδ_eq]; exact le_add_of_nonneg_left (by positivity)
          have hsum : 2 * C₁ * Λ_β * r + Λ_x * ε_f ≤ C_δ * (r + ε_f) :=
            (add_le_add (mul_le_mul_of_nonneg_right h1 hr.le)
              (mul_le_mul_of_nonneg_right h2 hεf_pos.le)).trans_eq (by ring)
          gcongr
  have hu_lip_split (w w' : (Fin 2 → ℝ) × X) :
      ‖u w - u w'‖ ≤ (2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f) * a * ‖w - w'‖ := by
    have hdiff : u w - u w' = (v₀ w.1 - v₀ w'.1) + (δu w - δu w') := by
      rw [hu_split, hu_split]; abel
    have hδ_alt : ‖δu w - δu w'‖ ≤ (2 * C₁ * Λ_β + Λ_x * ε_f) * a * ‖w - w'‖ := by
      have hdiff' : δu w - δu w' =
          (Λ_β * a * (w.1 0 - w'.1 0)) • (p₁ - Dilation.insert P₁₀) +
          (Λ_β * a * (w.1 1 - w'.1 1)) • (p₂ - Dilation.insert P₂₀) +
          (Λ_x * ε_f * a) • (w.2 - w'.2) := by
        simp only [δu, mul_sub, sub_smul, smul_sub]; abel
      have h0 : |w.1 0 - w'.1 0| ≤ ‖w - w'‖ :=
        (norm_le_pi_norm (w.1 - w'.1) 0).trans (norm_fst_le (w - w'))
      have h1 : |w.1 1 - w'.1 1| ≤ ‖w - w'‖ :=
        (norm_le_pi_norm (w.1 - w'.1) 1).trans (norm_fst_le (w - w'))
      have h2 : ‖w.2 - w'.2‖ ≤ ‖w - w'‖ := norm_snd_le (w - w')
      rw [hdiff']
      calc ‖(Λ_β * a * (w.1 0 - w'.1 0)) • (p₁ - Dilation.insert P₁₀) +
              (Λ_β * a * (w.1 1 - w'.1 1)) • (p₂ - Dilation.insert P₂₀) +
              (Λ_x * ε_f * a) • (w.2 - w'.2)‖
          ≤ ‖(Λ_β * a * (w.1 0 - w'.1 0)) • (p₁ - Dilation.insert P₁₀)‖ +
              ‖(Λ_β * a * (w.1 1 - w'.1 1)) • (p₂ - Dilation.insert P₂₀)‖ +
              ‖(Λ_x * ε_f * a) • (w.2 - w'.2)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (Λ_β * a * ‖w - w'‖) * (C₁ * r) + (Λ_β * a * ‖w - w'‖) * (C₁ * r) +
              (Λ_x * ε_f * a) * ‖w - w'‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos,
              abs_of_pos hΛβ_pos, abs_of_pos hΛx_pos, abs_of_pos hεf_pos]
            gcongr
        _ = (2 * C₁ * Λ_β * r + Λ_x * ε_f) * a * ‖w - w'‖ := by ring
        _ ≤ (2 * C₁ * Λ_β + Λ_x * ε_f) * a * ‖w - w'‖ := by
            have : 2 * C₁ * Λ_β * r ≤ 2 * C₁ * Λ_β := mul_le_of_le_one_right (by positivity) hr_le1
            gcongr
    rw [hdiff]
    calc ‖(v₀ w.1 - v₀ w'.1) + (δu w - δu w')‖
        ≤ ‖v₀ w.1 - v₀ w'.1‖ + ‖δu w - δu w'‖ := norm_add_le _ _
      _ ≤ 2 * C₀ * Λ_β * a * ‖w - w'‖ + (2 * C₁ * Λ_β + Λ_x * ε_f) * a * ‖w - w'‖ :=
          add_le_add (hv₀_lip w w') hδ_alt
      _ = (2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f) * a * ‖w - w'‖ := by ring
  have hu_lip (w w' : (Fin 2 → ℝ) × X) : ‖u w - u w'‖ ≤ C_lip_u * a * ‖w - w'‖ := by
    refine (hu_lip_split w w').trans ?_
    have hCδ1 : 1 ≤ C_δ := by rw [hCδ_eq]; exact hΛx_ge.trans (le_add_of_nonneg_left (by positivity))
    have hεf_le1 : ε_f ≤ 1 := by
      have h1 : C_δ * ε_f ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hεf_Cδ hCδ_pos.le).trans_eq (by field_simp)
      have h2 : 1 * ε_f ≤ C_δ * ε_f := mul_le_mul_of_nonneg_right hCδ1 hεf_pos.le
      linarith only [h1, h2]
    have hle : 2 * (C₀ + C₁) * Λ_β + Λ_x * ε_f ≤ C_lip_u := by
      rw [hClipu_eq]; exact add_le_add le_rfl (mul_le_of_le_one_right hΛx_pos.le hεf_le1)
    gcongr

  let N : X → Y := WeakConstraint.nonlinear t r s
  let E : X → Y := fun x => N x - s • flatQuad x
  have hE_eq (x : X) : E x = s⁻¹ • (WeakConstraint.remainder t r (s • x) - flatQuad (s • x)) := by
    unfold E N WeakConstraint.nonlinear
    rw [flatQuad_smul, smul_sub, smul_smul]
    congr 2; field_simp
  have hE_zero : E 0 = 0 := by
    rw [hE_eq, smul_zero, hreg_tr.zero]
    have hq0 : flatQuad 0 = 0 := by
      have := flatQuad_smul 0 (0 : X); simpa using this
    rw [hq0, sub_self, smul_zero]
  have hE_lip {x y : X} (hx : ‖s • x‖ < δ₁) (hy : ‖s • y‖ < δ₁) :
      ‖E x - E y‖ ≤ C₃ * (r * max ‖x‖ ‖y‖ + s * (max ‖x‖ ‖y‖) ^ 2) * s * ‖x - y‖ := by
    rw [hE_eq, hE_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
    have h1 := hcub t r ht (by rw [abs_of_pos hr]; exact hr_r1) (s • x) (s • y) hx hy
    rw [abs_of_pos hr, ← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs_pos, ← mul_max_of_nonneg _ _ hs_pos.le] at h1
    calc s⁻¹ * ‖(WeakConstraint.remainder t r (s • x) - flatQuad (s • x)) -
            (WeakConstraint.remainder t r (s • y) - flatQuad (s • y))‖
        ≤ s⁻¹ * (C₃ * (r * (s * max ‖x‖ ‖y‖) + (s * max ‖x‖ ‖y‖) ^ 2) * (s * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hs_pos).le
      _ = C₃ * (r * max ‖x‖ ‖y‖ + s * (max ‖x‖ ‖y‖) ^ 2) * s * ‖x - y‖ := by field_simp

  let T₁ : (Fin 2 → ℝ) × X → (Fin 2 → ℝ) := fun w =>
    (s * gammaZero * Λ_β * a ^ 2)⁻¹ • (M (N (u w) - s • flatQuad (v₀ w.1)) - M f)
  let T₂ : (Fin 2 → ℝ) × X → X := fun w =>
    (r ^ 3 / (Λ_x * s * a ^ 2)) • R (P (f - N (u w)))
  let T : (Fin 2 → ℝ) × X → (Fin 2 → ℝ) × X := fun w => (T₁ w, T₂ w)

  have hT1_zero : ‖T₁ 0‖ ≤ 1 / 2 :=
    repair_T1_zero hCQ_pos hC₃_pos hC₀_pos hCδ_pos hCv_pos hCu_pos hΛβ_pos hClipu_pos
      hCT1_pos hr hs_pos ha_pos hεf_pos hδ₁ hΛβ_eq hCu_eq hCT1_eq hsa2 hr_CT1 hεf_CT1
      hsa_le_εf hCδ_small hB_bd (fun x => by unfold E; abel) (hu_split 0)
      (lt_of_lt_of_le (hsu_lt (w := 0) (by simp)) (by rw [hδmin_eq]; exact min_le_right _ _))
      (hv₀_bd (by simp)) (hδu_bd (by simp)) (hu_bd (w := 0) (by simp)) hE_zero hE_lip

  have hT2_zero : ‖T₂ 0‖ ≤ 1 / 2 := by
    have hNu0 : ‖N (u 0)‖ ≤ A_eff * Cu ^ 2 * (s * a ^ 2) := by
      unfold N WeakConstraint.nonlinear
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
      have h1 := hreg_tr.size (lt_of_lt_of_le (hsu_lt (w := 0) (by simp)) (by rw [hδmin_eq]; exact min_le_left _ _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos] at h1
      have hu0 := hu_bd (w := 0) (by simp)
      calc s⁻¹ * ‖WeakConstraint.remainder t r (s • u 0)‖
          ≤ s⁻¹ * (A_r * (s * ‖u 0‖) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = A_r * s * ‖u 0‖ ^ 2 := by field_simp
        _ ≤ A_eff * s * (Cu * a) ^ 2 := by
            have hA : A_r ≤ A_eff := by rw [hAeff_eq]; exact le_max_left _ _
            gcongr
        _ = A_eff * Cu ^ 2 * (s * a ^ 2) := by ring
    have hfN : ‖f - N (u 0)‖ ≤ (1 + A_eff * Cu ^ 2) * (s * a ^ 2) := by
      calc ‖f - N (u 0)‖ ≤ ‖f‖ + ‖N (u 0)‖ := norm_sub_le _ _
        _ ≤ s * a ^ 2 + A_eff * Cu ^ 2 * (s * a ^ 2) := add_le_add hsa2.symm.le hNu0
        _ = (1 + A_eff * Cu ^ 2) * (s * a ^ 2) := by ring
    have hΛx_1 : 2 * K₀ * G * (1 + A_eff * Cu ^ 2) ≤ Λ_x := by
      rw [hΛx_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    unfold T₂
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc r ^ 3 / (Λ_x * s * a ^ 2) * ‖R (P (f - N (u 0)))‖
        = (Λ_x * s * a ^ 2)⁻¹ * (r ^ 3 * ‖R (P (f - N (u 0)))‖) := by ring
      _ ≤ (Λ_x * s * a ^ 2)⁻¹ * (K₀ * G * ((1 + A_eff * Cu ^ 2) * (s * a ^ 2))) :=
          mul_le_mul_of_nonneg_left ((hRP_bd _).trans
            (mul_le_mul_of_nonneg_left hfN (by positivity))) (by positivity)
      _ = K₀ * G * (1 + A_eff * Cu ^ 2) / Λ_x := by field_simp
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hΛx_pos]; linarith only [hΛx_1]

  have hT1_lip : ∀ w w' : (Fin 2 → ℝ) × X, ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ‖T₁ w - T₁ w'‖ ≤ ‖w - w'‖ / 2 :=
    fun w w' hw hw' =>
      repair_T1_lip hCQ_pos hC₃_pos hC₀_pos hCδ_pos
        (by rw [hCδ_eq]; exact hΛx_ge.trans (le_add_of_nonneg_left (by positivity)))
        hCv_pos hCu_pos hΛβ_pos hClipu_pos hCT1_pos hr hs_pos ha_pos hεf_pos
        hCT1_eq hr_CT1 hεf_CT1 hsa_le_εf hCδ_small hB_bd (fun x => by unfold E; abel)
        hu_split
        (lt_of_lt_of_le (hsu_lt hw) (by rw [hδmin_eq]; exact min_le_right _ _))
        (lt_of_lt_of_le (hsu_lt hw') (by rw [hδmin_eq]; exact min_le_right _ _))
        (hv₀_bd ((norm_fst_le w').trans hw')) (hδu_bd hw) (hδu_bd hw')
        (hu_bd hw) (hu_bd hw') (hv₀_lip w w') (hδu_lip w w') (hu_lip w w') hE_lip

  have hT2_lip : ∀ w w' : (Fin 2 → ℝ) × X, ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ‖T₂ w - T₂ w'‖ ≤ ‖w - w'‖ / 2 :=
    fun w w' hw hw' =>
      repair_T2_lip hreg_tr hr hs_pos ha_pos hεf_pos
        (by rw [hAeff_eq]; exact le_max_left _ _) hAeff_pos hK₀_pos hG_pos hCu_pos
        hC₀_pos hC₁_pos hΛβ_pos hΛx_pos
        (by rw [hΛx_eq]; exact (le_max_right _ _).trans (le_max_right _ _))
        hεf_T2 hRP_bd
        (lt_of_lt_of_le (hsu_lt hw) (by rw [hδmin_eq]; exact min_le_left _ _))
        (lt_of_lt_of_le (hsu_lt hw') (by rw [hδmin_eq]; exact min_le_left _ _))
        (hu_bd hw) (hu_bd hw') (hu_lip_split w w')

  have hT_zero : ‖T 0‖ ≤ (1 : ℝ) / 2 := by
    rw [Prod.norm_def]; exact max_le hT1_zero hT2_zero
  have hT_lip : ∀ w w' : (Fin 2 → ℝ) × X, ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ‖T w - T w'‖ ≤ ‖w - w'‖ / 2 :=
    fun w w' hw hw' => by
      rw [Prod.norm_def]; exact max_le (hT1_lip w w' hw hw') (hT2_lip w w' hw hw')
  obtain ⟨w, hTw, hw_bd, _⟩ := half_fixed T zero_le_one hT_zero hT_lip
  have hTw1 : T₁ w = w.1 := congrArg Prod.fst hTw
  have hTw2 : T₂ w = w.2 := congrArg Prod.snd hTw
  let x : X := u w

  have hLx : L t r x = P (f - N x) := by
    have h1 : L t r x = (Λ_x * ε_f * a) • L t r w.2 := by
      simp only [x, u, map_add, map_smul, hLh, hLp₁, hLp₂, smul_zero, zero_add]
    rw [h1, ← hTw2]
    change (Λ_x * ε_f * a) • L t r ((r ^ 3 / (Λ_x * s * a ^ 2)) • R (P (f - N x))) = _
    rw [map_smul, hR.right, smul_smul]
    have hcoeff : Λ_x * ε_f * a * (r ^ 3 / (Λ_x * s * a ^ 2)) = 1 := by
      rw [hεf_eq]; field_simp
    rw [hcoeff, one_smul]
  have hMN : M (N x) = M f := by
    have h1 := congrArg ((s * gammaZero * Λ_β * a ^ 2) • ·) hTw1
    change (s * gammaZero * Λ_β * a ^ 2) • ((s * gammaZero * Λ_β * a ^ 2)⁻¹ •
        (M (N x - s • flatQuad (v₀ w.1)) - M f)) = (s * gammaZero * Λ_β * a ^ 2) • w.1 at h1
    rw [smul_inv_smul₀ (by positivity)] at h1
    rw [map_sub, hMv₀ w.1, neg_smul, sub_neg_eq_add] at h1
    have h2 : M (N x) - M f = 0 := by
      have hsub := congrArg (· - (s * gammaZero * Λ_β * a ^ 2) • w.1) h1
      rw [sub_self] at hsub
      calc M (N x) - M f
          = M (N x) + (s * gammaZero * Λ_β * a ^ 2) • w.1 - M f - (s * gammaZero * Λ_β * a ^ 2) • w.1 := by abel
        _ = 0 := hsub
    exact sub_eq_zero.mp h2
  have hP_eq : P (f - N x) = f - N x := by
    change (f - N x) - B (M (f - N x)) = f - N x
    rw [map_sub, hMN, sub_self, map_zero, sub_zero]
  have hfull_eq : L t r x + N x = f := by
    rw [hLx, hP_eq, sub_add_cancel]
  have hx_lt : ‖s • x‖ < δ_r := lt_of_lt_of_le (hsu_lt hw_bd) (by rw [hδmin_eq]; exact min_le_left _ _)
  have hx_solves : Solves t r (Real.sqrt r) x f := by
    rw [← hs_eq, hreg_tr.iff hs_pos hx_lt, WeakConstraint.split t r hs_pos]
    exact hfull_eq
  refine ⟨x, hx_solves, ?_⟩
  rw [← hs_eq, ← ha_eq]
  exact hu_bd hw_bd

theorem einstein_beats_fold_ceiling :
    ∃ (η η₁ D D₀ K c₀ : ℝ) (g : Y),
      0 < η ∧ 0 < η₁ ∧ η₁ ≤ η ∧ 0 < D ∧ 0 < D₀ ∧ 0 < K ∧ 0 < c₀ ∧ ‖g‖ = 1 ∧
      (∃ j : CcInfB EuclVec, g = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1 / 2)) ∧
      (∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        (∀ ε : ℝ, 0 < ε → D₀ * Real.sqrt r * ε ≤ (d t r) ^ 2 →
          ∀ x : X, Solves t r (Real.sqrt r) x (ε • g) → c₀ * ε ≤ d t r * ‖x‖) ∧
        (∀ ε : ℝ, 0 < ε → D * Real.sqrt r * ε ≤ r ^ 6 →
          ∃ x : X, Solves t r (Real.sqrt r) x (ε • g) ∧
            ‖x‖ ≤ K * Real.sqrt (ε / Real.sqrt r))) ∧
      (∀ r : ℝ, 0 < r → r ≤ η₁ →
        let ε : ℝ := r ^ 6 / (D * Real.sqrt r)
        (d 0 r) ^ 2 < D₀ * Real.sqrt r * ε ∧
        ∃ x : X, Solves 0 r (Real.sqrt r) x (ε • g) ∧ d 0 r * ‖x‖ < c₀ * ε) := by
  obtain ⟨η₀, D₀, _, c₀, g, hη₀, hD₀, _, hc₀, hg_unit, hg_sm, hws⟩ := WeakConstraint.weak_sharp
  obtain ⟨D, K, η₂, hD, hK, hη₂, hrep⟩ := einstein_unconditional_r11_2_repair
  let η : ℝ := min η₀ η₂
  have hη : 0 < η := lt_min hη₀ hη₂
  let η₁ : ℝ := min η (min (Real.sqrt (D₀ / D) / 2) (c₀ / (2 * K * Real.sqrt D)))
  have hη₁ : 0 < η₁ := by
    have h1 : 0 < Real.sqrt (D₀ / D) / 2 := div_pos (Real.sqrt_pos.mpr (div_pos hD₀ hD)) (by norm_num)
    have h2 : 0 < c₀ / (2 * K * Real.sqrt D) := div_pos hc₀ (by positivity)
    exact lt_min hη (lt_min h1 h2)
  refine ⟨η, η₁, D, D₀, K, c₀, g, hη, hη₁, min_le_left _ _, hD, hD₀, hK, hc₀, hg_unit, hg_sm,
    fun t r ht hr hr' => ⟨?_, ?_⟩, fun r hr hr' => ?_⟩
  · exact (hws t r ht hr (hr'.trans (min_le_left _ _))).2
  · intro ε hε hε_bd
    have hnorm : ‖ε • g‖ = ε := by rw [norm_smul, hg_unit, mul_one, Real.norm_eq_abs, abs_of_pos hε]
    have hsmall : D * Real.sqrt r * ‖ε • g‖ ≤ r ^ 6 := by rw [hnorm]; exact hε_bd
    obtain ⟨x, hsol, hbd⟩ := hrep t r ht hr (hr'.trans (min_le_right _ _)) (ε • g) hsmall
    rw [hnorm] at hbd
    exact ⟨x, hsol, hbd⟩
  · intro ε
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hε_pos : 0 < ε := by unfold ε; positivity
    have hd0 : d 0 r = r ^ 4 := by
      simp [WeakConstraint.d]; ring
    have hr_1 : r ≤ Real.sqrt (D₀ / D) / 2 :=
      hr'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_2 : r ≤ c₀ / (2 * K * Real.sqrt D) :=
      hr'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hthresh : (d 0 r) ^ 2 < D₀ * Real.sqrt r * ε := by
      have hr_sq : r ^ 2 < D₀ / D := by
        have hlt : r < Real.sqrt (D₀ / D) :=
          lt_of_le_of_lt hr_1 (half_lt_self (Real.sqrt_pos.mpr (div_pos hD₀ hD)))
        have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (D₀ / D)]) hlt
        rwa [Real.sq_sqrt (div_pos hD₀ hD).le] at this
      have hLHS : (d 0 r) ^ 2 = r ^ 6 * r ^ 2 := by rw [hd0]; ring
      have hRHS : D₀ * Real.sqrt r * ε = r ^ 6 * (D₀ / D) := by unfold ε; field_simp
      rw [hLHS, hRHS]
      exact mul_lt_mul_of_pos_left hr_sq (pow_pos hr 6)
    refine ⟨hthresh, ?_⟩
    have hnorm : ‖ε • g‖ = ε := by rw [norm_smul, hg_unit, mul_one, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hsmall : D * Real.sqrt r * ‖ε • g‖ ≤ r ^ 6 := by
      rw [hnorm]; unfold ε; field_simp; exact le_rfl
    obtain ⟨x, hsol, hbd⟩ := hrep 0 r (by norm_num) hr
      (hr'.trans ((min_le_left _ _).trans (min_le_right _ _))) (ε • g) hsmall
    rw [hnorm] at hbd
    refine ⟨x, hsol, ?_⟩
    have hsqrt_ε : Real.sqrt (ε / Real.sqrt r) = r ^ 2 * Real.sqrt r / Real.sqrt D := by
      have heq : ε / Real.sqrt r = (r ^ 2 * Real.sqrt r) ^ 2 / D := by
        unfold ε
        rw [mul_pow, Real.sq_sqrt hr.le]
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
        field_simp; nlinarith [hsq]
      rw [heq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hLHS_le : d 0 r * ‖x‖ ≤ (K / Real.sqrt D) * r ^ 6 * Real.sqrt r := by
      rw [hd0]
      calc r ^ 4 * ‖x‖ ≤ r ^ 4 * (K * Real.sqrt (ε / Real.sqrt r)) :=
            mul_le_mul_of_nonneg_left hbd (pow_pos hr 4).le
        _ = r ^ 4 * (K * (r ^ 2 * Real.sqrt r / Real.sqrt D)) := by rw [hsqrt_ε]
        _ = (K / Real.sqrt D) * r ^ 6 * Real.sqrt r := by ring
    have hRHS_eq : c₀ * ε = (c₀ / D) * (r ^ 5 * Real.sqrt r) := by
      unfold ε
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
      field_simp; nlinarith [hsq]
    have hlt_r : (K / Real.sqrt D) * r < c₀ / D := by
      have hlt : r < c₀ / (K * Real.sqrt D) :=
        lt_of_le_of_lt hr_2 (by
          rw [show c₀ / (2 * K * Real.sqrt D) = (c₀ / (K * Real.sqrt D)) / 2 by ring]
          exact half_lt_self (div_pos hc₀ (by positivity)))
      have h1 : K * Real.sqrt D * r < c₀ := (lt_div_iff₀' (by positivity)).mp hlt
      rw [lt_div_iff₀ hD]
      have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
      have : K / Real.sqrt D * r * D = K * Real.sqrt D * r := by
        field_simp; nlinarith [hsqD]
      linarith
    have hstrict : (K / Real.sqrt D) * r ^ 6 * Real.sqrt r < (c₀ / D) * (r ^ 5 * Real.sqrt r) := by
      have hpos : 0 < r ^ 5 * Real.sqrt r := by positivity
      calc (K / Real.sqrt D) * r ^ 6 * Real.sqrt r
          = ((K / Real.sqrt D) * r) * (r ^ 5 * Real.sqrt r) := by ring
        _ < (c₀ / D) * (r ^ 5 * Real.sqrt r) := mul_lt_mul_of_pos_right hlt_r hpos
    rw [hRHS_eq]
    exact lt_of_le_of_lt hLHS_le hstrict

end Gromov.Physics.NonlinearCost
