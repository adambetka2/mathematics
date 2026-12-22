module

public import Gromov.Physics.Einstein.FlatCorrection.Operator

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.FlatCorrection

def rawBumpE3 : ContDiffBump (0 : EuclVec) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def rawBump : Vec 3 → ℝ := fun x => rawBumpE3 (toE3 x)

lemma rawBump_contDiff : ContDiff ℝ ∞ rawBump :=
  rawBumpE3.contDiff.comp toE3.contDiff

lemma rawBump_nonneg (x : Vec 3) : 0 ≤ rawBump x := rawBumpE3.nonneg

lemma rawBump_tsupport_subset : tsupport rawBump ⊆ closedBallE (1 / 2) := by
  intro x hx
  have h1 : toE3 x ∈ tsupport rawBumpE3 := by
    rw [tsupport] at hx ⊢
    have hsub : Function.support rawBump ⊆ toE3 ⁻¹' Function.support rawBumpE3 := fun y hy => hy
    exact closure_minimal (hsub.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage toE3.continuous) hx
  rw [rawBumpE3.tsupport_eq] at h1
  rwa [closedBallE_eq_preimage]

lemma rawBump_hasCompactSupport : HasCompactSupport rawBump :=
  HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1 / 2))
    (subset_closure.trans rawBump_tsupport_subset)

lemma rawBump_integral_pos : 0 < ∫ x : Vec 3, rawBump x := by
  have heq : ∫ x : Vec 3, rawBump x = ∫ y : EuclVec, rawBumpE3 y :=
    toE3_measurePreserving.integral_comp toE3.toHomeomorph.measurableEmbedding (fun y => rawBumpE3 y)
  rw [heq]
  have hpos_on : ∀ y ∈ Metric.ball (0 : EuclVec) (1 / 4), (1 : ℝ) ≤ rawBumpE3 y := fun y hy => by
    rw [rawBumpE3.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  have hint : Integrable (fun y : EuclVec => rawBumpE3 y) volume :=
    rawBumpE3.continuous.integrable_of_hasCompactSupport rawBumpE3.hasCompactSupport
  have h1 : ∫ y in Metric.ball (0 : EuclVec) (1 / 4), (1 : ℝ) ≤
      ∫ y in Metric.ball (0 : EuclVec) (1 / 4), rawBumpE3 y :=
    setIntegral_mono_on integrableOn_const hint.integrableOn Metric.isOpen_ball.measurableSet hpos_on
  have h2 : ∫ y in Metric.ball (0 : EuclVec) (1 / 4), rawBumpE3 y ≤ ∫ y : EuclVec, rawBumpE3 y :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ => rawBumpE3.nonneg)
  have hvol : 0 < ∫ _y in Metric.ball (0 : EuclVec) (1 / 4), (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      MeasureTheory.measure_ball_lt_top.ne
  linarith

def bumpEta : Vec 3 → ℝ :=
  fun x => (∫ y : Vec 3, rawBump y)⁻¹ * rawBump x

lemma bumpEta_contDiff : ContDiff ℝ ∞ bumpEta :=
  contDiff_const.mul rawBump_contDiff

lemma bumpEta_tsupport_subset : tsupport bumpEta ⊆ closedBallE (1 / 2) := by
  refine Subset.trans ?_ rawBump_tsupport_subset
  exact tsupport_mul_subset_right

lemma bumpEta_tsupport_subset_unitBall : tsupport bumpEta ⊆ unitBall :=
  bumpEta_tsupport_subset.trans (closedBallE_subset_unitBall (by norm_num))

lemma bumpEta_hasCompactSupport : HasCompactSupport bumpEta :=
  HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1 / 2))
    (subset_closure.trans bumpEta_tsupport_subset)

lemma bumpEta_nonneg (x : Vec 3) : 0 ≤ bumpEta x :=
  mul_nonneg (inv_nonneg.mpr rawBump_integral_pos.le) (rawBump_nonneg x)

lemma bumpEta_integral : ∫ x : Vec 3, bumpEta x = 1 := by
  unfold bumpEta
  rw [integral_const_mul, inv_mul_cancel₀ rawBump_integral_pos.ne']

lemma pderiv_bumpEta_tsupport_subset (j : Fin 3) :
    tsupport (pderiv j bumpEta) ⊆ closedBallE (1 / 2) := by
  refine Subset.trans ?_ bumpEta_tsupport_subset
  rw [tsupport]
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have hnear : bumpEta =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport bumpEta).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by rw [pderiv_congr j hnear]; exact pderiv_const j 0 x)

lemma integral_mul_pderiv_bumpEta {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ∫ x : Vec 3, f x * pderiv j bumpEta x = - ∫ x : Vec 3, pderiv j f x * bumpEta x := by
  have hcs1 : HasCompactSupport (fun x => f x * bumpEta x) := bumpEta_hasCompactSupport.mul_left
  have hcd1 : ContDiff ℝ ∞ (fun x => f x * bumpEta x) := hf.mul bumpEta_contDiff
  have hzero := integral_pderiv_eq_zero j hcd1 hcs1
  have hleib : (fun x => pderiv j (fun y => f y * bumpEta y) x) =
      fun x => pderiv j f x * bumpEta x + f x * pderiv j bumpEta x :=
    funext fun x => pderiv_mul j (hf.differentiable (by simp) x) (bumpEta_contDiff.differentiable (by simp) x)
  rw [hleib] at hzero
  have hint1 : Integrable (fun x => pderiv j f x * bumpEta x) volume :=
    ((pderiv_contDiff j hf).mul bumpEta_contDiff).continuous.integrable_of_hasCompactSupport
      bumpEta_hasCompactSupport.mul_left
  have hint2 : Integrable (fun x => f x * pderiv j bumpEta x) volume :=
    (hf.mul (pderiv_contDiff j bumpEta_contDiff)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv j bumpEta_hasCompactSupport).mul_left
  rw [integral_add hint1 hint2] at hzero
  linarith

def dualBumpH : Fin 4 → Vec 3 → ℝ
  | 0 => fun x => 4 * bumpEta x + ∑ k : Fin 3, x k * pderiv k bumpEta x
  | 1 => fun x => -pderiv 0 bumpEta x
  | 2 => fun x => -pderiv 1 bumpEta x
  | 3 => fun x => -pderiv 2 bumpEta x

def dualBumpM : Fin 6 → Vec 3 → Vec 3
  | 0 => fun x i => -x i * pderiv 0 bumpEta x
  | 1 => fun x i => -x i * pderiv 1 bumpEta x
  | 2 => fun x i => -x i * pderiv 2 bumpEta x
  | 3 => fun x => ![(1 / 2 : ℝ) * pderiv 1 bumpEta x, -(1 / 2 : ℝ) * pderiv 0 bumpEta x, 0]
  | 4 => fun x => ![(1 / 2 : ℝ) * pderiv 2 bumpEta x, 0, -(1 / 2 : ℝ) * pderiv 0 bumpEta x]
  | 5 => fun x => ![0, (1 / 2 : ℝ) * pderiv 2 bumpEta x, -(1 / 2 : ℝ) * pderiv 1 bumpEta x]

lemma dualBumpH_contDiff (α : Fin 4) : ContDiff ℝ ∞ (dualBumpH α) := by
  fin_cases α
  · exact (contDiff_const.mul bumpEta_contDiff).add
      (ContDiff.sum fun k _ => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).mul (pderiv_contDiff k bumpEta_contDiff))
  · exact (pderiv_contDiff 0 bumpEta_contDiff).neg
  · exact (pderiv_contDiff 1 bumpEta_contDiff).neg
  · exact (pderiv_contDiff 2 bumpEta_contDiff).neg

lemma dualBumpH_tsupport_subset (α : Fin 4) : tsupport (dualBumpH α) ⊆ closedBallE (1 / 2) := by
  fin_cases α
  · have hsub : Function.support (dualBumpH 0) ⊆ closedBallE (1 / 2) := fun x hx => by
      by_contra hnot
      have h0 : bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (bumpEta_tsupport_subset hm)
      have hd0 : ∀ k : Fin 3, pderiv k bumpEta x = 0 := fun k =>
        image_eq_zero_of_notMem_tsupport fun hm => hnot (pderiv_bumpEta_tsupport_subset k hm)
      exact hx (by simp [dualBumpH, h0, hd0])
    exact closure_minimal hsub (closedBallE_isCompact (1 / 2)).isClosed
  · exact (tsupport_neg (pderiv 0 bumpEta)).subset.trans (pderiv_bumpEta_tsupport_subset 0)
  · exact (tsupport_neg (pderiv 1 bumpEta)).subset.trans (pderiv_bumpEta_tsupport_subset 1)
  · exact (tsupport_neg (pderiv 2 bumpEta)).subset.trans (pderiv_bumpEta_tsupport_subset 2)

lemma dualBumpH_hasCompactSupport (α : Fin 4) : HasCompactSupport (dualBumpH α) :=
  HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1 / 2))
    (subset_closure.trans (dualBumpH_tsupport_subset α))

lemma dualBumpH_tsupport_subset_unitBall (α : Fin 4) : tsupport (dualBumpH α) ⊆ unitBall :=
  (dualBumpH_tsupport_subset α).trans (closedBallE_subset_unitBall (by norm_num))

lemma dualBumpM_contDiff (β : Fin 6) : ContDiff ℝ ∞ (dualBumpM β) := by
  fin_cases β
  · exact contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).neg.mul (pderiv_contDiff 0 bumpEta_contDiff)
  · exact contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).neg.mul (pderiv_contDiff 1 bumpEta_contDiff)
  · exact contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).neg.mul (pderiv_contDiff 2 bumpEta_contDiff)
  · exact contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.mul (pderiv_contDiff 1 bumpEta_contDiff)
      · exact contDiff_const.mul (pderiv_contDiff 0 bumpEta_contDiff)
      · exact contDiff_const
  · exact contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.mul (pderiv_contDiff 2 bumpEta_contDiff)
      · exact contDiff_const
      · exact contDiff_const.mul (pderiv_contDiff 0 bumpEta_contDiff)
  · exact contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const.mul (pderiv_contDiff 2 bumpEta_contDiff)
      · exact contDiff_const.mul (pderiv_contDiff 1 bumpEta_contDiff)

lemma dualBumpM_tsupport_subset (β : Fin 6) : tsupport (dualBumpM β) ⊆ closedBallE (1 / 2) := by
  have hsub : Function.support (dualBumpM β) ⊆ closedBallE (1 / 2) := fun x hx => by
    by_contra hnot
    have hd0 : ∀ k : Fin 3, pderiv k bumpEta x = 0 := fun k =>
      image_eq_zero_of_notMem_tsupport fun hm => hnot (pderiv_bumpEta_tsupport_subset k hm)
    have hzero : dualBumpM β x = 0 := by
      ext i
      fin_cases β <;> fin_cases i <;> simp [dualBumpM, hd0]
    exact hx hzero
  exact closure_minimal hsub (closedBallE_isCompact (1 / 2)).isClosed

lemma dualBumpM_hasCompactSupport (β : Fin 6) : HasCompactSupport (dualBumpM β) :=
  HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1 / 2))
    (subset_closure.trans (dualBumpM_tsupport_subset β))

lemma dualBumpM_tsupport_subset_unitBall (β : Fin 6) : tsupport (dualBumpM β) ⊆ unitBall :=
  (dualBumpM_tsupport_subset β).trans (closedBallE_subset_unitBall (by norm_num))

def dualBumpHCcInf (α : Fin 4) : CcInfB ℝ :=
  ⟨dualBumpH α, dualBumpH_contDiff α, dualBumpH_hasCompactSupport α, dualBumpH_tsupport_subset_unitBall α⟩

def dualBumpMCcInf (β : Fin 6) : CcInfB EuclVec :=
  ⟨fun x => toE3 (dualBumpM β x),
   toE3.contDiff.comp (dualBumpM_contDiff β),
   (dualBumpM_hasCompactSupport β).comp_left toE3.map_zero,
   by
     refine Subset.trans ?_ (dualBumpM_tsupport_subset_unitBall β)
     exact closure_minimal (fun x hx => subset_closure fun h0 => hx (by simp [h0])) isClosed_closure⟩

def dualBumpHL2 (α : Fin 4) : L2B ℝ := embedL2B (dualBumpHCcInf α)

def dualBumpML2 (β : Fin 6) : L2B EuclVec := embedL2B (dualBumpMCcInf β)

lemma integral_dualBumpH_mul_affineLapse (α β : Fin 4) :
    ∫ x : Vec 3, dualBumpH α x * affineLapse β x = if α = β then 1 else 0 := by
  have hint_eta : Integrable bumpEta volume :=
    bumpEta_contDiff.continuous.integrable_of_hasCompactSupport bumpEta_hasCompactSupport
  have hint_x_eta : ∀ k : Fin 3, Integrable (fun x : Vec 3 => x k * bumpEta x) volume := fun k =>
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).mul bumpEta_contDiff).continuous.integrable_of_hasCompactSupport
      bumpEta_hasCompactSupport.mul_left
  have hint_x_deta : ∀ (f : Vec 3 → ℝ) (k : Fin 3), ContDiff ℝ ∞ f →
      Integrable (fun x : Vec 3 => f x * pderiv k bumpEta x) volume := fun f k hf =>
    (hf.mul (pderiv_contDiff k bumpEta_contDiff)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv k bumpEta_hasCompactSupport).mul_left
  have hx_mul_deta : ∀ k : Fin 3, ∫ x : Vec 3, x k * pderiv k bumpEta x = -1 := fun k => by
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k) k]
    simp only [pderiv_coord, ↓reduceIte, one_mul]
    rw [bumpEta_integral]
  have hxx_mul_deta : ∀ a k : Fin 3,
      ∫ x : Vec 3, (x a * x k) * pderiv k bumpEta x =
        -(if k = a then 2 else 1) * ∫ x : Vec 3, x a * bumpEta x := fun a k => by
    rw [integral_mul_pderiv_bumpEta ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k)) k]
    have hpd : ∀ x : Vec 3, pderiv k (fun y => y a * y k) x =
        (if k = a then 1 else 0) * x k + x a := fun x => by
      rw [pderiv_mul k (differentiableAt_pi.mp differentiableAt_id a)
          (differentiableAt_pi.mp differentiableAt_id k), pderiv_coord, pderiv_coord]
      simp
    simp_rw [hpd]
    by_cases hka : k = a
    · subst hka
      simp only [↓reduceIte, one_mul]
      have h2 : (fun x : Vec 3 => (x k + x k) * bumpEta x) = fun x => 2 * (x k * bumpEta x) :=
        funext fun x => by ring
      rw [h2, integral_const_mul]; ring
    · simp only [hka, ↓reduceIte, zero_mul, zero_add]; ring
  fin_cases α <;> fin_cases β
  ·
    simp only [dualBumpH, affineLapse, mul_one, ↓reduceIte]
    rw [integral_add (hint_eta.const_mul 4)
        (integrable_finsetSum Finset.univ fun k _ => hint_x_deta (fun x => x k) k (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k)),
      integral_const_mul, bumpEta_integral,
      integral_finsetSum Finset.univ fun k _ => hint_x_deta (fun x => x k) k (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k)]
    simp [hx_mul_deta]; norm_num
  ·
    simp only [dualBumpH, affineLapse]
    have heq : (fun x : Vec 3 => (4 * bumpEta x + ∑ k : Fin 3, x k * pderiv k bumpEta x) * x 0) =
        fun x => 4 * (x 0 * bumpEta x) + ∑ k : Fin 3, (x 0 * x k) * pderiv k bumpEta x := by
      funext x; rw [add_mul, Finset.sum_mul]; congr 1; · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq, integral_add ((hint_x_eta 0).const_mul 4)
        (integrable_finsetSum Finset.univ fun k _ =>
          hint_x_deta (fun x => x 0 * x k) k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k))),
      integral_const_mul,
      integral_finsetSum Finset.univ fun k _ =>
        hint_x_deta (fun x => x 0 * x k) k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k))]
    simp_rw [hxx_mul_deta 0, Fin.sum_univ_three]
    norm_num; ring
  ·
    simp only [dualBumpH, affineLapse]
    have heq : (fun x : Vec 3 => (4 * bumpEta x + ∑ k : Fin 3, x k * pderiv k bumpEta x) * x 1) =
        fun x => 4 * (x 1 * bumpEta x) + ∑ k : Fin 3, (x 1 * x k) * pderiv k bumpEta x := by
      funext x; rw [add_mul, Finset.sum_mul]; congr 1; · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq, integral_add ((hint_x_eta 1).const_mul 4)
        (integrable_finsetSum Finset.univ fun k _ =>
          hint_x_deta (fun x => x 1 * x k) k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k))),
      integral_const_mul,
      integral_finsetSum Finset.univ fun k _ =>
        hint_x_deta (fun x => x 1 * x k) k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k))]
    simp_rw [hxx_mul_deta 1, Fin.sum_univ_three]
    norm_num; ring
  ·
    simp only [dualBumpH, affineLapse]
    have heq : (fun x : Vec 3 => (4 * bumpEta x + ∑ k : Fin 3, x k * pderiv k bumpEta x) * x 2) =
        fun x => 4 * (x 2 * bumpEta x) + ∑ k : Fin 3, (x 2 * x k) * pderiv k bumpEta x := by
      funext x; rw [add_mul, Finset.sum_mul]; congr 1; · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq, integral_add ((hint_x_eta 2).const_mul 4)
        (integrable_finsetSum Finset.univ fun k _ =>
          hint_x_deta (fun x => x 2 * x k) k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k))),
      integral_const_mul,
      integral_finsetSum Finset.univ fun k _ =>
        hint_x_deta (fun x => x 2 * x k) k ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k))]
    simp_rw [hxx_mul_deta 2, Fin.sum_univ_three]
    norm_num; ring

  all_goals
    simp only [dualBumpH, affineLapse, neg_mul, integral_neg, ↓reduceIte]
  ·
    rw [show (fun x => pderiv 0 bumpEta x * 1) = fun x => 1 * pderiv 0 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta contDiff_const 0]; simp [pderiv_const]
  ·
    rw [show (fun x : Vec 3 => pderiv 0 bumpEta x * x 0) = fun x => x 0 * pderiv 0 bumpEta x by funext x; ring]
    rw [hx_mul_deta 0]; ring
  ·
    rw [show (fun x : Vec 3 => pderiv 0 bumpEta x * x 1) = fun x => x 1 * pderiv 0 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1) 0]; simp [pderiv_coord]
  ·
    rw [show (fun x : Vec 3 => pderiv 0 bumpEta x * x 2) = fun x => x 2 * pderiv 0 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2) 0]; simp [pderiv_coord]
  ·
    rw [show (fun x => pderiv 1 bumpEta x * 1) = fun x => 1 * pderiv 1 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta contDiff_const 1]; simp [pderiv_const]
  ·
    rw [show (fun x : Vec 3 => pderiv 1 bumpEta x * x 0) = fun x => x 0 * pderiv 1 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0) 1]; simp [pderiv_coord]
  ·
    rw [show (fun x : Vec 3 => pderiv 1 bumpEta x * x 1) = fun x => x 1 * pderiv 1 bumpEta x by funext x; ring]
    rw [hx_mul_deta 1]; ring
  ·
    rw [show (fun x : Vec 3 => pderiv 1 bumpEta x * x 2) = fun x => x 2 * pderiv 1 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2) 1]; simp [pderiv_coord]
  ·
    rw [show (fun x => pderiv 2 bumpEta x * 1) = fun x => 1 * pderiv 2 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta contDiff_const 2]; simp [pderiv_const]
  ·
    rw [show (fun x : Vec 3 => pderiv 2 bumpEta x * x 0) = fun x => x 0 * pderiv 2 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0) 2]; simp [pderiv_coord]
  ·
    rw [show (fun x : Vec 3 => pderiv 2 bumpEta x * x 1) = fun x => x 1 * pderiv 2 bumpEta x by funext x; ring]
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1) 2]; simp [pderiv_coord]
  ·
    rw [show (fun x : Vec 3 => pderiv 2 bumpEta x * x 2) = fun x => x 2 * pderiv 2 bumpEta x by funext x; ring]
    rw [hx_mul_deta 2]; ring

theorem momentH_dualBumpHL2 (α β : Fin 4) :
    momentH β (dualBumpHL2 α) = if α = β then 1 else 0 := by
  rw [momentH_eq_integral]
  have h1 : ∫ x in unitBall, (dualBumpHL2 α : Vec 3 → ℝ) x * affineLapse β x =
      ∫ x : Vec 3, dualBumpH α x * affineLapse β x := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have he := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn (dualBumpHCcInf α))
    filter_upwards [he] with x hx
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm]
      change (embedL2B (dualBumpHCcInf α) : Vec 3 → ℝ) x * affineLapse β x = _
      rw [hx hm]; rfl
    · rw [Set.indicator_of_notMem hm]
      have hz : dualBumpH α x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hm (dualBumpH_tsupport_subset_unitBall α h)
      simp [hz]
  rw [h1, integral_dualBumpH_mul_affineLapse]

lemma integral_dualBumpM_inner_killingShift (α β : Fin 6) :
    ∫ x : Vec 3, euclInner (dualBumpM α x) (killingShift β x) = if α = β then 1 else 0 := by
  have hxd : ∀ a b : Fin 3, ∫ x : Vec 3, x a * pderiv b bumpEta x = if b = a then -1 else 0 := fun a b => by
    rw [integral_mul_pderiv_bumpEta (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a) b]
    simp_rw [pderiv_coord]
    by_cases hba : b = a
    · simp [hba, bumpEta_integral]
    · simp [hba]
  have hd0 : ∀ b : Fin 3, ∫ x : Vec 3, pderiv b bumpEta x = 0 := fun b =>
    integral_pderiv_eq_zero b bumpEta_contDiff bumpEta_hasCompactSupport
  have hint_xd : ∀ a b : Fin 3, Integrable (fun x : Vec 3 => x a * pderiv b bumpEta x) volume := fun a b =>
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a).mul (pderiv_contDiff b bumpEta_contDiff)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv b bumpEta_hasCompactSupport).mul_left
  have hneg_xd : ∀ a b : Fin 3, ∫ x : Vec 3, -(x a * pderiv b bumpEta x) = if b = a then 1 else 0 := fun a b => by
    rw [integral_neg, hxd a b]; split_ifs <;> norm_num
  have hhalf_d0 : ∀ (c : ℝ) (b : Fin 3), ∫ x : Vec 3, c * pderiv b bumpEta x = 0 := fun c b => by
    rw [integral_const_mul, hd0 b, mul_zero]
  have hhalf_xd : ∀ (c : ℝ) (a b : Fin 3), ∫ x : Vec 3, c * (x a * pderiv b bumpEta x) =
      if b = a then -c else 0 := fun c a b => by
    rw [integral_const_mul, hxd a b]; split_ifs <;> ring
  have hpair_xd : ∀ a b : Fin 3,
      ∫ x : Vec 3, (-(1 / 2 : ℝ) * (x a * pderiv a bumpEta x) + -(1 / 2 : ℝ) * (x b * pderiv b bumpEta x)) = 1 :=
    fun a b => by
      rw [integral_add ((hint_xd a a).const_mul _) ((hint_xd b b).const_mul _),
        hhalf_xd, hhalf_xd]
      simp; norm_num
  fin_cases α <;> fin_cases β
  all_goals
    simp only [euclInner, Fin.sum_univ_three, dualBumpM, killingShift, eVec, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 0 bumpEta x) = fun x => -(x 0 * pderiv 0 bumpEta x) by funext x; ring]
    simpa using hneg_xd 0 0
  · rw [show (fun x : Vec 3 => -x 1 * pderiv 0 bumpEta x) = fun x => -(x 1 * pderiv 0 bumpEta x) by funext x; ring]
    simpa using hneg_xd 1 0
  · rw [show (fun x : Vec 3 => -x 2 * pderiv 0 bumpEta x) = fun x => -(x 2 * pderiv 0 bumpEta x) by funext x; ring]
    simpa using hneg_xd 2 0
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 0 bumpEta x * -x 1 + -x 1 * pderiv 0 bumpEta x * x 0) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 0 bumpEta x * -x 2 + -x 2 * pderiv 0 bumpEta x * x 0) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 1 * pderiv 0 bumpEta x * -x 2 + -x 2 * pderiv 0 bumpEta x * x 1) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 1 bumpEta x) = fun x => -(x 0 * pderiv 1 bumpEta x) by funext x; ring]
    simpa using hneg_xd 0 1
  · rw [show (fun x : Vec 3 => -x 1 * pderiv 1 bumpEta x) = fun x => -(x 1 * pderiv 1 bumpEta x) by funext x; ring]
    simpa using hneg_xd 1 1
  · rw [show (fun x : Vec 3 => -x 2 * pderiv 1 bumpEta x) = fun x => -(x 2 * pderiv 1 bumpEta x) by funext x; ring]
    simpa using hneg_xd 2 1
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 1 bumpEta x * -x 1 + -x 1 * pderiv 1 bumpEta x * x 0) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 1 bumpEta x * -x 2 + -x 2 * pderiv 1 bumpEta x * x 0) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 1 * pderiv 1 bumpEta x * -x 2 + -x 2 * pderiv 1 bumpEta x * x 1) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 2 bumpEta x) = fun x => -(x 0 * pderiv 2 bumpEta x) by funext x; ring]
    simpa using hneg_xd 0 2
  · rw [show (fun x : Vec 3 => -x 1 * pderiv 2 bumpEta x) = fun x => -(x 1 * pderiv 2 bumpEta x) by funext x; ring]
    simpa using hneg_xd 1 2
  · rw [show (fun x : Vec 3 => -x 2 * pderiv 2 bumpEta x) = fun x => -(x 2 * pderiv 2 bumpEta x) by funext x; ring]
    simpa using hneg_xd 2 2
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 2 bumpEta x * -x 1 + -x 1 * pderiv 2 bumpEta x * x 0) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 0 * pderiv 2 bumpEta x * -x 2 + -x 2 * pderiv 2 bumpEta x * x 0) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · rw [show (fun x : Vec 3 => -x 1 * pderiv 2 bumpEta x * -x 2 + -x 2 * pderiv 2 bumpEta x * x 1) = fun _ => 0 by funext x; ring]
    exact integral_zero _ _
  · exact hhalf_d0 (1 / 2) 1
  · exact hhalf_d0 (-(1 / 2)) 0
  · exact integral_zero _ _
  · rw [show (fun x : Vec 3 => 1 / 2 * pderiv 1 bumpEta x * -x 1 + -(1 / 2) * pderiv 0 bumpEta x * x 0) =
        fun x => -(1 / 2 : ℝ) * (x 1 * pderiv 1 bumpEta x) + -(1 / 2 : ℝ) * (x 0 * pderiv 0 bumpEta x) by funext x; ring]
    exact hpair_xd 1 0
  · rw [show (fun x : Vec 3 => 1 / 2 * pderiv 1 bumpEta x * -x 2) =
        fun x => -(1 / 2 : ℝ) * (x 2 * pderiv 1 bumpEta x) by funext x; ring]
    simpa using hhalf_xd (-(1 / 2)) 2 1
  · rw [show (fun x : Vec 3 => -(1 / 2) * pderiv 0 bumpEta x * -x 2) =
        fun x => (1 / 2 : ℝ) * (x 2 * pderiv 0 bumpEta x) by funext x; ring]
    simpa using hhalf_xd (1 / 2) 2 0
  · exact hhalf_d0 (1 / 2) 2
  · exact integral_zero _ _
  · exact hhalf_d0 (-(1 / 2)) 0
  · rw [show (fun x : Vec 3 => 1 / 2 * pderiv 2 bumpEta x * -x 1) =
        fun x => -(1 / 2 : ℝ) * (x 1 * pderiv 2 bumpEta x) by funext x; ring]
    simpa using hhalf_xd (-(1 / 2)) 1 2
  · rw [show (fun x : Vec 3 => 1 / 2 * pderiv 2 bumpEta x * -x 2 + -(1 / 2) * pderiv 0 bumpEta x * x 0) =
        fun x => -(1 / 2 : ℝ) * (x 2 * pderiv 2 bumpEta x) + -(1 / 2 : ℝ) * (x 0 * pderiv 0 bumpEta x) by funext x; ring]
    exact hpair_xd 2 0
  · rw [show (fun x : Vec 3 => -(1 / 2) * pderiv 0 bumpEta x * x 1) =
        fun x => -(1 / 2 : ℝ) * (x 1 * pderiv 0 bumpEta x) by funext x; ring]
    simpa using hhalf_xd (-(1 / 2)) 1 0
  · exact integral_zero _ _
  · exact hhalf_d0 (1 / 2) 2
  · exact hhalf_d0 (-(1 / 2)) 1
  · rw [show (fun x : Vec 3 => 1 / 2 * pderiv 2 bumpEta x * x 0) =
        fun x => (1 / 2 : ℝ) * (x 0 * pderiv 2 bumpEta x) by funext x; ring]
    simpa using hhalf_xd (1 / 2) 0 2
  · rw [show (fun x : Vec 3 => -(1 / 2) * pderiv 1 bumpEta x * x 0) =
        fun x => -(1 / 2 : ℝ) * (x 0 * pderiv 1 bumpEta x) by funext x; ring]
    simpa using hhalf_xd (-(1 / 2)) 0 1
  · rw [show (fun x : Vec 3 => 1 / 2 * pderiv 2 bumpEta x * -x 2 + -(1 / 2) * pderiv 1 bumpEta x * x 1) =
        fun x => -(1 / 2 : ℝ) * (x 2 * pderiv 2 bumpEta x) + -(1 / 2 : ℝ) * (x 1 * pderiv 1 bumpEta x) by funext x; ring]
    exact hpair_xd 2 1

theorem momentM_dualBumpML2 (α β : Fin 6) :
    momentM β (dualBumpML2 α) = if α = β then 1 else 0 := by
  rw [momentM_eq_integral]
  have hinner : ∀ u v : Vec 3, ⟪toE3 u, toE3 v⟫ = euclInner u v := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct euclInner
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have h1 : ∫ x in unitBall, ⟪(dualBumpML2 α : Vec 3 → EuclVec) x, toE3 (killingShift β x)⟫ =
      ∫ x : Vec 3, euclInner (dualBumpM α x) (killingShift β x) := by
    rw [← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have he := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn (dualBumpMCcInf α))
    filter_upwards [he] with x hx
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm]
      change ⟪(embedL2B (dualBumpMCcInf α) : Vec 3 → EuclVec) x, toE3 (killingShift β x)⟫ = _
      rw [hx hm]; exact hinner _ _
    · rw [Set.indicator_of_notMem hm]
      have hz : dualBumpM α x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hm (dualBumpM_tsupport_subset_unitBall α h)
      simp [hz, euclInner]
  rw [h1, integral_dualBumpM_inner_killingShift]

def projH : L2B ℝ →L[ℝ] L2B ℝ :=
  ∑ α : Fin 4, (momentH α).smulRight (dualBumpHL2 α)

def projM : L2B EuclVec →L[ℝ] L2B EuclVec :=
  ∑ β : Fin 6, (momentM β).smulRight (dualBumpML2 β)

def proj0 : L2B ℝ × L2B EuclVec →L[ℝ] L2B ℝ × L2B EuclVec :=
  projH.prodMap projM

lemma projH_apply (ρ : L2B ℝ) :
    projH ρ = ∑ α : Fin 4, (momentH α ρ) • dualBumpHL2 α := by
  simp [projH]

lemma projM_apply (J : L2B EuclVec) :
    projM J = ∑ β : Fin 6, (momentM β J) • dualBumpML2 β := by
  simp [projM]

lemma momentH_projH (α : Fin 4) (ρ : L2B ℝ) :
    momentH α (projH ρ) = momentH α ρ := by
  rw [projH_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul, momentH_dualBumpHL2, mul_ite, mul_one, mul_zero]
  simp

lemma momentM_projM (β : Fin 6) (J : L2B EuclVec) :
    momentM β (projM J) = momentM β J := by
  rw [projM_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul, momentM_dualBumpML2, mul_ite, mul_one, mul_zero]
  simp

theorem projH_idempotent : projH.comp projH = projH := by
  apply ContinuousLinearMap.ext
  intro ρ
  simp only [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [projH_apply]
  conv_rhs => rw [projH_apply]
  exact Finset.sum_congr rfl fun α _ => by rw [momentH_projH]

theorem projM_idempotent : projM.comp projM = projM := by
  apply ContinuousLinearMap.ext
  intro J
  simp only [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [projM_apply]
  conv_rhs => rw [projM_apply]
  exact Finset.sum_congr rfl fun β _ => by rw [momentM_projM]

theorem proj0_idempotent : proj0.comp proj0 = proj0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨ρ, J⟩
  exact Prod.ext
    (congrFun (congrArg DFunLike.coe projH_idempotent) ρ)
    (congrFun (congrArg DFunLike.coe projM_idempotent) J)

theorem momentH_sub_projH (α : Fin 4) (ρ : L2B ℝ) :
    momentH α (ρ - projH ρ) = 0 := by
  rw [map_sub, momentH_projH, sub_self]

theorem momentM_sub_projM (β : Fin 6) (J : L2B EuclVec) :
    momentM β (J - projM J) = 0 := by
  rw [map_sub, momentM_projM, sub_self]

theorem moment0_sub_proj0 (γ : Fin 10) (f : L2B ℝ × L2B EuclVec) :
    moment0 γ (f - proj0 f) = 0 := by
  unfold moment0
  split_ifs with h
  · exact momentH_sub_projH ⟨γ.val, h⟩ f.1
  · exact momentM_sub_projM ⟨γ.val - 4, by omega⟩ f.2

def projHSmooth (ρ : Vec 3 → ℝ) (x : Vec 3) : ℝ :=
  ∑ α : Fin 4, (∫ y : Vec 3, ρ y * affineLapse α y) * dualBumpH α x

def projMSmooth (J : Vec 3 → Vec 3) (x : Vec 3) : Vec 3 :=
  ∑ β : Fin 6, (∫ y : Vec 3, euclInner (J y) (killingShift β y)) • dualBumpM β x

lemma projHSmooth_eq_explicit (ρ : Vec 3 → ℝ) (x : Vec 3) :
    projHSmooth ρ x =
      (∫ y : Vec 3, ρ y) * (4 * bumpEta x + ∑ k : Fin 3, x k * pderiv k bumpEta x) -
      ∑ k : Fin 3, (∫ y : Vec 3, y k * ρ y) * pderiv k bumpEta x := by
  unfold projHSmooth
  rw [Fin.sum_univ_four]
  simp only [affineLapse, dualBumpH, mul_one, mul_neg]
  simp_rw [Fin.sum_univ_three]
  have hmul : ∀ k : Fin 3, ∫ y : Vec 3, ρ y * y k = ∫ y : Vec 3, y k * ρ y := fun k =>
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [hmul 0, hmul 1, hmul 2]
  ring

lemma projMSmooth_eq_explicit (J : Vec 3 → Vec 3) (x : Vec 3) (i : Fin 3) :
    projMSmooth J x i =
      ∑ j : Fin 3, (∫ y : Vec 3, J y j) * (-x i * pderiv j bumpEta x) +
      (1 / 2 : ℝ) * ∑ j : Fin 3, (∫ y : Vec 3, (y i * J y j - y j * J y i)) * pderiv j bumpEta x := by
  unfold projMSmooth
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six, Fin.sum_univ_three,
    dualBumpM, killingShift, euclInner, eVec, Pi.single_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add]
  have h01 : ∫ y : Vec 3, (J y 0 * -y 1 + J y 1 * y 0) =
      ∫ y : Vec 3, (y 0 * J y 1 - y 1 * J y 0) :=
    integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h02 : ∫ y : Vec 3, (J y 0 * -y 2 + J y 2 * y 0) =
      ∫ y : Vec 3, (y 0 * J y 2 - y 2 * J y 0) :=
    integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h12 : ∫ y : Vec 3, (J y 1 * -y 2 + J y 2 * y 1) =
      ∫ y : Vec 3, (y 1 * J y 2 - y 2 * J y 1) :=
    integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h10 : ∫ y : Vec 3, (y 1 * J y 0 - y 0 * J y 1) =
      -(∫ y : Vec 3, (y 0 * J y 1 - y 1 * J y 0)) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h20 : ∫ y : Vec 3, (y 2 * J y 0 - y 0 * J y 2) =
      -(∫ y : Vec 3, (y 0 * J y 2 - y 2 * J y 0)) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have h21 : ∫ y : Vec 3, (y 2 * J y 1 - y 1 * J y 2) =
      -(∫ y : Vec 3, (y 1 * J y 2 - y 2 * J y 1)) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hself : ∀ k : Fin 3, ∫ y : Vec 3, (y k * J y k - y k * J y k) = 0 := fun k => by simp
  rw [h01, h02, h12]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [hself 0]; simp only [Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add]; ring
  · rw [hself 1, h10]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero]; ring
  · rw [hself 2, h20, h21]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero]; ring

lemma projHSmooth_agrees_projH (ρ : CcInfB ℝ) :
    (projH (embedL2B ρ) : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall] projHSmooth ρ.1 := by
  have hmom : ∀ α : Fin 4, momentH α (embedL2B ρ) = ∫ y : Vec 3, ρ.1 y * affineLapse α y := fun α => by
    rw [momentH_eq_integral, ← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have he := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn ρ)
    filter_upwards [he] with y hy
    by_cases hm : y ∈ unitBall
    · rw [Set.indicator_of_mem hm, hy hm]
    · rw [Set.indicator_of_notMem hm]
      have hz : ρ.1 y = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (ρ.2.2.2 h)
      simp [hz]
  rw [projH_apply]
  have hgen : ∀ (s : Finset (Fin 4)),
      ((∑ α ∈ s, (momentH α (embedL2B ρ)) • dualBumpHL2 α : L2B ℝ) : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall]
        fun x => ∑ α ∈ s, (∫ y : Vec 3, ρ.1 y * affineLapse α y) * dualBumpH α x := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact (Lp.coeFn_zero ℝ 2 (volume.restrict unitBall)).mono fun x hx => by
        dsimp only; rw [Finset.sum_empty, Finset.sum_empty]; exact hx
    | cons α s hα ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add ((momentH α (embedL2B ρ)) • dualBumpHL2 α) _,
        Lp.coeFn_smul (momentH α (embedL2B ρ)) (dualBumpHL2 α),
        embedL2B_coeFn (dualBumpHCcInf α), ih] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
      change (momentH α (embedL2B ρ)) * (embedL2B (dualBumpHCcInf α) : Vec 3 → ℝ) x + _ = _
      rw [h3, h4, hmom α, Finset.sum_cons]; rfl
  exact hgen Finset.univ

lemma projMSmooth_agrees_projM (J : CcInfB EuclVec) :
    (projM (embedL2B J) : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
      fun x => toE3 (projMSmooth (fun y => ofE3 (J.1 y)) x) := by
  have hinner : ∀ u v : Vec 3, ⟪toE3 u, toE3 v⟫ = euclInner u v := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct euclInner
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hmom : ∀ β : Fin 6, momentM β (embedL2B J) =
      ∫ y : Vec 3, euclInner (ofE3 (J.1 y)) (killingShift β y) := fun β => by
    rw [momentM_eq_integral, ← integral_indicator unitBall_measurableSet]
    refine integral_congr_ae ?_
    have he := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn J)
    filter_upwards [he] with y hy
    by_cases hm : y ∈ unitBall
    · rw [Set.indicator_of_mem hm, hy hm]
      conv_lhs => rw [← toE3_ofE3 (J.1 y)]
      exact hinner _ _
    · rw [Set.indicator_of_notMem hm]
      have hz : J.1 y = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (J.2.2.2 h)
      simp [hz, euclInner]
  rw [projM_apply]
  have hgen : ∀ (s : Finset (Fin 6)),
      ((∑ β ∈ s, (momentM β (embedL2B J)) • dualBumpML2 β : L2B EuclVec) : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
        fun x => ∑ β ∈ s, (∫ y : Vec 3, euclInner (ofE3 (J.1 y)) (killingShift β y)) • toE3 (dualBumpM β x) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact (Lp.coeFn_zero EuclVec 2 (volume.restrict unitBall)).mono fun x hx => by
        dsimp only; rw [Finset.sum_empty, Finset.sum_empty]; exact hx
    | cons β s hβ ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add ((momentM β (embedL2B J)) • dualBumpML2 β) _,
        Lp.coeFn_smul (momentM β (embedL2B J)) (dualBumpML2 β),
        embedL2B_coeFn (dualBumpMCcInf β), ih] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply]
      change (momentM β (embedL2B J)) • (embedL2B (dualBumpMCcInf β) : Vec 3 → EuclVec) x + _ = _
      rw [h3, h4, hmom β, Finset.sum_cons]; rfl
  refine (hgen Finset.univ).trans ?_
  filter_upwards with x
  unfold projMSmooth
  rw [map_sum]
  exact Finset.sum_congr rfl fun β _ => (map_smul toE3 _ _).symm

end Gromov.Physics.Einstein.FlatCorrection
end
