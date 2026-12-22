module

public import MassGap.Defs
public import Gromov.Physics.YangMills.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Metric Set MeasureTheory
open Gromov.Targets Gromov.Nash Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap

variable {n d : ℕ}

private lemma contDiff_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : Set E} (hQ : IsCompact Q)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ‖f z‖ ≤ C := by
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hf.continuous.continuousOn
  exact ⟨max 0 B, le_max_left _ _, fun z hz => (hB z hz).trans (le_max_right _ _)⟩

private lemma contDiff_lipschitz_on_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : Set E} (hQ : IsCompact Q)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a b : E},
      (∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ Q) → ‖f b - f a‖ ≤ B * ‖b - a‖ := by
  have hfD_cont : ContinuousOn (fderiv ℝ f) Q :=
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hfD_cont
  refine ⟨max 0 C, le_max_left _ _, fun {a b} hseg => ?_⟩
  let γ : ℝ → F := fun s => f (a + s • (b - a))
  have hγ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (fderiv ℝ f (a + s • (b - a)) (b - a)) s :=
    fun s _ => by
      have hDd : DifferentiableAt ℝ f (a + s • (b - a)) :=
        hf.contDiffAt.differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => a + t • (b - a)) (b - a) s := by
        simpa using (hasDerivAt_const s a).fun_add ((hasDerivAt_id s).smul_const (b - a))
      exact hDd.hasFDerivAt.comp_hasDerivAt s hline
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := γ) (C := max 0 C * ‖b - a‖)
    (fun s hs => (hγ_deriv s hs).differentiableAt)
    (fun s hs => by
      rw [(hγ_deriv s hs).deriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hC _ (hseg s hs)).trans (le_max_right _ _)) (norm_nonneg _)))
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h1 : γ 1 = f b := by simp [γ]
  have h0 : γ 0 = f a := by simp [γ]
  rw [h1, h0, Real.norm_eq_abs] at hmv
  norm_num at hmv
  exact hmv

theorem ymGram_det_eq_zero_of_reducible (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    {A₀ : YMField n d} (hA₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ A₀ x)
    {φ₀ : YMGauge n d} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hker : ∀ y ∈ U, ∀ i : Fin n, ymCovDeriv L A₀ φ₀ y i = 0)
    {x : Vec n} (hx : x ∈ U) (hne : φ₀ x ≠ 0) :
    (ymGram L A₀ x).det = 0 := by
  have hzero : ymFlat (ymCovDeriv L A₀ φ₀) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    funext p
    simp [ymFlat, hker y hy p.1]
  have hGφ : ymGram L A₀ x *ᵥ φ₀ x = 0 := by
    rw [← ymGramOp_apply L hU hA₀ hx (Eventually.of_forall fun _ => hφ₀.contDiffAt)]
    exact (ymGramOp L A₀).apply_eq_zero_of_eventuallyEq_zero hzero
  by_contra hdet
  have hinv : ((ymGram L A₀ x).det⁻¹ • (ymGram L A₀ x).adjugate) * ymGram L A₀ x = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hφ0 : φ₀ x = 0 := by
    calc φ₀ x
        = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ φ₀ x := (Matrix.one_mulVec _).symm
      _ = (((ymGram L A₀ x).det⁻¹ • (ymGram L A₀ x).adjugate) * ymGram L A₀ x) *ᵥ φ₀ x := by
            rw [hinv]
      _ = ((ymGram L A₀ x).det⁻¹ • (ymGram L A₀ x).adjugate) *ᵥ (ymGram L A₀ x *ᵥ φ₀ x) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGφ, Matrix.mulVec_zero]
  exact hne hφ0

theorem ymGram_det_zero_of_abelian (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    {A₀ : YMField n d} (hA₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ A₀ x)
    {c : Vec d} (hc : c ≠ 0) (hcomm : ∀ y ∈ U, ∀ i : Fin n, L.bracket (A₀ y i) c = 0)
    {x : Vec n} (hx : x ∈ U) :
    (ymGram L A₀ x).det = 0 :=
  ymGram_det_eq_zero_of_reducible L hU hA₀ (φ₀ := fun _ => c) contDiff_const
    (fun y hy i => by simp [ymCovDeriv, pderiv_const, hcomm y hy i]) hx hc

theorem ymGram_det_zero_at_vacuum (L : MetricLieAlg d) (hd : 0 < d) (x : Vec n) :
    (ymGram L (0 : YMField n d) x).det = 0 := by
  refine ymGram_det_zero_of_abelian L isOpen_univ (fun _ _ => contDiffAt_const)
    (c := eVec ⟨0, hd⟩) ?_ (fun _ _ _ => L.bracket_zero_left _) (mem_univ x)
  intro h0
  have h1 := congrFun h0 ⟨0, hd⟩
  simp [eVec] at h1

theorem ymGram_det_lipschitz_at_reducible (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    {A₀ : YMField n d} (hA₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ A₀ x)
    {φ₀ : YMGauge n d} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hker : ∀ y ∈ U, ∀ i : Fin n, ymCovDeriv L A₀ φ₀ y i = 0)
    {Q : Set (Tower n 2 (Fin n → Vec d))} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : YMField n d} {x : Vec n},
      x ∈ U → φ₀ x ≠ 0 → Reg A x →
      (∀ s ∈ Icc (0 : ℝ) 1, jet 2 A₀ x + s • (jet 2 A x - jet 2 A₀ x) ∈ Q) →
      |(ymGram L A x).det| ≤ C * ‖jet 2 (A - A₀) x‖ := by
  let D : Tower n 2 (Fin n → Vec d) → ℝ := fun z => matDet (ymGramJet L z)
  have hD_cd : ContDiff ℝ ∞ D := contDiff_matrix_det.comp (ymGramJet_contDiff L)
  obtain ⟨C, hC_nn, hLip⟩ := contDiff_lipschitz_on_segment hQ hD_cd
  refine ⟨C, hC_nn, ?_⟩
  intro A x hx hne hA hseg
  have hA₀_reg : Reg A₀ x := Filter.eventually_of_mem (hU.mem_nhds hx) hA₀
  have hDa : D (jet 2 A₀ x) = 0 := by
    change matDet (ymGramJet L (jet 2 A₀ x)) = 0
    rw [ymGramJet_eq L hA₀_reg]
    exact ymGram_det_eq_zero_of_reducible L hU hA₀ hφ₀ hker hx hne
  have hDb : D (jet 2 A x) = (ymGram L A x).det := by
    change matDet (ymGramJet L (jet 2 A x)) = (ymGram L A x).det
    rw [ymGramJet_eq L hA]; rfl
  have hmv := hLip hseg
  rw [hDb, hDa, sub_zero, Real.norm_eq_abs] at hmv
  rwa [← jet_sub hA.atPt (hA₀ x hx) 2] at hmv

def ymPairing (ρ φ : YMGauge n d) : ℝ :=
  ∫ x : Vec n, euclInner (ρ x) (φ x)

theorem ymPairing_gauss_eq_zero (L : MetricLieAlg d) {U Lset : Set (Vec n)}
    (_hU : IsOpen U) (hL : IsCompact Lset) (hLU : Lset ⊆ U)
    {A₀ : YMField n d} (_hA₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ A₀ x)
    {φ₀ : YMGauge n d} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hker : ∀ x ∈ U, ∀ i : Fin n, ymCovDeriv L A₀ φ₀ x i = 0)
    {e : YMField n d} (he : ContDiff ℝ ∞ e) (he_off : Off Lset e) :
    ymPairing (ymGauss L A₀ e) φ₀ = 0 := by
  have hpt : (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) =
      fun x => -∑ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ₀ y)) x := by
    funext x
    by_cases hx : x ∈ U
    · have hgr := ym_green L (A := A₀) (e := e) (φ := φ₀) (x := x)
        (he.contDiffAt.differentiableAt (by simp)) (hφ₀.contDiffAt.differentiableAt (by simp))
      have h0 : ∑ i : Fin n, euclInner (e x i) (ymCovDeriv L A₀ φ₀ x i) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [euclInner, hker x hx i]
      linarith
    · have hxL : x ∉ Lset := fun hm => hx (hLU hm)
      have he_near : e =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hxL) he_off
      have hGe0 : ymGauss L A₀ e x = 0 := by
        unfold ymGauss
        have hs : ∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket (A₀ x i) (e x i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hni : (fun y => e y i) =ᶠ[𝓝 x] fun _ => (0 : Vec d) :=
              he_near.mono fun y hy => congrFun hy i
            have h0 : e x i = 0 := congrFun (he_off x hxL) i
            rw [pderiv_congr i hni, pderiv_const, h0, L.bracket_zero_right, add_zero]
        rw [hs, neg_zero]
      have hfi : ∀ i : Fin n, pderiv i (fun y => euclInner (e y i) (φ₀ y)) x = 0 := fun i => by
        have h0 : (fun y => euclInner (e y i) (φ₀ y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          he_near.mono fun y hy => by simp [euclInner, hy]
        rw [pderiv_congr i h0, pderiv_const]
      simp only [hGe0, hfi, Finset.sum_const_zero, neg_zero]
      simp [euclInner]
  have hflux_cd : ∀ i : Fin n, ContDiff ℝ ∞ (fun y => euclInner (e y i) (φ₀ y)) := fun i =>
    ContDiff.sum fun a _ =>
      (contDiff_pi.mp (contDiff_pi.mp he i) a).mul (contDiff_pi.mp hφ₀ a)
  have hflux_cs : ∀ i : Fin n, HasCompactSupport (fun y => euclInner (e y i) (φ₀ y)) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hL fun x hx => by
      by_contra hnot; exact hx (by simp [euclInner, he_off x hnot])
  unfold ymPairing
  rw [hpt, integral_neg, integral_sum_finset Finset.univ fun i _ =>
    (pderiv_contDiff i (hflux_cd i)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv i (hflux_cs i))]
  simp [fun i => integral_pderiv_eq_zero i (hflux_cd i) (hflux_cs i)]

private lemma ymPairing_bound_on_compact {Lset : Set (Vec n)} (hL : IsCompact Lset)
    {φ₀ : YMGauge n d} (hφ₀ : ContDiff ℝ ∞ φ₀) :
    ∃ W_L : ℝ, 0 ≤ W_L ∧ ∀ {f : YMGauge n d},
      ContinuousOn f Lset → Off Lset f →
      ∀ {B : ℝ}, 0 ≤ B → (∀ x ∈ Lset, ‖f x‖ ≤ B) →
      |ymPairing f φ₀| ≤ W_L * B := by
  let w : Vec n → ℝ := fun x => ∑ a : Fin d, |φ₀ x a|
  have hw_cont : ContinuousOn w Lset :=
    continuousOn_sum fun a _ => (contDiff_pi.mp hφ₀ a).continuous.abs.continuousOn
  obtain ⟨M_w, hMw_bound⟩ := hL.exists_bound_of_continuousOn hw_cont
  let Mw : ℝ := max 0 M_w
  have hMw_nn : 0 ≤ Mw := le_max_left _ _
  refine ⟨volume.real Lset * Mw, mul_nonneg ENNReal.toReal_nonneg hMw_nn, ?_⟩
  intro f hf_cont hf_off B hB hf_bound
  let Φ : Vec n → ℝ := fun x => euclInner (f x) (φ₀ x)
  have hΦ_off : ∀ x ∉ Lset, Φ x = 0 := fun x hx => by simp [Φ, hf_off x hx, euclInner]
  have hΦ_cont : ContinuousOn Φ Lset :=
    continuousOn_sum fun a _ =>
      ((continuous_apply a).comp_continuousOn hf_cont).mul
        (contDiff_pi.mp hφ₀ a).continuous.continuousOn
  have hΦ_le : ∀ x ∈ Lset, ‖Φ x‖ ≤ Mw * B := fun x hx => by
    have hfx : ‖f x‖ ≤ B := hf_bound x hx
    have hfa : ∀ a : Fin d, |f x a| ≤ B := fun a => by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (f x) a).trans hfx
    have hwx_nn : 0 ≤ w x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hwx_le : w x ≤ Mw := by
      have hb := hMw_bound x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hwx_nn] at hb
      exact hb.trans (le_max_right _ _)
    rw [Real.norm_eq_abs]
    calc |Φ x|
        = |∑ a : Fin d, f x a * φ₀ x a| := rfl
      _ ≤ ∑ a : Fin d, |f x a * φ₀ x a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, |φ₀ x a| * B := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (hfa a) (abs_nonneg _)
      _ = w x * B := by rw [← Finset.sum_mul]
      _ ≤ Mw * B := mul_le_mul_of_nonneg_right hwx_le hB
  unfold ymPairing
  change |∫ x : Vec n, Φ x| ≤ volume.real Lset * Mw * B
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hΦ_off, ← Real.norm_eq_abs]
  have hint_const : IntegrableOn (fun _ : Vec n => Mw * B) Lset volume :=
    integrableOn_const (hs := hL.measure_lt_top.ne)
  calc ‖∫ x in Lset, Φ x‖
      ≤ ∫ x in Lset, ‖Φ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Lset, Mw * B :=
        setIntegral_mono_on (hΦ_cont.integrableOn_compact hL).norm hint_const hL.measurableSet hΦ_le
    _ = volume.real Lset * (Mw * B) := by rw [setIntegral_const, smul_eq_mul]
    _ = volume.real Lset * Mw * B := by ring

private lemma ymGauss_sub_eq (L : MetricLieAlg d) (A A₀ e : YMField n d) (x : Vec n) :
    ymGauss L A e x - ymGauss L A₀ e x =
      -∑ i : Fin n, L.bracket (A x i - A₀ x i) (e x i) := by
  unfold ymGauss
  rw [sub_eq_add_neg, neg_neg]
  have h1 : -(∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket (A x i) (e x i))) +
      (∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket (A₀ x i) (e x i))) =
      -∑ i : Fin n, ((pderiv i (fun y => e y i) x + L.bracket (A x i) (e x i)) -
        (pderiv i (fun y => e y i) x + L.bracket (A₀ x i) (e x i))) := by
    rw [Finset.sum_sub_distrib]; abel
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.bracket_sub_left]; abel

private lemma norm_bracket_le (L : MetricLieAlg d) (X Y : Vec d) :
    ‖L.bracket X Y‖ ≤ ‖L.bracketCLM‖ * ‖X‖ * ‖Y‖ := by
  rw [← L.bracketCLM_apply X Y]
  exact (ContinuousLinearMap.le_opNorm (L.bracketCLM X) Y).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm L.bracketCLM X) (norm_nonneg _))

theorem ym_linear_blowup_lower_bound (L : MetricLieAlg d) {U Lset : Set (Vec n)}
    (hU : IsOpen U) (hL : IsCompact Lset) (hLU : Lset ⊆ U)
    {A₀ : YMField n d} (hA₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ A₀ x)
    {φ₀ : YMGauge n d} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hker : ∀ x ∈ U, ∀ i : Fin n, ymCovDeriv L A₀ φ₀ x i = 0) :
    ∃ C_lin : ℝ, 0 < C_lin ∧ ∀ {A e : YMField n d} {ρ : YMGauge n d} {d_dist M : ℝ},
      0 ≤ d_dist → 0 ≤ M →
      (∀ x ∈ U, ContDiffAt ℝ ∞ A x) →
      ContDiff ℝ ∞ e → Off Lset e →
      ContDiff ℝ ∞ ρ → Off Lset ρ →
      (∀ x ∈ U, ymGauss L A e x = ρ x) →
      (∀ x ∈ Lset, ‖A x - A₀ x‖ ≤ d_dist) →
      (∀ x ∈ Lset, ‖e x‖ ≤ M) →
      |ymPairing ρ φ₀| ≤ C_lin * d_dist * M := by
  classical
  obtain ⟨W_L, hWL_nn, hWL⟩ := ymPairing_bound_on_compact hL hφ₀
  let B_br : ℝ := (n : ℝ) * ‖L.bracketCLM‖
  have hBbr_nn : 0 ≤ B_br := by positivity
  refine ⟨W_L * B_br + 1, by positivity, ?_⟩
  intro A e ρ d_dist M hd hM hA he he_off hρ hρ_off hsolve hd_le hM_le
  let f : YMGauge n d := fun x =>
    if x ∈ Lset then -∑ i : Fin n, L.bracket (A x i - A₀ x i) (e x i) else 0
  have hf_off : Off Lset f := fun x hx => by simp [f, hx]
  have hf_eq_L : ∀ x ∈ Lset, f x = ρ x - ymGauss L A₀ e x := fun x hx => by
    simp only [f, hx, ↓reduceIte, ← hsolve x (hLU hx), ymGauss_sub_eq]
  have hf_cont : ContinuousOn f Lset := by
    have hcont : ContinuousOn (fun x => -∑ i : Fin n, L.bracket (A x i - A₀ x i) (e x i)) Lset := by
      intro x hx
      have hcd : ContDiffAt ℝ ∞ (fun y => -∑ i : Fin n, L.bracket (A y i - A₀ y i) (e y i)) x :=
        (ContDiffAt.sum fun i _ => L.bracket_contDiffAt
          ((contDiffAt_pi.mp (hA x (hLU hx)) i).sub (contDiffAt_pi.mp (hA₀ x (hLU hx)) i))
          (contDiffAt_pi.mp he.contDiffAt i)).neg
      exact hcd.continuousAt.continuousWithinAt
    exact hcont.congr fun x hx => by simp [f, hx]
  have hf_bound : ∀ x ∈ Lset, ‖f x‖ ≤ B_br * d_dist * M := fun x hx => by
    simp only [f, hx, ↓reduceIte, norm_neg]
    calc ‖∑ i : Fin n, L.bracket (A x i - A₀ x i) (e x i)‖
        ≤ ∑ i : Fin n, ‖L.bracket (A x i - A₀ x i) (e x i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, ‖L.bracketCLM‖ * d_dist * M := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖A x i - A₀ x i‖ ≤ d_dist :=
            (norm_le_pi_norm (A x - A₀ x) i).trans (hd_le x hx)
          have h2 : ‖e x i‖ ≤ M := (norm_le_pi_norm (e x) i).trans (hM_le x hx)
          calc ‖L.bracket (A x i - A₀ x i) (e x i)‖
              ≤ ‖L.bracketCLM‖ * ‖A x i - A₀ x i‖ * ‖e x i‖ := norm_bracket_le L _ _
            _ ≤ ‖L.bracketCLM‖ * d_dist * M :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg L.bracketCLM)) h2
                  (norm_nonneg _) (mul_nonneg (norm_nonneg L.bracketCLM) hd)
      _ = B_br * d_dist * M := by simp [B_br, mul_assoc]
  have hpair_eq : ymPairing f φ₀ = ymPairing ρ φ₀ := by
    have h0 := ymPairing_gauss_eq_zero L hU hL hLU hA₀ hφ₀ hker he he_off
    have hsplit : (fun x => euclInner (f x) (φ₀ x)) =
        fun x => euclInner (ρ x) (φ₀ x) - euclInner (ymGauss L A₀ e x) (φ₀ x) := by
      funext x
      by_cases hx : x ∈ Lset
      · rw [hf_eq_L x hx]
        simp only [euclInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      · have he_near : e =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) he_off
        have hGe0 : ymGauss L A₀ e x = 0 := by
          unfold ymGauss
          have hs : ∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket (A₀ x i) (e x i)) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hni : (fun y => e y i) =ᶠ[𝓝 x] fun _ => (0 : Vec d) :=
                he_near.mono fun y hy => congrFun hy i
              have h0 : e x i = 0 := congrFun (he_off x hx) i
              rw [pderiv_congr i hni, pderiv_const, h0, L.bracket_zero_right, add_zero]
          rw [hs, neg_zero]
        simp [hf_off x hx, hρ_off x hx, hGe0, euclInner]
    have hint_ρ : Integrable (fun x => euclInner (ρ x) (φ₀ x)) volume := by
      have hcd : ContDiff ℝ ∞ (fun x => euclInner (ρ x) (φ₀ x)) :=
        ContDiff.sum fun a _ => (contDiff_pi.mp hρ a).mul (contDiff_pi.mp hφ₀ a)
      have hcs : HasCompactSupport (fun x => euclInner (ρ x) (φ₀ x)) :=
        HasCompactSupport.of_support_subset_isCompact hL fun x hx => by
          by_contra hnot; exact hx (by simp [euclInner, hρ_off x hnot])
      exact hcd.continuous.integrable_of_hasCompactSupport hcs
    have hint_G0 : Integrable (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) volume := by
      have hcont : ContinuousOn (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) Lset := by
        intro x hx
        have hG_cd : ContDiffAt ℝ ∞ (ymGauss L A₀ e) x := by
          unfold ymGauss
          exact (ContDiffAt.sum fun i _ =>
            (pderiv_contDiffAt i (contDiffAt_pi.mp he.contDiffAt i)).add
              (L.bracket_contDiffAt (contDiffAt_pi.mp (hA₀ x (hLU hx)) i)
                (contDiffAt_pi.mp he.contDiffAt i))).neg
        exact (ContDiffAt.sum fun a _ =>
          (contDiffAt_pi.mp hG_cd a).mul (contDiffAt_pi.mp hφ₀.contDiffAt a)).continuousAt.continuousWithinAt
      have heq_ind : (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) =
          Lset.indicator (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) := by
        funext x; by_cases hx : x ∈ Lset
        · simp [hx]
        · simp only [Set.indicator_of_notMem hx]
          have h1 := congrFun hsplit x
          simp only [hf_off x hx, hρ_off x hx, euclInner, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero] at h1 ⊢
          linarith
      rw [heq_ind, integrable_indicator_iff hL.measurableSet]
      exact hcont.integrableOn_compact hL
    unfold ymPairing at h0 ⊢
    rw [hsplit, integral_sub hint_ρ hint_G0, h0, sub_zero]
  rw [← hpair_eq]
  have hbound := hWL hf_cont hf_off (mul_nonneg (mul_nonneg hBbr_nn hd) hM) hf_bound
  have h1 : W_L * (B_br * d_dist * M) ≤ (W_L * B_br + 1) * d_dist * M := by nlinarith
  exact hbound.trans h1

theorem ym_linear_blowup_inv_d {C_lin d_dist M c : ℝ} (hC : 0 < C_lin) (hd : 0 < d_dist)
    (hineq : c ≤ C_lin * d_dist * M) :
    c / (C_lin * d_dist) ≤ M := by
  have hpos : 0 < C_lin * d_dist := mul_pos hC hd
  exact (div_le_iff₀ hpos).mpr (by linarith)

theorem ym_linear_cost_tendsto_top (L : MetricLieAlg d) {U Lset : Set (Vec n)}
    (hU : IsOpen U) (hL : IsCompact Lset) (hLU : Lset ⊆ U)
    {A₀ : YMField n d} (hA₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ A₀ x)
    {φ₀ : YMGauge n d} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hker : ∀ x ∈ U, ∀ i : Fin n, ymCovDeriv L A₀ φ₀ x i = 0)
    {ρ : YMGauge n d} (hρ : ContDiff ℝ ∞ ρ) (hρ_off : Off Lset ρ)
    (hpair_ne : ymPairing ρ φ₀ ≠ 0)
    {A_seq e_seq : ℕ → YMField n d}
    (hA_seq : ∀ m, ∀ x ∈ U, ContDiffAt ℝ ∞ (A_seq m) x)
    (he_seq : ∀ m, ContDiff ℝ ∞ (e_seq m) ∧ Off Lset (e_seq m))
    (hsolve : ∀ m, ∀ x ∈ U, ymGauss L (A_seq m) (e_seq m) x = ρ x)
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ Lset, ‖A_seq m x - A₀ x‖ ≤ ε) :
    ∀ B : ℝ, ∃ N : ℕ, ∀ m ≥ N, ¬ (∀ x ∈ Lset, ‖e_seq m x‖ ≤ B) := by
  obtain ⟨C_lin, hClin_pos, hblow⟩ := ym_linear_blowup_lower_bound L hU hL hLU hA₀ hφ₀ hker
  have hc_pos : 0 < |ymPairing ρ φ₀| := abs_pos.mpr hpair_ne
  intro B
  let B' := max 1 B
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε := |ymPairing ρ φ₀| / (2 * C_lin * B')
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := hconv ε hε_pos
  refine ⟨N, fun m hm hle => ?_⟩
  have hineq := hblow hε_pos.le hB'_pos.le (hA_seq m) (he_seq m).1 (he_seq m).2 hρ hρ_off
    (hsolve m) (hN m hm) fun x hx => (hle x hx).trans (le_max_right _ _)
  have hsimp : C_lin * ε * B' = |ymPairing ρ φ₀| / 2 := by
    dsimp only [ε]; field_simp [hClin_pos.ne', hB'_pos.ne']
  linarith

theorem ym_nonlinear_blowup_lower_bound (L : MetricLieAlg d) {U Lset : Set (Vec n)}
    (hU : IsOpen U) (hL : IsCompact Lset) (hLU : Lset ⊆ U)
    {A₀ E₀ : YMField n d} (hA₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ A₀ x)
    (hE₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ E₀ x)
    {φ₀ : YMGauge n d} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hkerA : ∀ x ∈ U, ∀ i : Fin n, ymCovDeriv L A₀ φ₀ x i = 0)
    (hkerE : ∀ x ∈ U, ∀ i : Fin n, L.bracket (E₀ x i) (φ₀ x) = 0) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {A E a e : YMField n d} {ρ : YMGauge n d} {d_dist M : ℝ},
        0 ≤ d_dist → 0 ≤ M →
        (∀ x ∈ U, ContDiffAt ℝ ∞ A x) → (∀ x ∈ U, ContDiffAt ℝ ∞ E x) →
        ContDiff ℝ ∞ a → Off Lset a →
        ContDiff ℝ ∞ e → Off Lset e →
        ContDiff ℝ ∞ ρ → Off Lset ρ →
        (∀ x ∈ U, ymGauss L (A + a) (E + e) x = ymGauss L A E x + ρ x) →
        (∀ x ∈ Lset, ‖(A x - A₀ x, E x - E₀ x)‖ ≤ d_dist) →
        (∀ x ∈ Lset, ‖(a x, e x)‖ ≤ M) →
        |ymPairing ρ φ₀| ≤ C₁ * d_dist * M + C₂ * M ^ 2 := by
  classical
  obtain ⟨W_L, hWL_nn, hWL⟩ := ymPairing_bound_on_compact hL hφ₀
  let B₁ : ℝ := 2 * (n : ℝ) * ‖L.bracketCLM‖
  let B₂ : ℝ := (n : ℝ) * ‖L.bracketCLM‖
  have hB1_nn : 0 ≤ B₁ := by positivity
  have hB2_nn : 0 ≤ B₂ := by positivity
  refine ⟨W_L * B₁ + 1, W_L * B₂ + 1, by positivity, by positivity, ?_⟩
  intro A E a e ρ d_dist M hd hM hA hE ha ha_off he he_off hρ hρ_off hsolve hd_le hM_le
  let f : YMGauge n d := fun x =>
    if x ∈ Lset then
      -∑ i : Fin n,
        (L.bracket (A x i - A₀ x i) (e x i) +
         L.bracket (a x i) (E x i - E₀ x i) +
         L.bracket (a x i) (e x i))
    else 0
  have hf_off : Off Lset f := fun x hx => by simp [f, hx]
  have hf_cont : ContinuousOn f Lset := by
    have hcont : ContinuousOn (fun x => -∑ i : Fin n,
        (L.bracket (A x i - A₀ x i) (e x i) +
         L.bracket (a x i) (E x i - E₀ x i) +
         L.bracket (a x i) (e x i))) Lset := by
      intro x hx
      have hcd : ContDiffAt ℝ ∞ (fun y => -∑ i : Fin n,
          (L.bracket (A y i - A₀ y i) (e y i) +
           L.bracket (a y i) (E y i - E₀ y i) +
           L.bracket (a y i) (e y i))) x :=
        (ContDiffAt.sum fun i _ =>
          ((L.bracket_contDiffAt
              ((contDiffAt_pi.mp (hA x (hLU hx)) i).sub (contDiffAt_pi.mp (hA₀ x (hLU hx)) i))
              (contDiffAt_pi.mp he.contDiffAt i)).add
            (L.bracket_contDiffAt
              (contDiffAt_pi.mp ha.contDiffAt i)
              ((contDiffAt_pi.mp (hE x (hLU hx)) i).sub (contDiffAt_pi.mp (hE₀ x (hLU hx)) i)))).add
          (L.bracket_contDiffAt
            (contDiffAt_pi.mp ha.contDiffAt i) (contDiffAt_pi.mp he.contDiffAt i))).neg
      exact hcd.continuousAt.continuousWithinAt
    exact hcont.congr fun x hx => by simp [f, hx]

  have hf_alg : ∀ x ∈ Lset,
      f x = ρ x - ymGauss L A₀ e x + ∑ i : Fin n, L.bracket (a x i) (E₀ x i) := fun x hx => by
    have h1 := ymGauss_add_perturbation L (A := A) (E := E) (a := a) (e := e)
      (hE x (hLU hx)) he.contDiffAt
    rw [hsolve x (hLU hx)] at h1
    have hρ_eq : ρ x = ymGauss L (A + a) e x - ∑ i : Fin n, L.bracket (a x i) (E x i) := by
      funext c
      have hc := congrFun h1 c
      simp only [Pi.add_apply, Pi.sub_apply] at hc ⊢
      linarith
    have hsub := ymGauss_sub_eq L (A + a) A₀ e x
    simp only [f, hx, ↓reduceIte, hρ_eq]
    have hrewrite :
        ymGauss L (A + a) e x - (∑ i : Fin n, L.bracket (a x i) (E x i)) - ymGauss L A₀ e x +
          ∑ i : Fin n, L.bracket (a x i) (E₀ x i) =
        (ymGauss L (A + a) e x - ymGauss L A₀ e x) -
          ∑ i : Fin n, L.bracket (a x i) (E x i - E₀ x i) := by
      have hs : ∑ i : Fin n, L.bracket (a x i) (E x i - E₀ x i) =
          (∑ i : Fin n, L.bracket (a x i) (E x i)) - ∑ i : Fin n, L.bracket (a x i) (E₀ x i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => L.bracket_sub_right _ _ _
      rw [hs]; abel
    rw [hrewrite, hsub]
    have hsplit : ∑ i : Fin n, L.bracket ((A + a) x i - A₀ x i) (e x i) =
        ∑ i : Fin n, (L.bracket (A x i - A₀ x i) (e x i) + L.bracket (a x i) (e x i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (A + a) x i - A₀ x i = (A x i - A₀ x i) + a x i := by
        change (A x i + a x i) - A₀ x i = _; abel
      rw [heq, L.bracket_add_left]
    rw [hsplit]
    funext c
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
    have hsum_eq : ∑ i : Fin n, (L.bracket (A x i - A₀ x i) (e x i) c +
        L.bracket (a x i) (E x i - E₀ x i) c + L.bracket (a x i) (e x i) c) =
        (∑ i : Fin n, (L.bracket (A x i - A₀ x i) (e x i) c + L.bracket (a x i) (e x i) c)) +
        ∑ i : Fin n, L.bracket (a x i) (E x i - E₀ x i) c := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]; ring
  have hf_bound : ∀ x ∈ Lset, ‖f x‖ ≤ B₁ * d_dist * M + B₂ * M ^ 2 := fun x hx => by
    simp only [f, hx, ↓reduceIte, norm_neg]
    have hdA : ‖A x - A₀ x‖ ≤ d_dist := (norm_fst_le _).trans (hd_le x hx)
    have hdE : ‖E x - E₀ x‖ ≤ d_dist := (norm_snd_le _).trans (hd_le x hx)
    have hMa : ‖a x‖ ≤ M := (norm_fst_le _).trans (hM_le x hx)
    have hMe : ‖e x‖ ≤ M := (norm_snd_le _).trans (hM_le x hx)
    calc ‖∑ i : Fin n, (L.bracket (A x i - A₀ x i) (e x i) +
            L.bracket (a x i) (E x i - E₀ x i) + L.bracket (a x i) (e x i))‖
        ≤ ∑ i : Fin n, ‖L.bracket (A x i - A₀ x i) (e x i) +
            L.bracket (a x i) (E x i - E₀ x i) + L.bracket (a x i) (e x i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (2 * ‖L.bracketCLM‖ * d_dist * M + ‖L.bracketCLM‖ * M ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖L.bracket (A x i - A₀ x i) (e x i)‖ ≤ ‖L.bracketCLM‖ * d_dist * M := by
            have hA' : ‖A x i - A₀ x i‖ ≤ d_dist := (norm_le_pi_norm (A x - A₀ x) i).trans hdA
            have he' : ‖e x i‖ ≤ M := (norm_le_pi_norm (e x) i).trans hMe
            exact (norm_bracket_le L _ _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hA' (norm_nonneg L.bracketCLM)) he'
                (norm_nonneg _) (mul_nonneg (norm_nonneg L.bracketCLM) hd))
          have h2 : ‖L.bracket (a x i) (E x i - E₀ x i)‖ ≤ ‖L.bracketCLM‖ * d_dist * M := by
            have ha' : ‖a x i‖ ≤ M := (norm_le_pi_norm (a x) i).trans hMa
            have hE' : ‖E x i - E₀ x i‖ ≤ d_dist := (norm_le_pi_norm (E x - E₀ x) i).trans hdE
            have h := (norm_bracket_le L _ _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left ha' (norm_nonneg L.bracketCLM)) hE'
                (norm_nonneg _) (mul_nonneg (norm_nonneg L.bracketCLM) hM))
            linarith
          have h3 : ‖L.bracket (a x i) (e x i)‖ ≤ ‖L.bracketCLM‖ * M ^ 2 := by
            have ha' : ‖a x i‖ ≤ M := (norm_le_pi_norm (a x) i).trans hMa
            have he' : ‖e x i‖ ≤ M := (norm_le_pi_norm (e x) i).trans hMe
            have h := (norm_bracket_le L _ _).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left ha' (norm_nonneg L.bracketCLM)) he'
                (norm_nonneg _) (mul_nonneg (norm_nonneg L.bracketCLM) hM))
            linarith [sq M]
          calc ‖L.bracket (A x i - A₀ x i) (e x i) + L.bracket (a x i) (E x i - E₀ x i) +
                  L.bracket (a x i) (e x i)‖
              ≤ ‖L.bracket (A x i - A₀ x i) (e x i) + L.bracket (a x i) (E x i - E₀ x i)‖ +
                  ‖L.bracket (a x i) (e x i)‖ := norm_add_le _ _
            _ ≤ ‖L.bracket (A x i - A₀ x i) (e x i)‖ + ‖L.bracket (a x i) (E x i - E₀ x i)‖ +
                  ‖L.bracket (a x i) (e x i)‖ := add_le_add (norm_add_le _ _) le_rfl
            _ ≤ 2 * ‖L.bracketCLM‖ * d_dist * M + ‖L.bracketCLM‖ * M ^ 2 := by linarith
      _ = B₁ * d_dist * M + B₂ * M ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B₁, B₂]
          ring

  have hpair_eq : ymPairing f φ₀ = ymPairing ρ φ₀ := by
    have h0 := ymPairing_gauss_eq_zero L hU hL hLU hA₀ hφ₀ hkerA he he_off
    have horthE : ∀ x ∈ Lset, euclInner (∑ i : Fin n, L.bracket (a x i) (E₀ x i)) (φ₀ x) = 0 := by
      intro x hx
      have hsum : euclInner (∑ i : Fin n, L.bracket (a x i) (E₀ x i)) (φ₀ x) =
          ∑ i : Fin n, euclInner (L.bracket (a x i) (E₀ x i)) (φ₀ x) := by
        simp only [euclInner, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have had := L.ad_invariant (E₀ x i) (a x i) (φ₀ x)
      rw [hkerE x (hLU hx) i] at had
      have hzero : euclInner (a x i) (0 : Vec d) = 0 := by simp [euclInner]
      rw [hzero, add_zero] at had
      rw [L.bracket_antisymm (a x i) (E₀ x i), euclInner_neg_left, had, neg_zero]
    have hsplit : (fun x => euclInner (f x) (φ₀ x)) =
        fun x => euclInner (ρ x) (φ₀ x) - euclInner (ymGauss L A₀ e x) (φ₀ x) := by
      funext x
      by_cases hx : x ∈ Lset
      · rw [hf_alg x hx, euclInner_add_left, horthE x hx, add_zero]
        simp only [euclInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      · have he_near : e =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) he_off
        have hGe0 : ymGauss L A₀ e x = 0 := by
          unfold ymGauss
          have hs : ∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket (A₀ x i) (e x i)) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hni : (fun y => e y i) =ᶠ[𝓝 x] fun _ => (0 : Vec d) :=
                he_near.mono fun y hy => congrFun hy i
              have h0 : e x i = 0 := congrFun (he_off x hx) i
              rw [pderiv_congr i hni, pderiv_const, h0, L.bracket_zero_right, add_zero]
          rw [hs, neg_zero]
        simp [hf_off x hx, hρ_off x hx, hGe0, euclInner]
    have hint_ρ : Integrable (fun x => euclInner (ρ x) (φ₀ x)) volume := by
      have hcd : ContDiff ℝ ∞ (fun x => euclInner (ρ x) (φ₀ x)) :=
        ContDiff.sum fun a' _ => (contDiff_pi.mp hρ a').mul (contDiff_pi.mp hφ₀ a')
      have hcs : HasCompactSupport (fun x => euclInner (ρ x) (φ₀ x)) :=
        HasCompactSupport.of_support_subset_isCompact hL fun x hx => by
          by_contra hnot; exact hx (by simp [euclInner, hρ_off x hnot])
      exact hcd.continuous.integrable_of_hasCompactSupport hcs
    have hint_G0 : Integrable (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) volume := by
      have hcont : ContinuousOn (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) Lset := by
        intro x hx
        have hG_cd : ContDiffAt ℝ ∞ (ymGauss L A₀ e) x := by
          unfold ymGauss
          exact (ContDiffAt.sum fun i _ =>
            (pderiv_contDiffAt i (contDiffAt_pi.mp he.contDiffAt i)).add
              (L.bracket_contDiffAt (contDiffAt_pi.mp (hA₀ x (hLU hx)) i)
                (contDiffAt_pi.mp he.contDiffAt i))).neg
        exact (ContDiffAt.sum fun a' _ =>
          (contDiffAt_pi.mp hG_cd a').mul (contDiffAt_pi.mp hφ₀.contDiffAt a')).continuousAt.continuousWithinAt
      have heq_ind : (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) =
          Lset.indicator (fun x => euclInner (ymGauss L A₀ e x) (φ₀ x)) := by
        funext x; by_cases hx : x ∈ Lset
        · simp [hx]
        · simp only [Set.indicator_of_notMem hx]
          have h1 := congrFun hsplit x
          simp only [hf_off x hx, hρ_off x hx, euclInner, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero] at h1 ⊢
          linarith
      rw [heq_ind, integrable_indicator_iff hL.measurableSet]
      exact hcont.integrableOn_compact hL
    unfold ymPairing at h0 ⊢
    rw [hsplit, integral_sub hint_ρ hint_G0, h0, sub_zero]
  rw [← hpair_eq]
  have hbound := hWL hf_cont hf_off
    (add_nonneg (mul_nonneg (mul_nonneg hB1_nn hd) hM) (mul_nonneg hB2_nn (sq_nonneg M))) hf_bound
  have h1 : W_L * (B₁ * d_dist * M + B₂ * M ^ 2) ≤
      (W_L * B₁ + 1) * d_dist * M + (W_L * B₂ + 1) * M ^ 2 := by nlinarith [sq_nonneg M]
  exact hbound.trans h1

theorem ym_nonlinear_blowup_min_bound {C₁ C₂ d_dist M c : ℝ}
    (hC1 : 0 < C₁) (hC2 : 0 < C₂) (hd : 0 < d_dist) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hineq : c ≤ C₁ * d_dist * M + C₂ * M ^ 2) :
    min (c / (2 * C₁ * d_dist)) (Real.sqrt (c / (2 * C₂))) ≤ M := by
  by_contra hlt
  push Not at hlt
  have hlt' := lt_min_iff.mp hlt
  have h1 : C₁ * d_dist * M < c / 2 := by
    have hpos : 0 < 2 * C₁ * d_dist := by positivity
    have h := (lt_div_iff₀ hpos).mp hlt'.1
    linarith
  have h2 : C₂ * M ^ 2 < c / 2 := by
    have hsq : M ^ 2 < c / (2 * C₂) := by
      have hr : Real.sqrt (c / (2 * C₂)) ^ 2 = c / (2 * C₂) := Real.sq_sqrt (by positivity)
      rw [← hr]
      exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (c / (2 * C₂))]) hlt'.2
    have hpos : 0 < 2 * C₂ := by positivity
    have h := (lt_div_iff₀ hpos).mp hsq
    linarith
  linarith

theorem ym_nonlinear_reducible_barrier {C₂ M c : ℝ}
    (hC2 : 0 < C₂) (hM : 0 ≤ M) (hineq : c ≤ C₂ * M ^ 2) :
    Real.sqrt (c / C₂) ≤ M := by
  rw [Real.sqrt_le_iff]
  exact ⟨hM, (div_le_iff₀ hC2).mpr (by linarith)⟩

theorem ym_nonlinear_vacuum_barrier (L : MetricLieAlg d) {Lset : Set (Vec n)} (hL : IsCompact Lset)
    (φ₀ : Vec d) :
    ∃ C₂ > 0, ∀ {a e : YMField n d} {ρ : YMGauge n d} {M : ℝ},
      0 ≤ M → ContDiff ℝ ∞ a → Off Lset a → ContDiff ℝ ∞ e → Off Lset e →
      ContDiff ℝ ∞ ρ → Off Lset ρ →
      (∀ x : Vec n, ymGauss L a e x = ρ x) →
      (∀ x ∈ Lset, ‖(a x, e x)‖ ≤ M) →
      Real.sqrt (|ymPairing ρ (fun _ => φ₀)| / C₂) ≤ M := by
  obtain ⟨_, C₂, _, hC2, hbound⟩ := ym_nonlinear_blowup_lower_bound L isOpen_univ hL (subset_univ _)
    (A₀ := 0) (E₀ := 0) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (φ₀ := fun _ => φ₀) contDiff_const
    (fun _ _ _ => by simp [ymCovDeriv, pderiv_const, L.bracket_zero_left])
    (fun _ _ _ => L.bracket_zero_left _)
  refine ⟨C₂, hC2, fun {a e ρ M} hM ha ha_off he he_off hρ hρ_off hsolve hM_le => ?_⟩
  have hG0 : ∀ x : Vec n, ymGauss L (0 : YMField n d) (0 : YMField n d) x = 0 := fun x => by
    unfold ymGauss
    simp [pderiv_const, L.bracket_zero_left]
  have hineq := hbound (A := 0) (E := 0) (d_dist := 0) (M := M) le_rfl hM
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const) ha ha_off he he_off hρ hρ_off
    (fun x _ => by simpa only [zero_add, hG0 x] using hsolve x)
    (fun x _ => by simp) hM_le
  simp only [mul_zero, zero_mul, zero_add] at hineq
  exact ym_nonlinear_reducible_barrier hC2 hM hineq

section JetBounds

private lemma bracket_contDiff_gen' (L : MetricLieAlg d) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → Vec d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => L.bracket (f z) (g z)) := by
  have h := (L.bracketCLM.contDiff.comp hf).clm_apply hg
  simpa only [Function.comp_apply, MetricLieAlg.bracketCLM_apply] using h

private lemma adMat_entry_contDiff (L : MetricLieAlg d) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → Vec d} (hf : ContDiff ℝ ∞ f) (a b : Fin d) :
    ContDiff ℝ ∞ (fun z => L.adMat (f z) a b) :=
  contDiff_pi.mp (bracket_contDiff_gen' L hf contDiff_const) a

def ymCurvOpJet1 (L : MetricLieAlg d) (m k : Fin n) :
    DiffOp2Jet n 1 (Fin n → Vec d) (Fin n × Fin d) (Fin d) where
  c0 z :=
    L.adMat (jetVal0 1 z m) * (ymExtract (n := n) (d := d) k).c0 0 -
    L.adMat (jetVal0 1 z k) * (ymExtract (n := n) (d := d) m).c0 0
  c1 i _ b p :=
    (if i = m then (ymExtract (n := n) (d := d) k).c0 0 b p else 0) -
    (if i = k then (ymExtract (n := n) (d := d) m).c0 0 b p else 0)
  c2 _ _ _ := 0

lemma ymCurvOpJet1_smoothOn (L : MetricLieAlg d) (m k : Fin n) :
    (ymCurvOpJet1 (n := n) L m k).SmoothOn Set.univ := by
  have h0 : ∀ j : Fin n, ContDiff ℝ ∞ (fun z : Tower n 1 (Fin n → Vec d) => jetVal0 1 z j) :=
    fun j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) j).comp
      (jetVal0 1)).contDiff
  refine ⟨fun b p => ?_, fun _ _ _ => contDiffOn_const, fun _ _ _ _ => contDiffOn_const⟩
  unfold ymCurvOpJet1
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  exact ((ContDiff.sum fun c _ => (adMat_entry_contDiff L (h0 m) b c).mul contDiff_const).sub
    (ContDiff.sum fun c _ => (adMat_entry_contDiff L (h0 k) b c).mul contDiff_const)).contDiffOn

lemma ymCurvOpJet1_eval (L : MetricLieAlg d) (m k : Fin n) (A : YMField n d) (x : Vec n) :
    ((ymCurvOpJet1 L m k).toDiffOp2 A).c0 x = (ymCurvOp L A m k).c0 x ∧
    (∀ i, ((ymCurvOpJet1 L m k).toDiffOp2 A).c1 i x = (ymCurvOp L A m k).c1 i x) ∧
    (∀ i j, ((ymCurvOpJet1 L m k).toDiffOp2 A).c2 i j x = (ymCurvOp L A m k).c2 i j x) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymCurvOpJet1, ymCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    simp only [DiffOp2.pderivLeft, DiffOp2.leftMul, ymExtract, DiffOp2.ofMat, jetVal0_jet,
      pderiv_const]
    ring
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymCurvOpJet1, ymCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg,
      Matrix.add_apply, Matrix.neg_apply]
    simp only [DiffOp2.pderivLeft, DiffOp2.leftMul, ymExtract, DiffOp2.ofMat, pderiv_const,
      Matrix.mul_zero, Matrix.zero_apply]
    ring
  · rw [ymCurvOp_c2_zero]; rfl

def ymCurvDerivOpJet2 (L : MetricLieAlg d) (r m k : Fin n) :
    DiffOp2Jet n 2 (Fin n → Vec d) (Fin n × Fin d) (Fin d) where
  c0 z b p :=
    let z1 := truncateTower (Nat.le_succ 1) z
    jetPDeriv r (fun w => (ymCurvOpJet1 L m k).c0 w b p) z +
    (L.adMat (jetVal0 2 z r) * (ymCurvOpJet1 L m k).c0 z1) b p -
    (L.adMat (ymCurvJet1 L m k z1) * (ymExtract (n := n) (d := d) r).c0 0) b p
  c1 i z b p :=
    let z1 := truncateTower (Nat.le_succ 1) z
    (if i = r then (ymCurvOpJet1 L m k).c0 z1 b p else 0) +
    (L.adMat (jetVal0 2 z r) * (ymCurvOpJet1 L m k).c1 i z1) b p
  c2 i j z b p :=
    if i = r then (ymCurvOpJet1 L m k).c1 j (truncateTower (Nat.le_succ 1) z) b p else 0

lemma ymCurvDerivOpJet2_smoothOn (L : MetricLieAlg d) (r m k : Fin n) :
    (ymCurvDerivOpJet2 (n := n) L r m k).SmoothOn Set.univ := by
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := Fin n → Vec d) (Nat.le_succ 1)) :=
    ContinuousLinearMap.contDiff _
  have hC := ymCurvOpJet1_smoothOn (n := n) L m k
  have h0r : ContDiff ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) => jetVal0 2 z r) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) r).comp (jetVal0 2)).contDiff
  have hF : ContDiff ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
      ymCurvJet1 L m k (truncateTower (Nat.le_succ 1) z)) :=
    (ymCurvJet1_contDiff L m k).comp htr
  refine ⟨fun b p => ?_, fun i b p => ?_, fun i j b p => ?_⟩
  · unfold ymCurvDerivOpJet2
    simp only [Matrix.mul_apply]
    have h1 : ContDiffOn ℝ ∞ (jetPDeriv r (fun w => (ymCurvOpJet1 L m k).c0 w b p)) Set.univ := by
      simpa only [preimage_univ] using contDiffOn_jetPDeriv isOpen_univ (hC.1 b p) r
    have h2 : ContDiffOn ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
        ∑ c : Fin d, L.adMat (jetVal0 2 z r) b c *
          (ymCurvOpJet1 L m k).c0 (truncateTower (Nat.le_succ 1) z) c p) Set.univ :=
      ContDiffOn.sum fun c _ => (adMat_entry_contDiff L h0r b c).contDiffOn.mul
        ((hC.1 c p).comp htr.contDiffOn fun _ _ => mem_univ _)
    have h3 : ContDiffOn ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
        ∑ c : Fin d, L.adMat (ymCurvJet1 L m k (truncateTower (Nat.le_succ 1) z)) b c *
          (ymExtract (n := n) (d := d) r).c0 0 c p) Set.univ :=
      ContDiffOn.sum fun c _ => (adMat_entry_contDiff L hF b c).contDiffOn.mul contDiffOn_const
    exact (h1.add h2).sub h3
  · unfold ymCurvDerivOpJet2
    simp only [Matrix.mul_apply]
    have h1 : ContDiffOn ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
        if i = r then (ymCurvOpJet1 L m k).c0 (truncateTower (Nat.le_succ 1) z) b p else 0) Set.univ := by
      by_cases hir : i = r
      · simp only [hir, ↓reduceIte]; exact (hC.1 b p).comp htr.contDiffOn fun _ _ => mem_univ _
      · simp only [hir, ↓reduceIte]; exact contDiffOn_const
    have h2 : ContDiffOn ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
        ∑ c : Fin d, L.adMat (jetVal0 2 z r) b c *
          (ymCurvOpJet1 L m k).c1 i (truncateTower (Nat.le_succ 1) z) c p) Set.univ :=
      ContDiffOn.sum fun c _ => (adMat_entry_contDiff L h0r b c).contDiffOn.mul
        ((hC.2.1 i c p).comp htr.contDiffOn fun _ _ => mem_univ _)
    exact h1.add h2
  · unfold ymCurvDerivOpJet2
    by_cases hir : i = r
    · simp only [hir, ↓reduceIte]; exact (hC.2.1 j b p).comp htr.contDiffOn fun _ _ => mem_univ _
    · simp only [hir, ↓reduceIte]; exact contDiffOn_const

lemma ymCurvDerivOpJet2_eval (L : MetricLieAlg d) (r m k : Fin n) {A : YMField n d} {x : Vec n}
    (hA : Reg A x) :
    ((ymCurvDerivOpJet2 L r m k).toDiffOp2 A).c0 x = (ymCurvDerivOp L A r m k).c0 x ∧
    (∀ i, ((ymCurvDerivOpJet2 L r m k).toDiffOp2 A).c1 i x = (ymCurvDerivOp L A r m k).c1 i x) ∧
    (∀ i j, ((ymCurvDerivOpJet2 L r m k).toDiffOp2 A).c2 i j x = (ymCurvDerivOp L A r m k).c2 i j x) := by
  have hC := ymCurvOpJet1_smoothOn (n := n) L m k
  have h1 := ymCurvOpJet1_eval L m k A x
  dsimp only [DiffOp2Jet.toDiffOp2] at h1
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymCurvDerivOpJet2, ymCurvDerivOp, DiffOp2.sub, DiffOp2.add,
      DiffOp2.neg, Matrix.add_apply, Matrix.neg_apply]
    simp only [DiffOp2.pderivLeft, DiffOp2.leftMul, truncate_jet, jetVal0_jet,
      ymCurvJet1_jet L m k hA.atPt, Matrix.mul_apply]
    have hpd := jetPDeriv_eval isOpen_univ (hC.1 b p) hA.atPt (mem_univ _) r
    have hcongr : (fun y => (ymCurvOpJet1 L m k).c0 (jet 1 A y) b p) =
        fun y => (ymCurvOp L A m k).c0 y b p :=
      funext fun y => congrFun (congrFun (ymCurvOpJet1_eval L m k A y).1 b) p
    rw [hpd, hcongr, h1.1]
    have hex : (ymExtract (n := n) (d := d) r).c0 x = (ymExtract (n := n) (d := d) r).c0 0 := rfl
    rw [hex]
    ring
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymCurvDerivOpJet2, ymCurvDerivOp, DiffOp2.sub, DiffOp2.add,
      DiffOp2.neg, Matrix.add_apply, Matrix.neg_apply]
    simp only [DiffOp2.pderivLeft, DiffOp2.leftMul, ymExtract, DiffOp2.ofMat, truncate_jet,
      jetVal0_jet, Matrix.mul_zero, Matrix.zero_apply, neg_zero, add_zero]
    have hc1_const : (fun y => (ymCurvOp L A m k).c1 i y b p) =
        fun _ => (ymCurvOpJet1 L m k).c1 i (jet 1 A x) b p := by
      funext y
      rw [← (ymCurvOpJet1_eval L m k A y).2.1 i]
      rfl
    rw [hc1_const, pderiv_const, add_zero, h1.1, h1.2.1 i]
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymCurvDerivOpJet2, ymCurvDerivOp, DiffOp2.sub, DiffOp2.add,
      DiffOp2.neg, Matrix.add_apply, Matrix.neg_apply]
    simp only [DiffOp2.pderivLeft, DiffOp2.leftMul, ymExtract, DiffOp2.ofMat, truncate_jet,
      ymCurvOp_c2_zero, Matrix.mul_zero, Matrix.zero_apply, add_zero, neg_zero, h1.2.1 j]

def ymGramOpJet2 (L : MetricLieAlg d) :
    DiffOp2Jet n 2 (Fin n → Vec d) (Fin n × Fin d) (Fin d) where
  c0 z :=
    let z1 := truncateTower (Nat.le_succ 1) z
    (∑ m : Fin n, ∑ k : Fin n,
      (L.adMat (ymCurvJet1 L m k z1))ᵀ * (ymCurvOpJet1 L m k).c0 z1) +
    (∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
      (L.adMat (ymCurvDerivJet2 L r m k z))ᵀ * (ymCurvDerivOpJet2 L r m k).c0 z)
  c1 i z :=
    let z1 := truncateTower (Nat.le_succ 1) z
    (∑ m : Fin n, ∑ k : Fin n,
      (L.adMat (ymCurvJet1 L m k z1))ᵀ * (ymCurvOpJet1 L m k).c1 i z1) +
    (∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
      (L.adMat (ymCurvDerivJet2 L r m k z))ᵀ * (ymCurvDerivOpJet2 L r m k).c1 i z)
  c2 i j z :=
    ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
      (L.adMat (ymCurvDerivJet2 L r m k z))ᵀ * (ymCurvDerivOpJet2 L r m k).c2 i j z

lemma ymGramOpJet2_smoothOn (L : MetricLieAlg d) :
    (ymGramOpJet2 (n := n) L).SmoothOn Set.univ := by
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := Fin n → Vec d) (Nat.le_succ 1)) :=
    ContinuousLinearMap.contDiff _
  have hF : ∀ m k, ContDiff ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
      ymCurvJet1 L m k (truncateTower (Nat.le_succ 1) z)) := fun m k =>
    (ymCurvJet1_contDiff L m k).comp htr
  refine ⟨fun b p => ?_, fun i b p => ?_, fun i j b p => ?_⟩
  · unfold ymGramOpJet2
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact (ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun c _ =>
        (adMat_entry_contDiff L (hF m k) c b).contDiffOn.mul
          (((ymCurvOpJet1_smoothOn L m k).1 c p).comp htr.contDiffOn fun _ _ => mem_univ _)).add
      (ContDiffOn.sum fun r _ => ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ =>
        ContDiffOn.sum fun c _ =>
          (adMat_entry_contDiff L (ymCurvDerivJet2_contDiff L r m k) c b).contDiffOn.mul
            ((ymCurvDerivOpJet2_smoothOn L r m k).1 c p))
  · unfold ymGramOpJet2
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact (ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun c _ =>
        (adMat_entry_contDiff L (hF m k) c b).contDiffOn.mul
          (((ymCurvOpJet1_smoothOn L m k).2.1 i c p).comp htr.contDiffOn fun _ _ => mem_univ _)).add
      (ContDiffOn.sum fun r _ => ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ =>
        ContDiffOn.sum fun c _ =>
          (adMat_entry_contDiff L (ymCurvDerivJet2_contDiff L r m k) c b).contDiffOn.mul
            ((ymCurvDerivOpJet2_smoothOn L r m k).2.1 i c p))
  · unfold ymGramOpJet2
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun r _ => ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ =>
      ContDiffOn.sum fun c _ =>
        (adMat_entry_contDiff L (ymCurvDerivJet2_contDiff L r m k) c b).contDiffOn.mul
          ((ymCurvDerivOpJet2_smoothOn L r m k).2.2 i j c p)

lemma ymGramOpJet2_eval (L : MetricLieAlg d) {A : YMField n d} {x : Vec n} (hA : Reg A x) :
    ((ymGramOpJet2 L).toDiffOp2 A).c0 x = (ymGramOp L A).c0 x ∧
    (∀ i, ((ymGramOpJet2 L).toDiffOp2 A).c1 i x = (ymGramOp L A).c1 i x) ∧
    (∀ i j, ((ymGramOpJet2 L).toDiffOp2 A).c2 i j x = (ymGramOp L A).c2 i j x) := by
  have h1 : ∀ m k, (ymCurvOpJet1 L m k).c0 (jet 1 A x) = (ymCurvOp L A m k).c0 x ∧
      (∀ i, (ymCurvOpJet1 L m k).c1 i (jet 1 A x) = (ymCurvOp L A m k).c1 i x) := fun m k =>
    ⟨(ymCurvOpJet1_eval L m k A x).1, (ymCurvOpJet1_eval L m k A x).2.1⟩
  have h2 : ∀ r m k, (ymCurvDerivOpJet2 L r m k).c0 (jet 2 A x) = (ymCurvDerivOp L A r m k).c0 x ∧
      (∀ i, (ymCurvDerivOpJet2 L r m k).c1 i (jet 2 A x) = (ymCurvDerivOp L A r m k).c1 i x) ∧
      (∀ i j, (ymCurvDerivOpJet2 L r m k).c2 i j (jet 2 A x) = (ymCurvDerivOp L A r m k).c2 i j x) :=
    fun r m k => ymCurvDerivOpJet2_eval L r m k hA
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymGramOpJet2, ymGramOp, DiffOp2.add, DiffOp2.sumFinset,
      DiffOp2.leftMul, truncate_jet, ymCurvJet1_jet L _ _ hA.atPt, ymCurvDerivJet2_jet L _ _ _ hA,
      Matrix.add_apply, Matrix.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      rw [(h1 m k).1]
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [(h2 r m k).1]
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymGramOpJet2, ymGramOp, DiffOp2.add, DiffOp2.sumFinset,
      DiffOp2.leftMul, truncate_jet, ymCurvJet1_jet L _ _ hA.atPt, ymCurvDerivJet2_jet L _ _ _ hA,
      Matrix.add_apply, Matrix.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      rw [(h1 m k).2 i]
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [(h2 r m k).2.1 i]
  · ext b p
    simp only [DiffOp2Jet.toDiffOp2, ymGramOpJet2, ymGramOp, DiffOp2.add,
      Matrix.add_apply, Matrix.sum_apply]
    simp only [DiffOp2.sumFinset, DiffOp2.leftMul, ymCurvDerivJet2_jet L _ _ _ hA,
      ymCurvOp_c2_zero, Matrix.mul_zero, Matrix.zero_apply, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [(h2 r m k).2.2 i j]

def ymAdjGramOpJet2 (L : MetricLieAlg d) :
    DiffOp2Jet n 2 (Fin n → Vec d) (Fin n × Fin d) (Fin d) where
  c0 z := (toMat (ymGramJet L z)).adjugate * (ymGramOpJet2 L).c0 z
  c1 i z := (toMat (ymGramJet L z)).adjugate * (ymGramOpJet2 L).c1 i z
  c2 i j z := (toMat (ymGramJet L z)).adjugate * (ymGramOpJet2 L).c2 i j z

lemma ymAdjGramOpJet2_smoothOn (L : MetricLieAlg d) :
    (ymAdjGramOpJet2 (n := n) L).SmoothOn Set.univ := by
  have hG := ymGramOpJet2_smoothOn (n := n) L
  have hadj : ∀ b c, ContDiff ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
      (toMat (ymGramJet L z)).adjugate b c) := fun b c =>
    contDiff_pi.mp (contDiff_pi.mp (contDiff_matrix_adjugate.comp (ymGramJet_contDiff L)) b) c
  refine ⟨fun b p => ?_, fun i b p => ?_, fun i j b p => ?_⟩
  · unfold ymAdjGramOpJet2; simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun c _ => (hadj b c).contDiffOn.mul (hG.1 c p)
  · unfold ymAdjGramOpJet2; simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun c _ => (hadj b c).contDiffOn.mul (hG.2.1 i c p)
  · unfold ymAdjGramOpJet2; simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun c _ => (hadj b c).contDiffOn.mul (hG.2.2 i j c p)

private lemma pderiv_inv_mul_ym {D f : Vec n → ℝ} {x : Vec n} (i : Fin n)
    (hD : ContDiffAt ℝ ∞ D x) (hf : ContDiffAt ℝ ∞ f x) (hD0 : D x ≠ 0) :
    pderiv i (fun y => (D y)⁻¹ * f y) x =
      (D x)⁻¹ * pderiv i f x - ((D x) ^ 2)⁻¹ * (pderiv i D x * f x) := by
  have hD_d : DifferentiableAt ℝ D x := hD.differentiableAt (by simp)
  have hf_d : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hinv_d : DifferentiableAt ℝ (fun y => (D y)⁻¹) x := hD_d.inv hD0
  have hpinv : pderiv i (fun y => (D y)⁻¹) x = -((D x) ^ 2)⁻¹ * pderiv i D x := by
    have h2 := (hasDerivAt_pderiv_line (f := fun y => (D y)⁻¹) (x := x) i hinv_d).unique
      ((hasDerivAt_pderiv_line (f := D) (x := x) i hD_d).inv (by simpa [zero_smul, add_zero] using hD0))
    simp only [zero_smul, add_zero] at h2
    rw [h2]; ring
  rw [pderiv_mul i hinv_d hf_d, hpinv]; ring

private lemma pderiv2_inv_mul_ym {D f : Vec n → ℝ} {x : Vec n} (i j : Fin n)
    (hD : Reg D x) (hf : Reg f x) (hD0 : D x ≠ 0) :
    pderiv j (fun y => pderiv i (fun z => (D z)⁻¹ * f z) y) x =
      (D x)⁻¹ * pderiv j (pderiv i f) x -
      ((D x) ^ 2)⁻¹ * (pderiv i D x * pderiv j f x + pderiv j D x * pderiv i f x +
        pderiv j (pderiv i D) x * f x) +
      2 * ((D x) ^ 3)⁻¹ * (pderiv i D x * pderiv j D x * f x) := by
  have hD_ne : ∀ᶠ y in 𝓝 x, D y ≠ 0 := hD.atPt.continuousAt.eventually_ne hD0
  have hev : (fun y => pderiv i (fun z => (D z)⁻¹ * f z) y) =ᶠ[𝓝 x]
      fun y => (D y)⁻¹ * pderiv i f y - ((D y) ^ 2)⁻¹ * (pderiv i D y * f y) := by
    filter_upwards [hD, hf, hD_ne] with y hyD hyf hy0
    exact pderiv_inv_mul_ym i hyD hyf hy0
  have hD_d : DifferentiableAt ℝ D x := hD.atPt.differentiableAt (by simp)
  have hf_d : DifferentiableAt ℝ f x := hf.atPt.differentiableAt (by simp)
  have hDi_d : DifferentiableAt ℝ (pderiv i D) x := (pderiv_contDiffAt i hD.atPt).differentiableAt (by simp)
  have hfi_d : DifferentiableAt ℝ (pderiv i f) x := (pderiv_contDiffAt i hf.atPt).differentiableAt (by simp)
  have hDsq_ne : (D x) ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hDsq_d : DifferentiableAt ℝ (fun y => (D y) ^ 2) x := hD_d.pow 2
  have hDinv_d : DifferentiableAt ℝ (fun y => (D y)⁻¹) x := hD_d.inv hD0
  have hDsq_inv_d : DifferentiableAt ℝ (fun y => ((D y) ^ 2)⁻¹) x := hDsq_d.inv hDsq_ne
  have hpinv1 : pderiv j (fun y => (D y)⁻¹) x = -((D x) ^ 2)⁻¹ * pderiv j D x := by
    have h2 := (hasDerivAt_pderiv_line (f := fun y => (D y)⁻¹) (x := x) j hDinv_d).unique
      ((hasDerivAt_pderiv_line (f := D) (x := x) j hD_d).inv (by simpa [zero_smul, add_zero] using hD0))
    simp only [zero_smul, add_zero] at h2
    rw [h2]; ring
  have hpinv2 : pderiv j (fun y => ((D y) ^ 2)⁻¹) x = -2 * ((D x) ^ 3)⁻¹ * pderiv j D x := by
    have h1 := ((hasDerivAt_pderiv_line (f := D) (x := x) j hD_d).pow 2).inv
      (by simpa [zero_smul, add_zero] using hDsq_ne)
    have heq := (hasDerivAt_pderiv_line (f := fun y => ((D y) ^ 2)⁻¹) (x := x) j hDsq_inv_d).unique h1
    simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at heq
    rw [heq]; field_simp [hD0]
  rw [pderiv_congr j hev,
    pderiv_sub j (hDinv_d.fun_mul hfi_d) (hDsq_inv_d.fun_mul (hDi_d.fun_mul hf_d)),
    pderiv_mul j hDinv_d hfi_d,
    pderiv_mul j hDsq_inv_d (hDi_d.fun_mul hf_d),
    pderiv_mul j hDi_d hf_d, hpinv1, hpinv2]
  field_simp [hD0]
  ring

def ymScaledAdjJet4 (L : MetricLieAlg d) :
    DiffOp2Jet n 4 (Fin n → Vec d) (Fin d) (Fin n × Fin d) where
  c0 z a b :=
    let D : Tower n 2 (Fin n → Vec d) → ℝ := fun w => matDet (ymGramJet L w)
    let P := ymAdjGramOpJet2 (n := n) L
    let z2 := truncateTower (by omega : 2 ≤ 4) z
    let z3 := truncateTower (by omega : 3 ≤ 4) z
    let D0 := D z2
    let D1 : Fin n → ℝ := fun i => jetPDeriv i D z3
    let D2 : Fin n → Fin n → ℝ := fun i j => jetPDeriv j (jetPDeriv i D) z
    D0 ^ 2 * P.adjJet.c0 z a b +
    D0 * ((∑ i : Fin n, D1 i * P.c1 i z2 b a) -
      ∑ i : Fin n, ∑ j : Fin n,
        (D1 i * jetPDeriv j (fun w => P.c2 i j w b a) z3 +
         D1 j * jetPDeriv i (fun w => P.c2 i j w b a) z3 +
         D2 i j * P.c2 i j z2 b a)) +
    2 * ∑ i : Fin n, ∑ j : Fin n, D1 i * D1 j * P.c2 i j z2 b a
  c1 k z a b :=
    let D : Tower n 2 (Fin n → Vec d) → ℝ := fun w => matDet (ymGramJet L w)
    let P := ymAdjGramOpJet2 (n := n) L
    let z2 := truncateTower (by omega : 2 ≤ 4) z
    let z3 := truncateTower (by omega : 3 ≤ 4) z
    let D0 := D z2
    let D1 : Fin n → ℝ := fun i => jetPDeriv i D z3
    D0 ^ 2 * P.adjJet.c1 k z a b -
    D0 * ((∑ j : Fin n, D1 j * P.c2 j k z2 b a) + ∑ i : Fin n, D1 i * P.c2 k i z2 b a)
  c2 j i z a b :=
    let D0 := matDet (ymGramJet L (truncateTower (by omega : 2 ≤ 4) z))
    D0 ^ 2 * (ymAdjGramOpJet2 (n := n) L).adjJet.c2 j i z a b

lemma ymScaledAdjJet4_smoothOn (L : MetricLieAlg d) :
    (ymScaledAdjJet4 (n := n) L).SmoothOn Set.univ := by
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := n) (F := Fin n → Vec d) (by omega : 2 ≤ 4)) :=
    ContinuousLinearMap.contDiff _
  have htr3 : ContDiff ℝ ∞ (truncateTower (n := n) (F := Fin n → Vec d) (by omega : 3 ≤ 4)) :=
    ContinuousLinearMap.contDiff _
  have hD_cd : ContDiffOn ℝ ∞ (fun w : Tower n 2 (Fin n → Vec d) => matDet (ymGramJet L w)) Set.univ :=
    (contDiff_matrix_det.comp (ymGramJet_contDiff L)).contDiffOn
  have hD0 : ContDiffOn ℝ ∞ (fun z : Tower n 4 (Fin n → Vec d) =>
      matDet (ymGramJet L (truncateTower (by omega : 2 ≤ 4) z))) Set.univ :=
    hD_cd.comp htr2.contDiffOn fun _ _ => mem_univ _
  have hD1 : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z : Tower n 4 (Fin n → Vec d) =>
      jetPDeriv i (fun w => matDet (ymGramJet L w)) (truncateTower (by omega : 3 ≤ 4) z)) Set.univ :=
    fun i => (contDiffOn_jetPDeriv isOpen_univ hD_cd i).comp htr3.contDiffOn fun _ _ => mem_univ _
  have hD2 : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z : Tower n 4 (Fin n → Vec d) =>
      jetPDeriv j (jetPDeriv i (fun w => matDet (ymGramJet L w))) z) Set.univ := fun i j => by
    simpa only [preimage_univ] using
      contDiffOn_jetPDeriv isOpen_univ
        (by simpa only [preimage_univ] using contDiffOn_jetPDeriv isOpen_univ hD_cd i) j
  have hP := ymAdjGramOpJet2_smoothOn (n := n) L
  have hPadj : (ymAdjGramOpJet2 (n := n) L).adjJet.SmoothOn Set.univ := by
    simpa only [preimage_univ] using DiffOp2Jet.adjJet_smoothOn isOpen_univ hP
  have hP1 : ∀ i b a, ContDiffOn ℝ ∞ (fun z : Tower n 4 (Fin n → Vec d) =>
      (ymAdjGramOpJet2 L).c1 i (truncateTower (by omega : 2 ≤ 4) z) b a) Set.univ := fun i b a =>
    (hP.2.1 i b a).comp htr2.contDiffOn fun _ _ => mem_univ _
  have hP2 : ∀ i j b a, ContDiffOn ℝ ∞ (fun z : Tower n 4 (Fin n → Vec d) =>
      (ymAdjGramOpJet2 L).c2 i j (truncateTower (by omega : 2 ≤ 4) z) b a) Set.univ := fun i j b a =>
    (hP.2.2 i j b a).comp htr2.contDiffOn fun _ _ => mem_univ _
  have hdP2 : ∀ l i j b a, ContDiffOn ℝ ∞ (fun z : Tower n 4 (Fin n → Vec d) =>
      jetPDeriv l (fun w => (ymAdjGramOpJet2 L).c2 i j w b a) (truncateTower (by omega : 3 ≤ 4) z))
      Set.univ := fun l i j b a =>
    (contDiffOn_jetPDeriv isOpen_univ (hP.2.2 i j b a) l).comp htr3.contDiffOn fun _ _ => mem_univ _
  refine ⟨fun a b => ?_, fun k a b => ?_, fun j i a b => ?_⟩
  · exact (((hD0.pow 2).mul (hPadj.1 a b)).add
      (hD0.mul ((ContDiffOn.sum fun i _ => (hD1 i).mul (hP1 i b a)).sub
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          (((hD1 i).mul (hdP2 j i j b a)).add ((hD1 j).mul (hdP2 i i j b a))).add
            ((hD2 i j).mul (hP2 i j b a)))))).add
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((hD1 i).mul (hD1 j)).mul (hP2 i j b a)))
  · exact ((hD0.pow 2).mul (hPadj.2.1 k a b)).sub
      (hD0.mul ((ContDiffOn.sum fun j _ => (hD1 j).mul (hP2 j k b a)).add
        (ContDiffOn.sum fun i _ => (hD1 i).mul (hP2 k i b a))))
  · exact (hD0.pow 2).mul (hPadj.2.2 j i a b)

lemma ymScaledAdjJet4_eval (L : MetricLieAlg d) {A : YMField n d} {x : Vec n}
    (hA : Reg A x) (hirr : YMInfinitesimallyIrreducible L A x) :
    ((ymScaledAdjJet4 L).toDiffOp2 A).c0 x =
      ((ymGram L A x).det ^ 3) • (ymLeftInv L A).adj.c0 x ∧
    (∀ k, ((ymScaledAdjJet4 L).toDiffOp2 A).c1 k x =
      ((ymGram L A x).det ^ 3) • (ymLeftInv L A).adj.c1 k x) ∧
    (∀ j i, ((ymScaledAdjJet4 L).toDiffOp2 A).c2 j i x =
      ((ymGram L A x).det ^ 3) • (ymLeftInv L A).adj.c2 j i x) := by
  have hD_cd : ContDiffOn ℝ ∞ (fun w : Tower n 2 (Fin n → Vec d) => matDet (ymGramJet L w)) Set.univ :=
    (contDiff_matrix_det.comp (ymGramJet_contDiff L)).contDiffOn
  let D_fun : Vec n → ℝ := fun y => matDet (ymGramJet L (jet 2 A y))
  have hD_reg : Reg D_fun x := by
    filter_upwards [hA] with y hy
    exact (contDiff_matrix_det.comp (ymGramJet_contDiff L)).contDiffAt.comp y (jet_smooth hy 2)
  have hD_at_x : D_fun x = (ymGram L A x).det := by
    dsimp only [D_fun]; rw [ymGramJet_eq L hA]; rfl
  have hD0_ne : D_fun x ≠ 0 := by rw [hD_at_x]; exact hirr.ne'
  have hD1_eq : ∀ i, jetPDeriv i (fun w => matDet (ymGramJet L w)) (jet 3 A x) = pderiv i D_fun x :=
    fun i => jetPDeriv_eval isOpen_univ hD_cd hA.atPt (mem_univ _) i
  have hD2_eq : ∀ i j,
      jetPDeriv j (jetPDeriv i (fun w => matDet (ymGramJet L w))) (jet 4 A x) =
      pderiv j (pderiv i D_fun) x := fun i j => by
    have h1 := contDiffOn_jetPDeriv isOpen_univ hD_cd i
    rw [jetPDeriv_eval (by simp) h1 hA.atPt (mem_univ _) j]
    refine pderiv_congr j ?_
    filter_upwards [hA] with y hy
    exact jetPDeriv_eval isOpen_univ hD_cd hy (mem_univ _) i
  have hP := ymAdjGramOpJet2_smoothOn (n := n) L
  have hPadj_eval := DiffOp2Jet.adjJet_eval isOpen_univ hP hA (mem_univ _)
  have hP1_reg : ∀ i b a, Reg (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c1 i y b a) x := fun i b a => by
    filter_upwards [hA] with y hy
    exact ((hP.2.1 i b a).contDiffAt (isOpen_univ.mem_nhds (mem_univ _))).comp y (jet_smooth hy 2)
  have hP2_reg : ∀ i j b a, Reg (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j y b a) x := fun i j b a => by
    filter_upwards [hA] with y hy
    exact ((hP.2.2 i j b a).contDiffAt (isOpen_univ.mem_nhds (mem_univ _))).comp y (jet_smooth hy 2)
  have hdP2_eq : ∀ l i j b a,
      jetPDeriv l (fun w => (ymAdjGramOpJet2 L).c2 i j w b a) (jet 3 A x) =
      pderiv l (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j y b a) x := fun l i j b a =>
    jetPDeriv_eval isOpen_univ (hP.2.2 i j b a) hA.atPt (mem_univ _) l
  have hc0_near : ∀ b a, (fun y => (ymLeftInv L A).c0 y b a) =ᶠ[𝓝 x]
      fun y => (D_fun y)⁻¹ * ((ymAdjGramOpJet2 L).toDiffOp2 A).c0 y b a := fun b a => by
    filter_upwards [eventually_eventually_nhds.mpr hA] with y hy
    have hGe := (ymGramOpJet2_eval L hy).1
    have hGj := ymGramJet_eq L hy
    simp only [ymLeftInv, DiffOp2.leftMul, DiffOp2Jet.toDiffOp2, ymAdjGramOpJet2, D_fun,
      ← hGe, hGj, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hc1_near : ∀ i b a, (fun y => (ymLeftInv L A).c1 i y b a) =ᶠ[𝓝 x]
      fun y => (D_fun y)⁻¹ * ((ymAdjGramOpJet2 L).toDiffOp2 A).c1 i y b a := fun i b a => by
    filter_upwards [eventually_eventually_nhds.mpr hA] with y hy
    have hGe := (ymGramOpJet2_eval L hy).2.1 i
    have hGj := ymGramJet_eq L hy
    simp only [ymLeftInv, DiffOp2.leftMul, DiffOp2Jet.toDiffOp2, ymAdjGramOpJet2, D_fun,
      ← hGe, hGj, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hc2_near : ∀ i j b a, (fun y => (ymLeftInv L A).c2 i j y b a) =ᶠ[𝓝 x]
      fun y => (D_fun y)⁻¹ * ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j y b a := fun i j b a => by
    filter_upwards [eventually_eventually_nhds.mpr hA] with y hy
    have hGe := (ymGramOpJet2_eval L hy).2.2 i j
    have hGj := ymGramJet_eq L hy
    simp only [ymLeftInv, DiffOp2.leftMul, DiffOp2Jet.toDiffOp2, ymAdjGramOpJet2, D_fun,
      ← hGe, hGj, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rfl
  refine ⟨?_, fun k => ?_, fun j i => ?_⟩
  · ext a b
    change (ymScaledAdjJet4 L).c0 (jet 4 A x) a b = _
    dsimp only [ymScaledAdjJet4]
    rw [hD_at_x.symm, Matrix.smul_apply, smul_eq_mul]
    simp only [DiffOp2.adj, truncate_jet, hD1_eq, hD2_eq, hdP2_eq]
    have hPadj0 : (ymAdjGramOpJet2 L).adjJet.c0 (jet 4 A x) a b =
        ((ymAdjGramOpJet2 L).toDiffOp2 A).adj.c0 x a b := congrFun (congrFun hPadj_eval.1 a) b
    rw [hPadj0]
    simp only [DiffOp2.adj]
    have hc0x : (ymLeftInv L A).c0 x b a =
        (D_fun x)⁻¹ * ((ymAdjGramOpJet2 L).toDiffOp2 A).c0 x b a := (hc0_near b a).self_of_nhds
    have hpd1 : ∀ i, pderiv i (fun y => (ymLeftInv L A).c1 i y b a) x =
        (D_fun x)⁻¹ * pderiv i (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c1 i y b a) x -
        ((D_fun x) ^ 2)⁻¹ * (pderiv i D_fun x * ((ymAdjGramOpJet2 L).toDiffOp2 A).c1 i x b a) := fun i => by
      rw [pderiv_congr i (hc1_near i b a)]
      exact pderiv_inv_mul_ym i hD_reg.atPt (hP1_reg i b a).atPt hD0_ne
    have hpd2 : ∀ i j, pderiv j (fun y => pderiv i (fun z => (ymLeftInv L A).c2 i j z b a) y) x =
        (D_fun x)⁻¹ * pderiv j (pderiv i (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j y b a)) x -
        ((D_fun x) ^ 2)⁻¹ * (pderiv i D_fun x * pderiv j (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j y b a) x +
          pderiv j D_fun x * pderiv i (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j y b a) x +
          pderiv j (pderiv i D_fun) x * ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j x b a) +
        2 * ((D_fun x) ^ 3)⁻¹ * (pderiv i D_fun x * pderiv j D_fun x *
          ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j x b a) := fun i j => by
      have hev1 : (fun y => pderiv i (fun z => (ymLeftInv L A).c2 i j z b a) y) =ᶠ[𝓝 x]
          fun y => pderiv i (fun z => (D_fun z)⁻¹ * ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j z b a) y := by
        filter_upwards [eventually_eventually_nhds.mpr (hc2_near i j b a)] with y hy
        exact pderiv_congr i hy
      rw [pderiv_congr j hev1]
      exact pderiv2_inv_mul_ym i j hD_reg (hP2_reg i j b a) hD0_ne
    rw [hc0x]
    simp_rw [hpd1, hpd2]
    change D_fun x ^ 2 * _ + D_fun x * _ + _ = _
    dsimp only [DiffOp2Jet.toDiffOp2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hD0_ne]
    ring
  · ext a b
    change (ymScaledAdjJet4 L).c1 k (jet 4 A x) a b = _
    dsimp only [ymScaledAdjJet4]
    rw [hD_at_x.symm, Matrix.smul_apply, smul_eq_mul]
    simp only [DiffOp2.adj, truncate_jet, hD1_eq]
    have hPadj1 : (ymAdjGramOpJet2 L).adjJet.c1 k (jet 4 A x) a b =
        ((ymAdjGramOpJet2 L).toDiffOp2 A).adj.c1 k x a b := congrFun (congrFun (hPadj_eval.2.1 k) a) b
    rw [hPadj1]
    simp only [DiffOp2.adj]
    have hc1x : (ymLeftInv L A).c1 k x b a =
        (D_fun x)⁻¹ * ((ymAdjGramOpJet2 L).toDiffOp2 A).c1 k x b a := (hc1_near k b a).self_of_nhds
    have hpd : ∀ l i j, pderiv l (fun y => (ymLeftInv L A).c2 i j y b a) x =
        (D_fun x)⁻¹ * pderiv l (fun y => ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j y b a) x -
        ((D_fun x) ^ 2)⁻¹ * (pderiv l D_fun x * ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j x b a) := fun l i j => by
      rw [pderiv_congr l (hc2_near i j b a)]
      exact pderiv_inv_mul_ym l hD_reg.atPt (hP2_reg i j b a).atPt hD0_ne
    rw [hc1x]
    simp_rw [hpd]
    change D_fun x ^ 2 * _ - D_fun x * _ = _
    dsimp only [DiffOp2Jet.toDiffOp2]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hD0_ne]
    ring
  · ext a b
    change (ymScaledAdjJet4 L).c2 j i (jet 4 A x) a b = _
    dsimp only [ymScaledAdjJet4]
    rw [hD_at_x.symm]
    simp only [Matrix.smul_apply, smul_eq_mul, truncate_jet]
    have hPadj2 : (ymAdjGramOpJet2 L).adjJet.c2 j i (jet 4 A x) a b =
        ((ymAdjGramOpJet2 L).toDiffOp2 A).adj.c2 j i x a b := congrFun (congrFun (hPadj_eval.2.2 j i) a) b
    rw [hPadj2]
    simp only [DiffOp2.adj]
    have hc2x : (ymLeftInv L A).c2 i j x b a =
        (D_fun x)⁻¹ * ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j x b a := (hc2_near i j b a).self_of_nhds
    rw [hc2x]
    change D_fun x ^ 2 * ((ymAdjGramOpJet2 L).toDiffOp2 A).c2 i j x b a = _
    field_simp [hD0_ne]

private lemma norm_ymUnflat_le (w : Vec n → (Fin n × Fin d → ℝ)) (x : Vec n) :
    ‖ymUnflat w x‖ ≤ ‖w x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (w x))).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (w x))).mpr fun a => ?_
  exact norm_le_pi_norm (w x) (i, a)

theorem ymRightInv_cost_upper_bound (L : MetricLieAlg d)
    {Q : Set (Tower n 4 (Fin n → Vec d))} (hQ : IsCompact Q) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ {A : YMField n d} {ρ : YMGauge n d} {x : Vec n},
      Reg A x → YMInfinitesimallyIrreducible L A x → Reg ρ x →
      jet 4 A x ∈ Q →
      ‖ymRightInv L A ρ x‖ ≤ (C_Q / (ymGram L A x).det ^ 3) * ‖jet 2 ρ x‖ := by
  let S_clm : Tower n 4 (Fin n → Vec d) → (Tower n 2 (Vec d) →L[ℝ] (Fin n × Fin d → ℝ)) :=
    (ymScaledAdjJet4 L).toCLM 2 le_rfl
  have hS_cd : ContDiff ℝ ∞ S_clm :=
    contDiffOn_univ.mp (DiffOp2Jet.contDiffOn_toCLM (ymScaledAdjJet4_smoothOn L) 2 le_rfl)
  obtain ⟨C_Q, hCQ_nn, hC⟩ := contDiff_norm_bound hQ hS_cd
  refine ⟨C_Q, hCQ_nn, ?_⟩
  intro A ρ x hA hirr hρ hmem
  have hdet_pos : 0 < (ymGram L A x).det ^ 3 := pow_pos hirr 3
  have hsc := ymScaledAdjJet4_eval L hA hirr
  have happ : S_clm (jet 4 A x) (jet 2 ρ x) =
      ((ymGram L A x).det ^ 3) • ((ymLeftInv L A).adj.apply ρ x) := by
    rw [DiffOp2Jet.toCLM_eval _ 2 le_rfl A hρ]
    funext p
    simp only [DiffOp2.apply, hsc.1, hsc.2.1, hsc.2.2, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  have hnorm : (ymGram L A x).det ^ 3 * ‖ymRightInv L A ρ x‖ ≤ C_Q * ‖jet 2 ρ x‖ := by
    calc (ymGram L A x).det ^ 3 * ‖ymRightInv L A ρ x‖
        ≤ (ymGram L A x).det ^ 3 * ‖(ymLeftInv L A).adj.apply ρ x‖ :=
          mul_le_mul_of_nonneg_left (norm_ymUnflat_le _ x) hdet_pos.le
      _ = ‖((ymGram L A x).det ^ 3) • ((ymLeftInv L A).adj.apply ρ x)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdet_pos]
      _ = ‖S_clm (jet 4 A x) (jet 2 ρ x)‖ := by rw [happ]
      _ ≤ ‖S_clm (jet 4 A x)‖ * ‖jet 2 ρ x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_Q * ‖jet 2 ρ x‖ := mul_le_mul_of_nonneg_right (hC _ hmem) (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hdet_pos]
  linarith

theorem ymRightInv_cost_upper_bound_delta (L : MetricLieAlg d)
    {Q : Set (Tower n 4 (Fin n → Vec d))} (hQ : IsCompact Q) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ {A : YMField n d} {ρ : YMGauge n d} {x : Vec n} {δ : ℝ},
      0 < δ → δ ≤ (ymGram L A x).det → Reg A x → Reg ρ x →
      jet 4 A x ∈ Q →
      ‖ymRightInv L A ρ x‖ ≤ (C_Q / δ ^ 3) * ‖jet 2 ρ x‖ := by
  obtain ⟨C_Q, hCQ_nn, hbound⟩ := ymRightInv_cost_upper_bound (n := n) L hQ
  refine ⟨C_Q, hCQ_nn, fun {A ρ x δ} hδ hle hA hρ hmem => ?_⟩
  have h1 := hbound hA (lt_of_lt_of_le hδ hle) hρ hmem
  have hpow : δ ^ 3 ≤ (ymGram L A x).det ^ 3 := pow_le_pow_left₀ hδ.le hle 3
  have hdiv : C_Q / (ymGram L A x).det ^ 3 ≤ C_Q / δ ^ 3 :=
    div_le_div_of_nonneg_left hCQ_nn (pow_pos hδ 3) hpow
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

private def ymFlatCLM (n d : ℕ) : (Fin n → Vec d) →L[ℝ] (Fin n × Fin d → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) p.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) p.1)

private lemma opNorm_ymFlatCLM_le_one : ‖ymFlatCLM n d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun p => ?_
  exact (norm_le_pi_norm (v p.1) p.2).trans (norm_le_pi_norm v p.1)

private lemma norm_jet_ymFlat_le (k : ℕ) {η : YMField n d} {x : Vec n} (hη : ContDiffAt ℝ ∞ η x) :
    ‖jet k (ymFlat η) x‖ ≤ ‖jet k η x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (jet k η x))).mpr fun m => ?_
  change ‖iteratedFDeriv ℝ m.val ((ymFlatCLM n d) ∘ η) x‖ ≤ ‖jet k η x‖
  rw [(ymFlatCLM n d).iteratedFDeriv_comp_left hη (by simp)]
  calc ‖(ymFlatCLM n d).compContinuousMultilinearMap (iteratedFDeriv ℝ m.val η x)‖
      ≤ ‖ymFlatCLM n d‖ * ‖iteratedFDeriv ℝ m.val η x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ m.val η x‖ :=
        mul_le_mul_of_nonneg_right opNorm_ymFlatCLM_le_one (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ m.val η x‖ := one_mul _
    _ ≤ ‖jet k η x‖ := norm_le_pi_norm (jet k η x) m

theorem ym_covariant_laplacian_coercivity (L : MetricLieAlg d)
    {Q : Set (Tower n 2 (Fin n → Vec d))} (hQ : IsCompact Q) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ {A : YMField n d} {φ : YMGauge n d} {x : Vec n},
      Reg A x → Reg φ x → YMInfinitesimallyIrreducible L A x →
      jet 2 A x ∈ Q →
      ‖φ x‖ ≤ (C_Q / (ymGram L A x).det) * ‖jet 2 (ymCovDeriv L A φ) x‖ := by
  let P_clm : Tower n 2 (Fin n → Vec d) → (Tower n 2 (Fin n × Fin d → ℝ) →L[ℝ] Vec d) :=
    (ymAdjGramOpJet2 L).toCLM 2 le_rfl
  have hP_cd : ContDiff ℝ ∞ P_clm :=
    contDiffOn_univ.mp (DiffOp2Jet.contDiffOn_toCLM (ymAdjGramOpJet2_smoothOn L) 2 le_rfl)
  obtain ⟨C_Q, hCQ_nn, hC⟩ := contDiff_norm_bound hQ hP_cd
  refine ⟨C_Q, hCQ_nn, ?_⟩
  intro A φ x hA hφ hirr hmem
  have hD_reg : Reg (ymCovDeriv L A φ) x := by
    filter_upwards [hA, hφ] with y hAy hφy
    refine contDiffAt_pi.mpr fun i => ?_
    exact (pderiv_contDiffAt i hφy).add (L.bracket_contDiffAt (contDiffAt_pi.mp hAy i) hφy)
  have hDflat_reg : Reg (ymFlat (ymCovDeriv L A φ)) x := hD_reg.mono fun _ hy => ymFlat_contDiffAt hy
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hA
  have happ : P_clm (jet 2 A x) (jet 2 (ymFlat (ymCovDeriv L A φ)) x) =
      (ymGram L A x).det • φ x := by
    rw [DiffOp2Jet.toCLM_eval _ 2 le_rfl A hDflat_reg]
    have hGe := ymGramOpJet2_eval L hA
    dsimp only [DiffOp2Jet.toDiffOp2] at hGe
    have hGj := ymGramJet_eq L hA
    have hcoef_eq : ((ymAdjGramOpJet2 L).toDiffOp2 A).apply (ymFlat (ymCovDeriv L A φ)) x =
        (DiffOp2.leftMul (fun y => (ymGram L A y).adjugate) (ymGramOp L A)).apply
          (ymFlat (ymCovDeriv L A φ)) x := by
      funext b
      simp only [DiffOp2.apply, DiffOp2Jet.toDiffOp2, ymAdjGramOpJet2, DiffOp2.leftMul,
        hGe.1, hGe.2.1, hGe.2.2, hGj]
      rfl
    rw [hcoef_eq, DiffOp2.apply_leftMul,
      ymGramOp_apply L hU_open (fun y hy => hU_sub hy) hxU hφ,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hnorm : (ymGram L A x).det * ‖φ x‖ ≤ C_Q * ‖jet 2 (ymCovDeriv L A φ) x‖ := by
    calc (ymGram L A x).det * ‖φ x‖
        = ‖(ymGram L A x).det • φ x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hirr]
      _ = ‖P_clm (jet 2 A x) (jet 2 (ymFlat (ymCovDeriv L A φ)) x)‖ := by rw [happ]
      _ ≤ ‖P_clm (jet 2 A x)‖ * ‖jet 2 (ymFlat (ymCovDeriv L A φ)) x‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_Q * ‖jet 2 (ymFlat (ymCovDeriv L A φ)) x‖ :=
            mul_le_mul_of_nonneg_right (hC _ hmem) (norm_nonneg _)
      _ ≤ C_Q * ‖jet 2 (ymCovDeriv L A φ) x‖ :=
            mul_le_mul_of_nonneg_left (norm_jet_ymFlat_le 2 hD_reg.atPt) hCQ_nn
  rw [div_mul_eq_mul_div, le_div_iff₀ hirr]
  linarith

theorem ym_covariant_laplacian_coercivity_delta (L : MetricLieAlg d)
    {Q : Set (Tower n 2 (Fin n → Vec d))} (hQ : IsCompact Q) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ {A : YMField n d} {φ : YMGauge n d} {x : Vec n} {δ : ℝ},
      0 < δ → δ ≤ (ymGram L A x).det → Reg A x → Reg φ x →
      jet 2 A x ∈ Q →
      ‖φ x‖ ≤ (C_Q / δ) * ‖jet 2 (ymCovDeriv L A φ) x‖ := by
  obtain ⟨C_Q, hCQ_nn, hbound⟩ := ym_covariant_laplacian_coercivity (n := n) L hQ
  refine ⟨C_Q, hCQ_nn, fun {A φ x δ} hδ hle hA hφ hmem => ?_⟩
  have h1 := hbound hA hφ (lt_of_lt_of_le hδ hle) hmem
  have hdiv : C_Q / (ymGram L A x).det ≤ C_Q / δ := div_le_div_of_nonneg_left hCQ_nn hδ hle
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

theorem ym_faddeev_popov_pos (L : MetricLieAlg d) {U : Set (Vec n)} (hU : IsOpen U)
    {A : YMField n d} (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L A x)
    {φ : YMGauge n d} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ U)
    (hne : ∃ x ∈ U, φ x ≠ 0) :
    0 < ymPairing (ymGauss L A (ymCovDeriv L A φ)) φ := by
  have hD_cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (ymCovDeriv L A φ) x := fun x hx =>
    contDiffAt_pi.mpr fun i =>
      (pderiv_contDiffAt i hφ.contDiffAt).add
        (L.bracket_contDiffAt (contDiffAt_pi.mp (hA x hx) i) hφ.contDiffAt)
  have hadj : ymPairing (ymGauss L A (ymCovDeriv L A φ)) φ =
      ∫ x : Vec n, ∑ i : Fin n, euclInner (ymCovDeriv L A φ x i) (ymCovDeriv L A φ x i) :=
    ym_formal_adjoint_on L hU hA hD_cd hφ hcs hsupp
  rw [hadj]
  let g : Vec n → ℝ := fun x => ∑ i : Fin n, euclInner (ymCovDeriv L A φ x i) (ymCovDeriv L A φ x i)
  have hg_cd : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp (hD_cd x hx) i) a).mul
          (contDiffAt_pi.mp (contDiffAt_pi.mp (hD_cd x hx) i) a)
    · have hnot : x ∉ tsupport φ := fun hm => hx (hsupp hm)
      have hnear : φ =ᶠ[𝓝 x] fun _ => (0 : Vec d) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hzero : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
        have hDi : ∀ i, ymCovDeriv L A φ y i = 0 := fun i => by
          unfold ymCovDeriv
          rw [pderiv_congr i hy, pderiv_const, hy.self_of_nhds, L.bracket_zero_right, add_zero]
        simp [g, euclInner, hDi]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hnear : φ =ᶠ[𝓝 x] fun _ => (0 : Vec d) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hDi : ∀ i, ymCovDeriv L A φ x i = 0 := fun i => by
        unfold ymCovDeriv
        rw [pderiv_congr i hnear, pderiv_const, hnear.self_of_nhds, L.bracket_zero_right, add_zero]
      exact hx (by simp [g, euclInner, hDi])
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_cs
  have hg_nn : ∀ x : Vec n, 0 ≤ g x := fun x =>
    Finset.sum_nonneg fun i _ => euclInner_self_nonneg _
  have hirr_on := ymInfinitesimallyIrreducible_implies_irreducible L hU hA hirr
  have hD_ne : ∃ x ∈ U, ∃ i : Fin n, ymCovDeriv L A φ x i ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x₀, hx₀, hφ₀⟩ := hne
    exact hφ₀ (hirr_on φ hφ hall x₀ hx₀)
  obtain ⟨x₁, _, i₁, hne₁⟩ := hD_ne
  have hg_pos : g x₁ ≠ 0 := by
    intro h0
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => euclInner_self_nonneg _).mp h0 i₁
      (Finset.mem_univ i₁)
    exact hne₁ (euclInner_self_eq_zero.mp hi)
  exact integral_pos_of_integrable_nonneg_ne_zero hg_cd.continuous hg_int hg_nn hg_pos

end JetBounds

end YMMassGap
end
