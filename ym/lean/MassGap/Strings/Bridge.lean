module

public import MassGap.Strings.Confinement
public import MassGap.Strings.Channels

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Filter Topology Set
open YMMassGap.ContinuumTarget

namespace YMMassGap.Strings

def wilsonSingleTwistLastAction4 (m M : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (U : Config4 (2 * m) (2 * M)) : ℝ :=
  wilsonPlaneTwistedAction4
    (fun q => decide (q = (⟨2 * m - 1, by omega⟩, (0 : Fin (2 * M))))) β U

lemma wilsonSingleTwistLastPartition4_eq (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    ∫ U, Real.exp (wilsonSingleTwistLastAction4 m M hm β U) ∂configHaar4 (2 * m) (2 * M) =
      wilsonSingleTwistPartition4 (2 * m) (2 * M) β := by
  let p0 : Fin (2 * m) × Fin (2 * M) := (⟨2 * m - 1, by omega⟩, (0 : Fin (2 * M)))
  change wilsonPlaneTwistedPartition4 (2 * m) (2 * M) (fun q => decide (q = p0)) β = _
  rw [wilsonPlaneTwistedPartition4_eq_of_parity (by omega) (by omega)]
  have hpar : planeTwistParity (fun q : Fin (2 * m) × Fin (2 * M) => decide (q = p0)) = true := by
    unfold planeTwistParity
    have hs : (Finset.univ.filter fun q : Fin (2 * m) × Fin (2 * M) =>
        decide (q = p0) = true) = {p0} := by
      ext q; simp
    rw [hs]; simp
  simp [hpar]

def wilsonUntwistedIntegral4 (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (F : Config4 (2 * m) (2 * M) → ℝ) : ℝ :=
  ∫ U, F U * wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M)

def wilsonSingleTwistIntegral4 (m M : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (F : Config4 (2 * m) (2 * M) → ℝ) : ℝ :=
  ∫ U, F U * Real.exp (wilsonSingleTwistLastAction4 m M hm β U) ∂configHaar4 (2 * m) (2 * M)

def wilsonNeutralProjExpect4 (m M : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (F : Config4 (2 * m) (2 * M) → ℝ) : ℝ :=
  (wilsonUntwistedIntegral4 m M β F + wilsonSingleTwistIntegral4 m M hm β F) /
    (2 * wilsonFluxPlus m M β)

def wilsonNeutralReturn4 (m M : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (F : Config4 (2 * m) (2 * M) → ℝ) : ℝ :=
  wilsonExpect4 (2 * m) (2 * M) β (fun U => F U * F (thetaLinkSite0 hm U))

def wilsonProjReturn4 (m M : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (F : Config4 (2 * m) (2 * M) → ℝ) : ℝ :=
  wilsonNeutralProjExpect4 m M hm β (fun U => F U * F (thetaLinkSite0 hm U))

lemma flip3Slice0_inv_of_strictPos0 {m M : ℕ} [NeZero (2 * m)] [NeZero (2 * M)]
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_pos : ∀ U V, (∀ e, isSitePosLink0 e → U e = V e) → F U = F V) :
    (∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) ∧
    (∀ U, F (centerFlipConfig4 (flip3Slice 0) U) = F U) := by
  refine ⟨fun U V hUV => hF_pos U V fun e he => hUV e fun hneg =>
    isSitePosLink0_disj e ⟨he, hneg⟩, fun U => hF_pos _ _ fun e he => ?_⟩
  have hfl : flip3Slice 0 e = false := by
    unfold isSitePosLink0 at he
    rcases he with ⟨_, h1, _⟩ | ⟨h0, _⟩
    · have hx0 : e.1.1 ≠ 0 := fun h => by rw [h] at h1; simp at h1
      simp [flip3Slice, hx0]
    · have hne3 : e.2 ≠ 3 := by rw [h0]; decide
      simp [flip3Slice, hne3]
  simp [centerFlipConfig4, hfl, centerElem]

private lemma integral_mul_sq_le_mul_integral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu_bd : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hv_bd : ∃ C : ℝ, ∀ x, |v x| ≤ C) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  obtain ⟨Cu, hCu⟩ := hu_bd
  obtain ⟨Cv, hCv⟩ := hv_bd
  have hiu2 : Integrable (fun x => u x ^ 2) μ :=
    Integrable.of_bound (hu.pow_const 2).aestronglyMeasurable (Cu ^ 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg (le_trans (abs_nonneg _) (hCu x))] using hCu x))
  have hiv2 : Integrable (fun x => v x ^ 2) μ :=
    Integrable.of_bound (hv.pow_const 2).aestronglyMeasurable (Cv ^ 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg (le_trans (abs_nonneg _) (hCv x))] using hCv x))
  have hiuv : Integrable (fun x => u x * v x) μ :=
    Integrable.of_bound (hu.mul hv).aestronglyMeasurable (Cu * Cv)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCu x) (hCv x) (abs_nonneg _) (le_trans (abs_nonneg _) (hCu x)))
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, u x * v x ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * u x + v x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 : ∫ x, (t * u x + v x) ^ 2 ∂μ =
        ∫ x, (t ^ 2 * u x ^ 2 + (2 * t * (u x * v x) + v x ^ 2)) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h2 : ∫ x, (t ^ 2 * u x ^ 2 + (2 * t * (u x * v x) + v x ^ 2)) ∂μ =
        (∫ x, t ^ 2 * u x ^ 2 ∂μ) + ∫ x, (2 * t * (u x * v x) + v x ^ 2) ∂μ :=
      integral_add (hiu2.const_mul (t ^ 2)) ((hiuv.const_mul (2 * t)).add hiv2)
    have h3 : ∫ x, (2 * t * (u x * v x) + v x ^ 2) ∂μ =
        (∫ x, 2 * t * (u x * v x) ∂μ) + ∫ x, v x ^ 2 ∂μ :=
      integral_add (hiuv.const_mul (2 * t)) hiv2
    rw [h1, h2, h3, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at h1
      have hcancel : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by
        field_simp [hB]
      linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have halg : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [halg, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma wilson4D_boundary_parity_split {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) :
    ∃ (a d P Mg : ℝ),
      0 ≤ P ∧ 0 ≤ Mg ∧
      wilsonUntwistedIntegral4 m M β F = a + d ∧
      wilsonSingleTwistIntegral4 m M hm β F = a - d ∧
      wilsonPartition4 (2 * m) (2 * M) β * wilsonNeutralReturn4 m M hm β F = P + Mg ∧
      a ^ 2 ≤ P * wilsonFluxPlus m M β ∧
      d ^ 2 ≤ Mg * wilsonFluxMinus m M β ∧
      ((∀ U, F (centerFlipConfig4 (flip3Slice 0) U) = F U) →
        wilsonSingleTwistIntegral4 m M hm β (fun U => F U * F (thetaLinkSite0 hm U)) = P - Mg) := by
  let B0 := { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e }
  let P0 := { e : Link4 (2 * m) (2 * M) // isSitePosLink0 e }
  let tri := reflectionTriEquiv isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
    (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi

  let wPos : Config4 (2 * m) (2 * M) → ℝ := fun U => Real.exp (wilsonAction4SitePos0 β U)
  have hwPos_cont : Continuous wPos := Real.continuous_exp.comp (continuous_wilsonAction4SitePos0 β)
  have hwPos_meas : Measurable wPos := hwPos_cont.measurable
  have hwPos_bd : ∃ C : ℝ, ∀ U, |wPos U| ≤ C := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hwPos_cont.continuousOn
    exact ⟨C, fun U => by simpa [Real.norm_eq_abs] using hC U (Set.mem_univ U)⟩
  have hwPos_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → wPos U = wPos V :=
    fun U V hUV => congrArg Real.exp (wilsonAction4SitePos0_dep β U V hUV)

  let Fw : Config4 (2 * m) (2 * M) → ℝ := fun U => F U * wPos U
  have hFw_meas : Measurable Fw := hF_meas.mul hwPos_meas
  have hFw_bd : ∃ C : ℝ, ∀ U, |Fw U| ≤ C := by
    obtain ⟨CF, hCF⟩ := hF_bd
    obtain ⟨Cw, hCw⟩ := hwPos_bd
    refine ⟨CF * Cw, fun U => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hCF U) (hCw U) (abs_nonneg _) (le_trans (abs_nonneg _) (hCF U))
  have hFw_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → Fw U = Fw V :=
    fun U V hUV => by simp only [Fw, hF_dep U V hUV, hwPos_dep U V hUV]

  let gF : (B0 → SU2) → ℝ := fun b =>
    ∫ p : P0 → SU2, Fw (tri.symm (b, (p, fun _ => 1))) ∂piHaar P0
  let h : (B0 → SU2) → ℝ := fun b =>
    ∫ p : P0 → SU2, wPos (tri.symm (b, (p, fun _ => 1))) ∂piHaar P0
  have hslice_meas : Measurable (fun bp : (B0 → SU2) × (P0 → SU2) =>
      tri.symm (bp.1, (bp.2, fun _ => 1))) :=
    tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hgF_meas : Measurable gF :=
    ((hFw_meas.comp hslice_meas).stronglyMeasurable.integral_prod_right').measurable
  have hh_meas : Measurable h :=
    ((hwPos_meas.comp hslice_meas).stronglyMeasurable.integral_prod_right').measurable
  have hgF_bd : ∃ C : ℝ, ∀ b, |gF b| ≤ C := by
    obtain ⟨C, hC⟩ := hFw_bd
    refine ⟨C, fun b => ?_⟩
    calc |gF b| ≤ ∫ p : P0 → SU2, |Fw (tri.symm (b, (p, fun _ => 1)))| ∂piHaar P0 :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _p : P0 → SU2, C ∂piHaar P0 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const C) (Eventually.of_forall fun p => hC _)
      _ = C := by simp [integral_const, Measure.real]
  have hh_bd : ∃ C : ℝ, ∀ b, |h b| ≤ C := by
    obtain ⟨C, hC⟩ := hwPos_bd
    refine ⟨C, fun b => ?_⟩
    calc |h b| ≤ ∫ p : P0 → SU2, |wPos (tri.symm (b, (p, fun _ => 1)))| ∂piHaar P0 :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _p : P0 → SU2, C ∂piHaar P0 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const C) (Eventually.of_forall fun p => hC _)
      _ = C := by simp [integral_const, Measure.real]

  let σ : (B0 → SU2) ≃ᵐ (B0 → SU2) := sigma0Bdry
  have hσ_mp : MeasurePreserving σ (piHaar B0) (piHaar B0) := sigma0Bdry_mp
  have hσ_inv : ∀ b, σ (σ b) = b := sigma0Bdry_involutive
  let gPlus : (B0 → SU2) → ℝ := fun b => (gF b + gF (σ b)) / 2
  let gMinus : (B0 → SU2) → ℝ := fun b => (gF b - gF (σ b)) / 2
  let hPlus : (B0 → SU2) → ℝ := fun b => (h b + h (σ b)) / 2
  let hMinus : (B0 → SU2) → ℝ := fun b => (h b - h (σ b)) / 2
  have hgP_meas : Measurable gPlus := (hgF_meas.add (hgF_meas.comp σ.measurable)).div_const 2
  have hgM_meas : Measurable gMinus := (hgF_meas.sub (hgF_meas.comp σ.measurable)).div_const 2
  have hhP_meas : Measurable hPlus := (hh_meas.add (hh_meas.comp σ.measurable)).div_const 2
  have hhM_meas : Measurable hMinus := (hh_meas.sub (hh_meas.comp σ.measurable)).div_const 2
  have hgP_bd : ∃ C : ℝ, ∀ b, |gPlus b| ≤ C := by
    obtain ⟨C, hC⟩ := hgF_bd
    refine ⟨C, fun b => ?_⟩
    have h1 := abs_add_le (gF b) (gF (σ b))
    have h2 : |gPlus b| = |gF b + gF (σ b)| / 2 := by simp [gPlus, abs_div]
    linarith [hC b, hC (σ b)]
  have hgM_bd : ∃ C : ℝ, ∀ b, |gMinus b| ≤ C := by
    obtain ⟨C, hC⟩ := hgF_bd
    refine ⟨C, fun b => ?_⟩
    have h1 := abs_sub (gF b) (gF (σ b))
    have h2 : |gMinus b| = |gF b - gF (σ b)| / 2 := by simp [gMinus, abs_div]
    linarith [hC b, hC (σ b)]
  have hhP_bd : ∃ C : ℝ, ∀ b, |hPlus b| ≤ C := by
    obtain ⟨C, hC⟩ := hh_bd
    refine ⟨C, fun b => ?_⟩
    have h1 := abs_add_le (h b) (h (σ b))
    have h2 : |hPlus b| = |h b + h (σ b)| / 2 := by simp [hPlus, abs_div]
    linarith [hC b, hC (σ b)]
  have hhM_bd : ∃ C : ℝ, ∀ b, |hMinus b| ≤ C := by
    obtain ⟨C, hC⟩ := hh_bd
    refine ⟨C, fun b => ?_⟩
    have h1 := abs_sub (h b) (h (σ b))
    have h2 : |hMinus b| = |h b - h (σ b)| / 2 := by simp [hMinus, abs_div]
    linarith [hC b, hC (σ b)]

  have mkInt : ∀ {u v : (B0 → SU2) → ℝ}, Measurable u → Measurable v →
      (∃ C, ∀ b, |u b| ≤ C) → (∃ C, ∀ b, |v b| ≤ C) →
      Integrable (fun b => u b * v b) (piHaar B0) := by
    intro u v hu hv ⟨Cu, hCu⟩ ⟨Cv, hCv⟩
    refine Integrable.of_bound (hu.mul hv).aestronglyMeasurable (Cu * Cv)
      (Eventually.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCu b) (hCv b) (abs_nonneg _) (le_trans (abs_nonneg _) (hCu b))

  have hodd_zero : ∀ {u : (B0 → SU2) → ℝ}, (∀ b, u (σ b) = -u b) →
      ∫ b, u b ∂piHaar B0 = 0 := by
    intro u hodd
    have heq : ∫ b, u (σ b) ∂piHaar B0 = ∫ b, u b ∂piHaar B0 := hσ_mp.integral_comp' u
    simp_rw [hodd, integral_neg] at heq
    linarith

  have hI0 : wilsonUntwistedIntegral4 m M β F = ∫ b, gF b * h b ∂piHaar B0 := by
    unfold wilsonUntwistedIntegral4
    have hpt : ∀ U, F U * wilsonWeight4 β U = Fw U * wPos (thetaLinkSite0 hm U) := fun U => by
      simp only [Fw, wPos, wilsonWeight4, wilsonAction4_eq_sitePos0_add_reflect hm β U, Real.exp_add]
      ring
    simp_rw [hpt]
    exact integral_piHaar_reflection_pair isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
      (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi siteReflect0Psi_mp
      (thetaLinkSite0 hm) (thetaLinkSite0_bdry hm) (thetaLinkSite0_pos hm)
      hFw_meas hwPos_meas hFw_bd hwPos_bd hFw_dep hwPos_dep
  have hItw : wilsonSingleTwistIntegral4 m M hm β F = ∫ b, gF b * h (σ b) ∂piHaar B0 := by
    unfold wilsonSingleTwistIntegral4 wilsonSingleTwistLastAction4
    have hpt : ∀ U, F U * Real.exp (wilsonPlaneTwistedAction4
        (fun q => decide (q = (⟨2 * m - 1, by omega⟩, (0 : Fin (2 * M))))) β U) =
        Fw U * wPos (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U)) := fun U => by
      simp only [Fw, wPos, ← wilsonAction4SitePos0_add_flip3Slice0_reflect hm β U, Real.exp_add]
      ring
    simp_rw [hpt]
    exact integral_piHaar_reflection0_sigma0 hm hFw_meas hwPos_meas hFw_bd hwPos_bd
      hFw_dep hwPos_dep
  have hQ0 : wilsonPartition4 (2 * m) (2 * M) β * wilsonNeutralReturn4 m M hm β F =
      ∫ b, gF b * gF b ∂piHaar B0 := by
    unfold wilsonNeutralReturn4 wilsonExpect4
    rw [mul_inv_cancel_left₀ (wilsonPartition4_pos (2 * m) (2 * M) β).ne']
    have hpt : ∀ U, F U * F (thetaLinkSite0 hm U) * wilsonWeight4 β U =
        Fw U * Fw (thetaLinkSite0 hm U) := fun U => by
      simp only [Fw, wPos, wilsonWeight4, wilsonAction4_eq_sitePos0_add_reflect hm β U, Real.exp_add]
      ring
    simp_rw [hpt]
    exact integral_piHaar_reflection_pair isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
      (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi siteReflect0Psi_mp
      (thetaLinkSite0 hm) (thetaLinkSite0_bdry hm) (thetaLinkSite0_pos hm)
      hFw_meas hFw_meas hFw_bd hFw_bd hFw_dep hFw_dep
  have hZ0 : wilsonPartition4 (2 * m) (2 * M) β = ∫ b, h b * h b ∂piHaar B0 := by
    unfold wilsonPartition4
    have hpt : ∀ U, wilsonWeight4 β U = wPos U * wPos (thetaLinkSite0 hm U) := fun U => by
      simp only [wPos, wilsonWeight4, wilsonAction4_eq_sitePos0_add_reflect hm β U, Real.exp_add]
    simp_rw [hpt]
    exact integral_piHaar_reflection_pair isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
      (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi siteReflect0Psi_mp
      (thetaLinkSite0 hm) (thetaLinkSite0_bdry hm) (thetaLinkSite0_pos hm)
      hwPos_meas hwPos_meas hwPos_bd hwPos_bd hwPos_dep hwPos_dep
  have hZtw : wilsonSingleTwistPartition4 (2 * m) (2 * M) β =
      ∫ b, h b * h (σ b) ∂piHaar B0 := by
    rw [← wilsonSingleTwistLastPartition4_eq m M hm hM β]
    unfold wilsonSingleTwistLastAction4
    have hpt : ∀ U, Real.exp (wilsonPlaneTwistedAction4
        (fun q => decide (q = (⟨2 * m - 1, by omega⟩, (0 : Fin (2 * M))))) β U) =
        wPos U * wPos (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U)) := fun U => by
      simp only [wPos, ← wilsonAction4SitePos0_add_flip3Slice0_reflect hm β U, Real.exp_add]
    simp_rw [hpt]
    exact integral_piHaar_reflection0_sigma0 hm hwPos_meas hwPos_meas hwPos_bd hwPos_bd
      hwPos_dep hwPos_dep

  have hcross1 : ∫ b, gPlus b * hMinus b ∂piHaar B0 = 0 := hodd_zero fun b => by
    simp only [gPlus, hMinus, hσ_inv]; ring
  have hcross2 : ∫ b, gMinus b * hPlus b ∂piHaar B0 = 0 := hodd_zero fun b => by
    simp only [gMinus, hPlus, hσ_inv]; ring
  have hcrossg : ∫ b, gPlus b * gMinus b ∂piHaar B0 = 0 := hodd_zero fun b => by
    simp only [gPlus, gMinus, hσ_inv]; ring
  have hcrossh : ∫ b, hPlus b * hMinus b ∂piHaar B0 = 0 := hodd_zero fun b => by
    simp only [hPlus, hMinus, hσ_inv]; ring
  have hgP_hP_int := mkInt hgP_meas hhP_meas hgP_bd hhP_bd
  have hgP_hM_int := mkInt hgP_meas hhM_meas hgP_bd hhM_bd
  have hgM_hP_int := mkInt hgM_meas hhP_meas hgM_bd hhP_bd
  have hgM_hM_int := mkInt hgM_meas hhM_meas hgM_bd hhM_bd
  have hgP2_int := mkInt hgP_meas hgP_meas hgP_bd hgP_bd
  have hgM2_int := mkInt hgM_meas hgM_meas hgM_bd hgM_bd
  have hgPM_int := mkInt hgP_meas hgM_meas hgP_bd hgM_bd
  have hhP2_int := mkInt hhP_meas hhP_meas hhP_bd hhP_bd
  have hhM2_int := mkInt hhM_meas hhM_meas hhM_bd hhM_bd
  have hhPM_int := mkInt hhP_meas hhM_meas hhP_bd hhM_bd
  let a := ∫ b, gPlus b * hPlus b ∂piHaar B0
  let d := ∫ b, gMinus b * hMinus b ∂piHaar B0
  let P := ∫ b, gPlus b ^ 2 ∂piHaar B0
  let Mg := ∫ b, gMinus b ^ 2 ∂piHaar B0
  have hI0_eq : wilsonUntwistedIntegral4 m M β F = a + d := by
    rw [hI0]
    have h1 : ∫ b, gF b * h b ∂piHaar B0 =
        ∫ b, ((gPlus b * hPlus b + gPlus b * hMinus b) +
          (gMinus b * hPlus b + gMinus b * hMinus b)) ∂piHaar B0 :=
      integral_congr_ae (Eventually.of_forall fun b => by simp only [gPlus, gMinus, hPlus, hMinus]; ring)
    have h2 : ∫ b, ((gPlus b * hPlus b + gPlus b * hMinus b) +
          (gMinus b * hPlus b + gMinus b * hMinus b)) ∂piHaar B0 =
        (∫ b, (gPlus b * hPlus b + gPlus b * hMinus b) ∂piHaar B0) +
          ∫ b, (gMinus b * hPlus b + gMinus b * hMinus b) ∂piHaar B0 :=
      integral_add (hgP_hP_int.add hgP_hM_int) (hgM_hP_int.add hgM_hM_int)
    have h3 : ∫ b, (gPlus b * hPlus b + gPlus b * hMinus b) ∂piHaar B0 =
        (∫ b, gPlus b * hPlus b ∂piHaar B0) + ∫ b, gPlus b * hMinus b ∂piHaar B0 :=
      integral_add hgP_hP_int hgP_hM_int
    have h4 : ∫ b, (gMinus b * hPlus b + gMinus b * hMinus b) ∂piHaar B0 =
        (∫ b, gMinus b * hPlus b ∂piHaar B0) + ∫ b, gMinus b * hMinus b ∂piHaar B0 :=
      integral_add hgM_hP_int hgM_hM_int
    rw [h1, h2, h3, h4, hcross1, hcross2]
    change (a + 0) + (0 + d) = a + d
    ring
  have hItw_eq : wilsonSingleTwistIntegral4 m M hm β F = a - d := by
    rw [hItw]
    have h1 : ∫ b, gF b * h (σ b) ∂piHaar B0 =
        ∫ b, ((gPlus b * hPlus b - gPlus b * hMinus b) +
          (gMinus b * hPlus b - gMinus b * hMinus b)) ∂piHaar B0 :=
      integral_congr_ae (Eventually.of_forall fun b => by simp only [gPlus, gMinus, hPlus, hMinus]; ring)
    have h2 : ∫ b, ((gPlus b * hPlus b - gPlus b * hMinus b) +
          (gMinus b * hPlus b - gMinus b * hMinus b)) ∂piHaar B0 =
        (∫ b, (gPlus b * hPlus b - gPlus b * hMinus b) ∂piHaar B0) +
          ∫ b, (gMinus b * hPlus b - gMinus b * hMinus b) ∂piHaar B0 :=
      integral_add (hgP_hP_int.sub hgP_hM_int) (hgM_hP_int.sub hgM_hM_int)
    have h3 : ∫ b, (gPlus b * hPlus b - gPlus b * hMinus b) ∂piHaar B0 =
        (∫ b, gPlus b * hPlus b ∂piHaar B0) - ∫ b, gPlus b * hMinus b ∂piHaar B0 :=
      integral_sub hgP_hP_int hgP_hM_int
    have h4 : ∫ b, (gMinus b * hPlus b - gMinus b * hMinus b) ∂piHaar B0 =
        (∫ b, gMinus b * hPlus b ∂piHaar B0) - ∫ b, gMinus b * hMinus b ∂piHaar B0 :=
      integral_sub hgM_hP_int hgM_hM_int
    rw [h1, h2, h3, h4, hcross1, hcross2]
    change (a - 0) + (0 - d) = a - d
    ring
  have hQ0_eq : wilsonPartition4 (2 * m) (2 * M) β * wilsonNeutralReturn4 m M hm β F = P + Mg := by
    rw [hQ0]
    have h1 : ∫ b, gF b * gF b ∂piHaar B0 =
        ∫ b, ((gPlus b * gPlus b + gMinus b * gMinus b) + 2 * (gPlus b * gMinus b)) ∂piHaar B0 :=
      integral_congr_ae (Eventually.of_forall fun b => by simp only [gPlus, gMinus]; ring)
    have h2 : ∫ b, ((gPlus b * gPlus b + gMinus b * gMinus b) + 2 * (gPlus b * gMinus b)) ∂piHaar B0 =
        (∫ b, (gPlus b * gPlus b + gMinus b * gMinus b) ∂piHaar B0) +
          ∫ b, 2 * (gPlus b * gMinus b) ∂piHaar B0 :=
      integral_add (hgP2_int.add hgM2_int) (hgPM_int.const_mul 2)
    have h3 : ∫ b, (gPlus b * gPlus b + gMinus b * gMinus b) ∂piHaar B0 =
        (∫ b, gPlus b * gPlus b ∂piHaar B0) + ∫ b, gMinus b * gMinus b ∂piHaar B0 :=
      integral_add hgP2_int hgM2_int
    rw [h1, h2, h3, integral_const_mul, hcrossg]
    simp only [P, Mg, sq, mul_zero, add_zero]
  have hZ0_eq : wilsonPartition4 (2 * m) (2 * M) β =
      (∫ b, hPlus b ^ 2 ∂piHaar B0) + (∫ b, hMinus b ^ 2 ∂piHaar B0) := by
    rw [hZ0]
    have h1 : ∫ b, h b * h b ∂piHaar B0 =
        ∫ b, ((hPlus b * hPlus b + hMinus b * hMinus b) + 2 * (hPlus b * hMinus b)) ∂piHaar B0 :=
      integral_congr_ae (Eventually.of_forall fun b => by simp only [hPlus, hMinus]; ring)
    have h2 : ∫ b, ((hPlus b * hPlus b + hMinus b * hMinus b) + 2 * (hPlus b * hMinus b)) ∂piHaar B0 =
        (∫ b, (hPlus b * hPlus b + hMinus b * hMinus b) ∂piHaar B0) +
          ∫ b, 2 * (hPlus b * hMinus b) ∂piHaar B0 :=
      integral_add (hhP2_int.add hhM2_int) (hhPM_int.const_mul 2)
    have h3 : ∫ b, (hPlus b * hPlus b + hMinus b * hMinus b) ∂piHaar B0 =
        (∫ b, hPlus b * hPlus b ∂piHaar B0) + ∫ b, hMinus b * hMinus b ∂piHaar B0 :=
      integral_add hhP2_int hhM2_int
    rw [h1, h2, h3, integral_const_mul, hcrossh]
    simp only [sq, mul_zero, add_zero]
  have hZtw_eq : wilsonSingleTwistPartition4 (2 * m) (2 * M) β =
      (∫ b, hPlus b ^ 2 ∂piHaar B0) - (∫ b, hMinus b ^ 2 ∂piHaar B0) := by
    rw [hZtw]
    have h1 : ∫ b, h b * h (σ b) ∂piHaar B0 =
        ∫ b, (hPlus b * hPlus b - hMinus b * hMinus b) ∂piHaar B0 :=
      integral_congr_ae (Eventually.of_forall fun b => by simp only [hPlus, hMinus]; ring)
    rw [h1, integral_sub hhP2_int hhM2_int]
    simp only [sq]
  have hZp_eq : wilsonFluxPlus m M β = ∫ b, hPlus b ^ 2 ∂piHaar B0 := by
    unfold wilsonFluxPlus; linarith
  have hZm_eq : wilsonFluxMinus m M β = ∫ b, hMinus b ^ 2 ∂piHaar B0 := by
    unfold wilsonFluxMinus; linarith
  refine ⟨a, d, P, Mg, integral_nonneg fun _ => sq_nonneg _, integral_nonneg fun _ => sq_nonneg _,
    hI0_eq, hItw_eq, hQ0_eq, ?_, ?_, ?_⟩
  · rw [hZp_eq]
    exact integral_mul_sq_le_mul_integral_sq (piHaar B0) hgP_meas hhP_meas hgP_bd hhP_bd
  · rw [hZm_eq]
    exact integral_mul_sq_le_mul_integral_sq (piHaar B0) hgM_meas hhM_meas hgM_bd hhM_bd
  · intro hF_flip
    unfold wilsonSingleTwistIntegral4 wilsonSingleTwistLastAction4
    have hpt : ∀ U, F U * F (thetaLinkSite0 hm U) *
        Real.exp (wilsonPlaneTwistedAction4
          (fun q => decide (q = (⟨2 * m - 1, by omega⟩, (0 : Fin (2 * M))))) β U) =
        Fw U * Fw (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U)) := fun U => by
      simp only [Fw, wPos, hF_flip (thetaLinkSite0 hm U),
        ← wilsonAction4SitePos0_add_flip3Slice0_reflect hm β U, Real.exp_add]
      ring
    simp_rw [hpt]
    rw [integral_piHaar_reflection0_sigma0 hm hFw_meas hFw_meas hFw_bd hFw_bd hFw_dep hFw_dep]
    have hsplit : ∫ b, gF b * gF (σ b) ∂piHaar B0 =
        ∫ b, (gPlus b * gPlus b - gMinus b * gMinus b) ∂piHaar B0 :=
      integral_congr_ae (Eventually.of_forall fun b => by simp only [gPlus, gMinus]; ring)
    rw [hsplit, integral_sub hgP2_int hgM2_int]
    simp only [P, Mg, sq]

theorem wilson4D_neutral_return_nonneg (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) :
    0 ≤ wilsonNeutralReturn4 m M hm β F := by
  obtain ⟨_, _, P, Mg, hP, hMg, _, _, hQ0, _, _, _⟩ :=
    wilson4D_boundary_parity_split hm hM β hF_meas hF_bd hF_dep
  have hZpos := wilsonPartition4_pos (2 * m) (2 * M) β
  nlinarith

theorem wilson4D_neutral_return_bounds_projected_return (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V)
    (hF_flip : ∀ U, F (centerFlipConfig4 (flip3Slice 0) U) = F U) :
    0 ≤ wilsonProjReturn4 m M hm β F ∧
    wilsonProjReturn4 m M hm β F ≤
      (wilsonPartition4 (2 * m) (2 * M) β / wilsonFluxPlus m M β) *
        wilsonNeutralReturn4 m M hm β F ∧
    wilsonProjReturn4 m M hm β F ≤ 2 * wilsonNeutralReturn4 m M hm β F := by
  obtain ⟨_, _, P, Mg, hP, hMg, _, _, hQ0, _, _, hQtw⟩ :=
    wilson4D_boundary_parity_split hm hM β hF_meas hF_bd hF_dep
  have hZpos := wilsonPartition4_pos (2 * m) (2 * M) β
  have hZp_pos := wilsonFluxPlus_pos m M hm hM β
  have hZm_nn := wilsonFluxMinus_nonneg m M hm hM β
  have hZsum := wilsonFluxPlus_add_fluxMinus m M β
  have hZm_le := wilsonFluxMinus_le_fluxPlus m M hm hM β
  have hQ0_un : wilsonUntwistedIntegral4 m M β (fun U => F U * F (thetaLinkSite0 hm U)) = P + Mg := by
    have hmul : wilsonPartition4 (2 * m) (2 * M) β * wilsonNeutralReturn4 m M hm β F =
        wilsonUntwistedIntegral4 m M β (fun U => F U * F (thetaLinkSite0 hm U)) := by
      unfold wilsonNeutralReturn4 wilsonExpect4 wilsonUntwistedIntegral4
      exact mul_inv_cancel_left₀ hZpos.ne' _
    linarith
  have hQplus_eq : wilsonProjReturn4 m M hm β F = P / wilsonFluxPlus m M β := by
    unfold wilsonProjReturn4 wilsonNeutralProjExpect4
    rw [hQ0_un, hQtw hF_flip]
    field_simp [hZp_pos.ne']
    ring
  have hQ0_nn : 0 ≤ wilsonNeutralReturn4 m M hm β F := by nlinarith
  have h1 : 0 ≤ wilsonProjReturn4 m M hm β F := by
    rw [hQplus_eq]; exact div_nonneg hP hZp_pos.le
  have h2 : wilsonProjReturn4 m M hm β F ≤
      (wilsonPartition4 (2 * m) (2 * M) β / wilsonFluxPlus m M β) *
        wilsonNeutralReturn4 m M hm β F := by
    rw [hQplus_eq, div_mul_eq_mul_div, hQ0]
    exact div_le_div_of_nonneg_right (by linarith) hZp_pos.le
  have h3 : wilsonProjReturn4 m M hm β F ≤ 2 * wilsonNeutralReturn4 m M hm β F := by
    refine h2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hQ0_nn
    rw [div_le_iff₀ hZp_pos]
    linarith
  exact ⟨h1, h2, h3⟩

theorem wilson4D_unnormalized_twist_shift_sq_le (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) :
    ((wilsonUntwistedIntegral4 m M β F - wilsonSingleTwistIntegral4 m M hm β F) /
        (2 * wilsonPartition4 (2 * m) (2 * M) β)) ^ 2 ≤
      wilsonVortexRatio m M β * wilsonNeutralReturn4 m M hm β F := by
  obtain ⟨a, d, P, Mg, hP, hMg, hI0, hItw, hQ0, _, hd_cs, _⟩ :=
    wilson4D_boundary_parity_split hm hM β hF_meas hF_bd hF_dep
  have hZpos := wilsonPartition4_pos (2 * m) (2 * M) β
  have hZp_pos := wilsonFluxPlus_pos m M hm hM β
  have hZm_nn := wilsonFluxMinus_nonneg m M hm hM β
  have hZsum := wilsonFluxPlus_add_fluxMinus m M β
  have hsub : (wilsonUntwistedIntegral4 m M β F - wilsonSingleTwistIntegral4 m M hm β F) /
      (2 * wilsonPartition4 (2 * m) (2 * M) β) = d / wilsonPartition4 (2 * m) (2 * M) β := by
    rw [hI0, hItw]; field_simp [hZpos.ne']; ring
  rw [hsub, div_pow, wilsonVortexRatio]
  rw [div_le_iff₀ (sq_pos_of_pos hZpos)]
  have hMg_le : Mg ≤ wilsonPartition4 (2 * m) (2 * M) β * wilsonNeutralReturn4 m M hm β F := by
    linarith
  have hd_le : d ^ 2 ≤ wilsonPartition4 (2 * m) (2 * M) β * wilsonNeutralReturn4 m M hm β F *
      wilsonFluxMinus m M β :=
    hd_cs.trans (mul_le_mul_of_nonneg_right hMg_le hZm_nn)
  have hZp_le : wilsonFluxPlus m M β ≤ wilsonPartition4 (2 * m) (2 * M) β := by linarith
  have hdiv : wilsonFluxMinus m M β / wilsonPartition4 (2 * m) (2 * M) β ≤
      wilsonFluxMinus m M β / wilsonFluxPlus m M β :=
    div_le_div_of_nonneg_left hZm_nn hZp_pos hZp_le
  have hQ0_nn : 0 ≤ wilsonNeutralReturn4 m M hm β F := by nlinarith
  calc d ^ 2
      ≤ (wilsonFluxMinus m M β / wilsonPartition4 (2 * m) (2 * M) β) *
          wilsonNeutralReturn4 m M hm β F * wilsonPartition4 (2 * m) (2 * M) β ^ 2 := by
        have hEq : (wilsonFluxMinus m M β / wilsonPartition4 (2 * m) (2 * M) β) *
            wilsonNeutralReturn4 m M hm β F * wilsonPartition4 (2 * m) (2 * M) β ^ 2 =
            wilsonPartition4 (2 * m) (2 * M) β * wilsonNeutralReturn4 m M hm β F *
              wilsonFluxMinus m M β := by
          field_simp [hZpos.ne']
        linarith
    _ ≤ (wilsonFluxMinus m M β / wilsonFluxPlus m M β) *
          wilsonNeutralReturn4 m M hm β F * wilsonPartition4 (2 * m) (2 * M) β ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiv hQ0_nn) (sq_nonneg _)

theorem wilson4D_periodic_vs_neutral_sq_le_sharp (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) :
    (wilsonExpect4 (2 * m) (2 * M) β F - wilsonNeutralProjExpect4 m M hm β F) ^ 2 ≤
      wilsonVortexRatio m M β * wilsonNeutralReturn4 m M hm β F := by
  obtain ⟨a, d, P, Mg, hP, hMg, hI0, hItw, hQ0, ha_cs, hd_cs, _⟩ :=
    wilson4D_boundary_parity_split hm hM β hF_meas hF_bd hF_dep
  have hZpos := wilsonPartition4_pos (2 * m) (2 * M) β
  have hZp_pos := wilsonFluxPlus_pos m M hm hM β
  have hZm_nn := wilsonFluxMinus_nonneg m M hm hM β
  have hZsum := wilsonFluxPlus_add_fluxMinus m M β
  set Z0 := wilsonPartition4 (2 * m) (2 * M) β
  set Zp := wilsonFluxPlus m M β
  set Zm := wilsonFluxMinus m M β
  have hmu0 : wilsonExpect4 (2 * m) (2 * M) β F = (a + d) / Z0 := by
    have heq : wilsonExpect4 (2 * m) (2 * M) β F = wilsonUntwistedIntegral4 m M β F / Z0 := by
      unfold wilsonExpect4 wilsonUntwistedIntegral4
      rw [div_eq_inv_mul]
    rw [heq, hI0]
  have hmup : wilsonNeutralProjExpect4 m M hm β F = a / Zp := by
    have heq : wilsonNeutralProjExpect4 m M hm β F =
        (wilsonUntwistedIntegral4 m M β F + wilsonSingleTwistIntegral4 m M hm β F) / (2 * Zp) := rfl
    rw [heq, hI0, hItw]
    field_simp [hZp_pos.ne']
    ring
  have hdiff : wilsonExpect4 (2 * m) (2 * M) β F - wilsonNeutralProjExpect4 m M hm β F =
      (d * Zp - a * Zm) / (Z0 * Zp) := by
    rw [hmu0, hmup]
    field_simp [hZpos.ne', hZp_pos.ne']
    have : Z0 = Zp + Zm := hZsum.symm
    rw [this]; ring
  rw [hdiff, div_pow, wilsonVortexRatio]

  have hcore : (d * Zp - a * Zm) ^ 2 ≤ Zm * Zp * Z0 * (P + Mg) := by
    have ha_abs : |a| ≤ Real.sqrt (P * Zp) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ha_cs
    have hd_abs : |d| ≤ Real.sqrt (Mg * Zm) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hd_cs
    have htri : |d * Zp - a * Zm| ≤ Real.sqrt (Mg * Zm) * Zp + Real.sqrt (P * Zp) * Zm := by
      calc |d * Zp - a * Zm|
          ≤ |d * Zp| + |a * Zm| := abs_sub _ _
        _ = |d| * Zp + |a| * Zm := by
              rw [abs_mul, abs_mul, abs_of_pos hZp_pos, abs_of_nonneg hZm_nn]
        _ ≤ Real.sqrt (Mg * Zm) * Zp + Real.sqrt (P * Zp) * Zm :=
              add_le_add (mul_le_mul_of_nonneg_right hd_abs hZp_pos.le)
                (mul_le_mul_of_nonneg_right ha_abs hZm_nn)
    have hsq : (d * Zp - a * Zm) ^ 2 ≤ (Real.sqrt (Mg * Zm) * Zp + Real.sqrt (P * Zp) * Zm) ^ 2 := by
      rw [← sq_abs (d * Zp - a * Zm)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hcross : 2 * (Real.sqrt (Mg * Zm) * Zp) * (Real.sqrt (P * Zp) * Zm) ≤
        Zm * Zp * (Mg * Zm + P * Zp) := by
      have h1 : 0 ≤ (Real.sqrt (Mg * Zm) - Real.sqrt (P * Zp)) ^ 2 := sq_nonneg _
      have h2 : 2 * Real.sqrt (Mg * Zm) * Real.sqrt (P * Zp) ≤ Mg * Zm + P * Zp := by
        have hsq1 : Real.sqrt (Mg * Zm) ^ 2 = Mg * Zm :=
          Real.sq_sqrt (mul_nonneg hMg hZm_nn)
        have hsq2 : Real.sqrt (P * Zp) ^ 2 = P * Zp :=
          Real.sq_sqrt (mul_nonneg hP hZp_pos.le)
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hZm_nn hZp_pos.le)
      linarith
    have hsq1 : Real.sqrt (Mg * Zm) ^ 2 = Mg * Zm := Real.sq_sqrt (mul_nonneg hMg hZm_nn)
    have hsq2 : Real.sqrt (P * Zp) ^ 2 = P * Zp := Real.sq_sqrt (mul_nonneg hP hZp_pos.le)
    have hexpand : (Real.sqrt (Mg * Zm) * Zp + Real.sqrt (P * Zp) * Zm) ^ 2 =
        Mg * Zm * Zp ^ 2 + P * Zp * Zm ^ 2 +
          2 * (Real.sqrt (Mg * Zm) * Zp) * (Real.sqrt (P * Zp) * Zm) := by
      calc (Real.sqrt (Mg * Zm) * Zp + Real.sqrt (P * Zp) * Zm) ^ 2
          = Real.sqrt (Mg * Zm) ^ 2 * Zp ^ 2 + Real.sqrt (P * Zp) ^ 2 * Zm ^ 2 +
              2 * (Real.sqrt (Mg * Zm) * Zp) * (Real.sqrt (P * Zp) * Zm) := by ring
        _ = _ := by rw [hsq1, hsq2]
    have hZ0_eq : Z0 = Zp + Zm := hZsum.symm
    nlinarith
  have hden_pos : 0 < (Z0 * Zp) ^ 2 := sq_pos_of_pos (mul_pos hZpos hZp_pos)
  rw [div_le_iff₀ hden_pos]
  have hrhs : Zm / Zp * wilsonNeutralReturn4 m M hm β F * (Z0 * Zp) ^ 2 =
      Zm * Zp * Z0 * (Z0 * wilsonNeutralReturn4 m M hm β F) := by
    field_simp [hZp_pos.ne']
  rw [hrhs, hQ0]
  exact hcore

theorem wilson4D_periodic_vs_neutral_of_flux_ratio (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) :
    |wilsonExpect4 (2 * m) (2 * M) β F - wilsonNeutralProjExpect4 m M hm β F| ≤
      Real.sqrt (wilsonVortexRatio m M β) * Real.sqrt (wilsonNeutralReturn4 m M hm β F) := by
  have hsq := wilson4D_periodic_vs_neutral_sq_le_sharp m M hm hM β hF_meas hF_bd hF_dep
  have hvr_nn := wilsonVortexRatio_nonneg m M hm hM β
  rw [← Real.sqrt_mul hvr_nn, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

theorem wilson4D_flux_ratio_lower_of_neutral_shift (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V)
    (hQ_pos : 0 < wilsonNeutralReturn4 m M hm β F) :
    (wilsonExpect4 (2 * m) (2 * M) β F - wilsonNeutralProjExpect4 m M hm β F) ^ 2 /
        wilsonNeutralReturn4 m M hm β F ≤
      wilsonVortexRatio m M β := by
  rw [div_le_iff₀ hQ_pos]
  exact wilson4D_periodic_vs_neutral_sq_le_sharp m M hm hM β hF_meas hF_bd hF_dep

theorem wilson4D_joint_wilson_and_neutral_control (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    (R T' : ℕ) (hR : R ≤ m) (hT' : T' ≤ 2 * M)
    {F : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V) :
    |wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R T')| ≤
      (8 : ℝ) ^ ((T' : ℝ) / (2 * M : ℝ)) *
        (wilsonVortexRatio m M β) ^ (((R * T' : ℕ) : ℝ) / ((4 * m * M : ℕ) : ℝ)) ∧
    |wilsonExpect4 (2 * m) (2 * M) β F - wilsonNeutralProjExpect4 m M hm β F| ≤
      Real.sqrt (wilsonVortexRatio m M β) * Real.sqrt (wilsonNeutralReturn4 m M hm β F) :=
  ⟨wilson4D_rect_loop_le_flux_ratio m M hm hM β R T' hR hT',
    wilson4D_periodic_vs_neutral_of_flux_ratio m M hm hM β hF_meas hF_bd hF_dep⟩

theorem wilson4D_refinement_shift_vanishes
    (m M : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k) (hM : ∀ k, 1 ≤ M k)
    [∀ k, NeZero (2 * m k)] [∀ k, NeZero (2 * M k)]
    (β : ℕ → ℝ) (F : ∀ k, Config4 (2 * m k) (2 * M k) → ℝ)
    (hF_meas : ∀ k, Measurable (F k))
    (hF_bd : ∀ k, ∃ C : ℝ, ∀ U, |F k U| ≤ C)
    (hF_dep : ∀ k U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F k U = F k V)
    (hQ_bdd : ∃ B : ℝ, ∀ᶠ k in atTop, wilsonNeutralReturn4 (m k) (M k) (hm k) (β k) (F k) ≤ B)
    (hvr : Tendsto (fun k => wilsonVortexRatio (m k) (M k) (β k)) atTop (𝓝 0)) :
    Tendsto (fun k => |wilsonExpect4 (2 * m k) (2 * M k) (β k) (F k) -
        wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k)|)
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hQ_bdd
  have hsqrt_vr : Tendsto (fun k => Real.sqrt (wilsonVortexRatio (m k) (M k) (β k)) *
      Real.sqrt (max B 0)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hvr).mul_const (Real.sqrt (max B 0))
  refine squeeze_zero_norm' ?_ hsqrt_vr
  filter_upwards [hB] with k hk
  rw [Real.norm_eq_abs, abs_abs]
  have hbound := wilson4D_periodic_vs_neutral_of_flux_ratio (m k) (M k) (hm k) (hM k) (β k)
    (hF_meas k) (hF_bd k) (hF_dep k)
  refine hbound.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hk.trans (le_max_left _ _)))
    (Real.sqrt_nonneg _)

theorem continuum_mass_gap_of_wilson_flux_refinement
    {g : Gauge} {R : Reference g} (Q : Theory R) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (m M : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k) (hM : ∀ k, 1 ≤ M k)
    [∀ k, NeZero (2 * m k)] [∀ k, NeZero (2 * M k)]
    (β : ℕ → ℝ)
    (hvr : Tendsto (fun k => wilsonVortexRatio (m k) (M k) (β k)) atTop (𝓝 0))
    (F : ∀ k, Q.H → ℝ → Config4 (2 * m k) (2 * M k) → ℝ)
    (hF_meas : ∀ k y t, Measurable (F k y t))
    (hF_bd : ∀ k y t, ∃ C : ℝ, ∀ U, |F k y t U| ≤ C)
    (hF_dep : ∀ k y t U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F k y t U = F k y t V)
    (hQ_bdd : ∀ y ∈ Final.probes Q, ∀ t ∈ ({s, s + h, s + 2 * h} : Set ℝ),
      ∃ B : ℝ, ∀ᶠ k in atTop, wilsonNeutralReturn4 (m k) (M k) (hm k) (β k) (F k y t) ≤ B)
    (hper_lim : ∀ y ∈ Final.probes Q, ∀ t ∈ ({s, s + h, s + 2 * h} : Set ℝ),
      Tendsto (fun k => wilsonExpect4 (2 * m k) (2 * M k) (β k) (F k y t))
        atTop (𝓝 (inner ℂ y (Q.sector.T t y)).re))
    (hproj_linked : ∀ y ∈ Final.probes Q, ∀ᶠ k in atTop,
      Periods.Linked
        (wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y s) -
          wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y (s + h)))
        (wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y (s + h)) -
          wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y (s + 2 * h)))) :
    ∃ m_gap : ℝ, Final.AtMass Q m_gap ∧ Real.log (125 / 98) / h ≤ m_gap := by
  let G_per : ℕ → Q.H → ℝ → ℝ := fun k y t => wilsonExpect4 (2 * m k) (2 * M k) (β k) (F k y t)
  let G_proj : ℕ → Q.H → ℝ → ℝ := fun k y t =>
    wilsonNeutralProjExpect4 (m k) (M k) (hm k) (β k) (F k y t)
  refine continuum_gap_of_vanishing_flux_defect Q hs hh G_proj G_per ?_ ?_ ?_ ?_ hproj_linked
  · intro y hy; exact hper_lim y hy s (by simp)
  · intro y hy; exact hper_lim y hy (s + h) (by simp)
  · intro y hy; exact hper_lim y hy (s + 2 * h) (by simp)
  · intro y hy t ht
    simpa only [G_proj, G_per, abs_sub_comm] using
      wilson4D_refinement_shift_vanishes m M hm hM β (fun k => F k y t)
        (fun k => hF_meas k y t) (fun k => hF_bd k y t) (fun k => hF_dep k y t)
        (hQ_bdd y hy t ht) hvr

end YMMassGap.Strings
end
