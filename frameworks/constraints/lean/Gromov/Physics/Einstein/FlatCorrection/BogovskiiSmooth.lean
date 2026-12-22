module

public import Gromov.Physics.Einstein.FlatCorrection.Statement
public import Gromov.Physics.Einstein.FlatCorrection.Spherical
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology Real RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.FlatCorrection

def bogBox : Set (Vec 4) :=
  Set.pi Set.univ fun k : Fin 4 =>
    match k with
    | 0 => Set.Ioo (0 : ℝ) 2
    | 1 => Set.Ioo (0 : ℝ) π
    | 2 => Set.Ioo (0 : ℝ) (2 * π)
    | 3 => Set.Ioo (0 : ℝ) 2

def bogBoxCompact : Set (Vec 4) :=
  Set.pi Set.univ fun k : Fin 4 =>
    match k with
    | 0 => Set.Icc (0 : ℝ) 2
    | 1 => Set.Icc (0 : ℝ) π
    | 2 => Set.Icc (0 : ℝ) (2 * π)
    | 3 => Set.Icc (0 : ℝ) 2

lemma bogBox_measurableSet : MeasurableSet bogBox :=
  MeasurableSet.univ_pi fun k => by fin_cases k <;> exact measurableSet_Ioo

lemma bogBox_subset_compact : bogBox ⊆ bogBoxCompact :=
  fun _ hq k hk => by
    have h := hq k hk
    fin_cases k <;> exact Ioo_subset_Icc_self h

lemma bogBoxCompact_isCompact : IsCompact bogBoxCompact :=
  isCompact_univ_pi fun k => by fin_cases k <;> exact isCompact_Icc

lemma bogBox_volume_lt_top : volume bogBox < ⊤ :=
  lt_of_le_of_lt (measure_mono bogBox_subset_compact) bogBoxCompact_isCompact.measure_lt_top

lemma bogBox_volume_ne_top : volume bogBox ≠ ⊤ := bogBox_volume_lt_top.ne

lemma integrableOn_bogBox_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Vec 4 → E} (hF : Continuous F) : IntegrableOn F bogBox volume :=
  (hF.continuousOn.integrableOn_compact bogBoxCompact_isCompact).mono_set bogBox_subset_compact

private def vec4ToQuad : Vec 4 ≃ᵐ ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) vec3ToTriple)

private lemma vec4ToQuad_measurePreserving :
    MeasurePreserving vec4ToQuad volume (volume.prod (volume.prod (volume.prod volume))) := by
  unfold vec4ToQuad
  exact (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    ((MeasurePreserving.id volume).prod vec3ToTriple_measurePreserving)

private lemma vec4ToQuad_apply (q : Vec 4) : vec4ToQuad q = (q 0, q 1, q 2, q 3) := by
  simp [vec4ToQuad, vec3ToTriple, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
    MeasurableEquiv.funUnique, Fin.tail]

private lemma vec4ToQuad_symm_apply (r θ φ t : ℝ) : vec4ToQuad.symm (r, θ, φ, t) = ![r, θ, φ, t] := by
  apply vec4ToQuad.injective
  rw [MeasurableEquiv.apply_symm_apply, vec4ToQuad_apply]
  rfl

lemma integrableOn_Ioo_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (hf : Continuous f) : IntegrableOn f (Set.Ioo a b) volume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma integrableOn_Ioo_prod_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} {f : ℝ × ℝ → E} (hf : Continuous f) :
    Integrable f ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma continuous_parametric_integral_Ioo {X E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : X → ℝ → E} (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ y in Set.Ioo a b, f x y) := by
  have heq : (fun x => ∫ y in Set.Ioo a b, f x y) = fun x => ∫ y in Set.Icc a b, f x y :=
    funext fun x => MeasureTheory.integral_Icc_eq_integral_Ioo.symm
  rw [heq]
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

lemma pderiv_parametric_integral {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure P} {K s₀ : Set P} (hK : IsCompact K) (hs₀ : s₀ ⊆ K) (hμ : μ s₀ < ⊤)
    {F : Vec 3 → P → E} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (a : Fin 3) (x : Vec 3) :
    pderiv a (fun y => ∫ p in s₀, F y p ∂μ) x =
      ∫ p in s₀, pderiv a (fun y => F y p) x ∂μ := by
  have : IsFiniteMeasure (μ.restrict s₀) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hcont_int : ContDiff ℝ ∞ (fun y => ∫ p in s₀, F y p ∂μ) :=
    ContDiff.parametric_integral hK hs₀ hμ.ne hF
  have hline := hasDerivAt_pderiv_line (f := fun y => ∫ p in s₀, F y p ∂μ) (x := x) a
    (hcont_int.differentiable (by simp) x)
  let G : ℝ → P → E := fun t p => F (x + t • eVec a) p
  let G' : ℝ → P → E := fun t p => pderiv a (fun y => F y p) (x + t • eVec a)
  have hpath : ContDiff ℝ ∞ (fun t : ℝ => x + t • eVec a) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hG_cd : ContDiff ℝ ∞ (Function.uncurry G) :=
    hF.comp ((hpath.comp contDiff_fst).prodMk contDiff_snd)
  have hG'_cd : ContDiff ℝ ∞ (Function.uncurry G') := by
    have hfd : ContDiff ℝ ∞ (fun q : Vec 3 × P => fderiv ℝ (Function.uncurry F) q ((eVec a, (0 : P)))) :=
      ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have hcomp : ContDiff ℝ ∞ (fun q : ℝ × P =>
        fderiv ℝ (Function.uncurry F) (x + q.1 • eVec a, q.2) (eVec a, (0 : P))) :=
      hfd.comp ((hpath.comp contDiff_fst).prodMk contDiff_snd)
    have heq : Function.uncurry G' = fun q : ℝ × P =>
        fderiv ℝ (Function.uncurry F) (x + q.1 • eVec a, q.2) (eVec a, (0 : P)) := by
      funext ⟨t, p⟩
      have h1 := ((hF.differentiable (by simp) (x + t • eVec a, p)).hasFDerivAt.comp (x + t • eVec a)
        ((hasFDerivAt_id (x + t • eVec a)).prodMk (hasFDerivAt_const p (x + t • eVec a)))).fderiv
      change pderiv a (fun y => F y p) (x + t • eVec a) = _
      unfold pderiv
      rw [show (fun y => F y p) = Function.uncurry F ∘ (fun y => (id y, p)) from rfl, h1]
      simp
    rw [heq]
    exact hcomp

  have hcomp_prod : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨M, hM⟩ := hcomp_prod.exists_bound_of_continuousOn hG'_cd.continuous.norm.continuousOn
  have hball_sub : Metric.ball (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hdiff_G : ∀ p : P, ∀ t : ℝ, HasDerivAt (fun s => G s p) (G' t p) t := fun p t => by
    have hFp : ContDiff ℝ ∞ (fun y => F y p) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    have hl := hasDerivAt_pderiv_line (f := fun y => F y p) (x := x + t • eVec a) a
      (hFp.differentiable (by simp) (x + t • eVec a))
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hc := hl.scomp_of_eq t hshift (sub_self t).symm
    have heq : ((fun s => F ((x + t • eVec a) + s • eVec a) p) ∘ fun s => s - t) = fun s => G s p := by
      funext s; simp only [Function.comp_apply, G]; congr 1
      ext i; simp [sub_smul]
    simpa [heq, G', one_smul] using hc
  have hmeas_G : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (G t) (μ.restrict s₀) :=
    Eventually.of_forall fun t => (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hint_G0 : Integrable (G 0) (μ.restrict s₀) := by
    obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
      (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine Integrable.of_bound
      (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable M0 ?_
    exact (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun p hp => hM0 p hp).filter_mono
      (ae_mono (Measure.restrict_mono hs₀ le_rfl))
  have hmeas_G'0 : AEStronglyMeasurable (G' 0) (μ.restrict s₀) :=
    (hG'_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound_ae : ∀ᵐ p ∂(μ.restrict s₀), ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖G' t p‖ ≤ M :=
    (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun p hp t ht => by
      have hb := hM (t, p) ⟨hball_sub ht, hp⟩
      simpa [norm_norm] using hb).filter_mono (ae_mono (Measure.restrict_mono hs₀ le_rfl))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds (by norm_num : (0 : ℝ) ∈ Metric.ball 0 1))
    hmeas_G hint_G0 hmeas_G'0 hbound_ae (integrable_const M)
    (Eventually.of_forall fun p t _ => hdiff_G p t)).2
  have heq_G0 : (fun p => G' 0 p) = fun p => pderiv a (fun y => F y p) x := by
    funext p; simp [G']
  rw [heq_G0] at hderiv
  exact hline.unique hderiv

lemma integral_bogBox_eq_ang_rt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Vec 4 → E} (hF : Continuous F) :
    ∫ q in bogBox, F q =
      ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, F ![r, θ, φ, t] := by
  let S : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Ioo (0 : ℝ) 2 ×ˢ (Set.Ioo (0 : ℝ) π ×ˢ (Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) 2))
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hpre : vec4ToQuad ⁻¹' S = bogBox := by
    ext q
    simp only [mem_preimage, S, bogBox, mem_prod, mem_univ_pi, vec4ToQuad_apply]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ k
      fin_cases k <;> assumption
    · intro h
      exact ⟨h 0, h 1, h 2, h 3⟩
  let G : ℝ × ℝ × ℝ × ℝ → E := fun p => F ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  have htr : ∫ q in bogBox, F q =
      ∫ p in S, G p ∂(volume.prod (volume.prod (volume.prod volume))) := by
    rw [← hpre]
    have hcomp := (vec4ToQuad_measurePreserving.restrict_preimage hS_meas).integral_comp' (g := G)
    rw [← hcomp]
    refine setIntegral_congr_fun (hpre ▸ bogBox_measurableSet) fun q _ => ?_
    change F q = F ![q 0, q 1, q 2, q 3]
    congr 1; ext k; fin_cases k <;> rfl
  rw [htr]
  have hint_dom : IntegrableOn F bogBox volume := integrableOn_bogBox_of_continuous hF
  have hint_S : IntegrableOn G S (volume.prod (volume.prod (volume.prod volume))) := by
    have hmp := vec4ToQuad_measurePreserving.restrict_preimage hS_meas
    rw [IntegrableOn, ← hmp.integrable_comp_emb vec4ToQuad.measurableEmbedding, hpre]
    exact hint_dom.congr_fun (fun q _ => by
      change F q = F ![q 0, q 1, q 2, q 3]
      congr 1; ext k; fin_cases k <;> rfl) bogBox_measurableSet
  have hres : (volume.prod (volume.prod (volume.prod volume))).restrict S =
      (volume.restrict (Set.Ioo (0 : ℝ) 2)).prod
        ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * π))).prod (volume.restrict (Set.Ioo (0 : ℝ) 2)))) := by
    simp only [S, ← Measure.prod_restrict]
  unfold IntegrableOn at hint_S
  rw [hres] at hint_S ⊢
  have h1 : ∫ p, G p ∂((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod
        ((volume.restrict (Set.Ioo (0 : ℝ) π)).prod
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * π))).prod (volume.restrict (Set.Ioo (0 : ℝ) 2))))) =
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        ∫ t in Set.Ioo (0 : ℝ) 2, F ![r, θ, φ, t] := by
    rw [MeasureTheory.integral_prod _ hint_S]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hint_S.prod_right_ae] with r hr hr_mem
    have hr' := hr hr_mem
    rw [MeasureTheory.integral_prod _ hr']
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hr'.prod_right_ae] with θ hθ hθ_mem
    exact MeasureTheory.integral_prod _ (hθ hθ_mem)
  rw [h1]
  have hswap_rθ :
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ θ in Set.Ioo (0 : ℝ) π,
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π), ∫ t in Set.Ioo (0 : ℝ) 2, F ![r, θ, φ, t]) =
      ∫ θ in Set.Ioo (0 : ℝ) π, ∫ r in Set.Ioo (0 : ℝ) 2,
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π), ∫ t in Set.Ioo (0 : ℝ) 2, F ![r, θ, φ, t]) := by
    have hcont_in : Continuous (fun p : ℝ × ℝ =>
        ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ∫ t in Set.Ioo (0 : ℝ) 2, F ![p.1, p.2, φ, t]) := by
      have harg1 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => F ![q.1.1.1, q.1.1.2, q.1.2, q.2]) :=
        hF.comp (continuous_pi fun k => by
          fin_cases k
          · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
          · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
          · exact continuous_snd.comp continuous_fst
          · exact continuous_snd)
      have h1' : Continuous (fun q : (ℝ × ℝ) × ℝ => ∫ t in Set.Ioo (0 : ℝ) 2, F ![q.1.1, q.1.2, q.2, t]) :=
        continuous_parametric_integral_Ioo
          (f := fun (q : (ℝ × ℝ) × ℝ) (t : ℝ) => F ![q.1.1, q.1.2, q.2, t]) harg1
      exact continuous_parametric_integral_Ioo
        (f := fun (p : ℝ × ℝ) (φ : ℝ) => ∫ t in Set.Ioo (0 : ℝ) 2, F ![p.1, p.2, φ, t]) h1'
    have hint_rθ : Integrable (Function.uncurry fun r θ =>
        ∫ φ in Set.Ioo (0 : ℝ) (2 * π), ∫ t in Set.Ioo (0 : ℝ) 2, F ![r, θ, φ, t])
        ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) π))) :=
      integrableOn_Ioo_prod_of_continuous hcont_in
    exact MeasureTheory.integral_integral_swap hint_rθ
  rw [hswap_rθ]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  have harg2 : Continuous (fun q : (ℝ × ℝ) × ℝ => F ![q.1.1, θ, q.1.2, q.2]) :=
    hF.comp (continuous_pi fun k => by
      fin_cases k
      · exact continuous_fst.comp continuous_fst
      · exact continuous_const
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd)
  have hcont_in2 : Continuous (fun p : ℝ × ℝ => ∫ t in Set.Ioo (0 : ℝ) 2, F ![p.1, θ, p.2, t]) :=
    continuous_parametric_integral_Ioo
      (f := fun (p : ℝ × ℝ) (t : ℝ) => F ![p.1, θ, p.2, t]) harg2
  have hint_rφ : Integrable (Function.uncurry fun r φ => ∫ t in Set.Ioo (0 : ℝ) 2, F ![r, θ, φ, t])
      ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) :=
    integrableOn_Ioo_prod_of_continuous hcont_in2
  exact MeasureTheory.integral_integral_swap hint_rφ

private lemma continuous_of_uncurry_contDiff {F : Vec 3 → Vec 4 → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (x : Vec 3) :
    Continuous (fun q : Vec 4 => F x q) :=
  hF.continuous.comp (continuous_const.prodMk continuous_id)

private lemma integrableOn_bogBox_of_uncurry_contDiff {F : Vec 3 → Vec 4 → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (x : Vec 3) :
    IntegrableOn (fun q : Vec 4 => F x q) bogBox volume :=
  integrableOn_bogBox_of_continuous (continuous_of_uncurry_contDiff hF x)

lemma integral_Ioo_deriv_eq_neg_zero {g g' : ℝ → ℝ}
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hcont : Continuous g') (h2 : g 2 = 0) :
    ∫ t in Set.Ioo (0 : ℝ) 2, g' t = -g 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable 0 2),
      h2, zero_sub]

lemma integral_Ioo_mul_deriv_eq {k k' g g' : ℝ → ℝ}
    (hk : ∀ t : ℝ, HasDerivAt k (k' t) t) (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hcont_k : Continuous k) (hcont_k' : Continuous k')
    (hcont_g : Continuous g) (hcont_g' : Continuous g') (h2 : g 2 = 0) :
    ∫ t in Set.Ioo (0 : ℝ) 2, k t * g' t =
      -(k 0 * g 0) - ∫ t in Set.Ioo (0 : ℝ) 2, k' t * g t := by
  have hprod := integral_Ioo_deriv_eq_neg_zero (g := fun t => k t * g t)
    (g' := fun t => k' t * g t + k t * g' t)
    (fun t => (hk t).mul (hg t))
    ((hcont_k'.mul hcont_g).add (hcont_k.mul hcont_g'))
    (by simp [h2])
  have hint1 : IntegrableOn (fun t => k' t * g t) (Set.Ioo 0 2) volume :=
    integrableOn_Ioo_of_continuous (hcont_k'.mul hcont_g)
  have hint2 : IntegrableOn (fun t => k t * g' t) (Set.Ioo 0 2) volume :=
    integrableOn_Ioo_of_continuous (hcont_k.mul hcont_g')
  rw [integral_add hint1 hint2] at hprod
  linarith

lemma ibp_rt_diff {K Kr Kt G Gr Gt : ℝ → ℝ → ℝ}
    (hKr : ∀ r t, HasDerivAt (fun s => K s t) (Kr r t) r)
    (hKt : ∀ r t, HasDerivAt (fun s => K r s) (Kt r t) t)
    (hGr : ∀ r t, HasDerivAt (fun s => G s t) (Gr r t) r)
    (hGt : ∀ r t, HasDerivAt (fun s => G r s) (Gt r t) t)
    (hcK : Continuous (Function.uncurry K)) (hcKr : Continuous (Function.uncurry Kr))
    (hcKt : Continuous (Function.uncurry Kt)) (hcG : Continuous (Function.uncurry G))
    (hcGr : Continuous (Function.uncurry Gr)) (hcGt : Continuous (Function.uncurry Gt))
    (hG_t2 : ∀ r, G r 2 = 0) (hG_r2 : ∀ t, G 2 t = 0) :
    ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * (Gt r t - Gr r t) =
      -(∫ r in Set.Ioo (0 : ℝ) 2, K r 0 * G r 0) +
      (∫ t in Set.Ioo (0 : ℝ) 2, K 0 t * G 0 t) -
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, (Kt r t - Kr r t) * G r t := by
  have hint_prod : ∀ {H : ℝ → ℝ → ℝ}, Continuous (Function.uncurry H) →
      Integrable (Function.uncurry H) ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) 2))) :=
    fun hH => integrableOn_Ioo_prod_of_continuous hH
  have hint_1d : ∀ {H : ℝ → ℝ → ℝ}, Continuous (Function.uncurry H) →
      ∀ r, IntegrableOn (fun t => H r t) (Set.Ioo (0 : ℝ) 2) volume := fun hH r =>
    integrableOn_Ioo_of_continuous (hH.comp (continuous_const.prodMk continuous_id))
  have hint_outer : ∀ {H : ℝ → ℝ → ℝ}, Continuous (Function.uncurry H) →
      IntegrableOn (fun r => ∫ t in Set.Ioo (0 : ℝ) 2, H r t) (Set.Ioo (0 : ℝ) 2) volume := fun hH =>
    integrableOn_Ioo_of_continuous (continuous_parametric_integral_Ioo hH)
  have hcKGt : Continuous (Function.uncurry fun r t => K r t * Gt r t) := hcK.mul hcGt
  have hcKGr : Continuous (Function.uncurry fun r t => K r t * Gr r t) := hcK.mul hcGr
  have hcKtG : Continuous (Function.uncurry fun r t => Kt r t * G r t) := hcKt.mul hcG
  have hcKrG : Continuous (Function.uncurry fun r t => Kr r t * G r t) := hcKr.mul hcG

  have hlhs_split :
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * (Gt r t - Gr r t) =
        (∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * Gt r t) -
        (∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * Gr r t) := by
    have h1 : ∀ r, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * (Gt r t - Gr r t) =
        (∫ t in Set.Ioo (0 : ℝ) 2, K r t * Gt r t) - (∫ t in Set.Ioo (0 : ℝ) 2, K r t * Gr r t) := fun r => by
      have heq : (fun t => K r t * (Gt r t - Gr r t)) = fun t => K r t * Gt r t - K r t * Gr r t :=
        funext fun t => mul_sub _ _ _
      rw [heq, integral_sub (hint_1d hcKGt r) (hint_1d hcKGr r)]
    simp_rw [h1]
    exact integral_sub (hint_outer hcKGt) (hint_outer hcKGr)

  have hpart_t :
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * Gt r t =
        -(∫ r in Set.Ioo (0 : ℝ) 2, K r 0 * G r 0) -
        (∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, Kt r t * G r t) := by
    have hinner : ∀ r, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * Gt r t =
        -(K r 0 * G r 0) - ∫ t in Set.Ioo (0 : ℝ) 2, Kt r t * G r t := fun r =>
      integral_Ioo_mul_deriv_eq (hKt r) (hGt r)
        (hcK.comp (continuous_const.prodMk continuous_id))
        (hcKt.comp (continuous_const.prodMk continuous_id))
        (hcG.comp (continuous_const.prodMk continuous_id))
        (hcGt.comp (continuous_const.prodMk continuous_id))
        (hG_t2 r)
    simp_rw [hinner]
    have h0_int : IntegrableOn (fun r => -(K r 0 * G r 0)) (Set.Ioo (0 : ℝ) 2) volume :=
      integrableOn_Ioo_of_continuous (((hcK.mul hcG).comp (continuous_id.prodMk continuous_const)).neg)
    rw [integral_sub h0_int (hint_outer hcKtG), integral_neg]

  have hpart_r :
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, K r t * Gr r t =
        -(∫ t in Set.Ioo (0 : ℝ) 2, K 0 t * G 0 t) -
        (∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, Kr r t * G r t) := by
    rw [MeasureTheory.integral_integral_swap (hint_prod hcKGr)]
    have hinner : ∀ t, ∫ r in Set.Ioo (0 : ℝ) 2, K r t * Gr r t =
        -(K 0 t * G 0 t) - ∫ r in Set.Ioo (0 : ℝ) 2, Kr r t * G r t := fun t =>
      integral_Ioo_mul_deriv_eq (fun r => hKr r t) (fun r => hGr r t)
        (hcK.comp (continuous_id.prodMk continuous_const))
        (hcKr.comp (continuous_id.prodMk continuous_const))
        (hcG.comp (continuous_id.prodMk continuous_const))
        (hcGr.comp (continuous_id.prodMk continuous_const))
        (hG_r2 t)
    simp_rw [hinner]
    have h0_int : IntegrableOn (fun t => -(K 0 t * G 0 t)) (Set.Ioo (0 : ℝ) 2) volume :=
      integrableOn_Ioo_of_continuous (((hcK.mul hcG).comp (continuous_const.prodMk continuous_id)).neg)
    have hcKrG_swap : Continuous (Function.uncurry fun t r => Kr r t * G r t) :=
      hcKrG.comp continuous_swap
    rw [integral_sub h0_int (hint_outer hcKrG_swap), integral_neg,
        MeasureTheory.integral_integral_swap (hint_prod hcKrG_swap)]

  have hrhs_split :
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, (Kt r t - Kr r t) * G r t =
        (∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, Kt r t * G r t) -
        (∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, Kr r t * G r t) := by
    have h1 : ∀ r, ∫ t in Set.Ioo (0 : ℝ) 2, (Kt r t - Kr r t) * G r t =
        (∫ t in Set.Ioo (0 : ℝ) 2, Kt r t * G r t) - (∫ t in Set.Ioo (0 : ℝ) 2, Kr r t * G r t) := fun r => by
      have heq : (fun t => (Kt r t - Kr r t) * G r t) = fun t => Kt r t * G r t - Kr r t * G r t :=
        funext fun t => sub_mul _ _ _
      rw [heq, integral_sub (hint_1d hcKtG r) (hint_1d hcKrG r)]
    simp_rw [h1]
    exact integral_sub (hint_outer hcKtG) (hint_outer hcKrG)
  rw [hlhs_split, hpart_t, hpart_r, hrhs_split]
  ring

lemma closedBallE_mono {r s : ℝ} (h : r ≤ s) : closedBallE r ⊆ closedBallE s :=
  fun _ hx => hx.trans h

lemma exists_support_radius_lt_one {W : Type*} [Zero W] {f : Vec 3 → W}
    (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ unitBall) :
    ∃ R₀ : ℝ, (1 / 2 : ℝ) ≤ R₀ ∧ R₀ < 1 ∧ tsupport f ⊆ closedBallE R₀ := by
  by_cases hne : (tsupport f).Nonempty
  · have hcont : ContinuousOn euclNorm (tsupport f) :=
      (Real.continuous_sqrt.comp euclNormSq_continuous).continuousOn
    obtain ⟨y₀, hy₀, hmax⟩ := hcs.exists_isMaxOn hne hcont
    have hy₀_lt : euclNorm y₀ < 1 := (mem_unitBall_iff_euclNorm y₀).mp (hsub hy₀)
    refine ⟨max (1 / 2) (euclNorm y₀), le_max_left _ _, max_lt (by norm_num) hy₀_lt, fun y hy => ?_⟩
    exact (hmax hy).trans (le_max_right _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 2, le_rfl, by norm_num, by rw [hne]; exact empty_subset _⟩

lemma not_mem_closedBallE_both {R : ℝ} {x w : Vec 3} {r t : ℝ}
    (hx : x ∉ closedBallE R) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    x + t • w ∉ closedBallE R ∨ x - r • w ∉ closedBallE R := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  apply hx
  by_cases hsum : t + r = 0
  · have ht0 : t = 0 := by linarith
    simpa [ht0] using h1
  · have hpos : 0 < t + r := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    have hconv : Convex ℝ (closedBallE R) := by
      rw [closedBallE_eq_preimage]
      exact (convex_closedBall (0 : EuclVec) R).linear_preimage toE3.toLinearMap
    have hcomb := hconv h1 h2 (div_nonneg hr hpos.le) (div_nonneg ht hpos.le) (by
      rw [← add_div, add_comm, div_self hpos.ne'])
    have heq : (r / (t + r)) • (x + t • w) + (t / (t + r)) • (x - r • w) = x := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']
      ring
    rwa [heq] at hcomb

lemma dirDeriv_prod_shift {g f : Vec 3 → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (x w : Vec 3) (r t : ℝ) :
    (∑ j : Fin 3, w j * pderiv j (fun y => g (y + t • w) * f (y - r • w)) x) =
      (∑ j : Fin 3, w j * pderiv j g (x + t • w)) * f (x - r • w) +
        g (x + t • w) * (∑ j : Fin 3, w j * pderiv j f (x - r • w)) := by
  have h1 : ∀ j : Fin 3,
      pderiv j (fun y => g (y + t • w) * f (y - r • w)) x =
        pderiv j g (x + t • w) * f (x - r • w) + g (x + t • w) * pderiv j f (x - r • w) := fun j => by
    have hg_sh : ContDiff ℝ ∞ (fun y => g (y + t • w)) := hg.comp (contDiff_id.add contDiff_const)
    have hf_sh : ContDiff ℝ ∞ (fun y => f (y - r • w)) := hf.comp (contDiff_id.sub contDiff_const)
    rw [pderiv_mul j (hg_sh.differentiable (by simp) x) (hf_sh.differentiable (by simp) x)]
    have hdg : pderiv j (fun y => g (y + t • w)) x = pderiv j g (x + t • w) := by
      have hl1 := hasDerivAt_pderiv_line (f := fun y => g (y + t • w)) (x := x) j (hg_sh.differentiable (by simp) x)
      have hl2 := hasDerivAt_pderiv_line (f := g) (x := x + t • w) j (hg.differentiable (by simp) (x + t • w))
      have heq : (fun s : ℝ => g ((x + s • eVec j) + t • w)) = fun s => g ((x + t • w) + s • eVec j) := by
        funext s; congr 1; abel
      rw [heq] at hl1; exact hl1.unique hl2
    have hdf : pderiv j (fun y => f (y - r • w)) x = pderiv j f (x - r • w) := by
      have hl1 := hasDerivAt_pderiv_line (f := fun y => f (y - r • w)) (x := x) j (hf_sh.differentiable (by simp) x)
      have hl2 := hasDerivAt_pderiv_line (f := f) (x := x - r • w) j (hf.differentiable (by simp) (x - r • w))
      have heq : (fun s : ℝ => f ((x + s • eVec j) - r • w)) = fun s => f ((x - r • w) + s • eVec j) := by
        funext s; congr 1; abel
      rw [heq] at hl1; exact hl1.unique hl2
    rw [hdg, hdf]
  simp_rw [h1, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

lemma hasDerivAt_shift_add {g : Vec 3 → ℝ} (hg : ContDiff ℝ ∞ g) (x w : Vec 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x + s • w)) (∑ j : Fin 3, w j * pderiv j g (x + t • w)) t := by
  have hpath : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hcomp := (hg.differentiable (by simp) (x + t • w)).hasFDerivAt.comp_hasDerivAt t hpath
  have hω : w = ∑ j : Fin 3, w j • eVec j := by
    ext k; simp [Finset.sum_apply, eVec, Pi.single_apply]
  have hval : fderiv ℝ g (x + t • w) w = ∑ j : Fin 3, w j * pderiv j g (x + t • w) := by
    conv_lhs => arg 2; rw [hω]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  simpa [Function.comp_def, hval] using hcomp

lemma hasDerivAt_shift_sub {f : Vec 3 → ℝ} (hf : ContDiff ℝ ∞ f) (x w : Vec 3) (r : ℝ) :
    HasDerivAt (fun s : ℝ => f (x - s • w)) (-(∑ j : Fin 3, w j * pderiv j f (x - r • w))) r := by
  have hpath : HasDerivAt (fun s : ℝ => x - s • w) (-w) r := by
    simpa using ((hasDerivAt_id r).smul_const w).const_sub x
  have hcomp := (hf.differentiable (by simp) (x - r • w)).hasFDerivAt.comp_hasDerivAt r hpath
  have hω : w = ∑ j : Fin 3, w j • eVec j := by
    ext k; simp [Finset.sum_apply, eVec, Pi.single_apply]
  have hval : fderiv ℝ f (x - r • w) (-w) = -(∑ j : Fin 3, w j * pderiv j f (x - r • w)) := by
    rw [map_neg]
    congr 1
    conv_lhs => arg 2; rw [hω]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  simpa [Function.comp_def, hval] using hcomp

private lemma contDiff_mul5 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f1 f2 f3 f4 f5 : X → ℝ}
    (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) (h3 : ContDiff ℝ ∞ f3)
    (h4 : ContDiff ℝ ∞ f4) (h5 : ContDiff ℝ ∞ f5) :
    ContDiff ℝ ∞ (fun x => f1 x * f2 x * f3 x * f4 x * f5 x) :=
  (((h1.mul h2).mul h3).mul h4).mul h5

private lemma contDiff_mul7 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f1 f2 f3 f4 f5 f6 f7 : X → ℝ}
    (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) (h3 : ContDiff ℝ ∞ f3)
    (h4 : ContDiff ℝ ∞ f4) (h5 : ContDiff ℝ ∞ f5) (h6 : ContDiff ℝ ∞ f6)
    (h7 : ContDiff ℝ ∞ f7) :
    ContDiff ℝ ∞ (fun x => f1 x * f2 x * f3 x * f4 x * f5 x * f6 x * f7 x) :=
  ((contDiff_mul5 h1 h2 h3 h4 h5).mul h6).mul h7

private lemma norm_toE3_two_smul_sphDir (θ φ : ℝ) :
    ‖toE3 ((2 : ℝ) • sphDir θ φ)‖ = 2 := by
  rw [norm_toE3]
  unfold euclNorm euclNormSq
  have hsq : ∑ i : Fin 3, ((2 : ℝ) * sphDir θ φ i) ^ 2 = 4 * euclNormSq (sphDir θ φ) := by
    unfold euclNormSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  change Real.sqrt (∑ i : Fin 3, ((2 : ℝ) * sphDir θ φ i) ^ 2) = 2
  rw [hsq, euclNormSq_sphDir, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

def bogHIntegrand (ρ : Vec 3 → ℝ) (i j : Fin 3) (x : Vec 3) (q : Vec 4) : ℝ :=
  let r := q 0; let θ := q 1; let φ := q 2; let t := q 3
  let w := sphDir θ φ
  r * Real.sin θ * w i * w j * (t + r) ^ 2 * bumpEta (x + t • w) * ρ (x - r • w)

lemma bogHIntegrand_contDiff {ρ : Vec 3 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (i j : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry (bogHIntegrand ρ i j)) := by
  have hr : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).comp contDiff_snd
  have hθ : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).comp contDiff_snd
  have hφ : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 2) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 3) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).comp contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => Real.sin (p.2 1)) :=
    Real.contDiff_sin.comp hθ
  have hω : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => sphDir (p.2 1) (p.2 2)) :=
    sphDir_contDiff.comp (hθ.prodMk hφ)
  have hωi : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => sphDir (p.2 1) (p.2 2) i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hω
  have hωj : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => sphDir (p.2 1) (p.2 2) j) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp hω
  have hsq : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => (p.2 3 + p.2 0) ^ 2) :=
    (ht.add hr).pow 2
  have heta : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => bumpEta (p.1 + p.2 3 • sphDir (p.2 1) (p.2 2))) :=
    bumpEta_contDiff.comp (contDiff_fst.add (ht.smul hω))
  have hρs : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => ρ (p.1 - p.2 0 • sphDir (p.2 1) (p.2 2))) :=
    hρ.comp (contDiff_fst.sub (hr.smul hω))
  exact contDiff_mul7 hr hsin hωi hωj hsq heta hρs

def bogHVal (ρ : Vec 3 → ℝ) (x : Vec 3) : Sym2Tensor :=
  ⟨fun i j => ∫ q in bogBox, bogHIntegrand ρ i j x q,
   fun i j => integral_congr_ae (Eventually.of_forall fun q => by
     dsimp only [bogHIntegrand]; ring)⟩

lemma bogHVal_contDiff {ρ : Vec 3 → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (bogHVal ρ) := by
  have hent : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => (bogHVal ρ x).val i j) := fun i j =>
    ContDiff.parametric_integral bogBoxCompact_isCompact bogBox_subset_compact bogBox_volume_ne_top
      (bogHIntegrand_contDiff hρ i j)
  have heq : bogHVal ρ = Sym2Tensor.toE6.symm ∘ fun x =>
      WithLp.toLp 2 ![(bogHVal ρ x).val 0 0, (bogHVal ρ x).val 1 1, (bogHVal ρ x).val 2 2,
        Real.sqrt 2 * (bogHVal ρ x).val 0 1, Real.sqrt 2 * (bogHVal ρ x).val 0 2,
        Real.sqrt 2 * (bogHVal ρ x).val 1 2] := by
    funext x
    apply Sym2Tensor.toE6.injective
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [heq]
  refine Sym2Tensor.toE6.symm.toContinuousLinearEquiv.contDiff.comp ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ℝ)).symm.contDiff.comp ?_
  refine contDiff_pi.mpr fun a => ?_
  fin_cases a
  · exact hent 0 0
  · exact hent 1 1
  · exact hent 2 2
  · exact contDiff_const.mul (hent 0 1)
  · exact contDiff_const.mul (hent 0 2)
  · exact contDiff_const.mul (hent 1 2)

lemma bogHVal_tsupport_subset {ρ : Vec 3 → ℝ}
    (hcs : HasCompactSupport ρ) (hsub : tsupport ρ ⊆ unitBall) :
    tsupport (bogHVal ρ) ⊆ unitBall := by
  obtain ⟨R₀, hR₀_half, hR₀_lt, hR₀_sub⟩ := exists_support_radius_lt_one hcs hsub
  have hsupp : Function.support (bogHVal ρ) ⊆ closedBallE R₀ := fun x hx => by
    by_contra hnot
    apply hx
    ext i j
    change ∫ q in bogBox, bogHIntegrand ρ i j x q = 0
    have hzero : ∀ q ∈ bogBox, bogHIntegrand ρ i j x q = 0 := fun q hq => by
      have hdisj := not_mem_closedBallE_both (w := sphDir (q 1) (q 2)) hnot
        (hq 0 trivial).1.le (hq 3 trivial).1.le
      unfold bogHIntegrand
      rcases hdisj with h1 | h2
      · have hη0 : bumpEta (x + q 3 • sphDir (q 1) (q 2)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm =>
            h1 (closedBallE_mono hR₀_half (bumpEta_tsupport_subset hm))
        simp [hη0]
      · have hρ0 : ρ (x - q 0 • sphDir (q 1) (q 2)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => h2 (hR₀_sub hm)
        simp [hρ0]
    rw [setIntegral_congr_fun bogBox_measurableSet hzero, integral_zero]
  exact (closure_minimal hsupp (closedBallE_isCompact R₀).isClosed).trans
    (closedBallE_subset_unitBall hR₀_lt)

lemma bogHVal_hasCompactSupport {ρ : Vec 3 → ℝ}
    (hcs : HasCompactSupport ρ) (hsub : tsupport ρ ⊆ unitBall) :
    HasCompactSupport (bogHVal ρ) := by
  obtain ⟨R₀, hR₀_half, _, hR₀_sub⟩ := exists_support_radius_lt_one hcs hsub
  refine HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact R₀) fun x hx => ?_
  by_contra hnot
  apply hx
  ext i j
  change ∫ q in bogBox, bogHIntegrand ρ i j x q = 0
  have hzero : ∀ q ∈ bogBox, bogHIntegrand ρ i j x q = 0 := fun q hq => by
    have hdisj := not_mem_closedBallE_both (w := sphDir (q 1) (q 2)) hnot
      (hq 0 trivial).1.le (hq 3 trivial).1.le
    unfold bogHIntegrand
    rcases hdisj with h1 | h2
    · have hη0 : bumpEta (x + q 3 • sphDir (q 1) (q 2)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          h1 (closedBallE_mono hR₀_half (bumpEta_tsupport_subset hm))
      simp [hη0]
    · have hρ0 : ρ (x - q 0 • sphDir (q 1) (q 2)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => h2 (hR₀_sub hm)
      simp [hρ0]
  rw [setIntegral_congr_fun bogBox_measurableSet hzero, integral_zero]

def bogH : CcInfB ℝ →ₗ[ℝ] CcInfB Sym2Tensor where
  toFun ρ := ⟨bogHVal ρ.1, bogHVal_contDiff ρ.2.1,
    bogHVal_hasCompactSupport ρ.2.2.1 ρ.2.2.2, bogHVal_tsupport_subset ρ.2.2.1 ρ.2.2.2⟩
  map_add' ρ₁ ρ₂ := by
    apply Subtype.ext; funext x; ext i j
    change ∫ q in bogBox, bogHIntegrand (ρ₁.1 + ρ₂.1) i j x q =
      (∫ q in bogBox, bogHIntegrand ρ₁.1 i j x q) + (∫ q in bogBox, bogHIntegrand ρ₂.1 i j x q)
    have heq : (fun q => bogHIntegrand (ρ₁.1 + ρ₂.1) i j x q) =
        fun q => bogHIntegrand ρ₁.1 i j x q + bogHIntegrand ρ₂.1 i j x q := by
      funext q; simp only [bogHIntegrand, Pi.add_apply]; ring
    have hint1 : IntegrableOn (fun q => bogHIntegrand ρ₁.1 i j x q) bogBox volume :=
      integrableOn_bogBox_of_continuous ((bogHIntegrand_contDiff ρ₁.2.1 i j).continuous.comp (continuous_const.prodMk continuous_id))
    have hint2 : IntegrableOn (fun q => bogHIntegrand ρ₂.1 i j x q) bogBox volume :=
      integrableOn_bogBox_of_continuous ((bogHIntegrand_contDiff ρ₂.2.1 i j).continuous.comp (continuous_const.prodMk continuous_id))
    rw [heq, integral_add hint1 hint2]
  map_smul' c ρ := by
    apply Subtype.ext; funext x; ext i j
    change ∫ q in bogBox, bogHIntegrand (c • ρ.1) i j x q =
      c * ∫ q in bogBox, bogHIntegrand ρ.1 i j x q
    have heq : (fun q => bogHIntegrand (c • ρ.1) i j x q) =
        fun q => c * bogHIntegrand ρ.1 i j x q := by
      funext q; simp only [bogHIntegrand, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, integral_const_mul]

theorem doubleDiv_bogH (ρ : CcInfB ℝ) (x : Vec 3) :
    doubleDiv (bogH ρ).1 x = ρ.1 x - projHSmooth ρ.1 x := by
  by_cases hxB : x ∈ unitBall
  swap
  ·
    have hnear : (bogH ρ).1 =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (bogH ρ).1).isOpen_compl.mem_nhds
        fun hm => hxB ((bogH ρ).2.2.2 hm)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd_zero : doubleDiv (bogH ρ).1 x = 0 := by
      unfold doubleDiv
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hev1 : (fun z => ((bogH ρ).1 z).val i j) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        hnear.mono fun y hy => by simp [hy]
      have hev2 : (fun y => pderiv j (fun z => ((bogH ρ).1 z).val i j) y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (eventually_eventually_nhds.mpr hev1).mono fun y hy => by dsimp only; rw [pderiv_congr j hy, pderiv_const]
      rw [pderiv_congr i hev2, pderiv_const]
    have hρ0 : ρ.1 x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxB (ρ.2.2.2 hm)
    have hPi0 : projHSmooth ρ.1 x = 0 := by
      unfold projHSmooth
      refine Finset.sum_eq_zero fun α _ => ?_
      have hw0 : dualBumpH α x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hxB (dualBumpH_tsupport_subset_unitBall α hm)
      rw [hw0, mul_zero]
    rw [hd_zero, hρ0, hPi0, sub_zero]

  have hx_lt : euclNorm x < 1 := (mem_unitBall_iff_euclNorm x).mp hxB
  have hF_cd : ∀ i j, ContDiff ℝ ∞ (Function.uncurry (bogHIntegrand ρ.1 i j)) :=
    fun i j => bogHIntegrand_contDiff ρ.2.1 i j
  have hcd1_ij : ∀ i j : Fin 3,
      ContDiff ℝ ∞ (Function.uncurry fun y (q : Vec 4) => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) := fun i j => by
    have hfd := ((hF_cd i j).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := (eVec j, (0 : Vec 4))))
    have heq : (Function.uncurry fun y (q : Vec 4) => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) =
        fun p : Vec 3 × Vec 4 =>
          fderiv ℝ (Function.uncurry (bogHIntegrand ρ.1 i j)) p (eVec j, (0 : Vec 4)) := by
      funext ⟨y, q⟩
      have h1 := (((hF_cd i j).differentiable (by simp) (y, q)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const q y))).fderiv
      change pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y = _
      rw [pderiv]
      rw [show (fun z => bogHIntegrand ρ.1 i j z q) =
          Function.uncurry (bogHIntegrand ρ.1 i j) ∘ (fun z => (id z, q)) from rfl, h1]
      simp
    rw [heq]
    exact hfd
  have hcd2_ij : ∀ i j : Fin 3,
      ContDiff ℝ ∞ (Function.uncurry fun y (q : Vec 4) =>
        pderiv i (fun y' => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y') y) := fun i j => by
    have hfd := ((hcd1_ij i j).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := (eVec i, (0 : Vec 4))))
    have heq : (Function.uncurry fun y (q : Vec 4) =>
          pderiv i (fun y' => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y') y) =
        fun p : Vec 3 × Vec 4 =>
          fderiv ℝ (Function.uncurry fun y' (q' : Vec 4) => pderiv j (fun z => bogHIntegrand ρ.1 i j z q') y') p
            (eVec i, (0 : Vec 4)) := by
      funext ⟨y, q⟩
      have h1 := (((hcd1_ij i j).differentiable (by simp) (y, q)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const q y))).fderiv
      change pderiv i (fun y' => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y') y = _
      rw [pderiv]
      rw [show (fun y' => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y') =
          (Function.uncurry fun y' (q' : Vec 4) => pderiv j (fun z => bogHIntegrand ρ.1 i j z q') y') ∘
            (fun y' => (id y', q)) from rfl, h1]
      simp
    rw [heq]
    exact hfd

  have hpd_ij : ∀ i j : Fin 3,
      pderiv i (fun y => pderiv j (fun z => ((bogH ρ).1 z).val i j) y) x =
        ∫ q in bogBox, pderiv i (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) x := fun i j => by
    have hinner : (fun y => pderiv j (fun z => ((bogH ρ).1 z).val i j) y) =
        fun y => ∫ q in bogBox, pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y := by
      funext y
      exact pderiv_parametric_integral bogBoxCompact_isCompact bogBox_subset_compact
        bogBox_volume_lt_top (hF_cd i j) j y
    rw [hinner]
    exact pderiv_parametric_integral bogBoxCompact_isCompact bogBox_subset_compact
      bogBox_volume_lt_top (hcd1_ij i j) i x

  let P0 (w : Vec 3) (r t : ℝ) : ℝ := bumpEta (x + t • w) * ρ.1 (x - r • w)
  let Dω (g : Vec 3 → ℝ) (w : Vec 3) (y : Vec 3) : ℝ := ∑ k : Fin 3, w k * pderiv k g y
  let P1 (w : Vec 3) (r t : ℝ) : ℝ :=
    Dω bumpEta w (x + t • w) * ρ.1 (x - r • w) + bumpEta (x + t • w) * Dω ρ.1 w (x - r • w)
  let P2 (w : Vec 3) (r t : ℝ) : ℝ :=
    Dω (Dω bumpEta w) w (x + t • w) * ρ.1 (x - r • w) +
    2 * (Dω bumpEta w (x + t • w) * Dω ρ.1 w (x - r • w)) +
    bumpEta (x + t • w) * Dω (Dω ρ.1 w) w (x - r • w)
  have hDω_cd : ∀ {g : Vec 3 → ℝ}, ContDiff ℝ ∞ g → ∀ w : Vec 3, ContDiff ℝ ∞ (Dω g w) :=
    fun hg w => ContDiff.sum fun k _ => contDiff_const.mul (pderiv_contDiff k hg)

  have hsum_integrand : ∀ q : Vec 4,
      (∑ i : Fin 3, ∑ j : Fin 3, pderiv i (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) x) =
        q 0 * Real.sin (q 1) * (q 3 + q 0) ^ 2 * P2 (sphDir (q 1) (q 2)) (q 0) (q 3) := fun q => by
    set r := q 0; set θ := q 1; set φ := q 2; set t := q 3
    set w := sphDir θ φ
    have hfac : ∀ i j : Fin 3, ∀ z : Vec 3,
        bogHIntegrand ρ.1 i j z q =
          (r * Real.sin θ * (t + r) ^ 2) * (w i * w j * (bumpEta (z + t • w) * ρ.1 (z - r • w))) :=
      fun i j z => by dsimp only [bogHIntegrand]; ring
    have hpd1 : ∀ i j : Fin 3, ∀ y : Vec 3,
        pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y =
          (r * Real.sin θ * (t + r) ^ 2) * (w i * (w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y)) :=
      fun i j y => by
        have hcd_prod : ContDiff ℝ ∞ (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) :=
          (bumpEta_contDiff.comp (contDiff_id.add contDiff_const)).mul
            (ρ.2.1.comp (contDiff_id.sub contDiff_const))
        have heq : (fun z => bogHIntegrand ρ.1 i j z q) =
            fun z => (r * Real.sin θ * (t + r) ^ 2 * (w i * w j)) * (bumpEta (z + t • w) * ρ.1 (z - r • w)) := by
          funext z; rw [hfac i j z]; ring
        rw [heq, pderiv_const_mul j _ (hcd_prod.differentiable (by simp) y)]; ring
    have hpd2 : ∀ i j : Fin 3,
        pderiv i (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) x =
          (r * Real.sin θ * (t + r) ^ 2) *
            (w i * pderiv i (fun y => w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) x) :=
      fun i j => by
        have hcd_prod : ContDiff ℝ ∞ (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) :=
          (bumpEta_contDiff.comp (contDiff_id.add contDiff_const)).mul
            (ρ.2.1.comp (contDiff_id.sub contDiff_const))
        have hcd_j : ContDiff ℝ ∞ (fun y => w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) :=
          contDiff_const.mul (pderiv_contDiff j hcd_prod)
        have heq : (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) =
            fun y => (r * Real.sin θ * (t + r) ^ 2 * w i) *
              (w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) := by
          funext y; rw [hpd1 i j y]; ring
        rw [heq, pderiv_const_mul i _ (hcd_j.differentiable (by simp) x)]; ring
    simp_rw [hpd2]
    have hpull_c : ∀ i : Fin 3,
        (∑ j : Fin 3, (r * Real.sin θ * (t + r) ^ 2) *
          (w i * pderiv i (fun y => w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) x)) =
        (r * Real.sin θ * (t + r) ^ 2) *
          ∑ j : Fin 3, w i * pderiv i (fun y => w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) x :=
      fun i => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull_c]
    rw [← Finset.mul_sum]
    congr 1
    have hcd_prod : ContDiff ℝ ∞ (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) :=
      (bumpEta_contDiff.comp (contDiff_id.add contDiff_const)).mul
        (ρ.2.1.comp (contDiff_id.sub contDiff_const))
    have hinner_sum : ∀ i : Fin 3,
        (∑ j : Fin 3, pderiv i (fun y => w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) x) =
          pderiv i (fun y => ∑ j : Fin 3, w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) x :=
      fun i => (pderiv_sum Finset.univ i fun j _ =>
        (contDiff_const.mul (pderiv_contDiff j hcd_prod)).differentiable (by simp) x).symm
    have hrew : ∀ i : Fin 3,
        ∑ j : Fin 3, w i * pderiv i (fun y => w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) x =
          w i * pderiv i (fun y => Dω bumpEta w (y + t • w) * ρ.1 (y - r • w) +
            bumpEta (y + t • w) * Dω ρ.1 w (y - r • w)) x := fun i => by
      rw [← Finset.mul_sum, hinner_sum i]
      congr 1
      have hfun : (fun y => ∑ j : Fin 3, w j * pderiv j (fun z => bumpEta (z + t • w) * ρ.1 (z - r • w)) y) =
          fun y => Dω bumpEta w (y + t • w) * ρ.1 (y - r • w) +
            bumpEta (y + t • w) * Dω ρ.1 w (y - r • w) :=
        funext fun y => dirDeriv_prod_shift bumpEta_contDiff ρ.2.1 y w r t
      rw [hfun]
    simp_rw [hrew]
    have hA_cd : ContDiff ℝ ∞ (fun y => Dω bumpEta w (y + t • w) * ρ.1 (y - r • w)) :=
      ((hDω_cd bumpEta_contDiff w).comp (contDiff_id.add contDiff_const)).mul
        (ρ.2.1.comp (contDiff_id.sub contDiff_const))
    have hB_cd : ContDiff ℝ ∞ (fun y => bumpEta (y + t • w) * Dω ρ.1 w (y - r • w)) :=
      (bumpEta_contDiff.comp (contDiff_id.add contDiff_const)).mul
        ((hDω_cd ρ.2.1 w).comp (contDiff_id.sub contDiff_const))
    have hsplit : ∀ i : Fin 3,
        w i * pderiv i (fun y => Dω bumpEta w (y + t • w) * ρ.1 (y - r • w) +
            bumpEta (y + t • w) * Dω ρ.1 w (y - r • w)) x =
          w i * pderiv i (fun y => Dω bumpEta w (y + t • w) * ρ.1 (y - r • w)) x +
          w i * pderiv i (fun y => bumpEta (y + t • w) * Dω ρ.1 w (y - r • w)) x := fun i => by
      rw [pderiv_add i (hA_cd.differentiable (by simp) x) (hB_cd.differentiable (by simp) x), mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [dirDeriv_prod_shift (hDω_cd bumpEta_contDiff w) ρ.2.1 x w r t,
        dirDeriv_prod_shift bumpEta_contDiff (hDω_cd ρ.2.1 w) x w r t]
    dsimp only [P2]
    ring

  have hdd_eq : doubleDiv (bogH ρ).1 x =
      ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        Real.sin θ * ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2,
          r * (t + r) ^ 2 * P2 (sphDir θ φ) r t := by
    unfold doubleDiv
    simp_rw [hpd_ij]
    have hint_ij : ∀ i j : Fin 3,
        IntegrableOn (fun q : Vec 4 => pderiv i (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) x) bogBox volume :=
      fun i j => integrableOn_bogBox_of_continuous ((hcd2_ij i j).continuous.comp (continuous_const.prodMk continuous_id))
    have hpull : (fun q : Vec 4 => ∑ i : Fin 3, ∑ j : Fin 3,
          pderiv i (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) x) =
        fun q => q 0 * Real.sin (q 1) * (q 3 + q 0) ^ 2 * P2 (sphDir (q 1) (q 2)) (q 0) (q 3) :=
      funext hsum_integrand
    have hinner_sum : (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ q in bogBox, pderiv i (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) x) =
        ∫ q in bogBox, ∑ i : Fin 3, ∑ j : Fin 3,
          pderiv i (fun y => pderiv j (fun z => bogHIntegrand ρ.1 i j z q) y) x := by
      rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_finsetSum Finset.univ fun j _ => hint_ij i j).symm
    have hcont_P2 : Continuous (fun q : Vec 4 =>
        q 0 * Real.sin (q 1) * (q 3 + q 0) ^ 2 * P2 (sphDir (q 1) (q 2)) (q 0) (q 3)) := by
      rw [← hpull]
      exact continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
        (hcd2_ij i j).continuous.comp (continuous_const.prodMk continuous_id)
    rw [hinner_sum, hpull, integral_bogBox_eq_ang_rt hcont_P2]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    have heq1 : ∀ r, (∫ t in Set.Ioo (0 : ℝ) 2,
          (![r, θ, φ, t] : Vec 4) 0 * Real.sin ((![r, θ, φ, t] : Vec 4) 1) *
            ((![r, θ, φ, t] : Vec 4) 3 + (![r, θ, φ, t] : Vec 4) 0) ^ 2 *
            P2 (sphDir ((![r, θ, φ, t] : Vec 4) 1) ((![r, θ, φ, t] : Vec 4) 2))
              ((![r, θ, φ, t] : Vec 4) 0) ((![r, θ, φ, t] : Vec 4) 3)) =
        Real.sin θ * ∫ t in Set.Ioo (0 : ℝ) 2, r * (t + r) ^ 2 * P2 (sphDir θ φ) r t := fun r => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]; ring)
    simp_rw [heq1, integral_const_mul]

  have hinner_rt : ∀ θ φ : ℝ,
      ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2,
        r * (t + r) ^ 2 * P2 (sphDir θ φ) r t =
      (∫ t in Set.Ioo (0 : ℝ) 2, t ^ 2 * bumpEta (x + t • sphDir θ φ) * ρ.1 x) -
      4 * (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * bumpEta x * ρ.1 (x - r • sphDir θ φ)) -
      (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * Dω bumpEta (sphDir θ φ) x * ρ.1 (x - r • sphDir θ φ)) := fun θ φ => by
    set w := sphDir θ φ
    have hω_norm : euclNorm w = 1 := euclNorm_sphDir θ φ
    have hη_t2 : bumpEta (x + (2 : ℝ) • w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => by
        have hle : euclNorm (x + (2 : ℝ) • w) ≤ 1 / 2 := bumpEta_tsupport_subset hm
        have htri : (2 : ℝ) ≤ euclNorm x + euclNorm (x + (2 : ℝ) • w) := by
          have h1 : ‖toE3 ((2 : ℝ) • w)‖ = 2 := norm_toE3_two_smul_sphDir θ φ
          have h2 : toE3 ((2 : ℝ) • w) = toE3 (x + (2 : ℝ) • w) - toE3 x := by ext i; simp
          have h3 := norm_sub_le (toE3 (x + (2 : ℝ) • w)) (toE3 x)
          rw [← h2, h1, norm_toE3, norm_toE3] at h3
          linarith
        linarith
    have hDη_t2 : Dω bumpEta w (x + (2 : ℝ) • w) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hd0 : pderiv k bumpEta (x + (2 : ℝ) • w) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => by
          have hle : euclNorm (x + (2 : ℝ) • w) ≤ 1 / 2 := pderiv_bumpEta_tsupport_subset k hm
          have htri : (2 : ℝ) ≤ euclNorm x + euclNorm (x + (2 : ℝ) • w) := by
            have h1 : ‖toE3 ((2 : ℝ) • w)‖ = 2 := norm_toE3_two_smul_sphDir θ φ
            have h2 : toE3 ((2 : ℝ) • w) = toE3 (x + (2 : ℝ) • w) - toE3 x := by ext i; simp
            have h3 := norm_sub_le (toE3 (x + (2 : ℝ) • w)) (toE3 x)
            rw [← h2, h1, norm_toE3, norm_toE3] at h3
            linarith
          linarith
      rw [hd0, mul_zero]
    have hρ_r2 : ρ.1 (x - (2 : ℝ) • w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : euclNorm (x - (2 : ℝ) • w) < 1 := (mem_unitBall_iff_euclNorm _).mp (ρ.2.2.2 hm)
        have htri : (2 : ℝ) ≤ euclNorm x + euclNorm (x - (2 : ℝ) • w) := by
          have h1 : ‖toE3 ((2 : ℝ) • w)‖ = 2 := norm_toE3_two_smul_sphDir θ φ
          have h2 : toE3 ((2 : ℝ) • w) = toE3 x - toE3 (x - (2 : ℝ) • w) := by ext i; simp
          have h3 := norm_sub_le (toE3 x) (toE3 (x - (2 : ℝ) • w))
          rw [← h2, h1, norm_toE3, norm_toE3] at h3
          linarith
        linarith
    have hDρ_r2 : Dω ρ.1 w (x - (2 : ℝ) • w) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hd0 : pderiv k ρ.1 (x - (2 : ℝ) • w) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => by
          have hlt : euclNorm (x - (2 : ℝ) • w) < 1 :=
            (mem_unitBall_iff_euclNorm _).mp ((pderivCcInfB k ρ).2.2.2 hm)
          have htri : (2 : ℝ) ≤ euclNorm x + euclNorm (x - (2 : ℝ) • w) := by
            have h1 : ‖toE3 ((2 : ℝ) • w)‖ = 2 := norm_toE3_two_smul_sphDir θ φ
            have h2 : toE3 ((2 : ℝ) • w) = toE3 x - toE3 (x - (2 : ℝ) • w) := by ext i; simp
            have h3 := norm_sub_le (toE3 x) (toE3 (x - (2 : ℝ) • w))
            rw [← h2, h1, norm_toE3, norm_toE3] at h3
            linarith
          linarith
      rw [hd0, mul_zero]

    let P0t (r t : ℝ) : ℝ := Dω bumpEta w (x + t • w) * ρ.1 (x - r • w)
    let P0r (r t : ℝ) : ℝ := -(bumpEta (x + t • w) * Dω ρ.1 w (x - r • w))
    let P1t (r t : ℝ) : ℝ :=
      Dω (Dω bumpEta w) w (x + t • w) * ρ.1 (x - r • w) + Dω bumpEta w (x + t • w) * Dω ρ.1 w (x - r • w)
    let P1r (r t : ℝ) : ℝ :=
      -(Dω bumpEta w (x + t • w) * Dω ρ.1 w (x - r • w) + bumpEta (x + t • w) * Dω (Dω ρ.1 w) w (x - r • w))
    have hP0_eq : ∀ r t, P0t r t - P0r r t = P1 w r t := fun r t => by dsimp only [P0t, P0r, P1]; ring
    have hP1_eq : ∀ r t, P1t r t - P1r r t = P2 w r t := fun r t => by dsimp only [P1t, P1r, P2]; ring

    have hibp1 := ibp_rt_diff
      (K := fun r t => r * (t + r) ^ 2)
      (Kr := fun r t => (t + r) ^ 2 + 2 * r * (t + r))
      (Kt := fun r t => 2 * r * (t + r))
      (G := P1 w) (Gr := P1r) (Gt := P1t)
      (fun r t => by
        have h1 : HasDerivAt (fun s : ℝ => (t + s) ^ 2) (2 * (t + r)) r := by
          simpa [pow_one] using ((hasDerivAt_id r).const_add t).fun_pow 2
        have h2 := (hasDerivAt_id r).fun_mul h1
        simpa [one_mul, mul_comm, mul_left_comm, mul_assoc] using h2)
      (fun r t => by
        have h1 : HasDerivAt (fun s : ℝ => (s + r) ^ 2) (2 * (t + r)) t := by
          simpa [pow_one] using ((hasDerivAt_id t).add_const r).fun_pow 2
        have h2 := h1.const_mul r
        simpa [mul_comm, mul_left_comm, mul_assoc] using h2)
      (fun r t => by
        have h1 := (hasDerivAt_shift_sub ρ.2.1 x w r).const_mul (Dω bumpEta w (x + t • w))
        have h2 := (hasDerivAt_shift_sub (hDω_cd ρ.2.1 w) x w r).const_mul (bumpEta (x + t • w))
        have h3 := h1.fun_add h2
        convert h3 using 1
        dsimp only [P1r, Dω]; ring)
      (fun r t => by
        have h1 := (hasDerivAt_shift_add (hDω_cd bumpEta_contDiff w) x w t).mul_const (ρ.1 (x - r • w))
        have h2 := (hasDerivAt_shift_add bumpEta_contDiff x w t).mul_const (Dω ρ.1 w (x - r • w))
        have h3 := h1.fun_add h2
        convert h3 using 1)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (by
        change Continuous (fun p : ℝ × ℝ => Dω bumpEta w (x + p.2 • w) * ρ.1 (x - p.1 • w) +
          bumpEta (x + p.2 • w) * Dω ρ.1 w (x - p.1 • w))
        have h1 : Continuous (fun p : ℝ × ℝ => Dω bumpEta w (x + p.2 • w) * ρ.1 (x - p.1 • w)) :=
          ((hDω_cd bumpEta_contDiff w).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
            (ρ.2.1.continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))
        have h2 : Continuous (fun p : ℝ × ℝ => bumpEta (x + p.2 • w) * Dω ρ.1 w (x - p.1 • w)) :=
          (bumpEta_contDiff.continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
            ((hDω_cd ρ.2.1 w).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))
        exact h1.add h2)
      (by
        change Continuous (fun p : ℝ × ℝ => -(Dω bumpEta w (x + p.2 • w) * Dω ρ.1 w (x - p.1 • w) +
          bumpEta (x + p.2 • w) * Dω (Dω ρ.1 w) w (x - p.1 • w)))
        have h1 : Continuous (fun p : ℝ × ℝ => Dω bumpEta w (x + p.2 • w) * Dω ρ.1 w (x - p.1 • w)) :=
          ((hDω_cd bumpEta_contDiff w).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
            ((hDω_cd ρ.2.1 w).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))
        have h2 : Continuous (fun p : ℝ × ℝ => bumpEta (x + p.2 • w) * Dω (Dω ρ.1 w) w (x - p.1 • w)) :=
          (bumpEta_contDiff.continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
            ((hDω_cd (hDω_cd ρ.2.1 w) w).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))
        exact (h1.add h2).neg)
      (by
        change Continuous (fun p : ℝ × ℝ => Dω (Dω bumpEta w) w (x + p.2 • w) * ρ.1 (x - p.1 • w) +
          Dω bumpEta w (x + p.2 • w) * Dω ρ.1 w (x - p.1 • w))
        have h1 : Continuous (fun p : ℝ × ℝ => Dω (Dω bumpEta w) w (x + p.2 • w) * ρ.1 (x - p.1 • w)) :=
          ((hDω_cd (hDω_cd bumpEta_contDiff w) w).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
            (ρ.2.1.continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))
        have h2 : Continuous (fun p : ℝ × ℝ => Dω bumpEta w (x + p.2 • w) * Dω ρ.1 w (x - p.1 • w)) :=
          ((hDω_cd bumpEta_contDiff w).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
            ((hDω_cd ρ.2.1 w).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))
        exact h1.add h2)
      (fun r => by simp [P1, hη_t2, hDη_t2])
      (fun t => by simp [P1, hρ_r2, hDρ_r2])

    have hibp2 := ibp_rt_diff
      (K := fun r t => (t + r) ^ 2)
      (Kr := fun r t => 2 * (t + r))
      (Kt := fun r t => 2 * (t + r))
      (G := P0 w) (Gr := P0r) (Gt := P0t)
      (fun r t => by simpa [pow_one] using ((hasDerivAt_id r).const_add t).fun_pow 2)
      (fun r t => by simpa [pow_one] using ((hasDerivAt_id t).add_const r).fun_pow 2)
      (fun r t => by simpa [P0, P0r, mul_neg] using (hasDerivAt_shift_sub ρ.2.1 x w r).const_mul (bumpEta (x + t • w)))
      (fun r t => by simpa [P0, P0t] using (hasDerivAt_shift_add bumpEta_contDiff x w t).mul_const (ρ.1 (x - r • w)))
      (by fun_prop) (by fun_prop) (by fun_prop)
      ((bumpEta_contDiff.continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
        (ρ.2.1.continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const))))
      (((bumpEta_contDiff.continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
        ((hDω_cd ρ.2.1 w).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))).neg)
      (((hDω_cd bumpEta_contDiff w).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
        (ρ.2.1.continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const))))
      (fun r => by simp [P0, hη_t2])
      (fun t => by simp [P0, hρ_r2])

    have h1d := integral_Ioo_mul_deriv_eq
      (k := fun r => r ^ 3) (k' := fun r => 3 * r ^ 2)
      (g := fun r => bumpEta x * ρ.1 (x - r • w))
      (g' := fun r => -(bumpEta x * Dω ρ.1 w (x - r • w)))
      (fun r => by simpa using (hasDerivAt_id r).fun_pow 3)
      (fun r => by simpa [mul_neg] using (hasDerivAt_shift_sub ρ.2.1 x w r).const_mul (bumpEta x))
      (by fun_prop) (by fun_prop)
      (continuous_const.mul (ρ.2.1.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))))
      ((continuous_const.mul ((hDω_cd ρ.2.1 w).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const)))).neg)
      (by simp [hρ_r2])

    simp_rw [hP1_eq] at hibp1
    simp_rw [hP0_eq, sub_self, zero_mul, integral_zero, sub_zero] at hibp2
    have hK_diff : ∀ r t : ℝ, (2 * r * (t + r) - ((t + r) ^ 2 + 2 * r * (t + r))) * P1 w r t =
        -((t + r) ^ 2 * P1 w r t) := fun r t => by ring
    simp_rw [hK_diff, integral_neg, zero_mul, integral_zero, add_zero] at hibp1
    have hbd_split :
        ∫ r in Set.Ioo (0 : ℝ) 2, r * (0 + r) ^ 2 * P1 w r 0 =
          (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * Dω bumpEta w x * ρ.1 (x - r • w)) -
          (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * -(bumpEta x * Dω ρ.1 w (x - r • w))) := by
      have heq : (fun r : ℝ => r * (0 + r) ^ 2 * P1 w r 0) =
          fun r => r ^ 3 * Dω bumpEta w x * ρ.1 (x - r • w) -
            r ^ 3 * -(bumpEta x * Dω ρ.1 w (x - r • w)) := by
        funext r; simp only [P1, zero_smul, add_zero]; ring
      have ha : IntegrableOn (fun r => r ^ 3 * Dω bumpEta w x * ρ.1 (x - r • w)) (Set.Ioo 0 2) volume :=
        integrableOn_Ioo_of_continuous (((continuous_pow 3).mul continuous_const).mul
          (ρ.2.1.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))))
      have hb : IntegrableOn (fun r => r ^ 3 * -(bumpEta x * Dω ρ.1 w (x - r • w))) (Set.Ioo 0 2) volume :=
        integrableOn_Ioo_of_continuous ((continuous_pow 3).mul (continuous_const.mul
          ((hDω_cd ρ.2.1 w).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const)))).neg)
      rw [heq, integral_sub ha hb]
    have h1d' : ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * -(bumpEta x * Dω ρ.1 w (x - r • w)) =
        -3 * ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * bumpEta x * ρ.1 (x - r • w) := by
      rw [h1d]
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_mul, neg_zero, zero_sub]
      have heq : (fun r : ℝ => 3 * r ^ 2 * (bumpEta x * ρ.1 (x - r • w))) =
          fun r => 3 * (r ^ 2 * bumpEta x * ρ.1 (x - r • w)) := funext fun r => by ring
      rw [heq, integral_const_mul]; ring
    have hP0_r0 : ∫ r in Set.Ioo (0 : ℝ) 2, (0 + r) ^ 2 * P0 w r 0 =
        ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * bumpEta x * ρ.1 (x - r • w) :=
      integral_congr_ae (Eventually.of_forall fun r => by simp [P0]; ring)
    have hP0_t0 : ∫ t in Set.Ioo (0 : ℝ) 2, (t + 0) ^ 2 * P0 w 0 t =
        ∫ t in Set.Ioo (0 : ℝ) 2, t ^ 2 * bumpEta (x + t • w) * ρ.1 x :=
      integral_congr_ae (Eventually.of_forall fun t => by simp [P0]; ring)
    rw [hibp1, hibp2, hbd_split, h1d', hP0_r0, hP0_t0]
    ring

  rw [hdd_eq]
  simp_rw [hinner_rt]

  have hsph_eval : ∀ (g : Vec 3 → ℝ), ContDiff ℝ ∞ g → (∀ z, z ∉ closedBallE 2 → g z = 0) →
      (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
        Real.sin θ * ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * g (r • sphDir θ φ)) =
      ∫ z : Vec 3, g z := fun g hg hsupp => by
    have hint_g : Integrable g volume :=
      hg.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact 2) fun z hz => by
          by_contra hn; exact hz (hsupp z hn))
    rw [integral_eq_spherical_ball (R := 2) (by norm_num) hint_g hsupp]
    have hcont3 : Continuous (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 * Real.sin q.2.1) * g (q.1 • sphDir q.2.1 q.2.2)) := by
      have hω : Continuous (fun q : ℝ × ℝ × ℝ => sphDir q.2.1 q.2.2) :=
        sphDir_contDiff.continuous.comp continuous_snd
      exact ((continuous_fst.pow 2).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
        (hg.continuous.comp (continuous_fst.smul hω))

    have hswap1 :
        ∫ r in Set.Ioo (0 : ℝ) 2, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) • g (r • sphDir θ φ) =
        ∫ θ in Set.Ioo (0 : ℝ) π, ∫ r in Set.Ioo (0 : ℝ) 2, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          (r ^ 2 * Real.sin θ) * g (r • sphDir θ φ) := by
      have hcont_in : Continuous (fun p : ℝ × ℝ =>
          ∫ φ in Set.Ioo (0 : ℝ) (2 * π), (p.1 ^ 2 * Real.sin p.2) * g (p.1 • sphDir p.2 φ)) :=
        continuous_parametric_integral_Ioo
          (f := fun (p : ℝ × ℝ) (φ : ℝ) => (p.1 ^ 2 * Real.sin p.2) * g (p.1 • sphDir p.2 φ))
          (hcont3.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hint_rθ : Integrable (Function.uncurry fun r θ =>
          ∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) * g (r • sphDir θ φ))
          ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) π))) :=
        integrableOn_Ioo_prod_of_continuous hcont_in
      simpa [smul_eq_mul] using MeasureTheory.integral_integral_swap hint_rθ
    rw [hswap1]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hint_rφ : Integrable (Function.uncurry fun r φ => (r ^ 2 * Real.sin θ) * g (r • sphDir θ φ))
        ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) :=
      integrableOn_Ioo_prod_of_continuous (hcont3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    rw [MeasureTheory.integral_integral_swap hint_rφ]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r => by ring)

  let T1 (θ φ : ℝ) : ℝ := Real.sin θ * ∫ t in Set.Ioo (0 : ℝ) 2, t ^ 2 * bumpEta (x + t • sphDir θ φ) * ρ.1 x
  let T2 (θ φ : ℝ) : ℝ := Real.sin θ * (4 * ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * bumpEta x * ρ.1 (x - r • sphDir θ φ))
  let T3 (θ φ : ℝ) : ℝ := Real.sin θ * ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * Dω bumpEta (sphDir θ φ) x * ρ.1 (x - r • sphDir θ φ)
  have hT1_c : Continuous (Function.uncurry T1) := by
    have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 ^ 2 * bumpEta (x + p.2 • sphDir p.1.1 p.1.2) * ρ.1 x) :=
      ((continuous_snd.pow 2).mul (bumpEta_contDiff.continuous.comp
        (continuous_const.add (continuous_snd.smul (sphDir_contDiff.continuous.comp continuous_fst))))).mul continuous_const
    exact (Real.continuous_sin.comp continuous_fst).mul
      (continuous_parametric_integral_Ioo (f := fun (q : ℝ × ℝ) (t : ℝ) => t ^ 2 * bumpEta (x + t • sphDir q.1 q.2) * ρ.1 x) h1)
  have hT2_c : Continuous (Function.uncurry T2) := by
    have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 ^ 2 * bumpEta x * ρ.1 (x - p.2 • sphDir p.1.1 p.1.2)) :=
      ((continuous_snd.pow 2).mul continuous_const).mul (ρ.2.1.continuous.comp
        (continuous_const.sub (continuous_snd.smul (sphDir_contDiff.continuous.comp continuous_fst))))
    exact (Real.continuous_sin.comp continuous_fst).mul (continuous_const.mul
      (continuous_parametric_integral_Ioo (f := fun (q : ℝ × ℝ) (r : ℝ) => r ^ 2 * bumpEta x * ρ.1 (x - r • sphDir q.1 q.2)) h1))
  have hT3_c : Continuous (Function.uncurry T3) := by
    have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 ^ 3 * Dω bumpEta (sphDir p.1.1 p.1.2) x * ρ.1 (x - p.2 • sphDir p.1.1 p.1.2)) :=
      ((continuous_snd.pow 3).mul (continuous_finsetSum Finset.univ fun k _ =>
        ((continuous_apply k).comp (sphDir_contDiff.continuous.comp continuous_fst)).mul continuous_const)).mul
        (ρ.2.1.continuous.comp (continuous_const.sub (continuous_snd.smul (sphDir_contDiff.continuous.comp continuous_fst))))
    exact (Real.continuous_sin.comp continuous_fst).mul
      (continuous_parametric_integral_Ioo (f := fun (q : ℝ × ℝ) (r : ℝ) => r ^ 3 * Dω bumpEta (sphDir q.1 q.2) x * ρ.1 (x - r • sphDir q.1 q.2)) h1)
  have hint_φ : ∀ {T : ℝ → ℝ → ℝ}, Continuous (Function.uncurry T) →
      ∀ θ, IntegrableOn (fun φ => T θ φ) (Set.Ioo (0 : ℝ) (2 * π)) volume := fun hT θ =>
    integrableOn_Ioo_of_continuous (hT.comp (continuous_const.prodMk continuous_id))
  have hint_θ : ∀ {T : ℝ → ℝ → ℝ}, Continuous (Function.uncurry T) →
      IntegrableOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T θ φ) (Set.Ioo (0 : ℝ) π) volume := fun hT =>
    integrableOn_Ioo_of_continuous (continuous_parametric_integral_Ioo hT)
  have hsplit_ang :
      (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          Real.sin θ * ((∫ t in Set.Ioo (0 : ℝ) 2, t ^ 2 * bumpEta (x + t • sphDir θ φ) * ρ.1 x) -
            4 * (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * bumpEta x * ρ.1 (x - r • sphDir θ φ)) -
            (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * Dω bumpEta (sphDir θ φ) x * ρ.1 (x - r • sphDir θ φ)))) =
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T1 θ φ) -
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T2 θ φ) -
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T3 θ φ) := by
    have h1 : ∀ θ,
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          Real.sin θ * ((∫ t in Set.Ioo (0 : ℝ) 2, t ^ 2 * bumpEta (x + t • sphDir θ φ) * ρ.1 x) -
            4 * (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * bumpEta x * ρ.1 (x - r • sphDir θ φ)) -
            (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * Dω bumpEta (sphDir θ φ) x * ρ.1 (x - r • sphDir θ φ)))) =
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π), T1 θ φ) - (∫ φ in Set.Ioo (0 : ℝ) (2 * π), T2 θ φ) -
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π), T3 θ φ) := fun θ => by
      have heq : (fun φ => Real.sin θ * ((∫ t in Set.Ioo (0 : ℝ) 2, t ^ 2 * bumpEta (x + t • sphDir θ φ) * ρ.1 x) -
            4 * (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * bumpEta x * ρ.1 (x - r • sphDir θ φ)) -
            (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * Dω bumpEta (sphDir θ φ) x * ρ.1 (x - r • sphDir θ φ)))) =
          fun φ => T1 θ φ - T2 θ φ - T3 θ φ := funext fun φ => by dsimp only [T1, T2, T3]; ring
      have h12 : IntegrableOn (fun φ => T1 θ φ - T2 θ φ) (Set.Ioo (0 : ℝ) (2 * π)) volume :=
        (hint_φ hT1_c θ).sub (hint_φ hT2_c θ)
      rw [heq, integral_sub h12 (hint_φ hT3_c θ),
          integral_sub (hint_φ hT1_c θ) (hint_φ hT2_c θ)]
    simp_rw [h1]
    have h12_θ : IntegrableOn (fun θ => (∫ φ in Set.Ioo (0 : ℝ) (2 * π), T1 θ φ) -
        (∫ φ in Set.Ioo (0 : ℝ) (2 * π), T2 θ φ)) (Set.Ioo (0 : ℝ) π) volume :=
      (hint_θ hT1_c).sub (hint_θ hT2_c)
    rw [integral_sub h12_θ (hint_θ hT3_c),
        integral_sub (hint_θ hT1_c) (hint_θ hT2_c)]
  rw [hsplit_ang]

  have hval1 : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T1 θ φ) = ρ.1 x := by
    have heq : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T1 θ φ) =
        ∫ z : Vec 3, bumpEta (x + z) * ρ.1 x := by
      rw [← hsph_eval (fun z => bumpEta (x + z) * ρ.1 x)
        ((bumpEta_contDiff.comp (contDiff_const.add contDiff_id)).mul contDiff_const)
        (fun z hz => by
          have hgt : 2 < euclNorm z := lt_of_not_ge hz
          have hη0 : bumpEta (x + z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
            have hle : euclNorm (x + z) ≤ 1 / 2 := bumpEta_tsupport_subset hm
            have htri : euclNorm z ≤ euclNorm x + euclNorm (x + z) := by
              have h2 : toE3 z = toE3 (x + z) - toE3 x := by ext i; simp
              have h3 := norm_sub_le (toE3 (x + z)) (toE3 x)
              rw [← h2, norm_toE3, norm_toE3, norm_toE3] at h3; linarith
            linarith
          simp [hη0])]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ =>
        setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      dsimp only [T1]; congr 1
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [heq, integral_mul_const, integral_add_left_eq_self bumpEta x, bumpEta_integral, one_mul]

  have hval2 : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T2 θ φ) =
      (∫ y : Vec 3, ρ.1 y) * (4 * bumpEta x) := by
    have heq : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T2 θ φ) =
        ∫ z : Vec 3, 4 * bumpEta x * ρ.1 (x - z) := by
      rw [← hsph_eval (fun z => 4 * bumpEta x * ρ.1 (x - z))
        (contDiff_const.mul (ρ.2.1.comp (contDiff_const.sub contDiff_id)))
        (fun z hz => by
          have hgt : 2 < euclNorm z := lt_of_not_ge hz
          have hρ0 : ρ.1 (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
            have hlt : euclNorm (x - z) < 1 := (mem_unitBall_iff_euclNorm _).mp (ρ.2.2.2 hm)
            have htri : euclNorm z ≤ euclNorm x + euclNorm (x - z) := by
              have h2 : toE3 z = toE3 x - toE3 (x - z) := by ext i; simp
              have h3 := norm_sub_le (toE3 x) (toE3 (x - z))
              rw [← h2, norm_toE3, norm_toE3, norm_toE3] at h3; linarith
            linarith
          simp [hρ0])]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ =>
        setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      dsimp only [T2]
      rw [← integral_const_mul (4 : ℝ)]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun r => by ring)
    rw [heq, integral_const_mul, integral_sub_left_eq_self ρ.1 volume x]; ring

  have hval3 : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T3 θ φ) =
      (∫ y : Vec 3, ρ.1 y) * (∑ k : Fin 3, x k * pderiv k bumpEta x) -
      ∑ k : Fin 3, (∫ y : Vec 3, y k * ρ.1 y) * pderiv k bumpEta x := by
    have heq : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T3 θ φ) =
        ∫ z : Vec 3, (∑ k : Fin 3, z k * pderiv k bumpEta x) * ρ.1 (x - z) := by
      rw [← hsph_eval (fun z => (∑ k : Fin 3, z k * pderiv k bumpEta x) * ρ.1 (x - z))
        ((ContDiff.sum fun k _ => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).mul contDiff_const).mul
          (ρ.2.1.comp (contDiff_const.sub contDiff_id)))
        (fun z hz => by
          have hgt : 2 < euclNorm z := lt_of_not_ge hz
          have hρ0 : ρ.1 (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
            have hlt : euclNorm (x - z) < 1 := (mem_unitBall_iff_euclNorm _).mp (ρ.2.2.2 hm)
            have htri : euclNorm z ≤ euclNorm x + euclNorm (x - z) := by
              have h2 : toE3 z = toE3 x - toE3 (x - z) := by ext i; simp
              have h3 := norm_sub_le (toE3 x) (toE3 (x - z))
              rw [← h2, norm_toE3, norm_toE3, norm_toE3] at h3; linarith
            linarith
          simp [hρ0])]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ =>
        setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      dsimp only [T3, Dω]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    have hch : ∫ z : Vec 3, (∑ k : Fin 3, z k * pderiv k bumpEta x) * ρ.1 (x - z) =
        ∫ y : Vec 3, ∑ k : Fin 3, ((x k * pderiv k bumpEta x) * ρ.1 y - pderiv k bumpEta x * (y k * ρ.1 y)) := by
      have h1 := integral_sub_left_eq_self (fun y : Vec 3 => (∑ k : Fin 3, (x k - y k) * pderiv k bumpEta x) * ρ.1 y) volume x
      have h2 : (fun z : Vec 3 => (∑ k : Fin 3, (x k - (x - z) k) * pderiv k bumpEta x) * ρ.1 (x - z)) =
          fun z => (∑ k : Fin 3, z k * pderiv k bumpEta x) * ρ.1 (x - z) := by
        funext z; congr 1; exact Finset.sum_congr rfl fun k _ => by simp
      rw [h2] at h1
      rw [h1]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hch]
    have hint_ρ : Integrable ρ.1 volume := ρ.2.1.continuous.integrable_of_hasCompactSupport ρ.2.2.1
    have hint_yρ : ∀ k : Fin 3, Integrable (fun y : Vec 3 => y k * ρ.1 y) volume := fun k =>
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).mul ρ.2.1).continuous.integrable_of_hasCompactSupport
        ρ.2.2.1.mul_left
    have hint_k : ∀ k : Fin 3,
        Integrable (fun y : Vec 3 => (x k * pderiv k bumpEta x) * ρ.1 y - pderiv k bumpEta x * (y k * ρ.1 y)) volume :=
      fun k => (hint_ρ.const_mul _).sub ((hint_yρ k).const_mul _)
    rw [integral_finsetSum Finset.univ fun k _ => hint_k k]
    have hterm : ∀ k : Fin 3,
        ∫ y : Vec 3, ((x k * pderiv k bumpEta x) * ρ.1 y - pderiv k bumpEta x * (y k * ρ.1 y)) =
          (∫ y : Vec 3, ρ.1 y) * (x k * pderiv k bumpEta x) - (∫ y : Vec 3, y k * ρ.1 y) * pderiv k bumpEta x := fun k => by
      rw [integral_sub (hint_ρ.const_mul _) ((hint_yρ k).const_mul _), integral_const_mul, integral_const_mul]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hval1, hval2, hval3, projHSmooth_eq_explicit]
  ring

def bogMWIntegrand (J : Vec 3 → Vec 3) (i k : Fin 3) (x : Vec 3) (q : Vec 4) : ℝ :=
  let r := q 0; let θ := q 1; let φ := q 2; let t := q 3
  let w := sphDir θ φ
  Real.sin θ * w i * w k * (t + r) ^ 3 * ∑ j : Fin 3, pderiv j bumpEta (x + t • w) * J (x - r • w) j

lemma bogMWIntegrand_contDiff {J : Vec 3 → Vec 3} (hJ : ContDiff ℝ ∞ J) (i k : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry (bogMWIntegrand J i k)) := by
  have hr : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).comp contDiff_snd
  have hθ : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).comp contDiff_snd
  have hφ : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 2) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => p.2 3) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).comp contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => Real.sin (p.2 1)) :=
    Real.contDiff_sin.comp hθ
  have hω : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => sphDir (p.2 1) (p.2 2)) :=
    sphDir_contDiff.comp (hθ.prodMk hφ)
  have hωi : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => sphDir (p.2 1) (p.2 2) i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hω
  have hωk : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => sphDir (p.2 1) (p.2 2) k) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).comp hω
  have hcb : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 => (p.2 3 + p.2 0) ^ 3) :=
    (ht.add hr).pow 3
  have hsum : ContDiff ℝ ∞ (fun p : Vec 3 × Vec 4 =>
      ∑ j : Fin 3, pderiv j bumpEta (p.1 + p.2 3 • sphDir (p.2 1) (p.2 2)) *
        J (p.1 - p.2 0 • sphDir (p.2 1) (p.2 2)) j) :=
    ContDiff.sum fun j _ =>
      ((pderiv_contDiff j bumpEta_contDiff).comp (contDiff_fst.add (ht.smul hω))).mul
        ((contDiff_pi.mp hJ j).comp (contDiff_fst.sub (hr.smul hω)))
  exact contDiff_mul5 hsin hωi hωk hcb hsum

def bogMWVal (J : Vec 3 → Vec 3) (x : Vec 3) : Sym2Tensor :=
  ⟨fun i k => ∫ q in bogBox, bogMWIntegrand J i k x q,
   fun i k => integral_congr_ae (Eventually.of_forall fun q => by
     dsimp only [bogMWIntegrand]; ring)⟩

def bogMVal (J : Vec 3 → Vec 3) (x : Vec 3) : Sym2Tensor :=
  ⟨fun i k => -(bogMWVal J x).val i k +
      (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * J y k + y k * J y i)) * bumpEta x,
   fun i k => by
     dsimp only
     have hsym := (bogMWVal J x).symm i k
     have hint : ∫ y : Vec 3, (y i * J y k + y k * J y i) = ∫ y : Vec 3, (y k * J y i + y i * J y k) :=
       integral_congr_ae (Eventually.of_forall fun y => add_comm _ _)
     rw [hsym, hint]⟩

lemma bogMWVal_contDiff {J : Vec 3 → Vec 3} (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (bogMWVal J) := by
  have hent : ∀ i k : Fin 3, ContDiff ℝ ∞ (fun x => (bogMWVal J x).val i k) := fun i k =>
    ContDiff.parametric_integral bogBoxCompact_isCompact bogBox_subset_compact bogBox_volume_ne_top
      (bogMWIntegrand_contDiff hJ i k)
  have heq : bogMWVal J = Sym2Tensor.toE6.symm ∘ fun x =>
      WithLp.toLp 2 ![(bogMWVal J x).val 0 0, (bogMWVal J x).val 1 1, (bogMWVal J x).val 2 2,
        Real.sqrt 2 * (bogMWVal J x).val 0 1, Real.sqrt 2 * (bogMWVal J x).val 0 2,
        Real.sqrt 2 * (bogMWVal J x).val 1 2] := by
    funext x
    apply Sym2Tensor.toE6.injective
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [heq]
  refine Sym2Tensor.toE6.symm.toContinuousLinearEquiv.contDiff.comp ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ℝ)).symm.contDiff.comp ?_
  refine contDiff_pi.mpr fun a => ?_
  fin_cases a
  · exact hent 0 0
  · exact hent 1 1
  · exact hent 2 2
  · exact contDiff_const.mul (hent 0 1)
  · exact contDiff_const.mul (hent 0 2)
  · exact contDiff_const.mul (hent 1 2)

lemma bogMVal_contDiff {J : Vec 3 → Vec 3} (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (bogMVal J) := by
  have h1 := bogMWVal_contDiff hJ
  have hent : ∀ i k : Fin 3, ContDiff ℝ ∞ (fun x => (bogMVal J x).val i k) := fun i k =>
    ((Sym2Tensor.entryCLM i k).contDiff.comp h1).neg.add (contDiff_const.mul bumpEta_contDiff)
  have heq : bogMVal J = Sym2Tensor.toE6.symm ∘ fun x =>
      WithLp.toLp 2 ![(bogMVal J x).val 0 0, (bogMVal J x).val 1 1, (bogMVal J x).val 2 2,
        Real.sqrt 2 * (bogMVal J x).val 0 1, Real.sqrt 2 * (bogMVal J x).val 0 2,
        Real.sqrt 2 * (bogMVal J x).val 1 2] := by
    funext x
    apply Sym2Tensor.toE6.injective
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [heq]
  refine Sym2Tensor.toE6.symm.toContinuousLinearEquiv.contDiff.comp ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ℝ)).symm.contDiff.comp ?_
  refine contDiff_pi.mpr fun a => ?_
  fin_cases a
  · exact hent 0 0
  · exact hent 1 1
  · exact hent 2 2
  · exact contDiff_const.mul (hent 0 1)
  · exact contDiff_const.mul (hent 0 2)
  · exact contDiff_const.mul (hent 1 2)

lemma bogMWVal_eq_zero_outside {J : Vec 3 → Vec 3} {R₀ : ℝ}
    (hR₀_half : (1 / 2 : ℝ) ≤ R₀) (hR₀_sub : tsupport J ⊆ closedBallE R₀)
    {x : Vec 3} (hx : x ∉ closedBallE R₀) : bogMWVal J x = 0 := by
  ext i k
  change ∫ q in bogBox, bogMWIntegrand J i k x q = 0
  have hzero : ∀ q ∈ bogBox, bogMWIntegrand J i k x q = 0 := fun q hq => by
    have hdisj := not_mem_closedBallE_both (w := sphDir (q 1) (q 2)) hx
      (hq 0 trivial).1.le (hq 3 trivial).1.le
    unfold bogMWIntegrand
    rcases hdisj with h1 | h2
    · have hd0 : ∀ j : Fin 3, pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) = 0 := fun j =>
        image_eq_zero_of_notMem_tsupport fun hm =>
          h1 (closedBallE_mono hR₀_half (pderiv_bumpEta_tsupport_subset j hm))
      simp [hd0]
    · have hJ0 : J (x - q 0 • sphDir (q 1) (q 2)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => h2 (hR₀_sub hm)
      simp [hJ0]
  rw [setIntegral_congr_fun bogBox_measurableSet hzero, integral_zero]

lemma bogMVal_tsupport_subset {J : Vec 3 → Vec 3}
    (hcs : HasCompactSupport J) (hsub : tsupport J ⊆ unitBall) :
    tsupport (bogMVal J) ⊆ unitBall := by
  obtain ⟨R₀, hR₀_half, hR₀_lt, hR₀_sub⟩ := exists_support_radius_lt_one hcs hsub
  have hsupp : Function.support (bogMVal J) ⊆ closedBallE R₀ := fun x hx => by
    by_contra hnot
    apply Function.mem_support.mp hx
    have hW0 := bogMWVal_eq_zero_outside hR₀_half hR₀_sub hnot
    have hη0 : bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hnot (closedBallE_mono hR₀_half (bumpEta_tsupport_subset hm))
    ext i k
    change -(bogMWVal J x).val i k +
        (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * J y k + y k * J y i)) * bumpEta x = 0
    rw [hW0, hη0]; simp
  exact (closure_minimal hsupp (closedBallE_isCompact R₀).isClosed).trans
    (closedBallE_subset_unitBall hR₀_lt)

lemma bogMVal_hasCompactSupport {J : Vec 3 → Vec 3}
    (hcs : HasCompactSupport J) (hsub : tsupport J ⊆ unitBall) :
    HasCompactSupport (bogMVal J) := by
  obtain ⟨R₀, hR₀_half, _, hR₀_sub⟩ := exists_support_radius_lt_one hcs hsub
  refine HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact R₀) fun x hx => ?_
  by_contra hnot
  apply Function.mem_support.mp hx
  have hW0 := bogMWVal_eq_zero_outside hR₀_half hR₀_sub hnot
  have hη0 : bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
    hnot (closedBallE_mono hR₀_half (bumpEta_tsupport_subset hm))
  ext i k
  change -(bogMWVal J x).val i k +
      (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * J y k + y k * J y i)) * bumpEta x = 0
  rw [hW0, hη0]; simp

def bogM : CcInfB EuclVec →ₗ[ℝ] CcInfB Sym2Tensor where
  toFun J :=
    let Jv : Vec 3 → Vec 3 := fun x => ofE3 (J.1 x)
    have hJv_cd : ContDiff ℝ ∞ Jv := ofE3.contDiff.comp J.2.1
    have hJv_cs : HasCompactSupport Jv := J.2.2.1.comp_left ofE3.map_zero
    have hJv_sub : tsupport Jv ⊆ unitBall :=
      (closure_minimal (fun x hx => subset_closure fun h0 => (Function.mem_support.mp hx) (by simp [Jv, h0])) isClosed_closure).trans J.2.2.2
    ⟨bogMVal Jv, bogMVal_contDiff hJv_cd,
      bogMVal_hasCompactSupport hJv_cs hJv_sub, bogMVal_tsupport_subset hJv_cs hJv_sub⟩
  map_add' J₁ J₂ := by
    apply Subtype.ext; funext x; ext i k
    have hof : ∀ y, ofE3 ((J₁ + J₂ : CcInfB EuclVec).1 y) = ofE3 (J₁.1 y) + ofE3 (J₂.1 y) :=
      fun y => map_add ofE3 _ _
    change -(∫ q in bogBox, bogMWIntegrand (fun y => ofE3 ((J₁ + J₂ : CcInfB EuclVec).1 y)) i k x q) +
        (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * ofE3 ((J₁ + J₂ : CcInfB EuclVec).1 y) k +
          y k * ofE3 ((J₁ + J₂ : CcInfB EuclVec).1 y) i)) * bumpEta x =
      (-(∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J₁.1 y)) i k x q) +
        (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * ofE3 (J₁.1 y) k + y k * ofE3 (J₁.1 y) i)) * bumpEta x) +
      (-(∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J₂.1 y)) i k x q) +
        (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * ofE3 (J₂.1 y) k + y k * ofE3 (J₂.1 y) i)) * bumpEta x)
    simp_rw [hof]
    have hcd1 : ContDiff ℝ ∞ (fun y => ofE3 (J₁.1 y)) := ofE3.contDiff.comp J₁.2.1
    have hcd2 : ContDiff ℝ ∞ (fun y => ofE3 (J₂.1 y)) := ofE3.contDiff.comp J₂.2.1
    have hW_add : (∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J₁.1 y) + ofE3 (J₂.1 y)) i k x q) =
        (∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J₁.1 y)) i k x q) +
        (∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J₂.1 y)) i k x q) := by
      have heq : (fun q => bogMWIntegrand (fun y => ofE3 (J₁.1 y) + ofE3 (J₂.1 y)) i k x q) =
          fun q => bogMWIntegrand (fun y => ofE3 (J₁.1 y)) i k x q +
            bogMWIntegrand (fun y => ofE3 (J₂.1 y)) i k x q := by
        funext q; simp only [bogMWIntegrand, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hint1 : IntegrableOn (fun q => bogMWIntegrand (fun y => ofE3 (J₁.1 y)) i k x q) bogBox volume :=
        integrableOn_bogBox_of_uncurry_contDiff (bogMWIntegrand_contDiff hcd1 i k) x
      have hint2 : IntegrableOn (fun q => bogMWIntegrand (fun y => ofE3 (J₂.1 y)) i k x q) bogBox volume :=
        integrableOn_bogBox_of_uncurry_contDiff (bogMWIntegrand_contDiff hcd2 i k) x
      rw [heq, integral_add hint1 hint2]
    have hM_add : ∫ y : Vec 3, (y i * (ofE3 (J₁.1 y) + ofE3 (J₂.1 y)) k +
          y k * (ofE3 (J₁.1 y) + ofE3 (J₂.1 y)) i) =
        (∫ y : Vec 3, (y i * ofE3 (J₁.1 y) k + y k * ofE3 (J₁.1 y) i)) +
        (∫ y : Vec 3, (y i * ofE3 (J₂.1 y) k + y k * ofE3 (J₂.1 y) i)) := by
      have heq : (fun y : Vec 3 => y i * (ofE3 (J₁.1 y) + ofE3 (J₂.1 y)) k +
            y k * (ofE3 (J₁.1 y) + ofE3 (J₂.1 y)) i) =
          fun y => (y i * ofE3 (J₁.1 y) k + y k * ofE3 (J₁.1 y) i) +
            (y i * ofE3 (J₂.1 y) k + y k * ofE3 (J₂.1 y) i) := funext fun y => by
        simp only [Pi.add_apply]; ring
      have hint : ∀ (J : CcInfB EuclVec), Integrable (fun y : Vec 3 => y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i) volume :=
        fun J => by
          have hJ_cd : ContDiff ℝ ∞ (fun y => ofE3 (J.1 y)) := ofE3.contDiff.comp J.2.1
          have hJ_cs : HasCompactSupport (fun y => ofE3 (J.1 y)) := J.2.2.1.comp_left ofE3.map_zero
          exact (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul (contDiff_pi.mp hJ_cd k)).continuous.integrable_of_hasCompactSupport
              ((hJ_cs.comp_left (g := fun v : Vec 3 => v k) rfl).mul_left)).add
            (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).mul (contDiff_pi.mp hJ_cd i)).continuous.integrable_of_hasCompactSupport
              ((hJ_cs.comp_left (g := fun v : Vec 3 => v i) rfl).mul_left))
      rw [heq, integral_add (hint J₁) (hint J₂)]
    rw [hW_add, hM_add]
    ring
  map_smul' c J := by
    apply Subtype.ext; funext x; ext i k
    have hof : ∀ y, ofE3 ((c • J : CcInfB EuclVec).1 y) = c • ofE3 (J.1 y) :=
      fun y => map_smul ofE3 c (J.1 y)
    change -(∫ q in bogBox, bogMWIntegrand (fun y => ofE3 ((c • J : CcInfB EuclVec).1 y)) i k x q) +
        (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * ofE3 ((c • J : CcInfB EuclVec).1 y) k +
          y k * ofE3 ((c • J : CcInfB EuclVec).1 y) i)) * bumpEta x =
      c * (-(∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J.1 y)) i k x q) +
        (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i)) * bumpEta x)
    simp_rw [hof]
    have hW_sm : (∫ q in bogBox, bogMWIntegrand (fun y => c • ofE3 (J.1 y)) i k x q) =
        c * ∫ q in bogBox, bogMWIntegrand (fun y => ofE3 (J.1 y)) i k x q := by
      have heq : (fun q => bogMWIntegrand (fun y => c • ofE3 (J.1 y)) i k x q) =
          fun q => c * bogMWIntegrand (fun y => ofE3 (J.1 y)) i k x q := by
        funext q
        dsimp only [bogMWIntegrand]
        have hsum : ∑ j : Fin 3, pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
              (c • ofE3 (J.1 (x - q 0 • sphDir (q 1) (q 2)))) j =
            c * ∑ j : Fin 3, pderiv j bumpEta (x + q 3 • sphDir (q 1) (q 2)) *
              ofE3 (J.1 (x - q 0 • sphDir (q 1) (q 2))) j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsum]; ring
      rw [heq, integral_const_mul]
    have hM_sm : ∫ y : Vec 3, (y i * (c • ofE3 (J.1 y)) k + y k * (c • ofE3 (J.1 y)) i) =
        c * ∫ y : Vec 3, (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i) := by
      have heq : (fun y : Vec 3 => y i * (c • ofE3 (J.1 y)) k + y k * (c • ofE3 (J.1 y)) i) =
          fun y => c * (y i * ofE3 (J.1 y) k + y k * ofE3 (J.1 y) i) := by
        funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, integral_const_mul]
    rw [hW_sm, hM_sm]
    ring

theorem symDiv_bogM (J : CcInfB EuclVec) (x : Vec 3) (i : Fin 3) :
    symDiv (bogM J).1 x i = ofE3 (J.1 x) i - projMSmooth (fun y => ofE3 (J.1 y)) x i := by
  let Jv : Vec 3 → Vec 3 := fun y => ofE3 (J.1 y)
  have hJv_cd : ContDiff ℝ ∞ Jv := ofE3.contDiff.comp J.2.1
  have hJv_cs : HasCompactSupport Jv := J.2.2.1.comp_left ofE3.map_zero
  have hJv_sub : tsupport Jv ⊆ unitBall :=
    (closure_minimal (fun y hy => subset_closure fun h0 => (Function.mem_support.mp hy) (by simp [Jv, h0])) isClosed_closure).trans J.2.2.2
  by_cases hxB : x ∈ unitBall
  swap
  · have hnear : (bogM J).1 =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (bogM J).1).isOpen_compl.mem_nhds
        fun hm => hxB ((bogM J).2.2.2 hm)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd_zero : symDiv (bogM J).1 x i = 0 := by
      unfold symDiv
      refine Finset.sum_eq_zero fun k _ => ?_
      have hev : (fun y => ((bogM J).1 y).val i k) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        hnear.mono fun y hy => by simp [hy]
      rw [pderiv_congr k hev, pderiv_const]
    have hJ0 : Jv x i = 0 := by
      have : Jv x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxB (hJv_sub hm)
      simp [this]
    have hPi0 : projMSmooth Jv x i = 0 := by
      unfold projMSmooth
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun β _ => ?_
      have hw0 : dualBumpM β x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hxB (dualBumpM_tsupport_subset_unitBall β hm)
      simp [hw0]
    change symDiv (bogM J).1 x i = Jv x i - projMSmooth Jv x i
    rw [hd_zero, hJ0, hPi0, sub_zero]

  have hx_lt : euclNorm x < 1 := (mem_unitBall_iff_euclNorm x).mp hxB
  have hF_cd : ∀ a b, ContDiff ℝ ∞ (Function.uncurry (bogMWIntegrand Jv a b)) :=
    fun a b => bogMWIntegrand_contDiff hJv_cd a b
  have hpd_W : ∀ k : Fin 3,
      pderiv k (fun y => (bogMWVal Jv y).val i k) x =
        ∫ q in bogBox, pderiv k (fun y => bogMWIntegrand Jv i k y q) x := fun k =>
    pderiv_parametric_integral bogBoxCompact_isCompact bogBox_subset_compact
      bogBox_volume_lt_top (hF_cd i k) k x
  let Dω (g : Vec 3 → ℝ) (w : Vec 3) (y : Vec 3) : ℝ := ∑ m : Fin 3, w m * pderiv m g y
  let Q0 (j : Fin 3) (w : Vec 3) (r t : ℝ) : ℝ := pderiv j bumpEta (x + t • w) * Jv (x - r • w) j
  let Q1 (j : Fin 3) (w : Vec 3) (r t : ℝ) : ℝ :=
    Dω (pderiv j bumpEta) w (x + t • w) * Jv (x - r • w) j +
      pderiv j bumpEta (x + t • w) * Dω (fun y => Jv y j) w (x - r • w)
  have hDω_cd : ∀ {g : Vec 3 → ℝ}, ContDiff ℝ ∞ g → ∀ w : Vec 3, ContDiff ℝ ∞ (Dω g w) :=
    fun hg w => ContDiff.sum fun m _ => contDiff_const.mul (pderiv_contDiff m hg)
  have hsum_int : ∀ q : Vec 4,
      (∑ k : Fin 3, pderiv k (fun y => bogMWIntegrand Jv i k y q) x) =
        Real.sin (q 1) * sphDir (q 1) (q 2) i * (q 3 + q 0) ^ 3 *
          ∑ j : Fin 3, Q1 j (sphDir (q 1) (q 2)) (q 0) (q 3) := fun q => by
    set r := q 0; set θ := q 1; set φ := q 2; set t := q 3; set w := sphDir θ φ
    have hpd_k : ∀ k : Fin 3,
        pderiv k (fun y => bogMWIntegrand Jv i k y q) x =
          Real.sin θ * w i * (t + r) ^ 3 *
            ∑ j : Fin 3, w k * pderiv k (fun y => pderiv j bumpEta (y + t • w) * Jv (y - r • w) j) x := fun k => by
      have hcd_j : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y => pderiv j bumpEta (y + t • w) * Jv (y - r • w) j) := fun j =>
        ((pderiv_contDiff j bumpEta_contDiff).comp (contDiff_id.add contDiff_const)).mul
          ((contDiff_pi.mp hJv_cd j).comp (contDiff_id.sub contDiff_const))
      have heq : (fun y => bogMWIntegrand Jv i k y q) =
          fun y => (Real.sin θ * w i * w k * (t + r) ^ 3) *
            ∑ j : Fin 3, pderiv j bumpEta (y + t • w) * Jv (y - r • w) j := by
        funext y; rfl
      rw [heq, pderiv_const_mul k _ ((ContDiff.sum fun j _ => hcd_j j).differentiable (by simp) x),
          pderiv_sum Finset.univ k fun j _ => (hcd_j j).differentiable (by simp) x]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpd_k]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact dirDeriv_prod_shift (pderiv_contDiff j bumpEta_contDiff) (contDiff_pi.mp hJv_cd j) x w r t

  have hW_div : symDiv (bogMWVal Jv) x i =
      -Jv x i - (∑ j : Fin 3, x i * pderiv j bumpEta x * ∫ y : Vec 3, Jv y j) +
        ∑ j : Fin 3, pderiv j bumpEta x * ∫ y : Vec 3, y i * Jv y j := by
    have hdiv_eq : symDiv (bogMWVal Jv) x i =
        ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          Real.sin θ * sphDir θ φ i * ∑ j : Fin 3,
            ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2,
              (t + r) ^ 3 * Q1 j (sphDir θ φ) r t := by
      unfold symDiv
      simp_rw [hpd_W]
      have hcd1_k : ∀ k : Fin 3,
          ContDiff ℝ ∞ (Function.uncurry fun y (q : Vec 4) => pderiv k (fun z => bogMWIntegrand Jv i k z q) y) := fun k => by
        have hfd := ((hF_cd i k).fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiff_const (c := (eVec k, (0 : Vec 4))))
        have heq : (Function.uncurry fun y (q : Vec 4) => pderiv k (fun z => bogMWIntegrand Jv i k z q) y) =
            fun p : Vec 3 × Vec 4 =>
              fderiv ℝ (Function.uncurry (bogMWIntegrand Jv i k)) p (eVec k, (0 : Vec 4)) := by
          funext ⟨y, q⟩
          have h1 := (((hF_cd i k).differentiable (by simp) (y, q)).hasFDerivAt.comp y
            ((hasFDerivAt_id y).prodMk (hasFDerivAt_const q y))).fderiv
          change pderiv k (fun z => bogMWIntegrand Jv i k z q) y = _
          rw [pderiv]
          rw [show (fun z => bogMWIntegrand Jv i k z q) =
              Function.uncurry (bogMWIntegrand Jv i k) ∘ (fun z => (id z, q)) from rfl, h1]
          simp
        rw [heq]
        exact hfd
      have hint_k : ∀ k : Fin 3,
          IntegrableOn (fun q : Vec 4 => pderiv k (fun y => bogMWIntegrand Jv i k y q) x) bogBox volume := fun k =>
        integrableOn_bogBox_of_uncurry_contDiff (hcd1_k k) x
      rw [← integral_finsetSum Finset.univ fun k _ => hint_k k]
      have hpull : (fun q : Vec 4 => ∑ k : Fin 3, pderiv k (fun y => bogMWIntegrand Jv i k y q) x) =
          fun q => Real.sin (q 1) * sphDir (q 1) (q 2) i * (q 3 + q 0) ^ 3 *
            ∑ j : Fin 3, Q1 j (sphDir (q 1) (q 2)) (q 0) (q 3) := funext hsum_int
      rw [hpull]
      have hcont_Q : Continuous (fun q : Vec 4 =>
          Real.sin (q 1) * sphDir (q 1) (q 2) i * (q 3 + q 0) ^ 3 *
            ∑ j : Fin 3, Q1 j (sphDir (q 1) (q 2)) (q 0) (q 3)) := by
        rw [← hpull]
        exact continuous_finsetSum Finset.univ fun k _ =>
          continuous_of_uncurry_contDiff (hcd1_k k) x
      rw [integral_bogBox_eq_ang_rt hcont_Q]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ =>
        setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      set w := sphDir θ φ
      have hint_Q1 : ∀ j : Fin 3, Continuous (Function.uncurry fun r t : ℝ => (t + r) ^ 3 * Q1 j w r t) := fun j =>
        ((continuous_snd.add continuous_fst).pow 3).mul
          ((((hDω_cd (pderiv_contDiff j bumpEta_contDiff) w).continuous.comp
              (continuous_const.add (continuous_snd.smul continuous_const))).mul
            ((contDiff_pi.mp hJv_cd j).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))).add
          (((pderiv_contDiff j bumpEta_contDiff).continuous.comp
              (continuous_const.add (continuous_snd.smul continuous_const))).mul
            ((hDω_cd (contDiff_pi.mp hJv_cd j) w).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))))
      have hpull_c : ∀ r, (∫ t in Set.Ioo (0 : ℝ) 2,
            Real.sin ((![r, θ, φ, t] : Vec 4) 1) * sphDir ((![r, θ, φ, t] : Vec 4) 1) ((![r, θ, φ, t] : Vec 4) 2) i *
              ((![r, θ, φ, t] : Vec 4) 3 + (![r, θ, φ, t] : Vec 4) 0) ^ 3 *
              ∑ j : Fin 3, Q1 j (sphDir ((![r, θ, φ, t] : Vec 4) 1) ((![r, θ, φ, t] : Vec 4) 2))
                ((![r, θ, φ, t] : Vec 4) 0) ((![r, θ, φ, t] : Vec 4) 3)) =
          Real.sin θ * w i * ∑ j : Fin 3, ∫ t in Set.Ioo (0 : ℝ) 2, (t + r) ^ 3 * Q1 j w r t := fun r => by
        have heq : (fun t => Real.sin ((![r, θ, φ, t] : Vec 4) 1) *
              sphDir ((![r, θ, φ, t] : Vec 4) 1) ((![r, θ, φ, t] : Vec 4) 2) i *
              ((![r, θ, φ, t] : Vec 4) 3 + (![r, θ, φ, t] : Vec 4) 0) ^ 3 *
              ∑ j : Fin 3, Q1 j (sphDir ((![r, θ, φ, t] : Vec 4) 1) ((![r, θ, φ, t] : Vec 4) 2))
                ((![r, θ, φ, t] : Vec 4) 0) ((![r, θ, φ, t] : Vec 4) 3)) =
            fun t => (Real.sin θ * w i) * ∑ j : Fin 3, (t + r) ^ 3 * Q1 j w r t := by
          funext t
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, w]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hint_t : ∀ j : Fin 3, IntegrableOn (fun t => (t + r) ^ 3 * Q1 j w r t) (Set.Ioo (0 : ℝ) 2) volume :=
          fun j => integrableOn_Ioo_of_continuous ((hint_Q1 j).comp (continuous_const.prodMk continuous_id))
        rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_t j]
      simp_rw [hpull_c, integral_const_mul]
      congr 1
      have hint_r : ∀ j : Fin 3, IntegrableOn (fun r => ∫ t in Set.Ioo (0 : ℝ) 2, (t + r) ^ 3 * Q1 j w r t)
          (Set.Ioo (0 : ℝ) 2) volume :=
        fun j => integrableOn_Ioo_of_continuous (continuous_parametric_integral_Ioo (hint_Q1 j))
      rw [integral_finsetSum Finset.univ fun j _ => hint_r j]

    have hinner_rt : ∀ θ φ : ℝ, ∀ j : Fin 3,
        ∫ r in Set.Ioo (0 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 2, (t + r) ^ 3 * Q1 j (sphDir θ φ) r t =
          (∫ t in Set.Ioo (0 : ℝ) 2, t ^ 3 * pderiv j bumpEta (x + t • sphDir θ φ) * Jv x j) -
          (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * pderiv j bumpEta x * Jv (x - r • sphDir θ φ) j) := fun θ φ j => by
      set w := sphDir θ φ
      have hω2 : ‖toE3 ((2 : ℝ) • w)‖ = 2 := norm_toE3_two_smul_sphDir θ φ
      have hdη_t2 : pderiv j bumpEta (x + (2 : ℝ) • w) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => by
          have hle : euclNorm (x + (2 : ℝ) • w) ≤ 1 / 2 := pderiv_bumpEta_tsupport_subset j hm
          have h2 : toE3 ((2 : ℝ) • w) = toE3 (x + (2 : ℝ) • w) - toE3 x := by ext m; simp
          have h3 := norm_sub_le (toE3 (x + (2 : ℝ) • w)) (toE3 x)
          rw [← h2, hω2, norm_toE3, norm_toE3] at h3; linarith
      have hJ_r2 : Jv (x - (2 : ℝ) • w) j = 0 := by
        have h0 : Jv (x - (2 : ℝ) • w) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have hlt : euclNorm (x - (2 : ℝ) • w) < 1 := (mem_unitBall_iff_euclNorm _).mp (hJv_sub hm)
          have h2 : toE3 ((2 : ℝ) • w) = toE3 x - toE3 (x - (2 : ℝ) • w) := by ext m; simp
          have h3 := norm_sub_le (toE3 x) (toE3 (x - (2 : ℝ) • w))
          rw [← h2, hω2, norm_toE3, norm_toE3] at h3; linarith
        simp [h0]
      let Q0t (r t : ℝ) : ℝ := Dω (pderiv j bumpEta) w (x + t • w) * Jv (x - r • w) j
      let Q0r (r t : ℝ) : ℝ := -(pderiv j bumpEta (x + t • w) * Dω (fun y => Jv y j) w (x - r • w))
      have hQ_eq : ∀ r t, Q0t r t - Q0r r t = Q1 j w r t := fun r t => by dsimp only [Q0t, Q0r, Q1]; ring
      have hibp := ibp_rt_diff
        (K := fun r t => (t + r) ^ 3)
        (Kr := fun r t => 3 * (t + r) ^ 2)
        (Kt := fun r t => 3 * (t + r) ^ 2)
        (G := Q0 j w) (Gr := Q0r) (Gt := Q0t)
        (fun r t => by simpa using ((hasDerivAt_id r).const_add t).fun_pow 3)
        (fun r t => by simpa using ((hasDerivAt_id t).add_const r).fun_pow 3)
        (fun r t => by simpa [Q0, Q0r, mul_neg] using
          (hasDerivAt_shift_sub (contDiff_pi.mp hJv_cd j) x w r).const_mul (pderiv j bumpEta (x + t • w)))
        (fun r t => by simpa [Q0, Q0t] using
          (hasDerivAt_shift_add (pderiv_contDiff j bumpEta_contDiff) x w t).mul_const (Jv (x - r • w) j))
        (by fun_prop) (by fun_prop) (by fun_prop)
        (((pderiv_contDiff j bumpEta_contDiff).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
          ((contDiff_pi.mp hJv_cd j).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const))))
        ((((pderiv_contDiff j bumpEta_contDiff).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
          ((hDω_cd (contDiff_pi.mp hJv_cd j) w).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const)))).neg)
        (((hDω_cd (pderiv_contDiff j bumpEta_contDiff) w).continuous.comp (continuous_const.add (continuous_snd.smul continuous_const))).mul
          ((contDiff_pi.mp hJv_cd j).continuous.comp (continuous_const.sub (continuous_fst.smul continuous_const))))
        (fun r => by simp [Q0, hdη_t2])
        (fun t => by simp [Q0, hJ_r2])
      simp_rw [hQ_eq, sub_self, zero_mul, integral_zero, sub_zero] at hibp
      rw [hibp]
      have h1 : ∫ t in Set.Ioo (0 : ℝ) 2, (t + 0) ^ 3 * Q0 j w 0 t =
          ∫ t in Set.Ioo (0 : ℝ) 2, t ^ 3 * pderiv j bumpEta (x + t • w) * Jv x j :=
        integral_congr_ae (Eventually.of_forall fun t => by simp [Q0]; ring)
      have h2 : ∫ r in Set.Ioo (0 : ℝ) 2, (0 + r) ^ 3 * Q0 j w r 0 =
          ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * pderiv j bumpEta x * Jv (x - r • w) j :=
        integral_congr_ae (Eventually.of_forall fun r => by simp [Q0]; ring)
      rw [h1, h2]; ring
    rw [hdiv_eq]
    simp_rw [hinner_rt]

    have hsph_eval : ∀ (g : Vec 3 → ℝ), ContDiff ℝ ∞ g → (∀ z, z ∉ closedBallE 2 → g z = 0) →
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          Real.sin θ * ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 2 * g (r • sphDir θ φ)) =
        ∫ z : Vec 3, g z := fun g hg hsupp => by
      have hint_g : Integrable g volume :=
        hg.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact 2) fun z hz => by
            by_contra hn; exact hz (hsupp z hn))
      rw [integral_eq_spherical_ball (R := 2) (by norm_num) hint_g hsupp]
      have hcont3 : Continuous (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 * Real.sin q.2.1) * g (q.1 • sphDir q.2.1 q.2.2)) :=
        ((continuous_fst.pow 2).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
          (hg.continuous.comp (continuous_fst.smul (sphDir_contDiff.continuous.comp continuous_snd)))
      have hswap1 :
          ∫ r in Set.Ioo (0 : ℝ) 2, ∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
            (r ^ 2 * Real.sin θ) • g (r • sphDir θ φ) =
          ∫ θ in Set.Ioo (0 : ℝ) π, ∫ r in Set.Ioo (0 : ℝ) 2, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
            (r ^ 2 * Real.sin θ) * g (r • sphDir θ φ) := by
        have hcont_in : Continuous (fun p : ℝ × ℝ =>
            ∫ φ in Set.Ioo (0 : ℝ) (2 * π), (p.1 ^ 2 * Real.sin p.2) * g (p.1 • sphDir p.2 φ)) :=
          continuous_parametric_integral_Ioo
            (f := fun (p : ℝ × ℝ) (φ : ℝ) => (p.1 ^ 2 * Real.sin p.2) * g (p.1 • sphDir p.2 φ))
            (hcont3.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
        have hint_rθ : Integrable (Function.uncurry fun r θ =>
            ∫ φ in Set.Ioo (0 : ℝ) (2 * π), (r ^ 2 * Real.sin θ) * g (r • sphDir θ φ))
            ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) π))) :=
          integrableOn_Ioo_prod_of_continuous hcont_in
        simpa [smul_eq_mul] using MeasureTheory.integral_integral_swap hint_rθ
      rw [hswap1]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      have hint_rφ : Integrable (Function.uncurry fun r φ => (r ^ 2 * Real.sin θ) * g (r • sphDir θ φ))
          ((volume.restrict (Set.Ioo (0 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * π)))) :=
        integrableOn_Ioo_prod_of_continuous (hcont3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      rw [MeasureTheory.integral_integral_swap hint_rφ]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun r => by ring)

    let A (j : Fin 3) (θ φ : ℝ) : ℝ :=
      Real.sin θ * sphDir θ φ i * ∫ t in Set.Ioo (0 : ℝ) 2, t ^ 3 * pderiv j bumpEta (x + t • sphDir θ φ) * Jv x j
    let B (j : Fin 3) (θ φ : ℝ) : ℝ :=
      Real.sin θ * sphDir θ φ i * ∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * pderiv j bumpEta x * Jv (x - r • sphDir θ φ) j
    have hA_c : ∀ j : Fin 3, Continuous (Function.uncurry (A j)) := fun j => by
      have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 ^ 3 * pderiv j bumpEta (x + p.2 • sphDir p.1.1 p.1.2) * Jv x j) :=
        ((continuous_snd.pow 3).mul ((pderiv_contDiff j bumpEta_contDiff).continuous.comp
          (continuous_const.add (continuous_snd.smul (sphDir_contDiff.continuous.comp continuous_fst))))).mul continuous_const
      exact ((Real.continuous_sin.comp continuous_fst).mul ((continuous_apply i).comp sphDir_contDiff.continuous)).mul
        (continuous_parametric_integral_Ioo (f := fun (q : ℝ × ℝ) (t : ℝ) => t ^ 3 * pderiv j bumpEta (x + t • sphDir q.1 q.2) * Jv x j) h1)
    have hB_c : ∀ j : Fin 3, Continuous (Function.uncurry (B j)) := fun j => by
      have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 ^ 3 * pderiv j bumpEta x * Jv (x - p.2 • sphDir p.1.1 p.1.2) j) :=
        ((continuous_snd.pow 3).mul continuous_const).mul ((contDiff_pi.mp hJv_cd j).continuous.comp
          (continuous_const.sub (continuous_snd.smul (sphDir_contDiff.continuous.comp continuous_fst))))
      exact ((Real.continuous_sin.comp continuous_fst).mul ((continuous_apply i).comp sphDir_contDiff.continuous)).mul
        (continuous_parametric_integral_Ioo (f := fun (q : ℝ × ℝ) (r : ℝ) => r ^ 3 * pderiv j bumpEta x * Jv (x - r • sphDir q.1 q.2) j) h1)
    have hint_φ : ∀ {T : ℝ → ℝ → ℝ}, Continuous (Function.uncurry T) →
        ∀ θ, IntegrableOn (fun φ => T θ φ) (Set.Ioo (0 : ℝ) (2 * π)) volume := fun hT θ =>
      integrableOn_Ioo_of_continuous (hT.comp (continuous_const.prodMk continuous_id))
    have hint_θ : ∀ {T : ℝ → ℝ → ℝ}, Continuous (Function.uncurry T) →
        IntegrableOn (fun θ => ∫ φ in Set.Ioo (0 : ℝ) (2 * π), T θ φ) (Set.Ioo (0 : ℝ) π) volume := fun hT =>
      integrableOn_Ioo_of_continuous (continuous_parametric_integral_Ioo hT)
    have hsplit_j :
        (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π),
          Real.sin θ * sphDir θ φ i * ∑ j : Fin 3,
            ((∫ t in Set.Ioo (0 : ℝ) 2, t ^ 3 * pderiv j bumpEta (x + t • sphDir θ φ) * Jv x j) -
             (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * pderiv j bumpEta x * Jv (x - r • sphDir θ φ) j))) =
        ∑ j : Fin 3, ((∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), A j θ φ) -
          (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), B j θ φ)) := by
      have h1 : ∀ θ,
          (∫ φ in Set.Ioo (0 : ℝ) (2 * π),
            Real.sin θ * sphDir θ φ i * ∑ j : Fin 3,
              ((∫ t in Set.Ioo (0 : ℝ) 2, t ^ 3 * pderiv j bumpEta (x + t • sphDir θ φ) * Jv x j) -
               (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * pderiv j bumpEta x * Jv (x - r • sphDir θ φ) j))) =
          ∑ j : Fin 3, ((∫ φ in Set.Ioo (0 : ℝ) (2 * π), A j θ φ) - (∫ φ in Set.Ioo (0 : ℝ) (2 * π), B j θ φ)) := fun θ => by
        have heq : (fun φ => Real.sin θ * sphDir θ φ i * ∑ j : Fin 3,
              ((∫ t in Set.Ioo (0 : ℝ) 2, t ^ 3 * pderiv j bumpEta (x + t • sphDir θ φ) * Jv x j) -
               (∫ r in Set.Ioo (0 : ℝ) 2, r ^ 3 * pderiv j bumpEta x * Jv (x - r • sphDir θ φ) j))) =
            fun φ => ∑ j : Fin 3, (A j θ φ - B j θ φ) := funext fun φ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only [A, B]; ring
        have hsub_φ : ∀ j : Fin 3, IntegrableOn (fun φ => A j θ φ - B j θ φ) (Set.Ioo (0 : ℝ) (2 * π)) volume :=
          fun j => (hint_φ (hA_c j) θ).sub (hint_φ (hB_c j) θ)
        rw [heq, integral_finsetSum Finset.univ fun j _ => hsub_φ j]
        exact Finset.sum_congr rfl fun j _ => integral_sub (hint_φ (hA_c j) θ) (hint_φ (hB_c j) θ)
      simp_rw [h1]
      have hsub_θ : ∀ j : Fin 3,
          IntegrableOn (fun θ => (∫ φ in Set.Ioo (0 : ℝ) (2 * π), A j θ φ) -
            (∫ φ in Set.Ioo (0 : ℝ) (2 * π), B j θ φ)) (Set.Ioo (0 : ℝ) π) volume :=
        fun j => (hint_θ (hA_c j)).sub (hint_θ (hB_c j))
      rw [integral_finsetSum Finset.univ fun j _ => hsub_θ j]
      exact Finset.sum_congr rfl fun j _ => integral_sub (hint_θ (hA_c j)) (hint_θ (hB_c j))
    rw [hsplit_j]

    have hvalA : ∀ j : Fin 3, (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), A j θ φ) =
        -(if j = i then 1 else 0) * Jv x j := fun j => by
      have heq : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), A j θ φ) =
          ∫ z : Vec 3, z i * pderiv j bumpEta (x + z) * Jv x j := by
        rw [← hsph_eval (fun z => z i * pderiv j bumpEta (x + z) * Jv x j)
          (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul
            ((pderiv_contDiff j bumpEta_contDiff).comp (contDiff_const.add contDiff_id))).mul contDiff_const)
          (fun z hz => by
            have hgt : 2 < euclNorm z := lt_of_not_ge hz
            have hd0 : pderiv j bumpEta (x + z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
              have hle : euclNorm (x + z) ≤ 1 / 2 := pderiv_bumpEta_tsupport_subset j hm
              have h2 : toE3 z = toE3 (x + z) - toE3 x := by ext m; simp
              have h3 := norm_sub_le (toE3 (x + z)) (toE3 x)
              rw [← h2, norm_toE3, norm_toE3, norm_toE3] at h3; linarith
            simp [hd0])]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ =>
          setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
        dsimp only [A]
        rw [mul_assoc, ← integral_const_mul (sphDir θ φ i)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, integral_mul_const]
      congr 1

      have hch : ∫ z : Vec 3, z i * pderiv j bumpEta (x + z) =
          ∫ y : Vec 3, (y i - x i) * pderiv j bumpEta y := by
        have h1 := integral_add_left_eq_self (μ := volume) (fun y : Vec 3 => (y i - x i) * pderiv j bumpEta y) x
        rw [← h1]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp
      rw [hch, integral_mul_pderiv_bumpEta ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).sub contDiff_const) j]
      have hpd : ∀ y : Vec 3, pderiv j (fun w => w i - x i) y = if j = i then 1 else 0 := fun y => by
        rw [pderiv_sub j ((contDiff_apply (n := ∞) ℝ (fun _ : Fin 3 => ℝ) i).differentiable (by simp) y) (differentiableAt_const _),
            pderiv_coord, pderiv_const, sub_zero]
      simp_rw [hpd]
      by_cases hji : j = i
      · simp [hji, bumpEta_integral]
      · simp [hji]

    have hvalB : ∀ j : Fin 3, (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), B j θ φ) =
        x i * pderiv j bumpEta x * (∫ y : Vec 3, Jv y j) - pderiv j bumpEta x * (∫ y : Vec 3, y i * Jv y j) := fun j => by
      have heq : (∫ θ in Set.Ioo (0 : ℝ) π, ∫ φ in Set.Ioo (0 : ℝ) (2 * π), B j θ φ) =
          ∫ z : Vec 3, z i * pderiv j bumpEta x * Jv (x - z) j := by
        rw [← hsph_eval (fun z => z i * pderiv j bumpEta x * Jv (x - z) j)
          (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul contDiff_const).mul
            ((contDiff_pi.mp hJv_cd j).comp (contDiff_const.sub contDiff_id)))
          (fun z hz => by
            have hgt : 2 < euclNorm z := lt_of_not_ge hz
            have hJ0 : Jv (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
              have hlt : euclNorm (x - z) < 1 := (mem_unitBall_iff_euclNorm _).mp (hJv_sub hm)
              have h2 : toE3 z = toE3 x - toE3 (x - z) := by ext m; simp
              have h3 := norm_sub_le (toE3 x) (toE3 (x - z))
              rw [← h2, norm_toE3, norm_toE3, norm_toE3] at h3; linarith
            simp [hJ0])]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ =>
          setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
        dsimp only [B]
        rw [mul_assoc, ← integral_const_mul (sphDir θ φ i)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      have hch : ∫ z : Vec 3, z i * pderiv j bumpEta x * Jv (x - z) j =
          ∫ y : Vec 3, ((x i * pderiv j bumpEta x) * Jv y j - pderiv j bumpEta x * (y i * Jv y j)) := by
        have h1 := integral_sub_left_eq_self (fun y : Vec 3 => (x i - y i) * pderiv j bumpEta x * Jv y j) volume x
        have h2 : (fun z : Vec 3 => (x i - (x - z) i) * pderiv j bumpEta x * Jv (x - z) j) =
            fun z => z i * pderiv j bumpEta x * Jv (x - z) j := funext fun z => by simp
        rw [h2] at h1
        rw [h1]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      have hint_Jj : Integrable (fun y : Vec 3 => Jv y j) volume :=
        (contDiff_pi.mp hJv_cd j).continuous.integrable_of_hasCompactSupport
          (hJv_cs.comp_left (g := fun v : Vec 3 => v j) rfl)
      have hint_yJj : Integrable (fun y : Vec 3 => y i * Jv y j) volume :=
        ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul (contDiff_pi.mp hJv_cd j)).continuous.integrable_of_hasCompactSupport
          ((hJv_cs.comp_left (g := fun v : Vec 3 => v j) rfl).mul_left)
      rw [hch, integral_sub (hint_Jj.const_mul _) (hint_yJj.const_mul _),
          integral_const_mul, integral_const_mul]
    simp_rw [hvalA, hvalB, Finset.sum_sub_distrib]
    have hsumA : (∑ j : Fin 3, -(if j = i then (1 : ℝ) else 0) * Jv x j) = -Jv x i := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [hsumA]
    ring

  change symDiv (bogMVal Jv) x i = Jv x i - projMSmooth Jv x i
  have hM_div : symDiv (bogMVal Jv) x i =
      -symDiv (bogMWVal Jv) x i +
        ∑ j : Fin 3, (1 / 2 : ℝ) * (∫ y : Vec 3, (y i * Jv y j + y j * Jv y i)) * pderiv j bumpEta x := by
    unfold symDiv bogMVal
    have hterm : ∀ k : Fin 3,
        pderiv k (fun y => -(bogMWVal Jv y).val i k +
            (1 / 2 : ℝ) * (∫ z : Vec 3, (z i * Jv z k + z k * Jv z i)) * bumpEta y) x =
          -pderiv k (fun y => (bogMWVal Jv y).val i k) x +
            (1 / 2 : ℝ) * (∫ z : Vec 3, (z i * Jv z k + z k * Jv z i)) * pderiv k bumpEta x := fun k => by
      have hcdW : ContDiff ℝ ∞ (fun y => (bogMWVal Jv y).val i k) :=
        (Sym2Tensor.entryCLM i k).contDiff.comp (bogMWVal_contDiff hJv_cd)
      rw [pderiv_add k (hcdW.neg.differentiable (by simp) x)
            ((contDiff_const.mul bumpEta_contDiff).differentiable (by simp) x),
          pderiv_neg k,
          pderiv_const_mul k _ (bumpEta_contDiff.differentiable (by simp) x)]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hM_div, hW_div, projMSmooth_eq_explicit Jv x i]
  have hint_split : ∀ j : Fin 3,
      (∫ y : Vec 3, (y i * Jv y j + y j * Jv y i)) =
        (∫ y : Vec 3, y i * Jv y j) + (∫ y : Vec 3, y j * Jv y i) := fun j =>
    integral_add
      (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul (contDiff_pi.mp hJv_cd j)).continuous.integrable_of_hasCompactSupport
        ((hJv_cs.comp_left (g := fun v : Vec 3 => v j) rfl).mul_left))
      (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).mul (contDiff_pi.mp hJv_cd i)).continuous.integrable_of_hasCompactSupport
        ((hJv_cs.comp_left (g := fun v : Vec 3 => v i) rfl).mul_left))
  have hint_sub : ∀ j : Fin 3,
      (∫ y : Vec 3, (y i * Jv y j - y j * Jv y i)) =
        (∫ y : Vec 3, y i * Jv y j) - (∫ y : Vec 3, y j * Jv y i) := fun j =>
    integral_sub
      (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul (contDiff_pi.mp hJv_cd j)).continuous.integrable_of_hasCompactSupport
        ((hJv_cs.comp_left (g := fun v : Vec 3 => v j) rfl).mul_left))
      (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).mul (contDiff_pi.mp hJv_cd i)).continuous.integrable_of_hasCompactSupport
        ((hJv_cs.comp_left (g := fun v : Vec 3 => v i) rfl).mul_left))
  simp_rw [hint_split, hint_sub, Fin.sum_univ_three]
  ring

def traceRevSymmCcInf : CcInfB Sym2Tensor →ₗ[ℝ] CcInfB Sym2Tensor where
  toFun u :=
    ⟨fun x => traceRev.symm (u.1 x),
     traceRev.symm.contDiff.comp u.2.1,
     u.2.2.1.comp_left (map_zero traceRev.symm),
     (closure_minimal (fun x hx => subset_closure fun h0 => (Function.mem_support.mp hx) (by simp [h0])) isClosed_closure).trans u.2.2.2⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext; funext x; ext i j
    change (traceRev.symm (u₁.1 x + u₂.1 x)).val i j = (traceRev.symm (u₁.1 x) + traceRev.symm (u₂.1 x)).val i j
    rw [map_add]
  map_smul' c u := by
    apply Subtype.ext; funext x; ext i j
    change (traceRev.symm (c • u.1 x)).val i j = (c • traceRev.symm (u.1 x)).val i j
    rw [map_smul]

def smoothSolverH : CcInfB ℝ →ₗ[ℝ] CcInfB Sym2Tensor :=
  traceRevSymmCcInf.comp bogH

def smoothSolverM : CcInfB EuclVec →ₗ[ℝ] CcInfB Sym2Tensor :=
  ((1 / 2 : ℝ) • traceRevSymmCcInf).comp bogM

theorem weakLinH_smoothSolverH (ρ : CcInfB ℝ) :
    weakLinH (embedH02 (smoothSolverH ρ)) = zeroExt (embedL2B ρ - projH (embedL2B ρ)) := by
  apply Lp.ext
  have h1 := weakLinH_embedH02 (smoothSolverH ρ)
  have h2 : (fun x : Vec 3 => linHamiltonian flatMetric zeroExtrinsic (fun y => ((smoothSolverH ρ).1 y).val) 0 x) =
      fun x => ρ.1 x - projHSmooth ρ.1 x := by
    funext x
    have hcd : ContDiff ℝ ∞ (fun y => ((smoothSolverH ρ).1 y).val) :=
      Sym2Tensor.toSMatCLM.contDiff.comp (smoothSolverH ρ).2.1
    rw [linHamiltonian_flat_eq hcd x]
    change flatLinH (fun y => (traceRev.symm ((bogH ρ).1 y)).val) x = _
    rw [flatLinH_traceRev_symm (bogH ρ).2.1 x, doubleDiv_bogH ρ x]
  rw [h2] at h1
  refine h1.trans ?_
  have hsubB : ((embedL2B ρ - projH (embedL2B ρ) : L2B ℝ) : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall]
      fun x => ρ.1 x - projHSmooth ρ.1 x := by
    filter_upwards [Lp.coeFn_sub (embedL2B ρ) (projH (embedL2B ρ)),
      embedL2B_coeFn ρ, projHSmooth_agrees_projH ρ] with x hs hρ hPi
    rw [hs, Pi.sub_apply, hρ, hPi]
  have hsubB' := (ae_restrict_iff' unitBall_measurableSet).mp hsubB
  filter_upwards [zeroExt_coeFn (embedL2B ρ - projH (embedL2B ρ)), hsubB'] with x hz hb
  rw [hz]
  by_cases hm : x ∈ unitBall
  · rw [Set.indicator_of_mem hm, hb hm]
  · rw [Set.indicator_of_notMem hm]
    have hρ0 : ρ.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (ρ.2.2.2 h)
    have hPi0 : projHSmooth ρ.1 x = 0 := by
      unfold projHSmooth
      exact Finset.sum_eq_zero fun α _ => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hm (dualBumpH_tsupport_subset_unitBall α h), mul_zero]
    rw [hρ0, hPi0, sub_zero]

theorem weakLinM_smoothSolverM (J : CcInfB EuclVec) :
    weakLinM (embedH01 (smoothSolverM J)) = zeroExt (embedL2B J - projM (embedL2B J)) := by
  apply Lp.ext
  have h1 := weakLinM_embedH01 (smoothSolverM J)
  have h2 : (fun x : Vec 3 => toE3 (linMomentum flatMetric zeroExtrinsic 0 (fun y => ((smoothSolverM J).1 y).val) x)) =
      fun x => J.1 x - toE3 (projMSmooth (fun y => ofE3 (J.1 y)) x) := by
    funext x
    have hcd : ContDiff ℝ ∞ (fun y => ((smoothSolverM J).1 y).val) :=
      Sym2Tensor.toSMatCLM.contDiff.comp (smoothSolverM J).2.1
    have hsym : ∀ y, IsSymm ((smoothSolverM J).1 y).val := fun y => ((smoothSolverM J).1 y).symm
    rw [linMomentum_flat_eq hcd hsym x]
    have heq_v : (fun y => ((smoothSolverM J).1 y).val) =
        fun y => (traceRev.symm ((1 / 2 : ℝ) • (bogM J).1 y)).val := by
      funext y
      change ((1 / 2 : ℝ) • traceRev.symm ((bogM J).1 y)).val = _
      rw [map_smul]
    rw [heq_v]
    have hlin : flatLinM (fun y => (traceRev.symm ((1 / 2 : ℝ) • (bogM J).1 y)).val) x =
        fun i => ofE3 (J.1 x) i - projMSmooth (fun y => ofE3 (J.1 y)) x i := by
      funext i
      rw [flatLinM_traceRev_symm ((bogM J).2.1.const_smul (1 / 2 : ℝ)) x i]
      have hsym_sm : symDiv (fun y => (1 / 2 : ℝ) • (bogM J).1 y) x i =
          (1 / 2 : ℝ) * symDiv (bogM J).1 x i := by
        unfold symDiv
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcd_ik : ContDiff ℝ ∞ (fun y => ((bogM J).1 y).val i k) :=
          (Sym2Tensor.entryCLM i k).contDiff.comp (bogM J).2.1
        simpa [Sym2Tensor.smul_val] using pderiv_const_mul k (1 / 2 : ℝ) (hcd_ik.differentiable (by simp) x)
      rw [hsym_sm, symDiv_bogM J x i]
      ring
    rw [hlin]
    ext l
    simp [toE3_apply, ofE3_apply]
  rw [h2] at h1
  refine h1.trans ?_
  have hsubB : ((embedL2B J - projM (embedL2B J) : L2B EuclVec) : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
      fun x => J.1 x - toE3 (projMSmooth (fun y => ofE3 (J.1 y)) x) := by
    filter_upwards [Lp.coeFn_sub (embedL2B J) (projM (embedL2B J)),
      embedL2B_coeFn J, projMSmooth_agrees_projM J] with x hs hJ hPi
    rw [hs, Pi.sub_apply, hJ, hPi]
  have hsubB' := (ae_restrict_iff' unitBall_measurableSet).mp hsubB
  filter_upwards [zeroExt_coeFn (embedL2B J - projM (embedL2B J)), hsubB'] with x hz hb
  rw [hz]
  by_cases hm : x ∈ unitBall
  · rw [Set.indicator_of_mem hm, hb hm]
  · rw [Set.indicator_of_notMem hm]
    have hJ0 : J.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (J.2.2.2 h)
    have hPi0 : projMSmooth (fun y => ofE3 (J.1 y)) x = 0 := by
      unfold projMSmooth
      exact Finset.sum_eq_zero fun β _ => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hm (dualBumpM_tsupport_subset_unitBall β h), smul_zero]
    simp [hJ0, hPi0]

theorem isWeakFlatKID_iff (NY : L2B ℝ × L2B EuclVec) :
    IsWeakFlatKID NY ↔ NY ∈ FlatKIDKernelL2 := by
  constructor
  · intro hweak

    have hN_mem : NY.1 ∈ FlatLapseKernelL2 := by
      let c : Fin 4 → ℝ := fun α => ⟪dualBumpHL2 α, NY.1⟫
      let N0 : L2B ℝ := ∑ α : Fin 4, c α • affineLapseL2 α
      have hN0_mem : N0 ∈ FlatLapseKernelL2 :=
        Submodule.sum_mem _ fun α _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
      have horth : ∀ ρ : CcInfB ℝ, ⟪embedL2B ρ, NY.1 - N0⟫ = 0 := fun ρ => by
        have ht := hweak (smoothSolverH ρ) 0
        have hM0 : ∀ x, linMomentum flatMetric zeroExtrinsic (fun y => ((smoothSolverH ρ).1 y).val) (fun y => ((0 : CcInfB Sym2Tensor).1 y).val) x = 0 := fun x => by
          have hcd0 : ContDiff ℝ ∞ (fun y => ((0 : CcInfB Sym2Tensor).1 y).val) :=
            Sym2Tensor.toSMatCLM.contDiff.comp (0 : CcInfB Sym2Tensor).2.1
          rw [linMomentum_flat_eq hcd0 (fun y => ((0 : CcInfB Sym2Tensor).1 y).symm) x]
          ext j; unfold flatLinM; simp [pderiv_const]
        simp_rw [hM0, map_zero, inner_zero_left, add_zero] at ht
        have hH_eq : (fun x : Vec 3 => linHamiltonian flatMetric zeroExtrinsic
              (fun y => ((smoothSolverH ρ).1 y).val) (fun y => ((0 : CcInfB Sym2Tensor).1 y).val) x) =ᵐ[volume.restrict unitBall]
            ((embedL2B ρ - projH (embedL2B ρ) : L2B ℝ) : Vec 3 → ℝ) := by
          have hae : (fun x : Vec 3 => linHamiltonian flatMetric zeroExtrinsic (fun y => ((smoothSolverH ρ).1 y).val) 0 x) =ᵐ[volume]
              unitBall.indicator ((embedL2B ρ - projH (embedL2B ρ) : L2B ℝ) : Vec 3 → ℝ) := by
            have h1 := (weakLinH_embedH02 (smoothSolverH ρ)).symm
            rw [weakLinH_smoothSolverH ρ] at h1
            exact h1.trans (zeroExt_coeFn _)
          filter_upwards [(ae_restrict_iff' unitBall_measurableSet).mpr
            (hae.mono fun x hx hm => by rw [Set.indicator_of_mem hm] at hx; exact hx)] with x hx
          have h0 : linHamiltonian flatMetric zeroExtrinsic (fun y => ((smoothSolverH ρ).1 y).val)
                (fun y => ((0 : CcInfB Sym2Tensor).1 y).val) x =
              linHamiltonian flatMetric zeroExtrinsic (fun y => ((smoothSolverH ρ).1 y).val) 0 x := by
            have hcd : ContDiff ℝ ∞ (fun y => ((smoothSolverH ρ).1 y).val) :=
              Sym2Tensor.toSMatCLM.contDiff.comp (smoothSolverH ρ).2.1
            rw [linHamiltonian_flat_eq hcd x, linHamiltonian_flat_eq hcd x]
          rw [h0, hx]
        have hinner0 : ⟪embedL2B ρ - projH (embedL2B ρ), NY.1⟫ = 0 := by
          rw [L2.inner_def]
          have hcongr : (fun x : Vec 3 => ⟪((embedL2B ρ - projH (embedL2B ρ) : L2B ℝ) : Vec 3 → ℝ) x, (NY.1 : Vec 3 → ℝ) x⟫) =ᵐ[volume.restrict unitBall]
              fun x => linHamiltonian flatMetric zeroExtrinsic (fun y => ((smoothSolverH ρ).1 y).val)
                (fun y => ((0 : CcInfB Sym2Tensor).1 y).val) x * (NY.1 : Vec 3 → ℝ) x :=
            hH_eq.mono fun x hx => by
              dsimp only at hx ⊢
              rw [← hx, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [integral_congr_ae hcongr, ht]

        rw [inner_sub_left, projH_apply, sum_inner] at hinner0
        have hsum_eq : ∑ α : Fin 4, ⟪(momentH α (embedL2B ρ)) • dualBumpHL2 α, NY.1⟫ = ⟪embedL2B ρ, N0⟫ := by
          simp_rw [inner_smul_left, conj_trivial]
          rw [inner_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [inner_smul_right]
          dsimp only [c, momentH]
          rw [innerSL_apply_apply ℝ, real_inner_comm]
          ring
        rw [hsum_eq, ← inner_sub_right] at hinner0
        exact hinner0
      have hzero : NY.1 - N0 = 0 := by
        have hcont : Continuous (fun u : L2B ℝ => ⟪u, NY.1 - N0⟫) :=
          continuous_id.inner continuous_const
        have hcl : (fun u : L2B ℝ => ⟪u, NY.1 - N0⟫) = fun _ => 0 :=
          denseRange_embedL2B.equalizer hcont continuous_const (funext horth)
        have hsq : ⟪NY.1 - N0, NY.1 - N0⟫ = 0 := congrFun hcl (NY.1 - N0)
        rwa [inner_self_eq_zero] at hsq
      rwa [sub_eq_zero.mp hzero]

    have hY_mem : NY.2 ∈ FlatShiftKernelL2 := by
      let d : Fin 6 → ℝ := fun β => ⟪dualBumpML2 β, NY.2⟫
      let Y0 : L2B EuclVec := ∑ β : Fin 6, d β • killingShiftL2 β
      have hY0_mem : Y0 ∈ FlatShiftKernelL2 :=
        Submodule.sum_mem _ fun β _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
      have horth : ∀ J : CcInfB EuclVec, ⟪embedL2B J, NY.2 - Y0⟫ = 0 := fun J => by
        have ht := hweak 0 (smoothSolverM J)
        have hH0 : ∀ x, linHamiltonian flatMetric zeroExtrinsic (fun y => ((0 : CcInfB Sym2Tensor).1 y).val)
            (fun y => ((smoothSolverM J).1 y).val) x = 0 := fun x => by
          have hcd0 : ContDiff ℝ ∞ (fun y => ((0 : CcInfB Sym2Tensor).1 y).val) :=
            Sym2Tensor.toSMatCLM.contDiff.comp (0 : CcInfB Sym2Tensor).2.1
          rw [linHamiltonian_flat_eq hcd0 x]
          unfold flatLinH
          simp [pderiv_const]
        simp_rw [hH0, zero_mul, zero_add] at ht
        have hM_eq : (fun x : Vec 3 => toE3 (linMomentum flatMetric zeroExtrinsic
              (fun y => ((0 : CcInfB Sym2Tensor).1 y).val) (fun y => ((smoothSolverM J).1 y).val) x)) =ᵐ[volume.restrict unitBall]
            ((embedL2B J - projM (embedL2B J) : L2B EuclVec) : Vec 3 → EuclVec) := by
          have hae : (fun x : Vec 3 => toE3 (linMomentum flatMetric zeroExtrinsic 0 (fun y => ((smoothSolverM J).1 y).val) x)) =ᵐ[volume]
              unitBall.indicator ((embedL2B J - projM (embedL2B J) : L2B EuclVec) : Vec 3 → EuclVec) := by
            have h1 := (weakLinM_embedH01 (smoothSolverM J)).symm
            rw [weakLinM_smoothSolverM J] at h1
            exact h1.trans (zeroExt_coeFn _)
          filter_upwards [(ae_restrict_iff' unitBall_measurableSet).mpr
            (hae.mono fun x hx hm => by rw [Set.indicator_of_mem hm] at hx; exact hx)] with x hx
          have h0 : linMomentum flatMetric zeroExtrinsic (fun y => ((0 : CcInfB Sym2Tensor).1 y).val)
                (fun y => ((smoothSolverM J).1 y).val) x =
              linMomentum flatMetric zeroExtrinsic 0 (fun y => ((smoothSolverM J).1 y).val) x := by
            have hcd : ContDiff ℝ ∞ (fun y => ((smoothSolverM J).1 y).val) :=
              Sym2Tensor.toSMatCLM.contDiff.comp (smoothSolverM J).2.1
            have hsym : ∀ y, IsSymm ((smoothSolverM J).1 y).val := fun y => ((smoothSolverM J).1 y).symm
            rw [linMomentum_flat_eq hcd hsym x, linMomentum_flat_eq hcd hsym x]
          rw [h0, hx]
        have hinner0 : ⟪embedL2B J - projM (embedL2B J), NY.2⟫ = 0 := by
          rw [L2.inner_def]
          have hcongr : (fun x : Vec 3 => ⟪((embedL2B J - projM (embedL2B J) : L2B EuclVec) : Vec 3 → EuclVec) x,
                (NY.2 : Vec 3 → EuclVec) x⟫) =ᵐ[volume.restrict unitBall]
              fun x => ⟪toE3 (linMomentum flatMetric zeroExtrinsic (fun y => ((0 : CcInfB Sym2Tensor).1 y).val)
                (fun y => ((smoothSolverM J).1 y).val) x), (NY.2 : Vec 3 → EuclVec) x⟫ :=
            hM_eq.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
          rw [integral_congr_ae hcongr, ht]
        rw [inner_sub_left, projM_apply, sum_inner] at hinner0
        have hsum_eq : ∑ β : Fin 6, ⟪(momentM β (embedL2B J)) • dualBumpML2 β, NY.2⟫ = ⟪embedL2B J, Y0⟫ := by
          simp_rw [inner_smul_left, conj_trivial]
          rw [inner_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [inner_smul_right]
          dsimp only [d, momentM]
          rw [innerSL_apply_apply ℝ, real_inner_comm]
          ring
        rw [hsum_eq, ← inner_sub_right] at hinner0
        exact hinner0
      have hzero : NY.2 - Y0 = 0 := by
        have hcont : Continuous (fun u : L2B EuclVec => ⟪u, NY.2 - Y0⟫) :=
          continuous_id.inner continuous_const
        have hcl : (fun u : L2B EuclVec => ⟪u, NY.2 - Y0⟫) = fun _ => 0 :=
          denseRange_embedL2B.equalizer hcont continuous_const (funext horth)
        have hsq : ⟪NY.2 - Y0, NY.2 - Y0⟫ = 0 := congrFun hcl (NY.2 - Y0)
        rwa [inner_self_eq_zero] at hsq
      rwa [sub_eq_zero.mp hzero]
    exact ⟨hN_mem, hY_mem⟩
  ·
    rintro ⟨hN_mem, hY_mem⟩ h k

    change NY.1 ∈ FlatLapseKernelL2 at hN_mem
    change NY.2 ∈ FlatShiftKernelL2 at hY_mem
    rw [FlatLapseKernelL2, Submodule.mem_span_range_iff_exists_fun] at hN_mem
    rw [FlatShiftKernelL2, Submodule.mem_span_range_iff_exists_fun] at hY_mem
    rcases hN_mem with ⟨a, ha⟩
    rcases hY_mem with ⟨b, hb⟩
    have hH_ae : (fun x : Vec 3 => linHamiltonian flatMetric zeroExtrinsic (fun y => (h.1 y).val)
          (fun y => (k.1 y).val) x) =ᵐ[volume.restrict unitBall]
        (restrictB (weakLinH (embedH02 h)) : Vec 3 → ℝ) := by
      have hcd : ContDiff ℝ ∞ (fun y => (h.1 y).val) := Sym2Tensor.toSMatCLM.contDiff.comp h.2.1
      have h1 := (weakLinH_embedH02 h).symm
      have h2 := restrictB_coeFn (weakLinH (embedH02 h))
      filter_upwards [(ae_restrict_iff' unitBall_measurableSet).mpr (h1.mono fun x hx _ => hx), h2] with x hx1 hx2
      rw [hx2, linHamiltonian_flat_eq hcd x, ← linHamiltonian_flat_eq (k := (0 : Vec 3 → SMat 3)) hcd x]
      exact hx1
    have hM_ae : (fun x : Vec 3 => toE3 (linMomentum flatMetric zeroExtrinsic (fun y => (h.1 y).val)
          (fun y => (k.1 y).val) x)) =ᵐ[volume.restrict unitBall]
        (restrictB (weakLinM (embedH01 k)) : Vec 3 → EuclVec) := by
      have hcd : ContDiff ℝ ∞ (fun y => (k.1 y).val) := Sym2Tensor.toSMatCLM.contDiff.comp k.2.1
      have hsym : ∀ y, IsSymm (k.1 y).val := fun y => (k.1 y).symm
      have h1 := (weakLinM_embedH01 k).symm
      have h2 := restrictB_coeFn (weakLinM (embedH01 k))
      filter_upwards [(ae_restrict_iff' unitBall_measurableSet).mpr (h1.mono fun x hx _ => hx), h2] with x hx1 hx2
      rw [hx2, linMomentum_flat_eq hcd hsym x, ← linMomentum_flat_eq (h := (0 : Vec 3 → SMat 3)) hcd hsym x]
      exact hx1
    have hint1 : Integrable (fun x : Vec 3 => linHamiltonian flatMetric zeroExtrinsic (fun y => (h.1 y).val)
          (fun y => (k.1 y).val) x * (NY.1 : Vec 3 → ℝ) x) (volume.restrict unitBall) :=
      (L2.integrable_inner (restrictB (weakLinH (embedH02 h))) NY.1).congr
        (hH_ae.mono fun x hx => by dsimp only at hx ⊢; rw [← hx, RCLike.inner_apply, conj_trivial, mul_comm])
    have hint2 : Integrable (fun x : Vec 3 => ⟪toE3 (linMomentum flatMetric zeroExtrinsic (fun y => (h.1 y).val)
          (fun y => (k.1 y).val) x), (NY.2 : Vec 3 → EuclVec) x⟫) (volume.restrict unitBall) :=
      (L2.integrable_inner (restrictB (weakLinM (embedH01 k))) NY.2).congr
        (hM_ae.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
    rw [integral_add hint1 hint2]
    have hterm1 : ∫ x in unitBall, linHamiltonian flatMetric zeroExtrinsic (fun y => (h.1 y).val)
          (fun y => (k.1 y).val) x * (NY.1 : Vec 3 → ℝ) x = 0 := by
      have h1 : ∫ x in unitBall, linHamiltonian flatMetric zeroExtrinsic (fun y => (h.1 y).val)
            (fun y => (k.1 y).val) x * (NY.1 : Vec 3 → ℝ) x =
          ⟪restrictB (weakLinH (embedH02 h)), NY.1⟫ := by
        rw [L2.inner_def]
        exact integral_congr_ae (hH_ae.mono fun x hx => by
          dsimp only at hx ⊢; rw [← hx, RCLike.inner_apply, conj_trivial, mul_comm])
      rw [h1, ← ha, inner_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [inner_smul_right, real_inner_comm]
      have hm := weakLinH_moment_eq_zero (embedH02 h) α
      dsimp only [momentH] at hm
      rw [innerSL_apply_apply ℝ] at hm
      rw [hm, mul_zero]
    have hterm2 : ∫ x in unitBall, ⟪toE3 (linMomentum flatMetric zeroExtrinsic (fun y => (h.1 y).val)
          (fun y => (k.1 y).val) x), (NY.2 : Vec 3 → EuclVec) x⟫ = 0 := by
      have h1 : ∫ x in unitBall, ⟪toE3 (linMomentum flatMetric zeroExtrinsic (fun y => (h.1 y).val)
            (fun y => (k.1 y).val) x), (NY.2 : Vec 3 → EuclVec) x⟫ =
          ⟪restrictB (weakLinM (embedH01 k)), NY.2⟫ := by
        rw [L2.inner_def]
        exact integral_congr_ae (hM_ae.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
      rw [h1, ← hb, inner_sum]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [inner_smul_right, real_inner_comm]
      have hm := weakLinM_moment_eq_zero (embedH01 k) β
      dsimp only [momentM] at hm
      rw [innerSL_apply_apply ℝ] at hm
      rw [hm, mul_zero]
    rw [hterm1, hterm2, add_zero]

end Gromov.Physics.Einstein.FlatCorrection
end
