module

public import MassGap.WeakCoupling.CoarseGradient

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma continuous_dens_pair (β lam : ℝ) :
    Continuous fun q : Config4 L T × Fine L T => dens β lam coarseStraightMap4 q.1 q.2 := by
  unfold CoarseFlux.dens pin
  refine cmul (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    SU2.continuous_normTrace.comp ?_))) ((weight_cont β).comp continuous_snd)
  exact (((continuous_apply e).comp continuous_fst).inv).mul
    ((continuous_apply e).comp (continuous_block.comp continuous_snd))

lemma continuous_dens_integral (β lam : ℝ) {H : Fine L T → ℝ} (hH : Continuous H) :
    Continuous fun V : Config4 L T =>
      ∫ U, H U * dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := configHaar4 (2 * L) (2 * T)) (s := Set.univ)
    (f := fun (V : Config4 L T) (U : Fine L T) => H U * dens β lam coarseStraightMap4 V U)
    (cmul (hH.comp continuous_snd) (continuous_dens_pair β lam)) isCompact_univ
  simpa using h

lemma continuous_condExpect (β lam : ℝ) {H : Fine L T → ℝ} (hH : Continuous H) :
    Continuous fun V : Config4 L T => condWilsonExpect4 β lam coarseStraightMap4 V H := by
  simp_rw [← cond_E β lam continuous_block]
  change Continuous fun V => (∫ U, dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T))⁻¹ *
    ∫ U, H U * dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T)
  have h1 := continuous_dens_integral (L := L) (T := T) β lam (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at h1
  exact (h1.inv₀ fun V => (dens_int_pos β lam continuous_block V).ne').mul
    (continuous_dens_integral β lam hH)

lemma partition_eq (β lam : ℝ) (V : Config4 L T) : condWilsonPartition4 β lam coarseStraightMap4 V =
    (su2VMNorm lam)⁻¹ ^ Fintype.card (Link4 L T) *
      ∫ U, dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T) := by
  unfold condWilsonPartition4
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [kernel_eq]; unfold CoarseFlux.dens; ring

lemma continuous_density (β lam : ℝ) :
    Continuous (coarseWilsonDensity4 (L := L) (T := T) β lam coarseStraightMap4) := by
  unfold coarseWilsonDensity4
  simp_rw [partition_eq]
  have h1 := continuous_dens_integral (L := L) (T := T) β lam (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at h1
  exact (continuous_const.mul h1).div_const _

def gradient (β lam : ℝ) (F : Fine L T → ℝ) (e : Link4 L T) (a : Fin 3) (V : Config4 L T) : ℝ :=
  condWilsonExpect4 β lam coarseStraightMap4 V
      (fun U => F U * (lam * su2Im ((V e)⁻¹ * coarseStraightMap4 U e) a)) -
    condWilsonExpect4 β lam coarseStraightMap4 V F *
      condWilsonExpect4 β lam coarseStraightMap4 V
        fun U => lam * su2Im ((V e)⁻¹ * coarseStraightMap4 U e) a

lemma continuous_condExpect_pair (β lam : ℝ) {H : Config4 L T → Fine L T → ℝ}
    (hH : Continuous fun q : Config4 L T × Fine L T => H q.1 q.2) :
    Continuous fun V : Config4 L T => condWilsonExpect4 β lam coarseStraightMap4 V (H V) := by
  simp_rw [← cond_E β lam continuous_block]
  change Continuous fun V => (∫ U, dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T))⁻¹ *
    ∫ U, H V U * dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T)
  have h1 := continuous_dens_integral (L := L) (T := T) β lam (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at h1
  have h2 := continuous_parametric_integral_of_continuous
    (μ := configHaar4 (2 * L) (2 * T)) (s := Set.univ)
    (f := fun (V : Config4 L T) (U : Fine L T) => H V U * dens β lam coarseStraightMap4 V U)
    (cmul hH (continuous_dens_pair β lam)) isCompact_univ
  rw [Measure.restrict_univ] at h2
  exact (h1.inv₀ fun V => (dens_int_pos β lam continuous_block V).ne').mul h2

lemma continuous_source_pair (lam : ℝ) (e : Link4 L T) (a : Fin 3) :
    Continuous fun q : Config4 L T × Fine L T =>
      lam * su2Im ((q.1 e)⁻¹ * coarseStraightMap4 q.2 e) a :=
  continuous_const.mul ((continuous_su2Im a).comp
    ((((continuous_apply e).comp continuous_fst).inv).mul
      ((continuous_apply e).comp (continuous_block.comp continuous_snd))))

lemma hasDerivAt_of_shift (φ : ℝ → ℝ) {d t : ℝ} (h : HasDerivAt (fun s => φ (t + s)) d 0) :
    HasDerivAt φ d t := by
  have k := HasDerivAt.comp_sub_const (f := fun s => φ (t + s)) t t (by simpa using h)
  simpa using k

lemma condExpect_hasDeriv (β lam : ℝ) {F : Fine L T → ℝ} (hF : Continuous F) (e : Link4 L T)
    (a : Fin 3) : HasLinkLeftDeriv e a (fun V => condWilsonExpect4 β lam coarseStraightMap4 V F)
      (gradient β lam F e a) := by
  have cs := continuous_source_pair (L := L) (T := T) lam e a
  refine ⟨continuous_condExpect β lam hF, ?_, fun V t => ?_⟩
  · exact (continuous_condExpect_pair β lam (cmul (hF.comp continuous_snd) cs)).sub
      ((continuous_condExpect β lam hF).mul (continuous_condExpect_pair β lam cs))
  · obtain ⟨V', hV'⟩ : ∃ V', V' = Function.update V e (V e * su2ExpAxis a t) := ⟨_, rfl⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s => condWilsonExpect4 β lam coarseStraightMap4
      (Function.update V e (V e * su2ExpAxis a s)) F := ⟨_, rfl⟩
    have h := condWilsonExpect4_coarse_deriv_eq_cov β lam continuous_block V' e a hF
    have e1 : (fun s => condWilsonExpect4 β lam coarseStraightMap4
        (Function.update V' e (V' e * su2ExpAxis a s)) F) = fun s => φ (t + s) := by
      funext s
      rw [hφ, hV', Function.update_self, Function.update_idem, mul_assoc, su2ExpAxis_add]
    rw [e1] at h
    have h2 := hasDerivAt_of_shift φ h
    rw [← hφ, ← hV']
    refine h2.congr_deriv ?_
    unfold condWilsonCov4 gradient
    have cg : Continuous fun U : Fine L T => lam * su2Im ((V' e)⁻¹ * coarseStraightMap4 U e) a :=
      cs.comp (continuous_const.prodMk continuous_id)
    simp_rw [← cond_E β lam continuous_block]
    set P := cond β lam continuous_block V'
    set c := P.E F
    set d := P.E fun U => lam * su2Im ((V' e)⁻¹ * coarseStraightMap4 U e) a
    have one : ∀ r : ℝ, P.E (fun _ => r) = r := cond_one β lam continuous_block V'
    have e2 : (fun U => (F U - c) * (lam * su2Im ((V' e)⁻¹ * coarseStraightMap4 U e) a - d)) =
        fun U => (F U * (lam * su2Im ((V' e)⁻¹ * coarseStraightMap4 U e) a) -
          c * (lam * su2Im ((V' e)⁻¹ * coarseStraightMap4 U e) a)) - d * (F U - c) :=
      funext fun _ => by ring
    rw [e2, P.sub (csub (cmul hF cg) (csmul c cg)) (csmul d (csub hF continuous_const)),
      P.sub (cmul hF cg) (csmul c cg),
      P.smul c (fun U => lam * su2Im ((V' e)⁻¹ * coarseStraightMap4 U e) a),
      P.smul d (fun U => F U - c), P.sub hF continuous_const, one, sub_self, mul_zero, sub_zero]

lemma gradient_sq_sum_le {β lam γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) {V : Config4 L T}
    (gap : ConditionalGap β lam V γ) {F : Fine L T → ℝ}
    {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : Invariant F) :
    ∑ e, ∑ a, gradient β lam F e a V ^ 2 ≤ (1 + 72 * β / γ) ^ 2 *
      condWilsonExpect4 β lam coarseStraightMap4 V fun U => ∑ e, ∑ b, XF e b U ^ 2 := by
  have h := coarse_gradient_le hβ hγ gap hF inv
  have e1 : ∀ e a, deriv (fun s => condWilsonExpect4 β lam coarseStraightMap4
      (Function.update V e (V e * su2ExpAxis a s)) F) 0 = gradient β lam F e a V := fun e a => by
    have k := (condExpect_hasDeriv β lam (hF (0, 0) 0).1 e a).2.2 V 0
    rw [su2ExpAxis_zero, mul_one, Function.update_eq_self] at k
    exact k.deriv
  simpa only [e1] using h

def GaugeInvariant {M N : ℕ} [NeZero M] [NeZero N] (F : Config4 M N → ℝ) : Prop :=
  ∀ g U, F (gaugeTransform4 g U) = F U

lemma condExpect_gaugeInvariant (β lam : ℝ) {F : Fine L T → ℝ} (inv : GaugeInvariant F) :
    GaugeInvariant fun V : Config4 L T => condWilsonExpect4 β lam coarseStraightMap4 V F := by
  intro k V
  obtain ⟨g, hg⟩ := (coarseStraightMap4_continuous_and_gauge_covariant L T).2.1 k
  have h1 : ∀ U, dens β lam coarseStraightMap4 (gaugeTransform4 k V) (gaugeTransform4 g U) =
      dens β lam coarseStraightMap4 V U := fun U => by
    unfold CoarseFlux.dens pin wilsonWeight4
    rw [wilsonAction4_gauge_invariant, hg]
    congr 3
    refine Finset.sum_congr rfl fun e _ => ?_
    have e1 : (gaugeTransform4 k V e)⁻¹ * gaugeTransform4 k (coarseStraightMap4 U) e =
        k (stepSite4 e.1 e.2) * ((V e)⁻¹ * coarseStraightMap4 U e) * (k (stepSite4 e.1 e.2))⁻¹ := by
      unfold gaugeTransform4; group
    rw [e1, SU2.normTrace_conj]
  have h2 : ∀ H : Fine L T → ℝ, GaugeInvariant H →
      ∫ U, H U * dens β lam coarseStraightMap4 (gaugeTransform4 k V) U ∂configHaar4 (2 * L) (2 * T) =
        ∫ U, H U * dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T) := fun H hH => by
    rw [← (measurePreserving_gaugeTransform4 g).integral_comp
      (gaugeTransform4Equiv g).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change H (gaugeTransform4 g U) *
      CoarseFlux.dens β lam coarseStraightMap4 (gaugeTransform4 k V) (gaugeTransform4 g U) = _
    rw [h1, hH]
  have h3 := h2 (fun _ => 1) fun _ _ => rfl
  simp only [one_mul] at h3
  simp only [← cond_E β lam continuous_block]
  change (∫ U, dens β lam coarseStraightMap4 (gaugeTransform4 k V) U ∂configHaar4 (2 * L) (2 * T))⁻¹ *
    ∫ U, F U * dens β lam coarseStraightMap4 (gaugeTransform4 k V) U ∂configHaar4 (2 * L) (2 * T) =
    (∫ U, dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T))⁻¹ *
    ∫ U, F U * dens β lam coarseStraightMap4 V U ∂configHaar4 (2 * L) (2 * T)
  rw [h3, h2 F inv]

def CoarseGap (L T : ℕ) [NeZero L] [NeZero T] (β lam C : ℝ) : Prop :=
  ∀ (G : Config4 L T → ℝ) (XG : Link4 L T → Fin 3 → Config4 L T → ℝ),
    (∀ e a, HasLinkLeftDeriv e a G (XG e a)) → GaugeInvariant G →
      ∫ V, coarseWilsonDensity4 β lam coarseStraightMap4 V *
          (G V - ∫ V', coarseWilsonDensity4 β lam coarseStraightMap4 V' * G V' ∂configHaar4 L T) ^ 2
          ∂configHaar4 L T ≤
        C * ∫ V, coarseWilsonDensity4 β lam coarseStraightMap4 V * ∑ e, ∑ a, XG e a V ^ 2
          ∂configHaar4 L T

theorem scale_step {β lam γ C : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hC : 0 ≤ C)
    (gap : ∀ V : Config4 L T, ConditionalGap β lam V γ) (coarse : CoarseGap L T β lam C)
    {F : Fine L T → ℝ} {XF : Link4 (2 * L) (2 * T) → Fin 3 → Fine L T → ℝ}
    (hF : ∀ e b, HasLinkLeftDeriv e b F (XF e b)) (inv : GaugeInvariant F) :
    wilsonVar4 (2 * L) (2 * T) β F ≤ (1 / γ + (1 + 72 * β / γ) ^ 2 * C) *
      wilsonExpect4 (2 * L) (2 * T) β fun U => ∑ e, ∑ b, XF e b U ^ 2 := by
  have cF := (hF (0, 0) 0).1
  have cD : Continuous fun U : Fine L T => ∑ e, ∑ b, XF e b U ^ 2 :=
    continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun b _ => ((hF e b).2.1).pow 2
  have inv' : Invariant F := fun g _ U => inv g U
  have dis := bare_wilson4D_exact_soft_blocking_disintegration L T β lam continuous_block
  have pos : ∀ V : Config4 L T, 0 < coarseWilsonDensity4 β lam coarseStraightMap4 V := dis.1.2.1
  have cw := continuous_density (L := L) (T := T) β lam
  have int : ∀ {H : Config4 L T → ℝ}, Continuous H → Integrable H (configHaar4 L T) := fun h =>
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set w := coarseWilsonDensity4 (L := L) (T := T) β lam coarseStraightMap4
  set D := fun U : Fine L T => ∑ e, ∑ b, XF e b U ^ 2
  set E := fun (V : Config4 L T) (H : Fine L T → ℝ) => condWilsonExpect4 β lam coarseStraightMap4 V H
  have towerF := (dis.2.2 cF).1
  have towerD := (dis.2.2 cD).1
  have cE := continuous_condExpect (L := L) (T := T) β lam cF
  have cED := continuous_condExpect (L := L) (T := T) β lam cD
  have cVar : Continuous fun V : Config4 L T => condWilsonVar4 β lam coarseStraightMap4 V F := by
    unfold condWilsonVar4
    exact continuous_condExpect_pair β lam
      (((cF.comp continuous_snd).sub (cE.comp continuous_fst)).pow 2)
  have first : ∫ V, w V * condWilsonVar4 β lam coarseStraightMap4 V F ∂configHaar4 L T ≤
      (1 / γ) * wilsonExpect4 (2 * L) (2 * T) β D := by
    rw [← towerD, ← integral_const_mul]
    refine integral_mono (int (cw.mul cVar)) (int (continuous_const.mul (cw.mul cED))) fun V => ?_
    calc w V * condWilsonVar4 β lam coarseStraightMap4 V F
        ≤ w V * ((1 / γ) * condWilsonExpect4 β lam coarseStraightMap4 V D) :=
          mul_le_mul_of_nonneg_left (gap V F XF hF inv') (pos V).le
      _ = _ := by ring
  have cgrad : Continuous fun V : Config4 L T => ∑ e, ∑ a, gradient β lam F e a V ^ 2 :=
    continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
      ((condExpect_hasDeriv β lam cF e a).2.1).pow 2
  have second : ∫ V, w V * (condWilsonExpect4 β lam coarseStraightMap4 V F -
      wilsonExpect4 (2 * L) (2 * T) β F) ^ 2 ∂configHaar4 L T ≤
      (1 + 72 * β / γ) ^ 2 * C * wilsonExpect4 (2 * L) (2 * T) β D := by
    have h := coarse _ _ (condExpect_hasDeriv β lam cF) (condExpect_gaugeInvariant β lam inv)
    rw [towerF] at h
    refine h.trans ?_
    rw [← towerD]
    calc C * ∫ V, w V * ∑ e, ∑ a, gradient β lam F e a V ^ 2 ∂configHaar4 L T
        ≤ C * ∫ V, (1 + 72 * β / γ) ^ 2 *
            (w V * condWilsonExpect4 β lam coarseStraightMap4 V D) ∂configHaar4 L T := by
          refine mul_le_mul_of_nonneg_left (integral_mono (int (cw.mul cgrad))
            (int (continuous_const.mul (cw.mul cED))) fun V => ?_) hC
          calc w V * ∑ e, ∑ a, gradient β lam F e a V ^ 2
              ≤ w V * ((1 + 72 * β / γ) ^ 2 * condWilsonExpect4 β lam coarseStraightMap4 V D) :=
                mul_le_mul_of_nonneg_left (gradient_sq_sum_le hβ hγ (gap V) hF inv') (pos V).le
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring
  rw [(dis.2.2 cF).2]
  calc _ ≤ (1 / γ) * wilsonExpect4 (2 * L) (2 * T) β D +
        (1 + 72 * β / γ) ^ 2 * C * wilsonExpect4 (2 * L) (2 * T) β D := add_le_add first second
    _ = _ := by ring

end YMMassGap.WeakCoupling
