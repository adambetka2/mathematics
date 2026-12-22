module

public import MassGap.PlaquetteDecay.ChatterjeeSetup
public import MassGap.PlaquetteDecay.SpectralMeasure
public import MassGap.Lattice.Excitation.Variance
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory Set YMMassGap.Excitation

namespace YMMassGap.PlaquetteDecay

section PeriodicLinkRP

private lemma integrable_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def wilsonMaskedAction4 {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  wilsonOpenAction4Upper β U +
  wilsonOpenAction4Upper β (thetaLinkPlane hM U) +
  β * (∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
    if mask (s, μ) then
      SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3)
    else 0) +
  β * (∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
    SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3))

def wilsonMaskedWeight4 {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  Real.exp (wilsonMaskedAction4 hM mask β U)

def wilsonMaskedPartition4 (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) : ℝ :=
  ∫ U, wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)

def wilsonMaskedExpect4 (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) (F : Config4 L (2 * M) → ℝ) : ℝ :=
  (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
    ∫ U, F U * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)

lemma continuous_wilsonMaskedAction4 {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) :
    Continuous (wilsonMaskedAction4 hM mask β) := by
  unfold wilsonMaskedAction4
  have hθ_cont : Continuous (thetaLinkPlane (L := L) hM) := by
    refine continuous_pi fun e => ?_
    change Continuous (fun U : Config4 L (2 * M) => thetaLinkPlane hM U e)
    unfold thetaLinkPlane linkTimeReflect
    split_ifs
    · exact continuous_apply _
    · exact continuous_inv.comp (continuous_apply _)
  have h1 : Continuous (wilsonOpenAction4Upper (L := L) (M := M) β) :=
    continuous_wilsonOpenAction4Upper β
  have h2 : Continuous (fun U : Config4 L (2 * M) => wilsonOpenAction4Upper β (thetaLinkPlane hM U)) :=
    h1.comp hθ_cont
  have h3 : Continuous (fun U : Config4 L (2 * M) =>
      β * ∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        if mask (s, μ) then
          SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3)
        else 0) :=
    continuous_const.mul (continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun μ _ => by
      split_ifs
      · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 _ _ _)
      · exact continuous_const)
  have h4 : Continuous (fun U : Config4 L (2 * M) =>
      β * ∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3)) :=
    continuous_const.mul (continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun μ _ =>
      SU2.continuous_normTrace.comp (continuous_plaquetteHol4 _ _ _))
  exact ((h1.add h2).add h3).add h4

lemma wilsonMaskedPartition4_pos (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) :
    0 < wilsonMaskedPartition4 L M hM mask β := by
  unfold wilsonMaskedPartition4 wilsonMaskedWeight4
  have hcont : Continuous (fun U : Config4 L (2 * M) => Real.exp (wilsonMaskedAction4 hM mask β U)) :=
    Real.continuous_exp.comp (continuous_wilsonMaskedAction4 hM mask β)
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hint : Integrable (fun U : Config4 L (2 * M) => Real.exp (wilsonMaskedAction4 hM mask β U))
      (configHaar4 L (2 * M)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ _U : Config4 L (2 * M), Real.exp (wilsonMaskedAction4 hM mask β U₀) ∂configHaar4 L (2 * M) ≤
      ∫ U : Config4 L (2 * M), Real.exp (wilsonMaskedAction4 hM mask β U) ∂configHaar4 L (2 * M) :=
    integral_mono (integrable_const _) hint fun U => hmin (Set.mem_univ U)
  have hconst : ∫ _U : Config4 L (2 * M), Real.exp (wilsonMaskedAction4 hM mask β U₀)
      ∂configHaar4 L (2 * M) = Real.exp (wilsonMaskedAction4 hM mask β U₀) := by simp
  linarith [Real.exp_pos (wilsonMaskedAction4 hM mask β U₀)]

lemma wilsonMaskedAction4_true_eq {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) :
    wilsonMaskedAction4 hM (fun _ => true) β U = wilsonAction4 β U := by
  unfold wilsonMaskedAction4
  simp only [↓reduceIte]
  have hopen : wilsonOpenAction4Upper β U + wilsonOpenAction4Upper β (thetaLinkPlane hM U) +
      β * ∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3) =
      wilsonOpenAction4 β U :=
    (wilsonOpenAction4_split hM β U).symm
  rw [hopen]
  unfold wilsonOpenAction4 wilsonAction4
  rw [← mul_add]
  congr 1
  have hwrap :
      (∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩)
          ⟨μ.val, by omega⟩ 3)) =
      ∑ x : Site4 L (2 * M), ∑ p ∈ plaqPairs4,
        if ¬(p.2.val < 3 ∨ x.2.2.2.val < 2 * M - 1) then
          SU2.normTrace (plaquetteHol4 U x p.1 p.2)
        else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ (μ : Fin 4),
        (∑ x : Site4 L (2 * M),
          if ¬x.2.2.2.val < 2 * M - 1 then SU2.normTrace (plaquetteHol4 U x μ 3) else 0) =
        ∑ s : Fin L × Fin L × Fin L,
          SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) μ 3) := by
      intro μ
      let tLast : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
      have hif : ∀ x : Site4 L (2 * M),
          (if ¬x.2.2.2.val < 2 * M - 1 then SU2.normTrace (plaquetteHol4 U x μ 3) else 0) =
          if x.2.2.2 = tLast then SU2.normTrace (plaquetteHol4 U x μ 3) else 0 := fun x => by
        have hlt := x.2.2.2.isLt
        exact if_congr ⟨fun h => Fin.ext (by dsimp only [tLast]; omega),
          fun h => by rw [h]; dsimp only [tLast]; omega⟩ rfl rfl
      simp_rw [hif]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [Finset.sum_ite_eq', tLast]
    have hplaq_list : plaqPairs4 =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [hplaq_list]
    have hm1 : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm2 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm3 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm4 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset _) := by decide
    have hm5 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset _) := by decide
    simp_rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
    have h01 : ((1 : Fin 4).val < 3) := by decide
    have h02 : ((2 : Fin 4).val < 3) := by decide
    have h03 : ¬((3 : Fin 4).val < 3) := by decide
    simp only [h01, h02, h03, true_or, false_or, not_true_eq_false, ↓reduceIte,
      Finset.sum_add_distrib, zero_add, hinner]
    simp_rw [Fin.sum_univ_three]
    have hfin0 : (⟨(0 : Fin 3).val, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨(1 : Fin 3).val, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨(2 : Fin 3).val, by omega⟩ : Fin 4) = 2 := rfl
    simp only [hfin0, hfin1, hfin2, add_assoc]
  rw [hwrap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

lemma thetaLinkPlane_involutive {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) :
    thetaLinkPlane hM (thetaLinkPlane hM U) = U :=
  (linkTimeReflectEquiv (thetaLinkTime hM) (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)).left_inv U

lemma wilsonMaskedAction4_thetaLinkPlane {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) (U : Config4 L (2 * M)) :
    wilsonMaskedAction4 hM mask β (thetaLinkPlane hM U) = wilsonMaskedAction4 hM mask β U := by
  unfold wilsonMaskedAction4
  rw [thetaLinkPlane_involutive hM U]
  have hseam1 : ∀ (s : Fin L × Fin L × Fin L) (μ : Fin 3),
      SU2.normTrace (plaquetteHol4 (thetaLinkPlane hM U)
        (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3) =
      SU2.normTrace (plaquetteHol4 U
        (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3) := by
    intro s μ
    rw [thetaLinkPlane, normTrace_plaquetteHol4_linkTimeReflect_temporal (thetaLinkTime_step hM) U _ μ.isLt]
    congr 2
    apply Prod.ext; rfl; apply Prod.ext; rfl; apply Prod.ext; rfl
    apply Fin.ext
    change 2 * M - 1 - (M - 1 + 1) % (2 * M) = M - 1
    rw [show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]; omega
  have hseam2 : ∀ (s : Fin L × Fin L × Fin L) (μ : Fin 3),
      SU2.normTrace (plaquetteHol4 (thetaLinkPlane hM U)
        (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3) =
      SU2.normTrace (plaquetteHol4 U
        (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3) := by
    intro s μ
    rw [thetaLinkPlane, normTrace_plaquetteHol4_linkTimeReflect_temporal (thetaLinkTime_step hM) U _ μ.isLt]
    congr 2
    apply Prod.ext; rfl; apply Prod.ext; rfl; apply Prod.ext; rfl
    apply Fin.ext
    change 2 * M - 1 - (2 * M - 1 + 1) % (2 * M) = 2 * M - 1
    rw [show 2 * M - 1 + 1 = 2 * M by omega, Nat.mod_self]; omega
  simp_rw [hseam1, hseam2]
  ring

private lemma integral_configHaar4_upper_rp {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    {G : Config4 L (2 * M) → ℝ} (hG_meas : Measurable G) (hG_bd : ∃ C : ℝ, ∀ U, |G U| ≤ C)
    (hG_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → G U = G V) :
    0 ≤ ∫ U : Config4 L (2 * M), G U * G (thetaLinkPlane hM U) ∂configHaar4 L (2 * M) := by
  have hdisjUL : ∀ e : Link4 L (2 * M), ¬(isOpenUpperLink e ∧ isOpenLowerLink e) := by
    intro e ⟨hu, hl⟩; unfold isOpenUpperLink at hu; unfold isOpenLowerLink at hl; omega
  let σ : { e : Link4 L (2 * M) // isOpenUpperLink e } ≃
      { e : Link4 L (2 * M) // isOpenLowerLink e } :=
    { toFun := fun ⟨e, he⟩ =>
        ⟨if e.2.val < 3 then (siteTimeReflect (thetaLinkTime hM) e.1, e.2)
          else (siteTimeReflect (thetaLinkTime hM) (stepSite4 e.1 3), 3), by
          by_cases hμ : e.2.val < 3
          · simp only [hμ, ↓reduceIte]; left; refine ⟨hμ, ?_⟩
            unfold isOpenUpperLink at he
            have hge : M ≤ e.1.2.2.2.val := by omega
            change 2 * M - 1 - e.1.2.2.2.val < M; omega
          · simp only [hμ, ↓reduceIte]; right; refine ⟨by simp, ?_⟩
            unfold isOpenUpperLink at he
            have hbd : M ≤ e.1.2.2.2.val ∧ e.1.2.2.2.val < 2 * M - 1 := by omega
            change 2 * M - 1 - (e.1.2.2.2.val + 1) % (2 * M) + 1 < M
            rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M)]; omega⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨if e.2.val < 3 then (siteTimeReflect (thetaLinkTime hM) e.1, e.2)
          else (siteTimeReflect (thetaLinkTime hM) (stepSite4 e.1 3), 3), by
          by_cases hμ : e.2.val < 3
          · simp only [hμ, ↓reduceIte]; left; refine ⟨hμ, ?_⟩
            unfold isOpenLowerLink at he
            have hlt : e.1.2.2.2.val < M := by omega
            change M ≤ 2 * M - 1 - e.1.2.2.2.val; omega
          · simp only [hμ, ↓reduceIte]; right; refine ⟨by simp, ?_⟩
            unfold isOpenLowerLink at he
            have hlt : e.1.2.2.2.val + 1 < M := by omega
            change M ≤ 2 * M - 1 - (e.1.2.2.2.val + 1) % (2 * M) ∧
              2 * M - 1 - (e.1.2.2.2.val + 1) % (2 * M) < 2 * M - 1
            rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M)]; omega⟩
      left_inv := fun ⟨⟨x, μ⟩, _⟩ => by
        apply Subtype.ext
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
        · have hμ3 : μ = 3 := Fin.ext (by omega); subst hμ3
          simp [stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
            siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
      right_inv := fun ⟨⟨x, μ⟩, _⟩ => by
        apply Subtype.ext
        by_cases hμ : μ.val < 3
        · simp [hμ, siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
        · have hμ3 : μ = 3 := Fin.ext (by omega); subst hμ3
          simp [stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
            siteTimeReflect_involutive (thetaLinkTime_involutive hM)] }
  let ψ : { e : Link4 L (2 * M) // isOpenUpperLink e } → (SU2 ≃ᵐ SU2) :=
    fun e => if e.1.2.val < 3 then MeasurableEquiv.refl SU2 else su2InvEquiv
  have hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar := fun e => by
    dsimp only [ψ]; split_ifs
    · exact MeasurePreserving.id su2Haar
    · exact measurePreserving_su2Haar_inv
  let θCore : Config4 L (2 * M) → Config4 L (2 * M) := fun U e =>
    if isOpenUpperLink e ∨ isOpenLowerLink e then thetaLinkPlane hM U e else U e
  have hG_theta : ∀ U, G (thetaLinkPlane hM U) = G (θCore U) := fun U =>
    hG_dep _ _ fun e hu => by simp [θCore, hu]
  have hG_eq : (fun U => G U * G (thetaLinkPlane hM U)) = fun U => G U * G (θCore U) := by
    funext U; rw [hG_theta]
  rw [hG_eq]
  have hG_dep' : ∀ U V, (∀ e, ¬isOpenLowerLink e → U e = V e) → G U = G V :=
    fun U V hUV => hG_dep U V fun e hu => hUV e fun hl => hdisjUL e ⟨hu, hl⟩
  refine integral_piHaar_reflection_nonneg isOpenUpperLink isOpenLowerLink hdisjUL σ ψ hψ
    θCore ?_ ?_ ?_ hG_meas hG_bd hG_dep'
  · intro U e hnu hnl; simp [θCore, hnu, hnl]
  · intro U ⟨⟨x, μ⟩, he⟩
    by_cases hμ : μ.val < 3
    · simp [θCore, he, thetaLinkPlane, linkTimeReflect, ψ, σ, hμ]
    · simp [θCore, he, thetaLinkPlane, linkTimeReflect, ψ, σ, hμ, su2InvEquiv]
  · intro U ⟨⟨x, μ⟩, he⟩
    have hlow : isOpenLowerLink (σ ⟨(x, μ), he⟩).1 := (σ ⟨(x, μ), he⟩).2
    have hθ : θCore U (σ ⟨(x, μ), he⟩).1 = thetaLinkPlane hM U (σ ⟨(x, μ), he⟩).1 := by
      simp [θCore, hlow]
    rw [hθ]
    by_cases hμ : μ.val < 3
    · simp [thetaLinkPlane, linkTimeReflect, ψ, σ, hμ,
        siteTimeReflect_involutive (thetaLinkTime_involutive hM)]
    · have hμ3 : μ = 3 := Fin.ext (by omega); subst hμ3
      simp [thetaLinkPlane, linkTimeReflect, ψ, σ, su2InvEquiv,
        stepSite4_siteTimeReflect_step3 (thetaLinkTime_step hM),
        siteTimeReflect_involutive (thetaLinkTime_involutive hM)]

private def twoSeamGaugeSite {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (x : Site4 L (2 * M)) : SU2 :=
  if x.2.2.2.val = 0 then
    (U ((x.1, x.2.1, x.2.2.1, ⟨2 * M - 1, by omega⟩), 3))⁻¹
  else
    U ((x.1, x.2.1, x.2.2.1, ⟨M - 1, by omega⟩), 3)

private lemma twoSeam_not_lower {L M : ℕ} (hM2 : 2 ≤ M) (s : Fin L × Fin L × Fin L) :
    ¬isOpenLowerLink (L := L) (M := M) ((s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩), 3) ∧
    ¬isOpenLowerLink (L := L) (M := M) ((s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩), 3) := by
  constructor
  · intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only at h1; exact absurd h1 (by decide)
    · dsimp only at h2; omega
  · intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only at h1; exact absurd h1 (by decide)
    · dsimp only at h2; omega

private def twoSeamEquiv {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)] :
    Config4 L (2 * M) ≃ᵐ Config4 L (2 * M) :=
  piTriangularEquiv isOpenLowerLink
    (fun U e => twoSeamGaugeSite hM2 U e.1)
    (fun U e => (twoSeamGaugeSite hM2 U (stepSite4 e.1 e.2))⁻¹)
    (fun e => by
      dsimp only [twoSeamGaugeSite]; split_ifs
      · exact continuous_inv.measurable.comp (measurable_pi_apply _)
      · exact measurable_pi_apply _)
    (fun e => by
      dsimp only [twoSeamGaugeSite]; split_ifs
      · exact continuous_inv.measurable.comp (continuous_inv.measurable.comp (measurable_pi_apply _))
      · exact continuous_inv.measurable.comp (measurable_pi_apply _))
    (fun U V hUV => by
      funext e; dsimp only [twoSeamGaugeSite]; split_ifs
      · rw [hUV _ (twoSeam_not_lower hM2 (e.1.1, e.1.2.1, e.1.2.2.1)).2]
      · rw [hUV _ (twoSeam_not_lower hM2 (e.1.1, e.1.2.1, e.1.2.2.1)).1])
    (fun U V hUV => by
      funext e; dsimp only [twoSeamGaugeSite]; split_ifs
      · rw [hUV _ (twoSeam_not_lower hM2 ((stepSite4 e.1 e.2).1, (stepSite4 e.1 e.2).2.1,
          (stepSite4 e.1 e.2).2.2.1)).2]
      · rw [hUV _ (twoSeam_not_lower hM2 ((stepSite4 e.1 e.2).1, (stepSite4 e.1 e.2).2.1,
          (stepSite4 e.1 e.2).2.2.1)).1])

private lemma measurePreserving_twoSeamEquiv {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)] :
    MeasurePreserving (twoSeamEquiv (L := L) hM2) (configHaar4 L (2 * M)) (configHaar4 L (2 * M)) :=
  measurePreserving_piTriangularEquiv ..

private lemma twoSeamEquiv_upper {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (e : Link4 L (2 * M)) (hu : isOpenUpperLink e) :
    twoSeamEquiv hM2 U e = U e := by
  have hnl : ¬isOpenLowerLink e := by
    unfold isOpenUpperLink at hu; unfold isOpenLowerLink; omega
  simp [twoSeamEquiv, piTriangularEquiv, hnl]

private lemma twoSeamEquiv_lower {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (e : Link4 L (2 * M)) (hl : isOpenLowerLink e) :
    twoSeamEquiv hM2 U e = gaugeTransform4 (twoSeamGaugeSite hM2 U) U e := by
  simp [twoSeamEquiv, piTriangularEquiv, gaugeTransform4, hl]

private lemma twoSeamEquiv_theta_upper {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (e : Link4 L (2 * M)) (hu : isOpenUpperLink e) :
    thetaLinkPlane (by omega : 1 ≤ M) (twoSeamEquiv hM2 U) e =
      thetaLinkPlane (by omega : 1 ≤ M) (gaugeTransform4 (twoSeamGaugeSite hM2 U) U) e := by
  rcases e with ⟨x, μ⟩
  by_cases hμ : μ.val < 3
  · have hge : M ≤ x.2.2.2.val := by unfold isOpenUpperLink at hu; dsimp only at hu; omega
    have hlt := x.2.2.2.isLt
    have hl : isOpenLowerLink (siteTimeReflect (thetaLinkTime (by omega : 1 ≤ M)) x, μ) := by
      left; refine ⟨hμ, ?_⟩; change 2 * M - 1 - x.2.2.2.val < M; omega
    simp only [thetaLinkPlane, linkTimeReflect, hμ, ↓reduceIte, twoSeamEquiv_lower hM2 U _ hl]
  · have hμ3 : μ = 3 := Fin.ext (by omega); subst hμ3
    have h3 : ¬((3 : Fin 4).val < 3) := by decide
    have hbd : M ≤ x.2.2.2.val ∧ x.2.2.2.val < 2 * M - 1 := by
      unfold isOpenUpperLink at hu; dsimp only at hu; omega
    have hl : isOpenLowerLink (siteTimeReflect (thetaLinkTime (by omega : 1 ≤ M)) (stepSite4 x 3), 3) := by
      right; refine ⟨h3, ?_⟩
      change 2 * M - 1 - (x.2.2.2.val + 1) % (2 * M) + 1 < M
      rw [Nat.mod_eq_of_lt (by omega : x.2.2.2.val + 1 < 2 * M)]; omega
    simp only [thetaLinkPlane, linkTimeReflect, h3, ↓reduceIte, twoSeamEquiv_lower hM2 U _ hl]

private lemma twoSeamEquiv_seam1_plaq {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (s : Fin L × Fin L × Fin L) (μ : Fin 3) :
    SU2.normTrace (plaquetteHol4 (twoSeamEquiv hM2 U)
      (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3) =
    SU2.inner
      (U ((s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩), ⟨μ.val, by omega⟩))
      (U ((s.1, s.2.1, s.2.2, ⟨M, by omega⟩), ⟨μ.val, by omega⟩)) := by
  let x : Site4 L (2 * M) := (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩)
  let μ4 : Fin 4 := ⟨μ.val, by omega⟩
  have hμ4 : μ4.val < 3 := μ.isLt
  have hxμ_time : (stepSite4 x μ4).2.2.2 = ⟨M - 1, by omega⟩ := by fin_cases μ <;> rfl
  have hx3 : stepSite4 x 3 = (s.1, s.2.1, s.2.2, ⟨M, by omega⟩) := by
    apply Prod.ext; rfl; apply Prod.ext; rfl; apply Prod.ext; rfl
    apply Fin.ext; change (M - 1 + 1) % (2 * M) = M
    rw [show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt (by omega)]
  have hl1 : isOpenLowerLink (x, μ4) := Or.inl ⟨hμ4, by change M - 1 < M; omega⟩
  have hnl2 : ¬isOpenLowerLink (stepSite4 x μ4, 3) := by
    intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only at h1; exact absurd h1 (by decide)
    · dsimp only at h2; rw [hxμ_time] at h2; change (M - 1) + 1 < M at h2; omega
  have hu3 : isOpenUpperLink (stepSite4 x 3, μ4) := Or.inl ⟨hμ4, by rw [hx3]⟩
  have hnl4 : ¬isOpenLowerLink (x, 3) := (twoSeam_not_lower hM2 s).1
  have hne0 : (M - 1 : ℕ) ≠ 0 := by omega
  have hg1 : twoSeamGaugeSite hM2 U x = U (x, 3) := by
    simp [twoSeamGaugeSite, x, hne0]
  have hg2 : twoSeamGaugeSite hM2 U (stepSite4 x μ4) = U (stepSite4 x μ4, 3) := by
    have hval0 : (stepSite4 x μ4).2.2.2.val ≠ 0 := by rw [hxμ_time]; exact hne0
    simp only [twoSeamGaugeSite, hval0, ↓reduceIte]
    congr 1; apply Prod.ext
    · rcases h : stepSite4 x μ4 with ⟨a0, a1, a2, a3⟩
      have ha3 : a3 = ⟨M - 1, by omega⟩ := by rw [← hxμ_time, h]
      subst ha3; rfl
    · rfl
  have he1 : twoSeamEquiv hM2 U (x, μ4) = U (x, 3) * U (x, μ4) * (U (stepSite4 x μ4, 3))⁻¹ := by
    rw [twoSeamEquiv_lower hM2 U _ hl1, gaugeTransform4, hg1, hg2]
  have he2 : twoSeamEquiv hM2 U (stepSite4 x μ4, 3) = U (stepSite4 x μ4, 3) := by
    simp [twoSeamEquiv, piTriangularEquiv, hnl2]
  have he3 : twoSeamEquiv hM2 U (stepSite4 x 3, μ4) = U (stepSite4 x 3, μ4) :=
    twoSeamEquiv_upper hM2 U _ hu3
  have he4 : twoSeamEquiv hM2 U (x, 3) = U (x, 3) := by
    simp [twoSeamEquiv, piTriangularEquiv, hnl4]
  have hhol : plaquetteHol4 (twoSeamEquiv hM2 U) x μ4 3 =
      U (x, 3) * (U (x, μ4) * (U (stepSite4 x 3, μ4))⁻¹) * (U (x, 3))⁻¹ := by
    simp only [plaquetteHol4, he1, he2, he3, he4]; group
  rw [hhol, SU2.normTrace_conj, SU2.normTrace_mul_inv, hx3]

private lemma twoSeamEquiv_seam2_plaq {L M : ℕ} [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (s : Fin L × Fin L × Fin L) (μ : Fin 3) :
    SU2.normTrace (plaquetteHol4 (twoSeamEquiv hM2 U)
      (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3) =
    SU2.inner
      (U ((s.1, s.2.1, s.2.2, ⟨0, by omega⟩), ⟨μ.val, by omega⟩))
      (U ((s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩), ⟨μ.val, by omega⟩)) := by
  let tLast : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
  let t0 : Fin (2 * M) := ⟨0, by omega⟩
  let x : Site4 L (2 * M) := (s.1, s.2.1, s.2.2, tLast)
  let μ4 : Fin 4 := ⟨μ.val, by omega⟩
  have hμ4 : μ4.val < 3 := μ.isLt
  have hxμ_time : (stepSite4 x μ4).2.2.2 = tLast := by fin_cases μ <;> rfl
  have hx3 : stepSite4 x 3 = (s.1, s.2.1, s.2.2, t0) := by
    apply Prod.ext; rfl; apply Prod.ext; rfl; apply Prod.ext; rfl
    apply Fin.ext; change (2 * M - 1 + 1) % (2 * M) = 0
    rw [show 2 * M - 1 + 1 = 2 * M by omega, Nat.mod_self]
  have hx3μ_time : (stepSite4 (stepSite4 x 3) μ4).2.2.2 = t0 := by
    rw [hx3]; fin_cases μ <;> rfl
  have hx3μ_spatial : ∀ y : Site4 L (2 * M),
      ((stepSite4 y μ4).1, (stepSite4 y μ4).2.1, (stepSite4 y μ4).2.2.1) =
      ((stepSite4 ((y.1, y.2.1, y.2.2.1, tLast) : Site4 L (2 * M)) μ4).1,
       (stepSite4 ((y.1, y.2.1, y.2.2.1, tLast) : Site4 L (2 * M)) μ4).2.1,
       (stepSite4 ((y.1, y.2.1, y.2.2.1, tLast) : Site4 L (2 * M)) μ4).2.2.1) := by
    intro y; fin_cases μ <;> rfl
  have hu1 : isOpenUpperLink (x, μ4) := Or.inl ⟨hμ4, by change M ≤ 2 * M - 1; omega⟩
  have hnl2 : ¬isOpenLowerLink (stepSite4 x μ4, 3) := by
    intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp only at h1; exact absurd h1 (by decide)
    · dsimp only at h2; rw [hxμ_time] at h2; change (2 * M - 1) + 1 < M at h2; omega
  have hl3 : isOpenLowerLink (stepSite4 x 3, μ4) := Or.inl ⟨hμ4, by rw [hx3]; change 0 < M; omega⟩
  have hnl4 : ¬isOpenLowerLink (x, 3) := (twoSeam_not_lower hM2 s).2
  have hg3 : twoSeamGaugeSite hM2 U (stepSite4 x 3) = (U (x, 3))⁻¹ := by
    rw [hx3]; simp [twoSeamGaugeSite, x, t0, tLast]
  have hg3μ : twoSeamGaugeSite hM2 U (stepSite4 (stepSite4 x 3) μ4) = (U (stepSite4 x μ4, 3))⁻¹ := by
    have hval0 : (stepSite4 (stepSite4 x 3) μ4).2.2.2.val = 0 := by rw [hx3μ_time]
    simp only [twoSeamGaugeSite, hval0, ↓reduceIte]
    congr 2; apply Prod.ext
    · have hsp := hx3μ_spatial (stepSite4 x 3)
      rw [hx3] at hsp
      rcases h1 : stepSite4 ((s.1, s.2.1, s.2.2, t0) : Site4 L (2 * M)) μ4 with ⟨a0, a1, a2, a3⟩
      rcases h2 : stepSite4 x μ4 with ⟨b0, b1, b2, b3⟩
      change ((stepSite4 ((s.1, s.2.1, s.2.2, t0) : Site4 L (2 * M)) μ4).1,
        (stepSite4 ((s.1, s.2.1, s.2.2, t0) : Site4 L (2 * M)) μ4).2.1,
        (stepSite4 ((s.1, s.2.1, s.2.2, t0) : Site4 L (2 * M)) μ4).2.2.1) = _ at hsp
      rw [h1] at hsp
      have hx_eq : ((s.1, s.2.1, s.2.2, tLast) : Site4 L (2 * M)) = x := rfl
      rw [hx_eq, h2] at hsp
      simp only [Prod.mk.injEq] at hsp
      have hb3 : b3 = tLast := by rw [← hxμ_time, h2]
      subst hb3
      rw [hx3, h1]
      exact Prod.ext hsp.1 (Prod.ext hsp.2.1 (Prod.ext hsp.2.2 rfl))
    · rfl
  have he1 : twoSeamEquiv hM2 U (x, μ4) = U (x, μ4) := twoSeamEquiv_upper hM2 U _ hu1
  have he2 : twoSeamEquiv hM2 U (stepSite4 x μ4, 3) = U (stepSite4 x μ4, 3) := by
    simp [twoSeamEquiv, piTriangularEquiv, hnl2]
  have he3 : twoSeamEquiv hM2 U (stepSite4 x 3, μ4) =
      (U (x, 3))⁻¹ * U (stepSite4 x 3, μ4) * ((U (stepSite4 x μ4, 3))⁻¹)⁻¹ := by
    rw [twoSeamEquiv_lower hM2 U _ hl3, gaugeTransform4, hg3, hg3μ]
  have he4 : twoSeamEquiv hM2 U (x, 3) = U (x, 3) := by
    simp [twoSeamEquiv, piTriangularEquiv, hnl4]
  have hhol : plaquetteHol4 (twoSeamEquiv hM2 U) x μ4 3 =
      U (x, μ4) * (U (stepSite4 x 3, μ4))⁻¹ := by
    simp only [plaquetteHol4, he1, he2, he3, he4, inv_inv]; group
  rw [hhol, SU2.normTrace_mul_inv, hx3]
  unfold SU2.inner; ring

theorem wilson4D_masked_periodic_link_rp_int (L M : ℕ) [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L (2 * M) → ℝ} (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V)
    (hF_ginv : ∀ (g : Site4 L (2 * M) → SU2) (U : Config4 L (2 * M)), F (gaugeTransform4 g U) = F U) :
    0 ≤ ∫ U : Config4 L (2 * M),
      F U * F (thetaLinkPlane (by omega : 1 ≤ M) U) *
        wilsonMaskedWeight4 (by omega : 1 ≤ M) mask β U ∂configHaar4 L (2 * M) := by
  have hM : 1 ≤ M := by omega
  let Ψ := twoSeamEquiv (L := L) hM2
  have hΨ_mp := measurePreserving_twoSeamEquiv (L := L) hM2
  have hΨ_F : ∀ U, F (Ψ U) = F U := fun U => hF_dep _ _ (twoSeamEquiv_upper hM2 U)
  have hΨ_Ftheta : ∀ U, F (thetaLinkPlane hM (Ψ U)) = F (thetaLinkPlane hM U) := fun U => by
    rw [hF_dep _ _ (twoSeamEquiv_theta_upper hM2 U), thetaLinkPlane,
      linkTimeReflect_gaugeTransform (thetaLinkTime_step hM), hF_ginv]
  have hΨ_Spos : ∀ U, wilsonOpenAction4Upper β (Ψ U) = wilsonOpenAction4Upper β U :=
    fun U => wilsonOpenAction4Upper_dep β _ _ (twoSeamEquiv_upper hM2 U)
  have hΨ_Sneg : ∀ U, wilsonOpenAction4Upper β (thetaLinkPlane hM (Ψ U)) =
      wilsonOpenAction4Upper β (thetaLinkPlane hM U) := fun U => by
    rw [wilsonOpenAction4Upper_dep β _ _ (twoSeamEquiv_theta_upper hM2 U)]
    unfold wilsonOpenAction4Upper; congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [thetaLinkPlane, linkTimeReflect_gaugeTransform (thetaLinkTime_step hM),
        plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
    · rfl

  let J := Bool × (Fin L × Fin L × Fin L) × Fin 3 × Fin 4
  let bFeat : J → Config4 L (2 * M) → ℝ := fun j U =>
    if j.1 then
      if mask (j.2.1, j.2.2.1) then
        (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨M, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2
      else 0
    else
      (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨2 * M - 1, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2
  have hbFeat_theta : ∀ (j : J) (U : Config4 L (2 * M)),
      bFeat j (thetaLinkPlane hM U) =
        if j.1 then
          if mask (j.2.1, j.2.2.1) then
            (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨M - 1, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2
          else 0
        else
          (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨0, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2 := by
    rintro ⟨b, ⟨s0, s1, s2⟩, μ, c⟩ U
    have hμ : (⟨μ.val, by omega⟩ : Fin 4).val < 3 := μ.isLt
    cases b
    · have ht : thetaLinkTime hM ⟨2 * M - 1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; change 2 * M - 1 - (2 * M - 1) = 0; omega
      simp [bFeat, thetaLinkPlane, linkTimeReflect, siteTimeReflect, hμ, ht]
    · have ht : thetaLinkTime hM ⟨M, by omega⟩ = ⟨M - 1, by omega⟩ := by
        apply Fin.ext; change 2 * M - 1 - M = M - 1; omega
      simp only [bFeat, ↓reduceIte]
      split_ifs
      · simp [thetaLinkPlane, linkTimeReflect, siteTimeReflect, hμ, ht]
      · rfl
  have hbFeat_dep : ∀ (j : J) U V, (∀ e, isOpenUpperLink e → U e = V e) → bFeat j U = bFeat j V := by
    rintro ⟨b, s, μ, c⟩ U V hUV
    cases b
    · have hu : isOpenUpperLink (L := L) (M := M)
          ((s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩), ⟨μ.val, by omega⟩) :=
        Or.inl ⟨μ.isLt, by change M ≤ 2 * M - 1; omega⟩
      simp [bFeat, hUV _ hu]
    · have hu : isOpenUpperLink (L := L) (M := M)
          ((s.1, s.2.1, s.2.2, ⟨M, by omega⟩), ⟨μ.val, by omega⟩) :=
        Or.inl ⟨μ.isLt, le_rfl⟩
      simp only [bFeat, ↓reduceIte]; split_ifs
      · rw [hUV _ hu]
      · rfl
  have hbFeat_abs : ∀ j U, |bFeat j U| ≤ 1 := by
    rintro ⟨b, s, μ, c⟩ U; cases b
    · simp only [bFeat, Bool.false_eq_true, ↓reduceIte]; exact SU2.abs_coord_le_one _ _
    · simp only [bFeat, ↓reduceIte]; split_ifs
      · exact SU2.abs_coord_le_one _ _
      · simp
  have hbFeat_meas : ∀ j : J, Measurable (bFeat j) := by
    rintro ⟨b, s, μ, c⟩; cases b
    · simp only [bFeat, Bool.false_eq_true, ↓reduceIte]
      exact (continuous_su2_coord c).measurable.comp (measurable_pi_apply _)
    · simp only [bFeat, ↓reduceIte]; split_ifs
      · exact (continuous_su2_coord c).measurable.comp (measurable_pi_apply _)
      · exact measurable_const
  have hcross_eq : ∀ U : Config4 L (2 * M),
      wilsonMaskedAction4 hM mask β (Ψ U) =
        wilsonOpenAction4Upper β U + wilsonOpenAction4Upper β (thetaLinkPlane hM U) +
        β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U := by
    intro U
    unfold wilsonMaskedAction4
    rw [hΨ_Spos, hΨ_Sneg, add_assoc, ← mul_add]
    congr 2
    conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [twoSeamEquiv_seam1_plaq hM2 U s μ]
      simp_rw [hbFeat_theta, bFeat]
      by_cases hm : mask (s, μ)
      · simp only [hm, ↓reduceIte, SU2.inner, Fin.sum_univ_four]
      · simp [hm]
    · conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [twoSeamEquiv_seam2_plaq hM2 U s μ]
      simp_rw [hbFeat_theta, bFeat]
      simp only [Bool.false_eq_true, ↓reduceIte, SU2.inner, Fin.sum_univ_four]
  rw [← hΨ_mp.integral_comp' (fun U => F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U)]
  let baseG : Config4 L (2 * M) → ℝ := fun U => F U * Real.exp (wilsonOpenAction4Upper β U)
  have hintegrand :
      (fun U => F (Ψ U) * F (thetaLinkPlane hM (Ψ U)) * wilsonMaskedWeight4 hM mask β (Ψ U)) =
      fun U => ∑' k : ℕ,
        (β ^ k / (Nat.factorial k : ℝ)) *
          ((baseG U * baseG (thetaLinkPlane hM U)) *
            (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k) := by
    funext U
    simp only [hΨ_F, hΨ_Ftheta, wilsonMaskedWeight4, hcross_eq, Real.exp_add]
    have hexp : Real.exp (β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) =
        ∑' k : ℕ, (β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k /
          (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq.symm
    rw [hexp, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [baseG, mul_pow]; ring
  rw [hintegrand]
  rcases hF_bd with ⟨C, hC⟩
  have hcontS : Continuous (fun U : Config4 L (2 * M) => Real.exp (wilsonOpenAction4Upper β U)) :=
    Real.continuous_exp.comp (continuous_wilsonOpenAction4Upper β)
  obtain ⟨U₀, _, hmaxS⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcontS.continuousOn
  set M_G : ℝ := max C 0 * Real.exp (wilsonOpenAction4Upper β U₀)
  have hM_G_nn : 0 ≤ M_G := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hbaseG_bd : ∀ U, |baseG U| ≤ M_G := fun U => by
    dsimp only [baseG]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((hC U).trans (le_max_left _ _)) (hmaxS (Set.mem_univ U))
      (Real.exp_pos _).le (le_max_right _ _)
  have hsumJ_bd : ∀ U : Config4 L (2 * M),
      |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ≤ (Fintype.card J : ℝ) := fun U => by
    calc |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U|
        ≤ ∑ j : J, |bFeat j (thetaLinkPlane hM U) * bFeat j U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          calc |bFeat j (thetaLinkPlane hM U)| * |bFeat j U| ≤ 1 * 1 :=
                mul_le_mul (hbFeat_abs j _) (hbFeat_abs j _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (Fintype.card J : ℝ) := by simp
  have hθ_meas : Measurable (thetaLinkPlane (L := L) hM) :=
    (linkTimeReflectEquiv (thetaLinkTime hM) (thetaLinkTime_involutive hM)
      (thetaLinkTime_step hM)).measurable
  have hbaseG_meas : Measurable baseG := hF_meas.mul hcontS.measurable
  let term : ℕ → Config4 L (2 * M) → ℝ := fun k U =>
    (β ^ k / (Nat.factorial k : ℝ)) *
      ((baseG U * baseG (thetaLinkPlane hM U)) *
        (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k)
  have hterm_meas : ∀ k, Measurable (term k) := fun k =>
    measurable_const.mul ((hbaseG_meas.mul (hbaseG_meas.comp hθ_meas)).mul
      ((Finset.measurable_sum _ fun j _ => ((hbFeat_meas j).comp hθ_meas).mul (hbFeat_meas j)).pow_const k))
  have hterm_bd : ∀ k U, ‖term k U‖ ≤
      M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)) := fun k U => by
    rw [Real.norm_eq_abs]; dsimp only [term]
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hβ k), abs_of_pos hfac, abs_mul, abs_mul, abs_pow]
    have h1 : |baseG U| * |baseG (thetaLinkPlane hM U)| ≤ M_G ^ 2 := by
      rw [sq]; exact mul_le_mul (hbaseG_bd U) (hbaseG_bd _) (abs_nonneg _) hM_G_nn
    have h2 : |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ^ k ≤ (Fintype.card J : ℝ) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (hsumJ_bd U) k
    calc β ^ k / (Nat.factorial k : ℝ) *
          ((|baseG U| * |baseG (thetaLinkPlane hM U)|) *
            |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ^ k)
        ≤ β ^ k / (Nat.factorial k : ℝ) * (M_G ^ 2 * (Fintype.card J : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) k) (sq_nonneg M_G))
            (div_nonneg (pow_nonneg hβ k) hfac.le)
      _ = M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by rw [mul_pow]; ring
  have hterm_int : ∀ k, Integrable (term k) (configHaar4 L (2 * M)) := fun k =>
    Integrable.of_bound (hterm_meas k).aestronglyMeasurable _ (ae_of_all _ (hterm_bd k))
  have hterm_sum : Summable (fun k => ∫ U, ‖term k U‖ ∂configHaar4 L (2 * M)) := by
    have hdom : Summable (fun k : ℕ =>
        M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ))) :=
      (NormedSpace.expSeries_div_hasSum_exp (β * (Fintype.card J : ℝ))).summable.mul_left (M_G ^ 2)
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hdom
    calc ∫ U, ‖term k U‖ ∂configHaar4 L (2 * M)
        ≤ ∫ _U, (M_G ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)))
            ∂configHaar4 L (2 * M) :=
          integral_mono (hterm_int k).norm (integrable_const _) (hterm_bd k)
      _ = _ := by simp
  change 0 ≤ ∫ U, ∑' k, term k U ∂configHaar4 L (2 * M)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum]
  refine tsum_nonneg fun k => ?_
  dsimp only [term]
  rw [integral_const_mul]
  refine mul_nonneg (div_nonneg (pow_nonneg hβ k) (by positivity)) ?_
  have hpow : ∀ U : Config4 L (2 * M),
      (baseG U * baseG (thetaLinkPlane hM U)) *
        (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k =
      ∑ α : Fin k → J,
        (baseG U * ∏ r : Fin k, bFeat (α r) U) *
          (baseG (thetaLinkPlane hM U) * ∏ r : Fin k, bFeat (α r) (thetaLinkPlane hM U)) := fun U => by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by rw [Finset.prod_mul_distrib]; ring
  simp_rw [hpow]
  have hprod_le_one : ∀ (s : Finset (Fin k)) (α : Fin k → J) (U : Config4 L (2 * M)),
      ∏ r ∈ s, |bFeat (α r) U| ≤ 1 := by
    intro s α U
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s' hrs ih =>
      rw [Finset.prod_insert hrs]
      calc |bFeat (α r) U| * ∏ x ∈ s', |bFeat (α x) U| ≤ 1 * 1 :=
            mul_le_mul (hbFeat_abs _ _) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hα_bd : ∀ (α : Fin k → J) (U : Config4 L (2 * M)),
      |baseG U * ∏ r : Fin k, bFeat (α r) U| ≤ M_G := fun α U => by
    rw [abs_mul, Finset.abs_prod]
    calc |baseG U| * ∏ r : Fin k, |bFeat (α r) U| ≤ M_G * 1 :=
          mul_le_mul (hbaseG_bd U) (hprod_le_one Finset.univ α U)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM_G_nn
      _ = M_G := mul_one _
  have hα_meas : ∀ α : Fin k → J, Measurable (fun U => baseG U * ∏ r : Fin k, bFeat (α r) U) :=
    fun α => hbaseG_meas.mul (Finset.measurable_prod _ fun r _ => hbFeat_meas (α r))
  have hα_int : ∀ α : Fin k → J,
      Integrable (fun U : Config4 L (2 * M) =>
        (baseG U * ∏ r : Fin k, bFeat (α r) U) *
          (baseG (thetaLinkPlane hM U) * ∏ r : Fin k, bFeat (α r) (thetaLinkPlane hM U)))
        (configHaar4 L (2 * M)) := fun α =>
    Integrable.of_bound ((hα_meas α).mul ((hα_meas α).comp hθ_meas)).aestronglyMeasurable
      (M_G * M_G) (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hα_bd α U) (hα_bd α _) (abs_nonneg _) hM_G_nn)
  rw [integral_finsetSum _ fun α _ => hα_int α]
  refine Finset.sum_nonneg fun α _ => ?_
  refine integral_configHaar4_upper_rp hM (hα_meas α) ⟨M_G, hα_bd α⟩ fun U V hUV => ?_
  dsimp only [baseG]
  rw [hF_dep U V hUV, wilsonOpenAction4Upper_dep β U V hUV]
  congr 1
  exact Finset.prod_congr rfl fun r _ => hbFeat_dep (α r) U V hUV

theorem wilson4D_periodic_link_reflection_positive (L M : ℕ) [NeZero L] (hM2 : 2 ≤ M)
    [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) {F : Config4 L (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V)
    (hF_ginv : ∀ (g : Site4 L (2 * M) → SU2) (U : Config4 L (2 * M)), F (gaugeTransform4 g U) = F U) :
    0 ≤ wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane (by omega : 1 ≤ M) U)) := by
  unfold wilsonExpect4
  refine mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L (2 * M) β).le) ?_
  have hEq : (fun U : Config4 L (2 * M) =>
        F U * F (thetaLinkPlane (by omega : 1 ≤ M) U) * wilsonWeight4 β U) =
      fun U => F U * F (thetaLinkPlane (by omega : 1 ≤ M) U) *
        wilsonMaskedWeight4 (by omega : 1 ≤ M) (fun _ => true) β U := by
    funext U
    simp only [wilsonWeight4, wilsonMaskedWeight4, wilsonMaskedAction4_true_eq]
  rw [hEq]
  exact wilson4D_masked_periodic_link_rp_int L M hM2 (fun _ => true) hβ hF_meas hF_bd hF_dep hF_ginv

lemma wilsonMaskedExpect4_sq_le_link_rp (L M : ℕ) [NeZero L] (hM2 : 2 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L (2 * M) → ℝ} (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V)
    (hF_ginv : ∀ (g : Site4 L (2 * M) → SU2) (U : Config4 L (2 * M)), F (gaugeTransform4 g U) = F U) :
    (wilsonMaskedExpect4 L M (by omega : 1 ≤ M) mask β F) ^ 2 ≤
      wilsonMaskedExpect4 L M (by omega : 1 ≤ M) mask β
        (fun U => F U * F (thetaLinkPlane (by omega : 1 ≤ M) U)) := by
  have hM : 1 ≤ M := by omega
  let c := wilsonMaskedExpect4 L M hM mask β F
  let G : Config4 L (2 * M) → ℝ := fun U => F U - c
  rcases hF_bd with ⟨C, hC⟩
  have hZpos : 0 < wilsonMaskedPartition4 L M hM mask β := wilsonMaskedPartition4_pos L M hM mask β
  have hrp : 0 ≤ ∫ U, G U * G (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U
      ∂configHaar4 L (2 * M) :=
    wilson4D_masked_periodic_link_rp_int L M hM2 mask hβ (hF_meas.sub measurable_const)
      ⟨C + |c|, fun U => by linarith [abs_sub (F U) c, hC U]⟩
      (fun U V hUV => by dsimp only [G]; rw [hF_dep U V hUV])
      (fun g U => by dsimp only [G]; rw [hF_ginv g U])
  have hWcont : Continuous (wilsonMaskedWeight4 hM mask β) :=
    Real.continuous_exp.comp (continuous_wilsonMaskedAction4 hM mask β)
  obtain ⟨U₀, _, hWmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hWcont.continuousOn
  set MW := wilsonMaskedWeight4 hM mask β U₀
  have hWbd : ∀ U, |wilsonMaskedWeight4 hM mask β U| ≤ MW := fun U => by
    dsimp only [wilsonMaskedWeight4]
    rw [abs_of_pos (Real.exp_pos _)]; exact hWmax (Set.mem_univ U)
  have hθ_mp := measurePreserving_linkTimeReflect (L := L)
    (thetaLinkTime hM) (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)
  have hθ_F : ∫ U, F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M) =
      ∫ U, F U * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M) := by
    have h1 := hθ_mp.integral_comp' (g := fun U => F U * wilsonMaskedWeight4 hM mask β U)
    change (∫ U, F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β (thetaLinkPlane hM U)
      ∂configHaar4 L (2 * M)) = _ at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [wilsonMaskedWeight4]
    rw [wilsonMaskedAction4_thetaLinkPlane hM mask β U]
  have hIntW : Integrable (wilsonMaskedWeight4 hM mask β) (configHaar4 L (2 * M)) :=
    hWcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntFW : Integrable (fun U => F U * wilsonMaskedWeight4 hM mask β U) (configHaar4 L (2 * M)) :=
    Integrable.of_bound (hF_meas.mul hWcont.measurable).aestronglyMeasurable
      (max C 0 * max MW 0) (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hC U).trans (le_max_left _ _)) ((hWbd U).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
  have hθ_meas : Measurable (thetaLinkPlane (L := L) hM) := hθ_mp.measurable
  have hIntFθW : Integrable (fun U => F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U)
      (configHaar4 L (2 * M)) :=
    Integrable.of_bound ((hF_meas.comp hθ_meas).mul hWcont.measurable).aestronglyMeasurable
      (max C 0 * max MW 0) (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hC _).trans (le_max_left _ _)) ((hWbd U).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
  have hIntFFW : Integrable (fun U => F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U)
      (configHaar4 L (2 * M)) :=
    Integrable.of_bound ((hF_meas.mul (hF_meas.comp hθ_meas)).mul hWcont.measurable).aestronglyMeasurable
      ((max C 0 * max C 0) * max MW 0) (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul ((hC U).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)) ((hWbd U).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity))
  have hIntFW_c : Integrable (fun U => c * (F U * wilsonMaskedWeight4 hM mask β U))
      (configHaar4 L (2 * M)) := hIntFW.const_mul c
  have hIntFθW_c : Integrable (fun U => c * (F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U))
      (configHaar4 L (2 * M)) := hIntFθW.const_mul c
  have hIntW_c2 : Integrable (fun U => c ^ 2 * wilsonMaskedWeight4 hM mask β U)
      (configHaar4 L (2 * M)) := hIntW.const_mul (c ^ 2)
  have hIntL : Integrable (fun U => F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U -
      c * (F U * wilsonMaskedWeight4 hM mask β U)) (configHaar4 L (2 * M)) :=
    hIntFFW.sub hIntFW_c
  have hIntR : Integrable (fun U => c * (F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U) -
      c ^ 2 * wilsonMaskedWeight4 hM mask β U) (configHaar4 L (2 * M)) :=
    hIntFθW_c.sub hIntW_c2
  have hexp : (fun U => G U * G (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U) =
      fun U => (F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U -
        c * (F U * wilsonMaskedWeight4 hM mask β U)) -
        (c * (F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U) -
          (c ^ 2) * wilsonMaskedWeight4 hM mask β U) := by
    funext U; dsimp only [G]; ring
  rw [hexp, integral_sub hIntL hIntR, integral_sub hIntFFW hIntFW_c, integral_sub hIntFθW_c hIntW_c2,
    integral_const_mul, integral_const_mul, integral_const_mul, hθ_F] at hrp
  have hZmul := mul_nonneg (inv_nonneg.mpr hZpos.le) hrp
  have hc_def : c = (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
      ∫ U, F U * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M) := rfl
  have hZ_def : wilsonMaskedPartition4 L M hM mask β =
      ∫ U, wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M) := rfl
  change c ^ 2 ≤ (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
      ∫ U, F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)
  rw [← hZ_def] at hZmul
  have hsimp : (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
      ((∫ U, F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)) -
        c * (∫ U, F U * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)) -
        (c * (∫ U, F U * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)) -
          c ^ 2 * wilsonMaskedPartition4 L M hM mask β)) =
      (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
        (∫ U, F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)) -
        c ^ 2 := by
    have hFint : ∫ U, F U * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M) =
        c * wilsonMaskedPartition4 L M hM mask β := by
      rw [hc_def]; field_simp [hZpos.ne']
    rw [hFint]; field_simp [hZpos.ne']; ring
  linarith

end PeriodicLinkRP

section AllBetaLowerBound

def su2Basis : Fin 4 → SU2 := ![1, su2I, su2J, su2K]

def plaqAlpha (idx : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℝ :=
  SU2.normTrace (su2Basis idx.1 * su2Basis idx.2.1 * (su2Basis idx.2.2.1)⁻¹ * (su2Basis idx.2.2.2)⁻¹)

lemma su2_normTrace_mul_basis_inv (g : SU2) (d : Fin 4) :
    SU2.normTrace (g * (su2Basis d)⁻¹) = g.1 d := by
  fin_cases d <;>
    simp [su2Basis, SU2.normTrace, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2I, su2J, su2K]

theorem sum_plaqAlpha_sq :
    ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4, (plaqAlpha idx) ^ 2 = 64 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ c₀ c₁ c₂ : Fin 4,
      ∑ c₃ : Fin 4, (plaqAlpha (c₀, c₁, c₂, c₃)) ^ 2 = 1 := fun c₀ c₁ c₂ => by
    let g : SU2 := su2Basis c₀ * su2Basis c₁ * (su2Basis c₂)⁻¹
    have hterm : ∀ c₃ : Fin 4, (plaqAlpha (c₀, c₁, c₂, c₃)) ^ 2 = (g.1 c₃) ^ 2 := fun c₃ => by
      unfold plaqAlpha; rw [su2_normTrace_mul_basis_inv]
    simp_rw [hterm, Fin.sum_univ_four]
    exact g.2
  simp_rw [Fintype.sum_prod_type, hinner]
  norm_num

private lemma su2_coord_eq_sum_basis (a : SU2) (i : Fin 4) :
    a.1 i = ∑ c : Fin 4, a.1 c * (su2Basis c).1 i := by
  have h10 : (1 : SU2).1 0 = 1 := rfl
  have h11 : (1 : SU2).1 1 = 0 := rfl
  have h12 : (1 : SU2).1 2 = 0 := rfl
  have h13 : (1 : SU2).1 3 = 0 := rfl
  fin_cases i <;>
    simp [Fin.sum_univ_four, su2Basis, su2I, su2J, su2K, h10, h11, h12, h13]

private lemma qmul_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (y : Fin 4 → ℝ) (i : Fin 4) :
    SU2.qmul (fun j => ∑ k ∈ s, f k j) y i = ∑ k ∈ s, SU2.qmul (f k) y i := by
  fin_cases i <;> simp only [SU2.qmul, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma qmul_sum_right {ι : Type*} (s : Finset ι) (x : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) (i : Fin 4) :
    SU2.qmul x (fun j => ∑ k ∈ s, f k j) i = ∑ k ∈ s, SU2.qmul x (f k) i := by
  fin_cases i <;> simp only [SU2.qmul, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma qmul_smul_left (c : ℝ) (x y : Fin 4 → ℝ) (i : Fin 4) :
    SU2.qmul (fun j => c * x j) y i = c * SU2.qmul x y i := by
  fin_cases i <;> simp only [SU2.qmul] <;> ring

private lemma qmul_smul_right (c : ℝ) (x y : Fin 4 → ℝ) (i : Fin 4) :
    SU2.qmul x (fun j => c * y j) i = c * SU2.qmul x y i := by
  fin_cases i <;> simp only [SU2.qmul] <;> ring

private lemma qconj_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (i : Fin 4) :
    SU2.qconj (fun j => ∑ k ∈ s, f k j) i = ∑ k ∈ s, SU2.qconj (f k) i := by
  fin_cases i <;> simp only [SU2.qconj, Finset.sum_neg_distrib]

private lemma qconj_smul (c : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    SU2.qconj (fun j => c * x j) i = c * SU2.qconj x i := by
  fin_cases i <;> simp only [SU2.qconj] <;> ring

theorem su2_normTrace_four_expand (a₀ a₁ a₂ a₃ : SU2) :
    SU2.normTrace (a₀ * a₁ * a₂⁻¹ * a₃⁻¹) =
      ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        plaqAlpha idx * (a₀.1 idx.1 * a₁.1 idx.2.1 * a₂.1 idx.2.2.1 * a₃.1 idx.2.2.2) := by
  have ha0 : a₀.1 = fun j => ∑ c : Fin 4, a₀.1 c * (su2Basis c).1 j := funext (su2_coord_eq_sum_basis a₀)
  have ha1 : a₁.1 = fun j => ∑ c : Fin 4, a₁.1 c * (su2Basis c).1 j := funext (su2_coord_eq_sum_basis a₁)
  have ha2 : a₂.1 = fun j => ∑ c : Fin 4, a₂.1 c * (su2Basis c).1 j := funext (su2_coord_eq_sum_basis a₂)
  have ha3 : a₃.1 = fun j => ∑ c : Fin 4, a₃.1 c * (su2Basis c).1 j := funext (su2_coord_eq_sum_basis a₃)
  change SU2.qmul (SU2.qmul (SU2.qmul a₀.1 a₁.1) (SU2.qconj a₂.1)) (SU2.qconj a₃.1) 0 = _
  conv_lhs => rw [ha0, ha1, ha2, ha3]
  have h1 : SU2.qmul (fun j => ∑ c₀ : Fin 4, a₀.1 c₀ * (su2Basis c₀).1 j)
      (fun j => ∑ c₁ : Fin 4, a₁.1 c₁ * (su2Basis c₁).1 j) =
      fun j => ∑ c₀ : Fin 4, ∑ c₁ : Fin 4,
        (a₀.1 c₀ * a₁.1 c₁) * SU2.qmul (su2Basis c₀).1 (su2Basis c₁).1 j := by
    funext j
    rw [qmul_sum_left]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    rw [qmul_smul_left, qmul_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => by rw [qmul_smul_right]; ring
  have h2 : SU2.qconj (fun j => ∑ c₂ : Fin 4, a₂.1 c₂ * (su2Basis c₂).1 j) =
      fun j => ∑ c₂ : Fin 4, a₂.1 c₂ * SU2.qconj (su2Basis c₂).1 j := by
    funext j; rw [qconj_sum]; exact Finset.sum_congr rfl fun c₂ _ => qconj_smul _ _ _
  have h3 : SU2.qconj (fun j => ∑ c₃ : Fin 4, a₃.1 c₃ * (su2Basis c₃).1 j) =
      fun j => ∑ c₃ : Fin 4, a₃.1 c₃ * SU2.qconj (su2Basis c₃).1 j := by
    funext j; rw [qconj_sum]; exact Finset.sum_congr rfl fun c₃ _ => qconj_smul _ _ _
  rw [h1, h2, h3]
  have h12 : SU2.qmul
      (fun j => ∑ c₀ : Fin 4, ∑ c₁ : Fin 4, (a₀.1 c₀ * a₁.1 c₁) * SU2.qmul (su2Basis c₀).1 (su2Basis c₁).1 j)
      (fun j => ∑ c₂ : Fin 4, a₂.1 c₂ * SU2.qconj (su2Basis c₂).1 j) =
      fun j => ∑ c₀ : Fin 4, ∑ c₁ : Fin 4, ∑ c₂ : Fin 4,
        (a₀.1 c₀ * a₁.1 c₁ * a₂.1 c₂) *
          SU2.qmul (SU2.qmul (su2Basis c₀).1 (su2Basis c₁).1) (SU2.qconj (su2Basis c₂).1) j := by
    funext j
    rw [qmul_sum_left]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    rw [qmul_sum_left]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [qmul_smul_left, qmul_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => by rw [qmul_smul_right]; ring
  rw [h12, qmul_sum_left]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [qmul_sum_left, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [qmul_sum_left, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [qmul_smul_left, qmul_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₃ _ => ?_
  rw [qmul_smul_right]
  change (a₀.1 c₀ * a₁.1 c₁ * a₂.1 c₂) * (a₃.1 c₃ * plaqAlpha (c₀, c₁, c₂, c₃)) =
    plaqAlpha (c₀, c₁, c₂, c₃) * (a₀.1 c₀ * a₁.1 c₁ * a₂.1 c₂ * a₃.1 c₃)
  ring

def plaqOrth (a₀ a₁ a₂ a₃ : SU2) (idx : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℝ :=
  a₀.1 idx.1 * a₁.1 idx.2.1 * a₂.1 idx.2.2.1 * a₃.1 idx.2.2.2 -
    (SU2.normTrace (a₀ * a₁ * a₂⁻¹ * a₃⁻¹) / 64) * plaqAlpha idx

theorem prod_four_su2_inner_sub_plaq_eq_sum (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : SU2) :
    SU2.inner a₀ b₀ * SU2.inner a₁ b₁ * SU2.inner a₂ b₂ * SU2.inner a₃ b₃ =
      (1 / 64 : ℝ) * SU2.normTrace (a₀ * a₁ * a₂⁻¹ * a₃⁻¹) *
        SU2.normTrace (b₀ * b₁ * b₂⁻¹ * b₃⁻¹) +
      ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        plaqOrth a₀ a₁ a₂ a₃ idx * plaqOrth b₀ b₁ b₂ b₃ idx := by
  let vA : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℝ :=
    fun idx => a₀.1 idx.1 * a₁.1 idx.2.1 * a₂.1 idx.2.2.1 * a₃.1 idx.2.2.2
  let vB : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℝ :=
    fun idx => b₀.1 idx.1 * b₁.1 idx.2.1 * b₂.1 idx.2.2.1 * b₃.1 idx.2.2.2
  let PA := SU2.normTrace (a₀ * a₁ * a₂⁻¹ * a₃⁻¹)
  let PB := SU2.normTrace (b₀ * b₁ * b₂⁻¹ * b₃⁻¹)
  have hvv : ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4, vA idx * vB idx =
      SU2.inner a₀ b₀ * SU2.inner a₁ b₁ * SU2.inner a₂ b₂ * SU2.inner a₃ b₃ := by
    have hmul : ∀ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        vA idx * vB idx = (a₀.1 idx.1 * b₀.1 idx.1) * (a₁.1 idx.2.1 * b₁.1 idx.2.1) *
          (a₂.1 idx.2.2.1 * b₂.1 idx.2.2.1) * (a₃.1 idx.2.2.2 * b₃.1 idx.2.2.2) := by
      intro idx; dsimp only [vA, vB]; ring
    simp_rw [hmul, Fintype.sum_prod_type]
    have h3 : ∀ c₀ c₁ c₂ : Fin 4,
        ∑ c₃ : Fin 4, (a₀.1 c₀ * b₀.1 c₀) * (a₁.1 c₁ * b₁.1 c₁) * (a₂.1 c₂ * b₂.1 c₂) *
          (a₃.1 c₃ * b₃.1 c₃) =
        (a₀.1 c₀ * b₀.1 c₀) * (a₁.1 c₁ * b₁.1 c₁) * (a₂.1 c₂ * b₂.1 c₂) * SU2.inner a₃ b₃ := by
      intro c₀ c₁ c₂; rw [← Finset.mul_sum]; simp [SU2.inner, Fin.sum_univ_four]
    simp_rw [h3, ← Finset.sum_mul]
    have h2 : ∀ c₀ c₁ : Fin 4,
        ∑ c₂ : Fin 4, (a₀.1 c₀ * b₀.1 c₀) * (a₁.1 c₁ * b₁.1 c₁) * (a₂.1 c₂ * b₂.1 c₂) =
        (a₀.1 c₀ * b₀.1 c₀) * (a₁.1 c₁ * b₁.1 c₁) * SU2.inner a₂ b₂ := by
      intro c₀ c₁; rw [← Finset.mul_sum]; simp [SU2.inner, Fin.sum_univ_four]
    simp_rw [h2, ← Finset.sum_mul]
    have h1 : ∀ c₀ : Fin 4,
        ∑ c₁ : Fin 4, (a₀.1 c₀ * b₀.1 c₀) * (a₁.1 c₁ * b₁.1 c₁) =
        (a₀.1 c₀ * b₀.1 c₀) * SU2.inner a₁ b₁ := by
      intro c₀; rw [← Finset.mul_sum]; simp [SU2.inner, Fin.sum_univ_four]
    simp_rw [h1, ← Finset.sum_mul]
    have h0 : ∑ c₀ : Fin 4, (a₀.1 c₀ * b₀.1 c₀) = SU2.inner a₀ b₀ := by
      simp [SU2.inner, Fin.sum_univ_four]
    rw [h0]
  have hαA : ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4, plaqAlpha idx * vA idx = PA :=
    (su2_normTrace_four_expand a₀ a₁ a₂ a₃).symm
  have hαB : ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4, plaqAlpha idx * vB idx = PB :=
    (su2_normTrace_four_expand b₀ b₁ b₂ b₃).symm
  have hexp : ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        plaqOrth a₀ a₁ a₂ a₃ idx * plaqOrth b₀ b₁ b₂ b₃ idx =
      (∑ idx, vA idx * vB idx) -
      (PB / 64) * (∑ idx, plaqAlpha idx * vA idx) -
      (PA / 64) * (∑ idx, plaqAlpha idx * vB idx) +
      (PA * PB / 64 ^ 2) * (∑ idx, (plaqAlpha idx) ^ 2) := by
    have hterm : ∀ idx, plaqOrth a₀ a₁ a₂ a₃ idx * plaqOrth b₀ b₁ b₂ b₃ idx =
        vA idx * vB idx - (PB / 64) * (plaqAlpha idx * vA idx) -
          (PA / 64) * (plaqAlpha idx * vB idx) + (PA * PB / 64 ^ 2) * (plaqAlpha idx) ^ 2 := by
      intro idx; dsimp only [plaqOrth, vA, vB, PA, PB]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hvv, hαA, hαB, sum_plaqAlpha_sq]
  dsimp only [PA, PB]; ring

def boxP0 {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)] (U : Config4 L (2 * M)) : ℝ :=
  SU2.normTrace (plaquetteHol4 U ((0 : Fin L), (0 : Fin L), (0 : Fin L), ⟨M, by omega⟩) 0 1)

def sideLinkIdx {L : ℕ} [NeZero L] (i : Fin 4) : (Fin L × Fin L × Fin L) × Fin 3 :=
  match i with
  | 0 => (((0 : Fin L), (0 : Fin L), (0 : Fin L)), 0)
  | 1 => ((finSuccMod (0 : Fin L), (0 : Fin L), (0 : Fin L)), 1)
  | 2 => (((0 : Fin L), finSuccMod (0 : Fin L), (0 : Fin L)), 0)
  | 3 => (((0 : Fin L), (0 : Fin L), (0 : Fin L)), 1)

def cutMask (L : ℕ) [NeZero L] : (Fin L × Fin L × Fin L) × Fin 3 → Bool :=
  fun x => decide (x ≠ sideLinkIdx 0 ∧ x ≠ sideLinkIdx 1 ∧ x ≠ sideLinkIdx 2 ∧ x ≠ sideLinkIdx 3)

private lemma sideLinkIdx_injective {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    Function.Injective (sideLinkIdx (L := L)) := by
  have h01 : finSuccMod (0 : Fin L) ≠ (0 : Fin L) := finSuccMod_ne_self hL 0
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [sideLinkIdx, Prod.mk.injEq] at hij ⊢
  all_goals first | exact absurd hij.1.1 h01 | exact absurd hij.1.1.symm h01 |
    exact absurd hij.1.2.1 h01 | exact absurd hij.1.2.1.symm h01 |
    exact absurd hij.2 (by decide)

lemma boxP0_dep_upper {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U V : Config4 L (2 * M)) (hUV : ∀ e, isOpenUpperLink e → U e = V e) :
    boxP0 hM U = boxP0 hM V := by
  unfold boxP0 plaquetteHol4
  have h0lt : (0 : Fin 4).val < 3 := by decide
  have h1lt : (1 : Fin 4).val < 3 := by decide
  have h1 : isOpenUpperLink (L := L) (M := M) (((0 : Fin L), 0, 0, ⟨M, by omega⟩), 0) :=
    Or.inl ⟨h0lt, le_rfl⟩
  have h2 : isOpenUpperLink (L := L) (M := M)
      (stepSite4 ((0 : Fin L), 0, 0, ⟨M, by omega⟩) 0, 1) :=
    Or.inl ⟨h1lt, le_rfl⟩
  have h3 : isOpenUpperLink (L := L) (M := M)
      (stepSite4 ((0 : Fin L), 0, 0, ⟨M, by omega⟩) 1, 0) :=
    Or.inl ⟨h0lt, le_rfl⟩
  have h4 : isOpenUpperLink (L := L) (M := M) (((0 : Fin L), 0, 0, ⟨M, by omega⟩), 1) :=
    Or.inl ⟨h1lt, le_rfl⟩
  rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

lemma boxP0_gauge_invariant {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (g : Site4 L (2 * M) → SU2) (U : Config4 L (2 * M)) :
    boxP0 hM (gaugeTransform4 g U) = boxP0 hM U := by
  unfold boxP0; rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]

lemma measurable_boxP0 {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)] :
    Measurable (boxP0 (L := L) hM) :=
  (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 _ 0 1)).measurable

lemma wilsonAction4_eq_cut_add_four {L M : ℕ} [NeZero L] (hL : 2 ≤ L) (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) :
    wilsonAction4 β U = wilsonMaskedAction4 hM (cutMask L) β U +
      β * ∑ i : Fin 4,
        SU2.normTrace (plaquetteHol4 U
          ((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1,
            (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩)
          ⟨(sideLinkIdx (L := L) i).2.val, by have := (sideLinkIdx (L := L) i).2.isLt; omega⟩ 3) := by
  rw [← wilsonMaskedAction4_true_eq hM β U]
  unfold wilsonMaskedAction4
  simp only [↓reduceIte]
  have hdiff :
      (∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3)) -
      (∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
        if cutMask L (s, μ) then
          SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3)
        else 0) =
      ∑ i : Fin 4,
        SU2.normTrace (plaquetteHol4 U
          ((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1,
            (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩)
          ⟨(sideLinkIdx (L := L) i).2.val, by omega⟩ 3) := by
    let g : (Fin L × Fin L × Fin L) × Fin 3 → ℝ := fun p =>
      SU2.normTrace (plaquetteHol4 U (p.1.1, p.1.2.1, p.1.2.2, ⟨M - 1, by omega⟩) ⟨p.2.val, by omega⟩ 3)
    change (∑ s, ∑ μ, g (s, μ)) - (∑ s, ∑ μ, if cutMask L (s, μ) then g (s, μ) else 0) =
      ∑ i : Fin 4, g (sideLinkIdx (L := L) i)
    rw [← Fintype.sum_prod_type (f := g),
      ← Fintype.sum_prod_type (f := fun p => if cutMask L p then g p else 0),
      ← Finset.sum_sub_distrib]
    have hpt : ∀ p : (Fin L × Fin L × Fin L) × Fin 3,
        g p - (if cutMask L p then g p else 0) =
          if p ∈ (Finset.univ.image (sideLinkIdx (L := L))) then g p else 0 := fun p => by
      have hiff : cutMask L p = false ↔ p ∈ Finset.univ.image (sideLinkIdx (L := L)) := by
        simp only [cutMask, decide_eq_false_iff_not, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro h
          by_contra hnot; push Not at hnot
          exact h ⟨(hnot 0).symm, (hnot 1).symm, (hnot 2).symm, (hnot 3).symm⟩
        · rintro ⟨i, rfl⟩ ⟨h0, h1, h2, h3⟩
          fin_cases i
          · exact h0 rfl
          · exact h1 rfl
          · exact h2 rfl
          · exact h3 rfl
      cases hm : cutMask L p
      · have hmem := hiff.mp hm; simp [hmem]
      · have hnot : p ∉ Finset.univ.image (sideLinkIdx (L := L)) := by
          intro hmem; have := hiff.mpr hmem; simp [hm] at this
        simp [hnot]
    simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_image fun a _ b _ h => sideLinkIdx_injective hL h
  have hβdiff := congrArg (β * ·) hdiff
  rw [mul_sub] at hβdiff
  linarith

theorem wilson4D_full_ge_cut_add_plaq (L M : ℕ) [NeZero L] (hL : 2 ≤ L) (hM2 : 2 ≤ M)
    [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) {F : Config4 L (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V)
    (hF_ginv : ∀ (g : Site4 L (2 * M) → SU2) (U : Config4 L (2 * M)), F (gaugeTransform4 g U) = F U) :
    (∫ U, F U * F (thetaLinkPlane (by omega : 1 ≤ M) U) *
        wilsonMaskedWeight4 (by omega : 1 ≤ M) (cutMask L) β U ∂configHaar4 L (2 * M)) +
      (β ^ 4 / 64) *
      (∫ U, (F U * boxP0 (by omega : 1 ≤ M) U) *
        (F (thetaLinkPlane (by omega : 1 ≤ M) U) * boxP0 (by omega : 1 ≤ M) (thetaLinkPlane (by omega : 1 ≤ M) U)) *
        wilsonMaskedWeight4 (by omega : 1 ≤ M) (cutMask L) β U ∂configHaar4 L (2 * M)) ≤
    ∫ U, F U * F (thetaLinkPlane (by omega : 1 ≤ M) U) * wilsonWeight4 β U ∂configHaar4 L (2 * M) := by
  have hM : 1 ≤ M := by omega
  let Ψ := twoSeamEquiv (L := L) hM2
  have hΨ_mp := measurePreserving_twoSeamEquiv (L := L) hM2
  have hΨ_F : ∀ U, F (Ψ U) = F U := fun U => hF_dep _ _ (twoSeamEquiv_upper hM2 U)
  have hΨ_Ftheta : ∀ U, F (thetaLinkPlane hM (Ψ U)) = F (thetaLinkPlane hM U) := fun U => by
    rw [hF_dep _ _ (twoSeamEquiv_theta_upper hM2 U), thetaLinkPlane,
      linkTimeReflect_gaugeTransform (thetaLinkTime_step hM), hF_ginv]
  have hΨ_P0 : ∀ U, boxP0 hM (Ψ U) = boxP0 hM U := fun U => boxP0_dep_upper hM _ _ (twoSeamEquiv_upper hM2 U)
  have hΨ_P0theta : ∀ U, boxP0 hM (thetaLinkPlane hM (Ψ U)) = boxP0 hM (thetaLinkPlane hM U) := fun U => by
    rw [boxP0_dep_upper hM _ _ (twoSeamEquiv_theta_upper hM2 U), thetaLinkPlane,
      linkTimeReflect_gaugeTransform (thetaLinkTime_step hM), boxP0_gauge_invariant]
  have hΨ_Spos : ∀ U, wilsonOpenAction4Upper β (Ψ U) = wilsonOpenAction4Upper β U :=
    fun U => wilsonOpenAction4Upper_dep β _ _ (twoSeamEquiv_upper hM2 U)
  have hΨ_Sneg : ∀ U, wilsonOpenAction4Upper β (thetaLinkPlane hM (Ψ U)) =
      wilsonOpenAction4Upper β (thetaLinkPlane hM U) := fun U => by
    rw [wilsonOpenAction4Upper_dep β _ _ (twoSeamEquiv_theta_upper hM2 U)]
    unfold wilsonOpenAction4Upper; congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [thetaLinkPlane, linkTimeReflect_gaugeTransform (thetaLinkTime_step hM),
        plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
    · rfl

  rw [← hΨ_mp.integral_comp' (fun U => F U * F (thetaLinkPlane hM U) * wilsonWeight4 β U),
      ← hΨ_mp.integral_comp' (fun U => F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β U),
      ← hΨ_mp.integral_comp' (fun U => (F U * boxP0 hM U) *
        (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) * wilsonMaskedWeight4 hM (cutMask L) β U)]

  let J := Bool × (Fin L × Fin L × Fin L) × Fin 3 × Fin 4
  let bFeat : J → Config4 L (2 * M) → ℝ := fun j U =>
    if j.1 then
      if cutMask L (j.2.1, j.2.2.1) then
        (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨M, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2
      else 0
    else
      (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨2 * M - 1, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2
  have hbFeat_theta : ∀ (j : J) (U : Config4 L (2 * M)),
      bFeat j (thetaLinkPlane hM U) =
        if j.1 then
          if cutMask L (j.2.1, j.2.2.1) then
            (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨M - 1, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2
          else 0
        else
          (U ((j.2.1.1, j.2.1.2.1, j.2.1.2.2, ⟨0, by omega⟩), ⟨j.2.2.1.val, by omega⟩)).1 j.2.2.2 := by
    rintro ⟨b, ⟨s0, s1, s2⟩, μ, c⟩ U
    have hμ : (⟨μ.val, by omega⟩ : Fin 4).val < 3 := μ.isLt
    cases b
    · have ht : thetaLinkTime hM ⟨2 * M - 1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; change 2 * M - 1 - (2 * M - 1) = 0; omega
      simp [bFeat, thetaLinkPlane, linkTimeReflect, siteTimeReflect, hμ, ht]
    · have ht : thetaLinkTime hM ⟨M, by omega⟩ = ⟨M - 1, by omega⟩ := by
        apply Fin.ext; change 2 * M - 1 - M = M - 1; omega
      simp only [bFeat, ↓reduceIte]; split_ifs
      · simp [thetaLinkPlane, linkTimeReflect, siteTimeReflect, hμ, ht]
      · rfl
  have hbFeat_dep : ∀ (j : J) U V, (∀ e, isOpenUpperLink e → U e = V e) → bFeat j U = bFeat j V := by
    rintro ⟨b, s, μ, c⟩ U V hUV; cases b
    · exact congrArg (fun g : SU2 => g.1 c)
        (hUV ((s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩), ⟨μ.val, by omega⟩)
          (Or.inl ⟨μ.isLt, by change M ≤ 2 * M - 1; omega⟩))
    · simp only [bFeat, ↓reduceIte]; split_ifs
      · exact congrArg (fun g : SU2 => g.1 c)
          (hUV ((s.1, s.2.1, s.2.2, ⟨M, by omega⟩), ⟨μ.val, by omega⟩) (Or.inl ⟨μ.isLt, le_rfl⟩))
      · rfl
  have hbFeat_abs : ∀ j U, |bFeat j U| ≤ 1 := by
    rintro ⟨b, s, μ, c⟩ U; cases b
    · simp only [bFeat, Bool.false_eq_true, ↓reduceIte]; exact SU2.abs_coord_le_one _ _
    · simp only [bFeat, ↓reduceIte]; split_ifs
      · exact SU2.abs_coord_le_one _ _
      · simp
  have hbFeat_meas : ∀ j : J, Measurable (bFeat j) := by
    rintro ⟨b, s, μ, c⟩; cases b
    · simp only [bFeat, Bool.false_eq_true, ↓reduceIte]
      exact (continuous_su2_coord c).measurable.comp (measurable_pi_apply _)
    · simp only [bFeat, ↓reduceIte]; split_ifs
      · exact (continuous_su2_coord c).measurable.comp (measurable_pi_apply _)
      · exact measurable_const
  let aLink : Fin 4 → Config4 L (2 * M) → SU2 := fun i U =>
    U (((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1, (sideLinkIdx (L := L) i).1.2.2, ⟨M, by omega⟩),
      ⟨(sideLinkIdx (L := L) i).2.val, by have := (sideLinkIdx (L := L) i).2.isLt; omega⟩)
  have haLink_theta : ∀ (i : Fin 4) (U : Config4 L (2 * M)),
      aLink i (thetaLinkPlane hM U) =
        U (((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1, (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩),
          ⟨(sideLinkIdx (L := L) i).2.val, by have := (sideLinkIdx (L := L) i).2.isLt; omega⟩) := fun i U => by
    have hμ : (⟨(sideLinkIdx (L := L) i).2.val, by have := (sideLinkIdx (L := L) i).2.isLt; omega⟩ : Fin 4).val < 3 :=
      (sideLinkIdx (L := L) i).2.isLt
    have ht : thetaLinkTime hM ⟨M, by omega⟩ = ⟨M - 1, by omega⟩ := by
      apply Fin.ext; change 2 * M - 1 - M = M - 1; omega
    simp [aLink, thetaLinkPlane, linkTimeReflect, siteTimeReflect, hμ, ht]
  have haLink_dep : ∀ (i : Fin 4) U V, (∀ e, isOpenUpperLink e → U e = V e) → aLink i U = aLink i V :=
    fun i U V hUV => hUV _ (Or.inl ⟨(sideLinkIdx i).2.isLt, le_rfl⟩)
  have haLink_meas : ∀ i : Fin 4, Measurable (aLink i) := fun i => measurable_pi_apply _
  have hP0_eq_aLink : ∀ U : Config4 L (2 * M),
      boxP0 hM U = SU2.normTrace (aLink 0 U * aLink 1 U * (aLink 2 U)⁻¹ * (aLink 3 U)⁻¹) := fun U => by
    rfl
  let xSide : Fin 4 → Config4 L (2 * M) → ℝ := fun i U =>
    SU2.inner (aLink i (thetaLinkPlane hM U)) (aLink i U)
  have hScut_Ψ : ∀ U : Config4 L (2 * M),
      wilsonMaskedAction4 hM (cutMask L) β (Ψ U) =
        wilsonOpenAction4Upper β U + wilsonOpenAction4Upper β (thetaLinkPlane hM U) +
        β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U := fun U => by
    unfold wilsonMaskedAction4
    rw [hΨ_Spos, hΨ_Sneg, add_assoc, ← mul_add]; congr 2
    conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [twoSeamEquiv_seam1_plaq hM2 U s μ]; simp_rw [hbFeat_theta, bFeat]
      by_cases hm : cutMask L (s, μ)
      · simp only [hm, ↓reduceIte, SU2.inner, Fin.sum_univ_four]
      · simp [hm]
    · conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [twoSeamEquiv_seam2_plaq hM2 U s μ]; simp_rw [hbFeat_theta, bFeat]
      simp only [Bool.false_eq_true, ↓reduceIte, SU2.inner, Fin.sum_univ_four]
  have hSfull_Ψ : ∀ U : Config4 L (2 * M),
      wilsonAction4 β (Ψ U) = wilsonMaskedAction4 hM (cutMask L) β (Ψ U) +
        β * ∑ i : Fin 4, xSide i U := fun U => by
    rw [wilsonAction4_eq_cut_add_four hL hM β (Ψ U)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [twoSeamEquiv_seam1_plaq hM2 U (sideLinkIdx i).1 (sideLinkIdx i).2]
    dsimp only [xSide]; rw [haLink_theta]

  have hWcut_cont : Continuous (fun U : Config4 L (2 * M) => wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) := by
    have hcont : Continuous (fun U => Real.exp (wilsonOpenAction4Upper β U +
        wilsonOpenAction4Upper β (thetaLinkPlane hM U) +
        β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U)) := by
      have hθ_cont : Continuous (thetaLinkPlane (L := L) hM) := by
        refine continuous_pi fun e => ?_
        unfold thetaLinkPlane linkTimeReflect; split_ifs
        · exact continuous_apply _
        · exact continuous_inv.comp (continuous_apply _)
      have hb_cont : ∀ j : J, Continuous (bFeat j) := by
        rintro ⟨b, s, μ, c⟩; cases b
        · simp only [bFeat, Bool.false_eq_true, ↓reduceIte]
          exact (continuous_su2_coord c).comp (continuous_apply _)
        · simp only [bFeat, ↓reduceIte]; split_ifs
          · exact (continuous_su2_coord c).comp (continuous_apply _)
          · exact continuous_const
      exact Real.continuous_exp.comp (((continuous_wilsonOpenAction4Upper β).add
        ((continuous_wilsonOpenAction4Upper β).comp hθ_cont)).add
        (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          ((hb_cont j).comp hθ_cont).mul (hb_cont j))))
    convert hcont using 1; funext U; unfold wilsonMaskedWeight4; rw [hScut_Ψ]
  rcases hF_bd with ⟨C, hC⟩
  have hθ_meas : Measurable (thetaLinkPlane (L := L) hM) :=
    (linkTimeReflectEquiv (thetaLinkTime hM) (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)).measurable
  have hcontS : Continuous (fun U : Config4 L (2 * M) => Real.exp (wilsonOpenAction4Upper β U)) :=
    Real.continuous_exp.comp (continuous_wilsonOpenAction4Upper β)
  obtain ⟨U₀, _, hmaxS⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcontS.continuousOn
  set M_G : ℝ := max C 0 * Real.exp (wilsonOpenAction4Upper β U₀)
  have hM_G_nn : 0 ≤ M_G := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

  have hCutRP : ∀ {H : Config4 L (2 * M) → ℝ}, Measurable H → (∃ MH, ∀ U, |H U| ≤ MH) →
      (∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → H U = H V) →
      0 ≤ ∫ U, H U * H (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)
        ∂configHaar4 L (2 * M) := by
    intro H hHm ⟨MH, hHb⟩ hHd
    let baseH : Config4 L (2 * M) → ℝ := fun U => H U * Real.exp (wilsonOpenAction4Upper β U)
    set M_H : ℝ := max MH 0 * Real.exp (wilsonOpenAction4Upper β U₀)
    have hM_H_nn : 0 ≤ M_H := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    have hbaseH_bd : ∀ U, |baseH U| ≤ M_H := fun U => by
      dsimp only [baseH]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul ((hHb U).trans (le_max_left _ _)) (hmaxS (Set.mem_univ U))
        (Real.exp_pos _).le (le_max_right _ _)
    have hbaseH_meas : Measurable baseH := hHm.mul hcontS.measurable
    have hsumJ_bd : ∀ U : Config4 L (2 * M),
        |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ≤ (Fintype.card J : ℝ) := fun U => by
      calc |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U|
          ≤ ∑ j : J, |bFeat j (thetaLinkPlane hM U) * bFeat j U| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact (mul_le_mul (hbFeat_abs j _) (hbFeat_abs j _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = (Fintype.card J : ℝ) := by simp
    let term : ℕ → Config4 L (2 * M) → ℝ := fun k U =>
      (β ^ k / (Nat.factorial k : ℝ)) *
        ((baseH U * baseH (thetaLinkPlane hM U)) *
          (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k)
    have heq : (fun U => H U * H (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) =
        fun U => ∑' k : ℕ, term k U := by
      funext U
      simp only [wilsonMaskedWeight4, hScut_Ψ, Real.exp_add]
      have hexp : Real.exp (β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) =
          ∑' k : ℕ, (β * ∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k /
            (Nat.factorial k : ℝ) := by
        rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq.symm
      rw [hexp, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      simp only [term, baseH, mul_pow]; ring
    rw [heq]
    have hterm_meas : ∀ k, Measurable (term k) := fun k =>
      measurable_const.mul ((hbaseH_meas.mul (hbaseH_meas.comp hθ_meas)).mul
        ((Finset.measurable_sum _ fun j _ => ((hbFeat_meas j).comp hθ_meas).mul (hbFeat_meas j)).pow_const k))
    have hterm_bd : ∀ k U, ‖term k U‖ ≤
        M_H ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)) := fun k U => by
      rw [Real.norm_eq_abs]; dsimp only [term]
      have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
      rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hβ k), abs_of_pos hfac, abs_mul, abs_mul, abs_pow]
      have h1 : |baseH U| * |baseH (thetaLinkPlane hM U)| ≤ M_H ^ 2 := by
        rw [sq]; exact mul_le_mul (hbaseH_bd U) (hbaseH_bd _) (abs_nonneg _) hM_H_nn
      have h2 : |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ^ k ≤ (Fintype.card J : ℝ) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) (hsumJ_bd U) k
      calc β ^ k / (Nat.factorial k : ℝ) *
            ((|baseH U| * |baseH (thetaLinkPlane hM U)|) *
              |∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U| ^ k)
          ≤ β ^ k / (Nat.factorial k : ℝ) * (M_H ^ 2 * (Fintype.card J : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) k) (sq_nonneg M_H))
              (div_nonneg (pow_nonneg hβ k) hfac.le)
        _ = M_H ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by rw [mul_pow]; ring
    have hterm_int : ∀ k, Integrable (term k) (configHaar4 L (2 * M)) := fun k =>
      Integrable.of_bound (hterm_meas k).aestronglyMeasurable _ (ae_of_all _ (hterm_bd k))
    have hterm_sum : Summable (fun k => ∫ U, ‖term k U‖ ∂configHaar4 L (2 * M)) := by
      have hdom : Summable (fun k : ℕ =>
          M_H ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ))) :=
        (NormedSpace.expSeries_div_hasSum_exp (β * (Fintype.card J : ℝ))).summable.mul_left (M_H ^ 2)
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hdom
      calc ∫ U, ‖term k U‖ ∂configHaar4 L (2 * M)
          ≤ ∫ _U, (M_H ^ 2 * ((β * (Fintype.card J : ℝ)) ^ k / (Nat.factorial k : ℝ)))
              ∂configHaar4 L (2 * M) :=
            integral_mono (hterm_int k).norm (integrable_const _) (hterm_bd k)
        _ = _ := by simp
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum]
    refine tsum_nonneg fun k => ?_
    dsimp only [term]; rw [integral_const_mul]
    refine mul_nonneg (div_nonneg (pow_nonneg hβ k) (by positivity)) ?_
    have hpow : ∀ U : Config4 L (2 * M),
        (baseH U * baseH (thetaLinkPlane hM U)) *
          (∑ j : J, bFeat j (thetaLinkPlane hM U) * bFeat j U) ^ k =
        ∑ α : Fin k → J,
          (baseH U * ∏ r : Fin k, bFeat (α r) U) *
            (baseH (thetaLinkPlane hM U) * ∏ r : Fin k, bFeat (α r) (thetaLinkPlane hM U)) := fun U => by
      rw [Fintype.sum_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpow]
    have hprod_le_one : ∀ (s : Finset (Fin k)) (α : Fin k → J) (U : Config4 L (2 * M)),
        ∏ r ∈ s, |bFeat (α r) U| ≤ 1 := by
      intro s α U
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s' hrs ih =>
        rw [Finset.prod_insert hrs]
        calc |bFeat (α r) U| * ∏ x ∈ s', |bFeat (α x) U| ≤ 1 * 1 :=
              mul_le_mul (hbFeat_abs _ _) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hα_bd : ∀ (α : Fin k → J) (U : Config4 L (2 * M)),
        |baseH U * ∏ r : Fin k, bFeat (α r) U| ≤ M_H := fun α U => by
      rw [abs_mul, Finset.abs_prod]
      calc |baseH U| * ∏ r : Fin k, |bFeat (α r) U| ≤ M_H * 1 :=
            mul_le_mul (hbaseH_bd U) (hprod_le_one Finset.univ α U)
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM_H_nn
        _ = M_H := mul_one _
    have hα_meas : ∀ α : Fin k → J, Measurable (fun U => baseH U * ∏ r : Fin k, bFeat (α r) U) :=
      fun α => hbaseH_meas.mul (Finset.measurable_prod _ fun r _ => hbFeat_meas (α r))
    have hα_int : ∀ α : Fin k → J,
        Integrable (fun U : Config4 L (2 * M) =>
          (baseH U * ∏ r : Fin k, bFeat (α r) U) *
            (baseH (thetaLinkPlane hM U) * ∏ r : Fin k, bFeat (α r) (thetaLinkPlane hM U)))
          (configHaar4 L (2 * M)) := fun α =>
      Integrable.of_bound ((hα_meas α).mul ((hα_meas α).comp hθ_meas)).aestronglyMeasurable
        (M_H * M_H) (ae_of_all _ fun U => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hα_bd α U) (hα_bd α _) (abs_nonneg _) hM_H_nn)
    rw [integral_finsetSum _ fun α _ => hα_int α]
    refine Finset.sum_nonneg fun α _ =>
      integral_configHaar4_upper_rp hM (hα_meas α) ⟨M_H, hα_bd α⟩ fun U V hUV => by
        dsimp only [baseH]
        rw [hHd U V hUV, wilsonOpenAction4Upper_dep β U V hUV]
        congr 1; exact Finset.prod_congr rfl fun r _ => hbFeat_dep (α r) U V hUV

  let aFeat : (Fin 4 × Fin 4) → Config4 L (2 * M) → ℝ := fun ic U => (aLink ic.1 U).1 ic.2
  have haFeat_theta : ∀ (ic : Fin 4 × Fin 4) (U : Config4 L (2 * M)),
      aFeat ic (thetaLinkPlane hM U) = (aLink ic.1 (thetaLinkPlane hM U)).1 ic.2 := fun _ _ => rfl
  have hsum4_eq : ∀ U : Config4 L (2 * M),
      ∑ i : Fin 4, xSide i U =
        ∑ ic : Fin 4 × Fin 4, aFeat ic (thetaLinkPlane hM U) * aFeat ic U := fun U => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [xSide, aFeat, SU2.inner]; rw [Fin.sum_univ_four]
  have hsum4_bd : ∀ U : Config4 L (2 * M), |∑ i : Fin 4, xSide i U| ≤ 16 := fun U => by
    rw [hsum4_eq]
    calc |∑ ic : Fin 4 × Fin 4, aFeat ic (thetaLinkPlane hM U) * aFeat ic U|
        ≤ ∑ ic : Fin 4 × Fin 4, |aFeat ic (thetaLinkPlane hM U) * aFeat ic U| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ic : Fin 4 × Fin 4, (1 : ℝ) := Finset.sum_le_sum fun ic _ => by
          rw [abs_mul]
          exact (mul_le_mul (SU2.abs_coord_le_one _ _) (SU2.abs_coord_le_one _ _) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
      _ = 16 := by simp
  obtain ⟨U₁, _, hWcut_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hWcut_cont.continuousOn
  set MW := wilsonMaskedWeight4 hM (cutMask L) β (Ψ U₁)
  have hMW_nn : 0 ≤ MW := (Real.exp_pos _).le
  have hWcut_bd : ∀ U, |wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)| ≤ MW := fun U => by
    dsimp only [wilsonMaskedWeight4]
    rw [abs_of_pos (Real.exp_pos _)]; exact hWcut_max (Set.mem_univ U)
  let sTerm : ℕ → Config4 L (2 * M) → ℝ := fun n U =>
    (β ^ n / (Nat.factorial n : ℝ)) *
      (F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
        (∑ i : Fin 4, xSide i U) ^ n)
  have hfull_tsum : (fun U => F (Ψ U) * F (thetaLinkPlane hM (Ψ U)) * wilsonWeight4 β (Ψ U)) =
      fun U => ∑' n : ℕ, sTerm n U := by
    funext U
    simp only [hΨ_F, hΨ_Ftheta, wilsonWeight4, hSfull_Ψ, Real.exp_add]
    have hexp : Real.exp (β * ∑ i : Fin 4, xSide i U) =
        ∑' n : ℕ, (β * ∑ i : Fin 4, xSide i U) ^ n / (Nat.factorial n : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq.symm
    rw [hexp, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [sTerm, wilsonMaskedWeight4, mul_pow]; ring
  have hsTerm_meas : ∀ n, Measurable (sTerm n) := fun n =>
    measurable_const.mul (((hF_meas.mul (hF_meas.comp hθ_meas)).mul hWcut_cont.measurable).mul
      ((Finset.measurable_sum _ fun i _ =>
        SU2.continuous_inner.measurable.comp
          (((haLink_meas i).comp hθ_meas).prodMk (haLink_meas i))).pow_const n))
  have hsTerm_bd : ∀ n U, ‖sTerm n U‖ ≤
      (max C 0 ^ 2 * MW) * ((16 * β) ^ n / (Nat.factorial n : ℝ)) := fun n U => by
    rw [Real.norm_eq_abs]; dsimp only [sTerm]
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hβ n), abs_of_pos hfac, abs_mul, abs_mul, abs_mul, abs_pow]
    have h1 : |F U| * |F (thetaLinkPlane hM U)| ≤ max C 0 ^ 2 := by
      rw [sq]; exact mul_le_mul ((hC U).trans (le_max_left _ _)) ((hC _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    have h2 : |∑ i : Fin 4, xSide i U| ^ n ≤ (16 : ℝ) ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) (hsum4_bd U) n
    calc β ^ n / (Nat.factorial n : ℝ) *
          (|F U| * |F (thetaLinkPlane hM U)| * |wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)| *
            |∑ i : Fin 4, xSide i U| ^ n)
        ≤ β ^ n / (Nat.factorial n : ℝ) * ((max C 0 ^ 2 * MW) * (16 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul h1 (hWcut_bd U) (abs_nonneg _) (sq_nonneg _)) h2
              (pow_nonneg (abs_nonneg _) n) (mul_nonneg (sq_nonneg _) hMW_nn))
            (div_nonneg (pow_nonneg hβ n) hfac.le)
      _ = (max C 0 ^ 2 * MW) * ((16 * β) ^ n / (Nat.factorial n : ℝ)) := by rw [mul_pow]; ring
  have hsTerm_int : ∀ n, Integrable (sTerm n) (configHaar4 L (2 * M)) := fun n =>
    Integrable.of_bound (hsTerm_meas n).aestronglyMeasurable _ (ae_of_all _ (hsTerm_bd n))
  have hsTerm_sum : Summable (fun n => ∫ U, ‖sTerm n U‖ ∂configHaar4 L (2 * M)) := by
    have hdom : Summable (fun n : ℕ =>
        (max C 0 ^ 2 * MW) * ((16 * β) ^ n / (Nat.factorial n : ℝ))) :=
      (NormedSpace.expSeries_div_hasSum_exp (16 * β)).summable.mul_left _
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hdom
    calc ∫ U, ‖sTerm n U‖ ∂configHaar4 L (2 * M)
        ≤ ∫ _U, ((max C 0 ^ 2 * MW) * ((16 * β) ^ n / (Nat.factorial n : ℝ)))
            ∂configHaar4 L (2 * M) :=
          integral_mono (hsTerm_int n).norm (integrable_const _) (hsTerm_bd n)
      _ = _ := by simp
  have hsTerm_summable : Summable (fun n => ∫ U, sTerm n U ∂configHaar4 L (2 * M)) :=
    Summable.of_norm_bounded hsTerm_sum fun n => by
      rw [Real.norm_eq_abs]
      exact (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (ae_of_all _ fun U => (Real.norm_eq_abs _).symm))

  have hsTerm_nonneg : ∀ n : ℕ, 0 ≤ ∫ U, sTerm n U ∂configHaar4 L (2 * M) := fun n => by
    dsimp only [sTerm]; rw [integral_const_mul]
    refine mul_nonneg (div_nonneg (pow_nonneg hβ n) (by positivity)) ?_
    have hpow : ∀ U : Config4 L (2 * M),
        F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
          (∑ i : Fin 4, xSide i U) ^ n =
        ∑ γ : Fin n → Fin 4 × Fin 4,
          (F U * ∏ r : Fin n, aFeat (γ r) U) *
          (F (thetaLinkPlane hM U) * ∏ r : Fin n, aFeat (γ r) (thetaLinkPlane hM U)) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) := fun U => by
      rw [hsum4_eq, Fintype.sum_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpow]
    have hprod_le1 : ∀ (γ : Fin n → Fin 4 × Fin 4) U, |∏ r : Fin n, aFeat (γ r) U| ≤ 1 := fun γ U => by
      rw [Finset.abs_prod]
      have h : ∀ s : Finset (Fin n), ∏ r ∈ s, |aFeat (γ r) U| ≤ 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert r s' hrs ih =>
          rw [Finset.prod_insert hrs]
          exact (mul_le_mul (SU2.abs_coord_le_one _ _) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
      exact h Finset.univ
    have hγ_meas : ∀ γ : Fin n → Fin 4 × Fin 4,
        Measurable (fun U => F U * ∏ r : Fin n, aFeat (γ r) U) := fun γ =>
      hF_meas.mul (Finset.measurable_prod _ fun r _ => (continuous_su2_coord (γ r).2).measurable.comp (haLink_meas (γ r).1))
    have hγ_bd : ∀ (γ : Fin n → Fin 4 × Fin 4) (U : Config4 L (2 * M)),
        |F U * ∏ r : Fin n, aFeat (γ r) U| ≤ max C 0 := fun γ U => by
      rw [abs_mul]
      exact (mul_le_mul ((hC U).trans (le_max_left _ _)) (hprod_le1 γ U) (abs_nonneg _)
        (le_max_right _ _)).trans_eq (mul_one _)
    have hγ_int : ∀ γ : Fin n → Fin 4 × Fin 4,
        Integrable (fun U => (F U * ∏ r : Fin n, aFeat (γ r) U) *
          (F (thetaLinkPlane hM U) * ∏ r : Fin n, aFeat (γ r) (thetaLinkPlane hM U)) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) (configHaar4 L (2 * M)) := fun γ =>
      Integrable.of_bound (((hγ_meas γ).mul ((hγ_meas γ).comp hθ_meas)).mul hWcut_cont.measurable).aestronglyMeasurable
        (max C 0 ^ 2 * MW) (ae_of_all _ fun U => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
          exact mul_le_mul (mul_le_mul (hγ_bd γ U) (hγ_bd γ _) (abs_nonneg _) (le_max_right _ _))
            (hWcut_bd U) (abs_nonneg _) (by positivity))
    rw [integral_finsetSum _ fun γ _ => hγ_int γ]
    refine Finset.sum_nonneg fun γ _ =>
      hCutRP (hγ_meas γ) ⟨max C 0, hγ_bd γ⟩ fun U V hUV => by
        rw [hF_dep U V hUV]; congr 1
        refine Finset.prod_congr rfl fun r _ => by dsimp only [aFeat]; rw [haLink_dep _ U V hUV]

  have hsTerm_0 : ∫ U, sTerm 0 U ∂configHaar4 L (2 * M) =
      ∫ U, F (Ψ U) * F (thetaLinkPlane hM (Ψ U)) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)
        ∂configHaar4 L (2 * M) := by
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp [sTerm, hΨ_F, hΨ_Ftheta]
  have hsTerm_4 :
      (β ^ 4 / 64) *
        (∫ U, (F (Ψ U) * boxP0 hM (Ψ U)) *
          (F (thetaLinkPlane hM (Ψ U)) * boxP0 hM (thetaLinkPlane hM (Ψ U))) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) ∂configHaar4 L (2 * M)) ≤
      ∫ U, sTerm 4 U ∂configHaar4 L (2 * M) := by

    let bijFin4 : Finset (Fin 4 → Fin 4) := Finset.univ.filter Function.Bijective
    have hbij_card : bijFin4.card = 24 := by
      have hcard : bijFin4.card = Fintype.card (Equiv.Perm (Fin 4)) := by
        refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
          (fun _ _ => Finset.mem_univ _)
          (fun f₁ _ f₂ _ h => by funext x; exact congrArg (fun e : Equiv.Perm (Fin 4) => e x) h)
          (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, by ext x; rfl⟩)
      rw [hcard, Fintype.card_perm, Fintype.card_fin]; decide
    have hpow4 : ∀ U : Config4 L (2 * M),
        (∑ i : Fin 4, xSide i U) ^ 4 =
          24 * (xSide 0 U * xSide 1 U * xSide 2 U * xSide 3 U) +
          ∑ α ∈ Finset.univ.filter (fun α : Fin 4 → Fin 4 => ¬ Function.Bijective α),
            ∏ r : Fin 4, xSide (α r) U := fun U => by
      rw [Fintype.sum_pow, ← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Bijective]
      congr 1
      have hconst : ∀ α ∈ bijFin4, ∏ r : Fin 4, xSide (α r) U =
          xSide 0 U * xSide 1 U * xSide 2 U * xSide 3 U := fun α hα => by
        let e : Equiv.Perm (Fin 4) := Equiv.ofBijective α (Finset.mem_filter.mp hα).2
        have hperm : ∏ r : Fin 4, xSide (e r) U = ∏ i : Fin 4, xSide i U :=
          Fintype.prod_equiv e (fun r => xSide (e r) U) (fun i => xSide i U) (fun _ => rfl)
        change ∏ r : Fin 4, xSide (e r) U = _
        rw [hperm, Fin.prod_univ_four]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hbij_card, nsmul_eq_mul]
      norm_num
    have h4_decomp : ∀ U : Config4 L (2 * M),
        sTerm 4 U =
          (β ^ 4 / 64) *
            ((F U * boxP0 hM U) * (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) *
              wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) +
          (β ^ 4 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) *
            (F (thetaLinkPlane hM U) *
              plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
                (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx) *
            wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) +
          ((β ^ 4 / 24) * ∑ α ∈ Finset.univ.filter (fun α : Fin 4 → Fin 4 => ¬ Function.Bijective α),
            F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
              ∏ r : Fin 4, xSide (α r) U) := fun U => by
      dsimp only [sTerm]
      have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac4, hpow4 U]
      have hproj := prod_four_su2_inner_sub_plaq_eq_sum
        (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
        (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U))
        (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U)
      change xSide 0 U * xSide 1 U * xSide 2 U * xSide 3 U =
        (1 / 64 : ℝ) * boxP0 hM (thetaLinkPlane hM U) * boxP0 hM U +
          ∑ idx, plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
            (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx *
            plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx at hproj
      rw [hproj, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hsum_idx :
          β ^ 4 / 24 * (F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
            (24 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
                (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx *
                plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx)) =
          β ^ 4 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) *
            (F (thetaLinkPlane hM U) *
              plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
                (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx) *
            wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      have h1 : β ^ 4 / 24 *
          (F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
            (24 * ((1 / 64 : ℝ) * boxP0 hM (thetaLinkPlane hM U) * boxP0 hM U +
              ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
                plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
                  (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx *
                  plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx))) =
          (β ^ 4 / 64) *
            ((F U * boxP0 hM U) * (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) *
              wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) +
          β ^ 4 / 24 * (F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
            (24 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
                (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx *
                plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx)) := by ring
      have h2 : β ^ 4 / 24 *
          (∑ α ∈ Finset.univ.filter (fun α : Fin 4 → Fin 4 => ¬ Function.Bijective α),
            F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
              ∏ r : Fin 4, xSide (α r) U) =
          (β ^ 4 / 24) *
            ∑ α ∈ Finset.univ.filter (fun α : Fin 4 → Fin 4 => ¬ Function.Bijective α),
              F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
                ∏ r : Fin 4, xSide (α r) U := rfl
      rw [mul_add, h1, hsum_idx, Finset.mul_sum]
      congr 1; rw [Finset.mul_sum]

    have horth_meas : ∀ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        Measurable (fun U => F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) :=
      fun idx => hF_meas.mul ((((continuous_su2_coord idx.1).measurable.comp (haLink_meas 0)).mul
        ((continuous_su2_coord idx.2.1).measurable.comp (haLink_meas 1)) |>.mul
        ((continuous_su2_coord idx.2.2.1).measurable.comp (haLink_meas 2)) |>.mul
        ((continuous_su2_coord idx.2.2.2).measurable.comp (haLink_meas 3))).sub
        (((measurable_boxP0 hM).div_const 64).mul measurable_const))
    have horth_bd : ∀ idx U,
        |F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx| ≤ max C 0 * 2 := fun idx U => by
      rw [abs_mul]
      have hp_bd : |plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx| ≤ 2 := by
        unfold plaqOrth
        have h1 : |(aLink 0 U).1 idx.1 * (aLink 1 U).1 idx.2.1 *
            (aLink 2 U).1 idx.2.2.1 * (aLink 3 U).1 idx.2.2.2| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_mul]
          have c0 := SU2.abs_coord_le_one (aLink 0 U) idx.1
          have c1 := SU2.abs_coord_le_one (aLink 1 U) idx.2.1
          have c2 := SU2.abs_coord_le_one (aLink 2 U) idx.2.2.1
          have c3 := SU2.abs_coord_le_one (aLink 3 U) idx.2.2.2
          have h01 := (mul_le_mul c0 c1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have h012 := (mul_le_mul h01 c2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul h012 c3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have h2 : |SU2.normTrace (aLink 0 U * aLink 1 U * (aLink 2 U)⁻¹ * (aLink 3 U)⁻¹) / 64 *
            plaqAlpha idx| ≤ 1 := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
          have hnt := SU2.abs_normTrace_le_one (aLink 0 U * aLink 1 U * (aLink 2 U)⁻¹ * (aLink 3 U)⁻¹)
          have hα := SU2.abs_normTrace_le_one
            (su2Basis idx.1 * su2Basis idx.2.1 * (su2Basis idx.2.2.1)⁻¹ * (su2Basis idx.2.2.2)⁻¹)
          calc |SU2.normTrace _| / 64 * |plaqAlpha idx| ≤ (1 / 64) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_right hnt (by norm_num)) hα (abs_nonneg _) (by norm_num)
            _ ≤ 1 := by norm_num
        exact (abs_sub _ _).trans (by linarith)
      exact mul_le_mul ((hC U).trans (le_max_left _ _)) hp_bd (abs_nonneg _) (le_max_right _ _)
    have hInt1_base : Integrable (fun U =>
        (F U * boxP0 hM U) * (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) (configHaar4 L (2 * M)) :=
      Integrable.of_bound
        ((((hF_meas.mul (measurable_boxP0 hM)).mul
          ((hF_meas.comp hθ_meas).mul ((measurable_boxP0 hM).comp hθ_meas))).mul
          hWcut_cont.measurable)).aestronglyMeasurable (max C 0 ^ 2 * MW) (ae_of_all _ fun U => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, sq]
            have h1 : |F U| * |boxP0 hM U| ≤ max C 0 :=
              (mul_le_mul ((hC U).trans (le_max_left _ _)) (SU2.abs_normTrace_le_one _)
                (abs_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
            have h2 : |F (thetaLinkPlane hM U)| * |boxP0 hM (thetaLinkPlane hM U)| ≤ max C 0 :=
              (mul_le_mul ((hC _).trans (le_max_left _ _)) (SU2.abs_normTrace_le_one _)
                (abs_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (le_max_right _ _))
              (hWcut_bd U) (abs_nonneg _) (by positivity))
    have hInt1 : Integrable (fun U => (β ^ 4 / 64) *
        ((F U * boxP0 hM U) * (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U))) (configHaar4 L (2 * M)) :=
      hInt1_base.const_mul (β ^ 4 / 64)
    have hInt2_each : ∀ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        Integrable (fun U => (F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) *
          (F (thetaLinkPlane hM U) *
            plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
              (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) (configHaar4 L (2 * M)) := fun idx =>
      Integrable.of_bound
        (((horth_meas idx).mul ((horth_meas idx).comp hθ_meas)).mul hWcut_cont.measurable).aestronglyMeasurable
        ((max C 0 * 2) ^ 2 * MW) (ae_of_all _ fun U => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
          exact mul_le_mul (mul_le_mul (horth_bd idx U) (horth_bd idx _) (abs_nonneg _) (by positivity))
            (hWcut_bd U) (abs_nonneg _) (by positivity))
    have hInt2 : Integrable (fun U => β ^ 4 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        (F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) *
        (F (thetaLinkPlane hM U) *
          plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
            (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx) *
        wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) (configHaar4 L (2 * M)) :=
      (integrable_finsetSum _ fun idx _ => hInt2_each idx).const_mul _
    have hInt3_each : ∀ α : Fin 4 → Fin 4,
        Integrable (fun U => F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
          ∏ r : Fin 4, xSide (α r) U) (configHaar4 L (2 * M)) := fun α =>
      Integrable.of_bound
        (((hF_meas.mul (hF_meas.comp hθ_meas)).mul hWcut_cont.measurable).mul
          (Finset.measurable_prod _ fun r _ => SU2.continuous_inner.measurable.comp
            (((haLink_meas (α r)).comp hθ_meas).prodMk (haLink_meas (α r))))).aestronglyMeasurable
        (max C 0 ^ 2 * MW * 4 ^ 4) (ae_of_all _ fun U => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
          have hx_le : |∏ r : Fin 4, xSide (α r) U| ≤ 4 ^ 4 := by
            rw [Finset.abs_prod]
            have hx1 : ∀ i : Fin 4, |xSide i U| ≤ 4 := fun i => by
              dsimp only [xSide, SU2.inner]
              have h0 := SU2.abs_coord_le_one (aLink i (thetaLinkPlane hM U)) 0
              have h1 := SU2.abs_coord_le_one (aLink i (thetaLinkPlane hM U)) 1
              have h2 := SU2.abs_coord_le_one (aLink i (thetaLinkPlane hM U)) 2
              have h3 := SU2.abs_coord_le_one (aLink i (thetaLinkPlane hM U)) 3
              have g0 := SU2.abs_coord_le_one (aLink i U) 0
              have g1 := SU2.abs_coord_le_one (aLink i U) 1
              have g2 := SU2.abs_coord_le_one (aLink i U) 2
              have g3 := SU2.abs_coord_le_one (aLink i U) 3
              have m0 := (mul_le_mul h0 g0 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have m1 := (mul_le_mul h1 g1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have m2 := (mul_le_mul h2 g2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have m3 := (mul_le_mul h3 g3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
              rw [← abs_mul] at m0 m1 m2 m3
              linarith [abs_add_le ((aLink i (thetaLinkPlane hM U)).1 0 * (aLink i U).1 0 +
                (aLink i (thetaLinkPlane hM U)).1 1 * (aLink i U).1 1 +
                (aLink i (thetaLinkPlane hM U)).1 2 * (aLink i U).1 2)
                ((aLink i (thetaLinkPlane hM U)).1 3 * (aLink i U).1 3),
                abs_add_le ((aLink i (thetaLinkPlane hM U)).1 0 * (aLink i U).1 0 +
                (aLink i (thetaLinkPlane hM U)).1 1 * (aLink i U).1 1)
                ((aLink i (thetaLinkPlane hM U)).1 2 * (aLink i U).1 2),
                abs_add_le ((aLink i (thetaLinkPlane hM U)).1 0 * (aLink i U).1 0)
                ((aLink i (thetaLinkPlane hM U)).1 1 * (aLink i U).1 1)]
            rw [Fin.prod_univ_four]
            have h01 := mul_le_mul (hx1 (α 0)) (hx1 (α 1)) (abs_nonneg _) (by norm_num)
            have h012 := mul_le_mul h01 (hx1 (α 2)) (abs_nonneg _) (by norm_num)
            have h0123 := mul_le_mul h012 (hx1 (α 3)) (abs_nonneg _) (by norm_num)
            linarith
          exact mul_le_mul (mul_le_mul (mul_le_mul ((hC U).trans (le_max_left _ _))
            ((hC _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)) (hWcut_bd U)
            (abs_nonneg _) (by positivity)) hx_le (abs_nonneg _) (by positivity))
    have hInt3 : Integrable (fun U => (β ^ 4 / 24) *
        ∑ α ∈ Finset.univ.filter (fun α : Fin 4 → Fin 4 => ¬ Function.Bijective α),
          F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
            ∏ r : Fin 4, xSide (α r) U) (configHaar4 L (2 * M)) :=
      (integrable_finsetSum _ fun α _ => hInt3_each α).const_mul _
    have hnonneg2 : 0 ≤ ∫ U, β ^ 4 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        (F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) *
        (F (thetaLinkPlane hM U) *
          plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
            (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx) *
        wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) ∂configHaar4 L (2 * M) := by
      rw [integral_const_mul, integral_finsetSum _ fun idx _ => hInt2_each idx]
      refine mul_nonneg (pow_nonneg hβ 4) (Finset.sum_nonneg fun idx _ => ?_)
      refine hCutRP (horth_meas idx) ⟨max C 0 * 2, horth_bd idx⟩ fun U V hUV => by
        rw [hF_dep U V hUV, haLink_dep 0 U V hUV, haLink_dep 1 U V hUV,
          haLink_dep 2 U V hUV, haLink_dep 3 U V hUV]
    have hnonneg3 : 0 ≤ ∫ U, (β ^ 4 / 24) *
        ∑ α ∈ Finset.univ.filter (fun α : Fin 4 → Fin 4 => ¬ Function.Bijective α),
          F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
            ∏ r : Fin 4, xSide (α r) U ∂configHaar4 L (2 * M) := by
      rw [integral_const_mul, integral_finsetSum _ fun α _ => hInt3_each α]
      refine mul_nonneg (div_nonneg (pow_nonneg hβ 4) (by norm_num)) (Finset.sum_nonneg fun α _ => ?_)
      have hexp_α : ∀ U : Config4 L (2 * M),
          F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
            ∏ r : Fin 4, xSide (α r) U =
          ∑ c : Fin 4 → Fin 4,
            (F U * ∏ r : Fin 4, aFeat (α r, c r) U) *
            (F (thetaLinkPlane hM U) * ∏ r : Fin 4, aFeat (α r, c r) (thetaLinkPlane hM U)) *
            wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) := fun U => by
        have hpx : ∏ r : Fin 4, xSide (α r) U =
            ∑ c : Fin 4 → Fin 4, ∏ r : Fin 4,
              aFeat (α r, c r) (thetaLinkPlane hM U) * aFeat (α r, c r) U := by
          have h1 : ∀ r : Fin 4, xSide (α r) U =
              ∑ j : Fin 4, aFeat (α r, j) (thetaLinkPlane hM U) * aFeat (α r, j) U := fun r => by
            dsimp only [xSide, aFeat, SU2.inner]; rw [Fin.sum_univ_four]
          simp_rw [h1]
          exact Fintype.prod_sum _
        rw [hpx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [Finset.prod_mul_distrib]; ring
      simp_rw [hexp_α]
      have hc_meas : ∀ c : Fin 4 → Fin 4,
          Measurable (fun U => F U * ∏ r : Fin 4, aFeat (α r, c r) U) := fun c =>
        hF_meas.mul (Finset.measurable_prod _ fun r _ =>
          (continuous_su2_coord (c r)).measurable.comp (haLink_meas (α r)))
      have hc_bd : ∀ (c : Fin 4 → Fin 4) (U : Config4 L (2 * M)),
          |F U * ∏ r : Fin 4, aFeat (α r, c r) U| ≤ max C 0 := fun c U => by
        rw [abs_mul, Finset.abs_prod, Fin.prod_univ_four]
        have p0 := SU2.abs_coord_le_one (aLink (α 0) U) (c 0)
        have p1 := SU2.abs_coord_le_one (aLink (α 1) U) (c 1)
        have p2 := SU2.abs_coord_le_one (aLink (α 2) U) (c 2)
        have p3 := SU2.abs_coord_le_one (aLink (α 3) U) (c 3)
        have m01 := (mul_le_mul p0 p1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have m012 := (mul_le_mul m01 p2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have m0123 := (mul_le_mul m012 p3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul ((hC U).trans (le_max_left _ _)) m0123 (by positivity)
          (le_max_right _ _)).trans_eq (mul_one _)
      have hc_int : ∀ c : Fin 4 → Fin 4,
          Integrable (fun U => (F U * ∏ r : Fin 4, aFeat (α r, c r) U) *
            (F (thetaLinkPlane hM U) * ∏ r : Fin 4, aFeat (α r, c r) (thetaLinkPlane hM U)) *
            wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) (configHaar4 L (2 * M)) := fun c =>
        Integrable.of_bound (((hc_meas c).mul ((hc_meas c).comp hθ_meas)).mul hWcut_cont.measurable).aestronglyMeasurable
          (max C 0 ^ 2 * MW) (ae_of_all _ fun U => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
            exact mul_le_mul (mul_le_mul (hc_bd c U) (hc_bd c _) (abs_nonneg _) (le_max_right _ _))
              (hWcut_bd U) (abs_nonneg _) (by positivity))
      rw [integral_finsetSum _ fun c _ => hc_int c]
      refine Finset.sum_nonneg fun c _ =>
        hCutRP (hc_meas c) ⟨max C 0, hc_bd c⟩ fun U V hUV => by
          rw [hF_dep U V hUV]; congr 1
          exact Finset.prod_congr rfl fun r _ => by dsimp only [aFeat]; rw [haLink_dep _ U V hUV]
    have h4_int : ∫ U, sTerm 4 U ∂configHaar4 L (2 * M) =
        (∫ U, (β ^ 4 / 64) *
          ((F U * boxP0 hM U) * (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) *
            wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) ∂configHaar4 L (2 * M)) +
        (∫ U, β ^ 4 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
          (F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) *
          (F (thetaLinkPlane hM U) *
            plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
              (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) ∂configHaar4 L (2 * M)) +
        (∫ U, (β ^ 4 / 24) *
          ∑ α ∈ Finset.univ.filter (fun α : Fin 4 → Fin 4 => ¬ Function.Bijective α),
            F U * F (thetaLinkPlane hM U) * wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) *
              ∏ r : Fin 4, xSide (α r) U ∂configHaar4 L (2 * M)) := by
      have hInt12 : Integrable (fun U =>
          (β ^ 4 / 64) *
            ((F U * boxP0 hM U) * (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) *
              wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) +
          β ^ 4 * ∑ idx : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (F U * plaqOrth (aLink 0 U) (aLink 1 U) (aLink 2 U) (aLink 3 U) idx) *
            (F (thetaLinkPlane hM U) *
              plaqOrth (aLink 0 (thetaLinkPlane hM U)) (aLink 1 (thetaLinkPlane hM U))
                (aLink 2 (thetaLinkPlane hM U)) (aLink 3 (thetaLinkPlane hM U)) idx) *
            wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) (configHaar4 L (2 * M)) :=
        hInt1.add hInt2
      have heq4 : sTerm 4 = _ := funext h4_decomp
      rw [heq4]; dsimp only
      rw [integral_add hInt12 hInt3, integral_add hInt1 hInt2]
    have h1_eq : ∫ U, (β ^ 4 / 64) *
        ((F U * boxP0 hM U) * (F (thetaLinkPlane hM U) * boxP0 hM (thetaLinkPlane hM U)) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U)) ∂configHaar4 L (2 * M) =
      (β ^ 4 / 64) *
        ∫ U, (F (Ψ U) * boxP0 hM (Ψ U)) *
          (F (thetaLinkPlane hM (Ψ U)) * boxP0 hM (thetaLinkPlane hM (Ψ U))) *
          wilsonMaskedWeight4 hM (cutMask L) β (Ψ U) ∂configHaar4 L (2 * M) := by
      rw [integral_const_mul]; congr 1
      refine integral_congr_ae (ae_of_all _ fun U => by simp only [hΨ_F, hΨ_Ftheta, hΨ_P0, hΨ_P0theta])
    linarith

  rw [hfull_tsum, ← MeasureTheory.integral_tsum_of_summable_integral_norm hsTerm_int hsTerm_sum]
  have hsum_ge : (∫ U, sTerm 0 U ∂configHaar4 L (2 * M)) + (∫ U, sTerm 4 U ∂configHaar4 L (2 * M)) ≤
      ∑' n : ℕ, ∫ U, sTerm n U ∂configHaar4 L (2 * M) := by
    have h04 : ({0, 4} : Finset ℕ).sum (fun n => ∫ U, sTerm n U ∂configHaar4 L (2 * M)) ≤
        ∑' n : ℕ, ∫ U, sTerm n U ∂configHaar4 L (2 * M) :=
      hsTerm_summable.sum_le_tsum {0, 4} fun n _ => hsTerm_nonneg n
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 4)] using h04
  linarith

lemma wilsonMaskedExpect4_plaq_var_lower (L M : ℕ) [NeZero L] (hL : 2 ≤ L) (hM2 : 2 ≤ M)
    [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) (m₁ : ℝ) :
    (1 / 4 : ℝ) * Real.exp (-12 * β) ≤
      wilsonMaskedExpect4 L M (by omega : 1 ≤ M) (cutMask L) β
        (fun U => (boxP0 (by omega : 1 ≤ M) U - m₁) ^ 2) := by
  have hM : 1 ≤ M := by omega
  let x0 : Site4 L (2 * M) := ((0 : Fin L), 0, 0, ⟨M, by omega⟩)
  let e1 : Link4 L (2 * M) := (x0, 0)
  have hL01 : finSuccMod (0 : Fin L) ≠ (0 : Fin L) := finSuccMod_ne_self hL 0
  have hback3 : backSite4 x0 3 = ((0 : Fin L), 0, 0, ⟨M - 1, by omega⟩) := by
    apply Prod.ext; · rfl
    apply Prod.ext; · rfl
    apply Prod.ext; · rfl
    apply Fin.ext
    change (finPredMod (⟨M, by omega⟩ : Fin (2 * M))).val = M - 1
    simp only [finPredMod]
    have hmod : M + 2 * M - 1 = 2 * M + (M - 1) := by omega
    rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hback3_ne : backSite4 x0 3 ≠ x0 := by
    intro h
    have ht := congrArg (fun x : Site4 L (2 * M) => x.2.2.2.val) h
    rw [hback3] at ht
    dsimp only [x0] at ht
    omega

  let T5 : Finset (Site4 L (2 * M) × (Fin 4 × Fin 4)) :=
    {(x0, (0, 1)), (x0, (0, 2)), (x0, (0, 3)), (backSite4 x0 1, (0, 1)), (backSite4 x0 2, (0, 2))}
  let T6 : Finset (Site4 L (2 * M) × (Fin 4 × Fin 4)) :=
    insert (backSite4 x0 3, (0, 3)) T5
  have hT5_not : (backSite4 x0 3, (0, 3)) ∉ T5 := by
    simp only [T5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨hx, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hback3_ne hx
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hT5_card : T5.card ≤ 5 := by
    calc T5.card ≤ ({(x0, (0, 2)), (x0, (0, 3)), (backSite4 x0 1, (0, 1)), (backSite4 x0 2, (0, 2))} :
            Finset (Site4 L (2 * M) × (Fin 4 × Fin 4))).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({(x0, (0, 3)), (backSite4 x0 1, (0, 1)), (backSite4 x0 2, (0, 2))} :
            Finset (Site4 L (2 * M) × (Fin 4 × Fin 4))).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({(backSite4 x0 1, (0, 1)), (backSite4 x0 2, (0, 2))} :
            Finset (Site4 L (2 * M) × (Fin 4 × Fin 4))).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ ≤ ({(backSite4 x0 2, (0, 2))} :
            Finset (Site4 L (2 * M) × (Fin 4 × Fin 4))).card + 1 + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1
      _ = 5 := by simp
  have hT6_sub : T6 ⊆ (Finset.univ : Finset (Site4 L (2 * M))) ×ˢ plaqPairs4 := by
    intro qp hqp
    simp only [T6, T5, Finset.mem_insert, Finset.mem_singleton] at hqp
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hplaq_unchanged : ∀ (U : Config4 L (2 * M)) (u : SU2) (x : Site4 L (2 * M)) (p : Fin 4 × Fin 4),
      p ∈ plaqPairs4 → (x, p) ∉ T6 →
      plaquetteHol4 (Function.update U e1 u) x p.1 p.2 = plaquetteHol4 U x p.1 p.2 := by
    intro U u x p hp hnot
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hp2_ne0 : p.2 ≠ 0 := by
      intro h0; rw [h0] at hlt
      have : p.1.val < 0 := hlt
      omega
    have h1 : (x, p.1) ≠ e1 := by
      intro heq
      have hx : x = x0 := congrArg Prod.fst heq
      have hp1 : p.1 = 0 := congrArg Prod.snd heq
      apply hnot; subst hx
      rcases p with ⟨μ, ν⟩; dsimp only at hp1 hlt; subst hp1
      fin_cases ν
      · exact absurd hlt (by decide)
      · simp [T6, T5]
      · simp [T6, T5]
      · simp [T6, T5]
    have h2 : (stepSite4 x p.1, p.2) ≠ e1 := fun heq => hp2_ne0 (congrArg Prod.snd heq)
    have h3 : (stepSite4 x p.2, p.1) ≠ e1 := by
      intro heq
      have hx : stepSite4 x p.2 = x0 := congrArg Prod.fst heq
      have hx' : x = backSite4 x0 p.2 := by rw [← hx, backSite4_stepSite4]
      have hp1 : p.1 = 0 := congrArg Prod.snd heq
      apply hnot; subst hx'
      rcases p with ⟨μ, ν⟩; dsimp only at hp1 hlt; subst hp1
      fin_cases ν
      · exact absurd hlt (by decide)
      · simp [T6, T5]
      · simp [T6, T5]
      · simp [T6, T5]
    have h4 : (x, p.2) ≠ e1 := fun heq => hp2_ne0 (congrArg Prod.snd heq)
    unfold plaquetteHol4
    rw [Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, Function.update_of_ne h4]
  have hS_meas : Measurable (wilsonMaskedAction4 hM (cutMask L) β) :=
    (continuous_wilsonMaskedAction4 hM (cutMask L) β).measurable
  have hS_bd : ∃ C : ℝ, ∀ U, |wilsonMaskedAction4 hM (cutMask L) β U| ≤ C := by
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((continuous_abs.comp (continuous_wilsonMaskedAction4 hM (cutMask L) β)).continuousOn)
    exact ⟨|wilsonMaskedAction4 hM (cutMask L) β U₀|, fun U => hmax (Set.mem_univ U)⟩
  have hF_meas : Measurable (fun U : Config4 L (2 * M) => (boxP0 hM U - m₁) ^ 2) :=
    ((measurable_boxP0 hM).sub measurable_const).pow_const 2
  have hF_bd : ∃ Mf : ℝ, ∀ U : Config4 L (2 * M), |(boxP0 hM U - m₁) ^ 2| ≤ Mf :=
    ⟨(1 + |m₁|) ^ 2, fun U => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hP : |boxP0 hM U| ≤ 1 := SU2.abs_normTrace_le_one _
      have h1 : |boxP0 hM U - m₁| ≤ 1 + |m₁| := by
        linarith [abs_sub (boxP0 hM U) m₁]
      calc (boxP0 hM U - m₁) ^ 2 = |boxP0 hM U - m₁| ^ 2 := (sq_abs _).symm
        _ ≤ (1 + |m₁|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2⟩

  have hlow := gibbsExpect_lower_of_singleLink_osc
    (S := wilsonMaskedAction4 hM (cutMask L) β)
    (F := fun U => (boxP0 hM U - m₁) ^ 2)
    hS_meas hS_bd hF_meas hF_bd (fun _ => sq_nonneg _) e1 (B := 6 * β) (m := 1 / 4) (by linarith)
    (fun U => by
      let S0 : ℝ := wilsonMaskedAction4 hM (cutMask L) β (Function.update U e1 1) -
        β * ∑ qp ∈ T5, SU2.normTrace (plaquetteHol4 (Function.update U e1 1) qp.1 qp.2.1 qp.2.2)
      refine ⟨S0, fun u => ?_⟩
      let U' := Function.update U e1 u
      let U1 := Function.update U e1 1
      have hU'eq : U' = Function.update U1 e1 u := by
        funext e; by_cases he : e = e1 <;> simp [U', U1, he]
      have hside_ne : ∀ i : Fin 4, i ≠ 0 →
          plaquetteHol4 U' ((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1,
            (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩)
            ⟨(sideLinkIdx (L := L) i).2.val, by omega⟩ 3 =
          plaquetteHol4 U1 ((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1,
            (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩)
            ⟨(sideLinkIdx (L := L) i).2.val, by omega⟩ 3 := by
        intro i hi
        fin_cases i
        · exact absurd rfl hi
        · rw [hU'eq]
          exact hplaq_unchanged U1 u _ (1, 3) (by decide) (by
            simp only [T6, T5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
              exact absurd h (by decide))
        · rw [hU'eq]
          exact hplaq_unchanged U1 u _ (0, 3) (by decide) (by
            simp only [T6, T5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            rintro (⟨hx, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hx, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
            · have hy := congrArg (fun x : Site4 L (2 * M) => x.2.1) hx
              rw [hback3] at hy; exact hL01 hy
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · have hy := congrArg (fun x : Site4 L (2 * M) => x.2.1) hx
              exact hL01 hy
            · exact absurd h (by decide)
            · exact absurd h (by decide))
        · rw [hU'eq]
          exact hplaq_unchanged U1 u _ (1, 3) (by decide) (by
            simp only [T6, T5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
              exact absurd h (by decide))
      have hdiff_act : wilsonAction4 β U' - wilsonAction4 β U1 =
          β * (SU2.normTrace (plaquetteHol4 U' (backSite4 x0 3) 0 3) -
            SU2.normTrace (plaquetteHol4 U1 (backSite4 x0 3) 0 3)) +
          β * ∑ qp ∈ T5, (SU2.normTrace (plaquetteHol4 U' qp.1 qp.2.1 qp.2.2) -
            SU2.normTrace (plaquetteHol4 U1 qp.1 qp.2.1 qp.2.2)) := by
        unfold wilsonAction4
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_product']
        have hzero : ∀ qp ∈ (Finset.univ : Finset (Site4 L (2 * M))) ×ˢ plaqPairs4, qp ∉ T6 →
            SU2.normTrace (plaquetteHol4 U' qp.1 qp.2.1 qp.2.2) -
              SU2.normTrace (plaquetteHol4 U1 qp.1 qp.2.1 qp.2.2) = 0 := fun qp hqp hnot => by
          rw [hU'eq, hplaq_unchanged U1 u qp.1 qp.2 (Finset.mem_product.mp hqp).2 hnot, sub_self]
        rw [← Finset.sum_subset hT6_sub hzero, Finset.sum_insert hT5_not, mul_add]
      have hdiff_side :
          (∑ i : Fin 4, SU2.normTrace (plaquetteHol4 U'
            ((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1,
              (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩)
            ⟨(sideLinkIdx (L := L) i).2.val, by omega⟩ 3)) -
          (∑ i : Fin 4, SU2.normTrace (plaquetteHol4 U1
            ((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1,
              (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩)
            ⟨(sideLinkIdx (L := L) i).2.val, by omega⟩ 3)) =
          SU2.normTrace (plaquetteHol4 U' (backSite4 x0 3) 0 3) -
            SU2.normTrace (plaquetteHol4 U1 (backSite4 x0 3) 0 3) := by
        rw [← Finset.sum_sub_distrib, Fin.sum_univ_four]
        rw [hside_ne 1 (by decide), hside_ne 2 (by decide), hside_ne 3 (by decide)]
        simp only [sub_self, add_zero, sideLinkIdx, hback3]
        rfl
      have hcut_diff : wilsonMaskedAction4 hM (cutMask L) β U' - S0 =
          β * ∑ qp ∈ T5, SU2.normTrace (plaquetteHol4 U' qp.1 qp.2.1 qp.2.2) := by
        have h1 := wilsonAction4_eq_cut_add_four hL hM β U'
        have h2 := wilsonAction4_eq_cut_add_four hL hM β U1
        have hβside := congrArg (β * ·) hdiff_side
        rw [mul_sub, mul_sub] at hβside
        dsimp only [S0]
        rw [Finset.sum_sub_distrib, mul_sub] at hdiff_act
        linarith
      change |wilsonMaskedAction4 hM (cutMask L) β U' - S0| ≤ 6 * β
      rw [hcut_diff, abs_mul, abs_of_nonneg hβ]
      have hsum_le : |∑ qp ∈ T5, SU2.normTrace (plaquetteHol4 U' qp.1 qp.2.1 qp.2.2)| ≤ 6 := by
        calc |∑ qp ∈ T5, SU2.normTrace (plaquetteHol4 U' qp.1 qp.2.1 qp.2.2)|
            ≤ ∑ qp ∈ T5, |SU2.normTrace (plaquetteHol4 U' qp.1 qp.2.1 qp.2.2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _qp ∈ T5, (1 : ℝ) := Finset.sum_le_sum fun _ _ => SU2.abs_normTrace_le_one _
          _ = (T5.card : ℝ) := by simp
          _ ≤ 6 := by exact_mod_cast (hT5_card.trans (by decide : 5 ≤ 6))
      nlinarith)
    (fun U => by
      let A : SU2 := U (stepSite4 x0 0, 1) * (U (stepSite4 x0 1, 0))⁻¹ * (U (x0, 1))⁻¹
      have hbox : ∀ u : SU2, boxP0 hM (Function.update U e1 u) = SU2.normTrace (u * A) := fun u => by
        unfold boxP0 plaquetteHol4
        have hne2 : (stepSite4 x0 0, (1 : Fin 4)) ≠ e1 := fun h => by
          have := congrArg Prod.snd h; dsimp only [e1] at this; exact absurd this (by decide)
        have hne3 : (stepSite4 x0 1, (0 : Fin 4)) ≠ e1 := fun h => by
          have hx := congrArg (fun p : Link4 L (2 * M) => p.1.2.1) h
          exact hL01 hx
        have hne4 : (x0, (1 : Fin 4)) ≠ e1 := fun h => by
          have := congrArg Prod.snd h; dsimp only [e1] at this; exact absurd this (by decide)
        change SU2.normTrace (Function.update U e1 u e1 *
          Function.update U e1 u (stepSite4 x0 0, 1) *
          (Function.update U e1 u (stepSite4 x0 1, 0))⁻¹ *
          (Function.update U e1 u (x0, 1))⁻¹) = _
        rw [Function.update_self, Function.update_of_ne hne2,
          Function.update_of_ne hne3, Function.update_of_ne hne4]
        dsimp only [A]; simp only [mul_assoc]
      simp_rw [hbox]
      have hmul := integral_su2Haar_mul_right A (fun g : SU2 => (SU2.normTrace g - m₁) ^ 2)
      rw [hmul, integral_su2Haar_normTrace_sub_sq m₁]
      nlinarith [sq_nonneg m₁])
  have hexp_eq : -2 * (6 * β) = -12 * β := by ring
  rw [hexp_eq] at hlow
  exact hlow

private lemma wilsonMaskedExpect4_const (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β c : ℝ) :
    wilsonMaskedExpect4 L M hM mask β (fun _ => c) = c := by
  unfold wilsonMaskedExpect4
  rw [integral_const_mul]
  change (wilsonMaskedPartition4 L M hM mask β)⁻¹ * (c * wilsonMaskedPartition4 L M hM mask β) = c
  have hZ := (wilsonMaskedPartition4_pos L M hM mask β).ne'
  field_simp [hZ]

private lemma wilsonMaskedExpect4_sub (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) {F G : Config4 L (2 * M) → ℝ}
    (hFm : Measurable F) (hFb : ∃ CF, ∀ U, |F U| ≤ CF)
    (hGm : Measurable G) (hGb : ∃ CG, ∀ U, |G U| ≤ CG) :
    wilsonMaskedExpect4 L M hM mask β (fun U => F U - G U) =
      wilsonMaskedExpect4 L M hM mask β F - wilsonMaskedExpect4 L M hM mask β G := by
  have hWcont : Continuous (wilsonMaskedWeight4 hM mask β) :=
    Real.continuous_exp.comp (continuous_wilsonMaskedAction4 hM mask β)
  obtain ⟨U₀, _, hWmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hWcont.continuousOn
  set MW := wilsonMaskedWeight4 hM mask β U₀
  have hWbd : ∀ U, |wilsonMaskedWeight4 hM mask β U| ≤ MW := fun U => by
    dsimp only [wilsonMaskedWeight4]
    rw [abs_of_pos (Real.exp_pos _)]; exact hWmax (Set.mem_univ U)
  rcases hFb with ⟨CF, hCF⟩; rcases hGb with ⟨CG, hCG⟩
  have hIF : Integrable (fun U => F U * wilsonMaskedWeight4 hM mask β U) (configHaar4 L (2 * M)) :=
    Integrable.of_bound (hFm.mul hWcont.measurable).aestronglyMeasurable
      (max CF 0 * max MW 0) (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hCF U).trans (le_max_left _ _)) ((hWbd U).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
  have hIG : Integrable (fun U => G U * wilsonMaskedWeight4 hM mask β U) (configHaar4 L (2 * M)) :=
    Integrable.of_bound (hGm.mul hWcont.measurable).aestronglyMeasurable
      (max CG 0 * max MW 0) (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hCG U).trans (le_max_left _ _)) ((hWbd U).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
  unfold wilsonMaskedExpect4
  have hsub : (fun U => (F U - G U) * wilsonMaskedWeight4 hM mask β U) =
      fun U => F U * wilsonMaskedWeight4 hM mask β U - G U * wilsonMaskedWeight4 hM mask β U := by
    funext U; ring
  rw [hsub, integral_sub hIF hIG, mul_sub]

private lemma wilsonMaskedExpect4_const_mul (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β c : ℝ) (F : Config4 L (2 * M) → ℝ) :
    wilsonMaskedExpect4 L M hM mask β (fun U => c * F U) =
      c * wilsonMaskedExpect4 L M hM mask β F := by
  unfold wilsonMaskedExpect4
  have hmul : (fun U => c * F U * wilsonMaskedWeight4 hM mask β U) =
      fun U => c * (F U * wilsonMaskedWeight4 hM mask β U) := by funext U; ring
  rw [hmul, integral_const_mul]; ring

private lemma abs_wilsonMaskedExpect4_le (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (mask : (Fin L × Fin L × Fin L) × Fin 3 → Bool) (β : ℝ) {F : Config4 L (2 * M) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hFm : Measurable F) (hFb : ∀ U, |F U| ≤ C) :
    |wilsonMaskedExpect4 L M hM mask β F| ≤ C := by
  have hZpos := wilsonMaskedPartition4_pos L M hM mask β
  have hWcont : Continuous (wilsonMaskedWeight4 hM mask β) :=
    Real.continuous_exp.comp (continuous_wilsonMaskedAction4 hM mask β)
  obtain ⟨U₀, _, hWmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hWcont.continuousOn
  set MW := wilsonMaskedWeight4 hM mask β U₀
  have hWint : Integrable (wilsonMaskedWeight4 hM mask β) (configHaar4 L (2 * M)) :=
    hWcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFint : Integrable (fun U => |F U * wilsonMaskedWeight4 hM mask β U|) (configHaar4 L (2 * M)) :=
    Integrable.of_bound
      (continuous_abs.measurable.comp (hFm.mul hWcont.measurable)).aestronglyMeasurable
      (C * MW) (ae_of_all _ fun U => by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        have hWpos : 0 < wilsonMaskedWeight4 hM mask β U := Real.exp_pos _
        rw [abs_of_pos hWpos]
        exact mul_le_mul (hFb U) (hWmax (Set.mem_univ U)) hWpos.le hC)
  unfold wilsonMaskedExpect4
  rw [abs_mul, abs_inv, abs_of_pos hZpos]
  calc (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
        |∫ U, F U * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M)|
      ≤ (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
        ∫ U, |F U * wilsonMaskedWeight4 hM mask β U| ∂configHaar4 L (2 * M) :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hZpos.le)
    _ ≤ (wilsonMaskedPartition4 L M hM mask β)⁻¹ *
        ∫ U, C * wilsonMaskedWeight4 hM mask β U ∂configHaar4 L (2 * M) := by
        refine mul_le_mul_of_nonneg_left (integral_mono hFint (hWint.const_mul C) fun U => ?_)
          (inv_nonneg.mpr hZpos.le)
        have hWpos : 0 < wilsonMaskedWeight4 hM mask β U := Real.exp_pos _
        rw [abs_mul, abs_of_pos hWpos]
        exact mul_le_mul_of_nonneg_right (hFb U) hWpos.le
    _ = C := by
        rw [integral_const_mul]
        change (wilsonMaskedPartition4 L M hM mask β)⁻¹ * (C * wilsonMaskedPartition4 L M hM mask β) = C
        field_simp [hZpos.ne']

theorem wilsonExpect4_plaq_one_step_lower_all_beta (L M : ℕ) [NeZero L] (hL : 2 ≤ L) (hM2 : 2 ≤ M)
    [NeZero (2 * M)] {β : ℝ} (hβ : 0 < β) :
    (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤
      wilsonExpect4 L (2 * M) β (fun U => boxP0 (by omega : 1 ≤ M) U *
          boxP0 (by omega : 1 ≤ M) (thetaLinkPlane (by omega : 1 ≤ M) U)) -
        (wilsonExpect4 L (2 * M) β (boxP0 (by omega : 1 ≤ M))) ^ 2 := by
  have hM : 1 ≤ M := by omega
  let P : Config4 L (2 * M) → ℝ := boxP0 hM
  let m : ℝ := wilsonExpect4 L (2 * M) β P
  let F : Config4 L (2 * M) → ℝ := fun U => P U - m
  have hP_meas : Measurable P := measurable_boxP0 hM
  have hP_bd : ∀ U, |P U| ≤ 1 := fun U => SU2.abs_normTrace_le_one _
  have hP_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → P U = P V := boxP0_dep_upper hM
  have hP_ginv : ∀ g U, P (gaugeTransform4 g U) = P U := boxP0_gauge_invariant hM
  have hF_meas : Measurable F := hP_meas.sub measurable_const
  have hF_bd : ∃ C, ∀ U, |F U| ≤ C :=
    ⟨1 + |m|, fun U => by linarith [abs_sub (P U) m, hP_bd U]⟩
  have hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V := fun U V hUV => by
    dsimp only [F]; rw [hP_dep U V hUV]
  have hF_ginv : ∀ g U, F (gaugeTransform4 g U) = F U := fun g U => by
    dsimp only [F]; rw [hP_ginv g U]
  have hFP_meas : Measurable (fun U => F U * P U) := hF_meas.mul hP_meas
  have hFP_bd : ∃ C, ∀ U, |F U * P U| ≤ C :=
    ⟨1 + |m|, fun U => by
      rw [abs_mul]
      have h1 : |F U| ≤ 1 + |m| := by linarith [abs_sub (P U) m, hP_bd U]
      exact (mul_le_mul h1 (hP_bd U) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)⟩
  have hFP_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U * P U = F V * P V := fun U V hUV => by
    rw [hF_dep U V hUV, hP_dep U V hUV]
  have hFP_ginv : ∀ g U, F (gaugeTransform4 g U) * P (gaugeTransform4 g U) = F U * P U := fun g U => by
    rw [hF_ginv g U, hP_ginv g U]

  have hfull_eq_mask : ∀ G : Config4 L (2 * M) → ℝ,
      wilsonExpect4 L (2 * M) β G = wilsonMaskedExpect4 L M hM (fun _ => true) β G := fun G => by
    unfold wilsonExpect4 wilsonMaskedExpect4 wilsonPartition4 wilsonMaskedPartition4
      wilsonWeight4 wilsonMaskedWeight4
    simp_rw [wilsonMaskedAction4_true_eq]
  have hcov_eq : wilsonExpect4 L (2 * M) β (fun U => P U * P (thetaLinkPlane hM U)) - m ^ 2 =
      wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane hM U)) := by
    have hθ_mp := measurePreserving_linkTimeReflect (L := L)
      (thetaLinkTime hM) (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)
    have hθP : wilsonMaskedExpect4 L M hM (fun _ => true) β (fun U => P (thetaLinkPlane hM U)) = m := by
      rw [← hfull_eq_mask]; dsimp only [m]; unfold wilsonExpect4; congr 1
      have hcomp := hθ_mp.integral_comp' (g := fun U => P U * wilsonWeight4 β U)
      change (∫ U, P (thetaLinkPlane hM U) * wilsonWeight4 β (thetaLinkPlane hM U)
        ∂configHaar4 L (2 * M)) = _ at hcomp
      rw [← hcomp]
      refine integral_congr_ae (ae_of_all _ fun U => ?_)
      dsimp only [wilsonWeight4]
      rw [← wilsonMaskedAction4_true_eq hM β U, ← wilsonMaskedAction4_true_eq hM β (thetaLinkPlane hM U),
        wilsonMaskedAction4_thetaLinkPlane]
    have hθ_meas : Measurable (thetaLinkPlane (L := L) hM) := hθ_mp.measurable
    rw [hfull_eq_mask, hfull_eq_mask]
    have hexp : (fun U => F U * F (thetaLinkPlane hM U)) =
        fun U => (P U * P (thetaLinkPlane hM U) - m * P U) - (m * P (thetaLinkPlane hM U) - m ^ 2) := by
      funext U; dsimp only [F]; ring
    rw [hexp,
      wilsonMaskedExpect4_sub L M hM (fun _ => true) β
        (F := fun U => P U * P (thetaLinkPlane hM U) - m * P U)
        (G := fun U => m * P (thetaLinkPlane hM U) - m ^ 2)
        ((hP_meas.mul (hP_meas.comp hθ_meas)).sub (measurable_const.mul hP_meas))
        ⟨1 + |m|, fun U => (abs_sub _ _).trans (add_le_add
          (by rw [abs_mul]; exact (mul_le_mul (hP_bd U) (hP_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
          (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hP_bd U) (abs_nonneg _)).trans_eq (mul_one _)))⟩
        ((measurable_const.mul (hP_meas.comp hθ_meas)).sub measurable_const)
        ⟨|m| + m ^ 2, fun U => (abs_sub _ _).trans (add_le_add
          (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hP_bd _) (abs_nonneg _)).trans_eq (mul_one _))
          (by rw [abs_of_nonneg (sq_nonneg _)]))⟩,
      wilsonMaskedExpect4_sub L M hM (fun _ => true) β
        (F := fun U => P U * P (thetaLinkPlane hM U))
        (G := fun U => m * P U)
        (hP_meas.mul (hP_meas.comp hθ_meas))
        ⟨1, fun U => by rw [abs_mul]; exact (mul_le_mul (hP_bd U) (hP_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
        (measurable_const.mul hP_meas)
        ⟨|m|, fun U => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hP_bd U) (abs_nonneg _)).trans_eq (mul_one _)⟩,
      wilsonMaskedExpect4_sub L M hM (fun _ => true) β
        (F := fun U => m * P (thetaLinkPlane hM U))
        (G := fun _ => m ^ 2)
        (measurable_const.mul (hP_meas.comp hθ_meas))
        ⟨|m|, fun U => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hP_bd _) (abs_nonneg _)).trans_eq (mul_one _)⟩
        measurable_const ⟨m ^ 2, fun _ => by rw [abs_of_nonneg (sq_nonneg _)]⟩,
      wilsonMaskedExpect4_const_mul, wilsonMaskedExpect4_const_mul, wilsonMaskedExpect4_const, hθP]
    have hPm : wilsonMaskedExpect4 L M hM (fun _ => true) β P = m := (hfull_eq_mask P).symm
    rw [hPm]; ring
  rw [hcov_eq]

  have hZfull_pos : 0 < wilsonPartition4 L (2 * M) β := wilsonPartition4_pos L (2 * M) β
  have hZcut_pos : 0 < wilsonMaskedPartition4 L M hM (cutMask L) β :=
    wilsonMaskedPartition4_pos L M hM (cutMask L) β
  have hZ_ratio : Real.exp (-4 * β) ≤
      wilsonMaskedPartition4 L M hM (cutMask L) β / wilsonPartition4 L (2 * M) β := by
    have hZfull_le : wilsonPartition4 L (2 * M) β ≤
        Real.exp (4 * β) * wilsonMaskedPartition4 L M hM (cutMask L) β := by
      unfold wilsonPartition4 wilsonMaskedPartition4
      rw [← integral_const_mul]
      refine integral_mono
        ((Real.continuous_exp.comp (continuous_wilsonAction4 β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((Real.continuous_exp.comp (continuous_wilsonMaskedAction4 hM (cutMask L) β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _)
        fun U => ?_
      unfold wilsonWeight4 wilsonMaskedWeight4
      rw [← Real.exp_add, wilsonAction4_eq_cut_add_four hL hM β U]
      refine Real.exp_le_exp.mpr ?_
      have hsum4 : ∑ i : Fin 4, SU2.normTrace (plaquetteHol4 U
            ((sideLinkIdx (L := L) i).1.1, (sideLinkIdx (L := L) i).1.2.1,
              (sideLinkIdx (L := L) i).1.2.2, ⟨M - 1, by omega⟩)
            ⟨(sideLinkIdx (L := L) i).2.val, by omega⟩ 3) ≤ 4 := by
        calc _ ≤ ∑ _i : Fin 4, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => (abs_le.mp (SU2.abs_normTrace_le_one _)).2
          _ = 4 := by simp
      nlinarith
    rw [le_div_iff₀ hZfull_pos]
    have hmul := mul_le_mul_of_nonneg_left hZfull_le (Real.exp_pos (-4 * β)).le
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have h0 : -4 * β + 4 * β = 0 := by ring
    rw [h0, Real.exp_zero, one_mul] at hmul
    linarith

  have hge := wilson4D_full_ge_cut_add_plaq L M hL hM2 hβ.le hF_meas hF_bd hF_dep hF_ginv
  have hge_div :
      (wilsonMaskedPartition4 L M hM (cutMask L) β / wilsonPartition4 L (2 * M) β) *
        (wilsonMaskedExpect4 L M hM (cutMask L) β (fun U => F U * F (thetaLinkPlane hM U)) +
          (β ^ 4 / 64) *
            wilsonMaskedExpect4 L M hM (cutMask L) β
              (fun U => (F U * P U) * (F (thetaLinkPlane hM U) * P (thetaLinkPlane hM U)))) ≤
      wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane hM U)) := by
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hZfull_pos.le)
    refine le_trans ?_ hmul
    unfold wilsonMaskedExpect4
    have hZne := hZcut_pos.ne'
    have hZfull_ne := hZfull_pos.ne'
    field_simp [hZne, hZfull_ne]
    rfl
  have hsq1 : (wilsonMaskedExpect4 L M hM (cutMask L) β F) ^ 2 ≤
      wilsonMaskedExpect4 L M hM (cutMask L) β (fun U => F U * F (thetaLinkPlane hM U)) :=
    wilsonMaskedExpect4_sq_le_link_rp L M hM2 (cutMask L) hβ.le hF_meas hF_bd hF_dep hF_ginv
  have hsq2 : (wilsonMaskedExpect4 L M hM (cutMask L) β (fun U => F U * P U)) ^ 2 ≤
      wilsonMaskedExpect4 L M hM (cutMask L) β
        (fun U => (F U * P U) * (F (thetaLinkPlane hM U) * P (thetaLinkPlane hM U))) :=
    wilsonMaskedExpect4_sq_le_link_rp L M hM2 (cutMask L) hβ.le hFP_meas hFP_bd hFP_dep hFP_ginv

  set m₁ : ℝ := wilsonMaskedExpect4 L M hM (cutMask L) β P
  set d : ℝ := m₁ - m
  set v : ℝ := wilsonMaskedExpect4 L M hM (cutMask L) β (fun U => (P U - m₁) ^ 2)
  set c : ℝ := β ^ 4 / 64
  have hc_pos : 0 < c := by positivity
  have hm₁_abs : |m₁| ≤ 1 := abs_wilsonMaskedExpect4_le L M hM (cutMask L) β zero_le_one hP_meas hP_bd
  have hm₁_sq : m₁ ^ 2 ≤ 1 := by
    calc m₁ ^ 2 = |m₁| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm₁_abs 2
      _ = 1 := one_pow 2
  have hd_eq : wilsonMaskedExpect4 L M hM (cutMask L) β F = d := by
    dsimp only [F, d, m₁]
    rw [wilsonMaskedExpect4_sub L M hM (cutMask L) β (F := P) (G := fun _ => m)
      hP_meas ⟨1, hP_bd⟩ measurable_const ⟨|m|, fun _ => le_rfl⟩,
      wilsonMaskedExpect4_const]
  have hFP_eq : wilsonMaskedExpect4 L M hM (cutMask L) β (fun U => F U * P U) = v + m₁ * d := by
    have hsplit : (fun U => F U * P U) =
        fun U => (P U - m₁) ^ 2 - (-(2 * m₁ - m) * P U - (-m₁ ^ 2)) := by
      funext U; dsimp only [F]; ring
    rw [hsplit,
      wilsonMaskedExpect4_sub L M hM (cutMask L) β
        (F := fun U => (P U - m₁) ^ 2)
        (G := fun U => -(2 * m₁ - m) * P U - (-m₁ ^ 2))
        ((hP_meas.sub measurable_const).pow_const 2)
        ⟨(1 + |m₁|) ^ 2, fun U => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |P U - m₁| ≤ 1 + |m₁| := by linarith [abs_sub (P U) m₁, hP_bd U]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2⟩
        ((measurable_const.mul hP_meas).sub measurable_const)
        ⟨|-(2 * m₁ - m)| + m₁ ^ 2, fun U => (abs_sub _ _).trans (add_le_add
          (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hP_bd U) (abs_nonneg _)).trans_eq (mul_one _))
          (by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]))⟩,
      wilsonMaskedExpect4_sub L M hM (cutMask L) β
        (F := fun U => -(2 * m₁ - m) * P U)
        (G := fun _ => -m₁ ^ 2)
        (measurable_const.mul hP_meas)
        ⟨|-(2 * m₁ - m)|, fun U => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hP_bd U) (abs_nonneg _)).trans_eq (mul_one _)⟩
        measurable_const ⟨m₁ ^ 2, fun _ => by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]⟩,
      wilsonMaskedExpect4_const_mul, wilsonMaskedExpect4_const]
    change v - (-(2 * m₁ - m) * m₁ - -m₁ ^ 2) = v + m₁ * d
    dsimp only [d]; ring
  have halg : (c / (1 + c)) * v ^ 2 ≤ d ^ 2 + c * (v + m₁ * d) ^ 2 := by
    have hid : (1 + c * m₁ ^ 2) * (d ^ 2 + c * (v + m₁ * d) ^ 2) =
        ((1 + c * m₁ ^ 2) * d + c * m₁ * v) ^ 2 + c * v ^ 2 := by ring
    have hpos1 : 0 < 1 + c * m₁ ^ 2 := by positivity
    have hle1 : 1 + c * m₁ ^ 2 ≤ 1 + c := by nlinarith
    have h1 : c * v ^ 2 ≤ (1 + c * m₁ ^ 2) * (d ^ 2 + c * (v + m₁ * d) ^ 2) := by
      linarith [sq_nonneg ((1 + c * m₁ ^ 2) * d + c * m₁ * v)]
    have h2 : c * v ^ 2 / (1 + c * m₁ ^ 2) ≤ d ^ 2 + c * (v + m₁ * d) ^ 2 :=
      (div_le_iff₀ hpos1).mpr (by linarith)
    have h3 : c * v ^ 2 / (1 + c) ≤ c * v ^ 2 / (1 + c * m₁ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos1 hle1
    linarith [show c / (1 + c) * v ^ 2 = c * v ^ 2 / (1 + c) by ring]
  have hv_low : (1 / 4 : ℝ) * Real.exp (-12 * β) ≤ v :=
    wilsonMaskedExpect4_plaq_var_lower L M hL hM2 hβ.le m₁
  have hv_sq : (1 / 16 : ℝ) * Real.exp (-24 * β) ≤ v ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hv_low 2
    refine le_trans ?_ hsq
    rw [mul_pow, ← Real.exp_natCast_mul]
    have h24 : ((2 : ℕ) : ℝ) * (-12 * β) = -24 * β := by push_cast; ring
    rw [h24]; norm_num
  have hc_div : c / (1 + c) = β ^ 4 / (64 + β ^ 4) := by
    dsimp only [c]; field_simp
  have hmid : (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-24 * β) ≤
      d ^ 2 + c * (v + m₁ * d) ^ 2 := by
    calc (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-24 * β)
        = (c / (1 + c)) * ((1 / 16 : ℝ) * Real.exp (-24 * β)) := by
            have hden : (64 : ℝ) + β ^ 4 ≠ 0 := by positivity
            rw [hc_div]; field_simp [hden]
      _ ≤ (c / (1 + c)) * v ^ 2 := mul_le_mul_of_nonneg_left hv_sq (by positivity)
      _ ≤ d ^ 2 + c * (v + m₁ * d) ^ 2 := halg
  have hbrack : d ^ 2 + c * (v + m₁ * d) ^ 2 ≤
      wilsonMaskedExpect4 L M hM (cutMask L) β (fun U => F U * F (thetaLinkPlane hM U)) +
        c * wilsonMaskedExpect4 L M hM (cutMask L) β
          (fun U => (F U * P U) * (F (thetaLinkPlane hM U) * P (thetaLinkPlane hM U))) := by
    rw [← hFP_eq, ← hd_eq]
    exact add_le_add hsq1 (mul_le_mul_of_nonneg_left hsq2 hc_pos.le)
  calc (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β)
      = Real.exp (-4 * β) * ((β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-24 * β)) := by
          have hexp : Real.exp (-28 * β) = Real.exp (-4 * β) * Real.exp (-24 * β) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
    _ ≤ (wilsonMaskedPartition4 L M hM (cutMask L) β / wilsonPartition4 L (2 * M) β) *
          (wilsonMaskedExpect4 L M hM (cutMask L) β (fun U => F U * F (thetaLinkPlane hM U)) +
            c * wilsonMaskedExpect4 L M hM (cutMask L) β
              (fun U => (F U * P U) * (F (thetaLinkPlane hM U) * P (thetaLinkPlane hM U)))) :=
          mul_le_mul hZ_ratio (hmid.trans hbrack) (by positivity) (by positivity)
    _ ≤ wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane hM U)) := hge_div

theorem wilsonPeriodicBoxExpect_plaq_one_step_lower_all_beta (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤
      wilsonPeriodicBoxExpect N β (fun U =>
        plaqNormTraceZ4 originSpatialPlaq U * plaqNormTraceZ4 (timeShiftPlaq 1 originSpatialPlaq) U) -
      (wilsonPeriodicBoxExpect N β (plaqNormTraceZ4 originSpatialPlaq)) ^ 2 := by
  let L := 2 * N + 3
  let M := N + 2
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * M) := ⟨by omega⟩
  have hL : 2 ≤ L := by omega
  have hM2 : 2 ≤ M := by omega
  have hM : 1 ≤ M := by omega
  have hlow := wilsonExpect4_plaq_one_step_lower_all_beta L M hL hM2 hβ

  have hpull_shift : ∀ U : Config4 L (2 * M),
      pullbackConfig (projShifted L M) U =
        pullbackConfig (projPeriodic L (2 * M)) (timeShift4 (M : ℤ) U) := fun U => by
    funext ⟨⟨x0, x1, x2, t⟩, μ⟩
    simp [pullbackConfig, projShifted, projPeriodic, timeShift4, intModFin_add_intModFin]
  have hP0_shift : ∀ U : Config4 L (2 * M),
      plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projShifted L M) U) = boxP0 hM U := fun U => by
    unfold plaqNormTraceZ4 plaquetteHolZ4 originSpatialPlaq boxP0 plaquetteHol4
    simp only [pullbackConfig, stepSite4_projShifted]
    have h0 : projShifted L M (0, 0, 0, 0) = ((0 : Fin L), 0, 0, ⟨M, by omega⟩) := by
      simp only [projShifted, intModFin, zero_add, Int.zero_emod, Int.toNat_zero]
      apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Fin.ext; dsimp only
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [h0]
  have hP0_theta : ∀ U : Config4 L (2 * M),
      plaqNormTraceZ4 (timeShiftPlaq (-1) originSpatialPlaq) (pullbackConfig (projShifted L M) U) =
        boxP0 hM (thetaLinkPlane hM U) := fun U => by
    rw [← hP0_shift (thetaLinkPlane hM U), pullbackConfig_thetaLinkPlane hM]
    unfold plaqNormTraceZ4 plaquetteHolZ4 originSpatialPlaq timeShiftPlaq thetaLinkZ4
    simp only [stepSiteZ4]
    have h0 : (0 : Fin 4).val < 3 := by decide
    have h1 : (1 : Fin 4).val < 3 := by decide
    simp only [h0, h1, ↓reduceIte]
    rfl
  have hmean : wilsonPeriodicBoxExpect N β (plaqNormTraceZ4 originSpatialPlaq) =
      wilsonExpect4 L (2 * M) β (boxP0 hM) := by
    unfold wilsonPeriodicBoxExpect
    change wilsonExpect4 L (2 * M) β (fun U => plaqNormTraceZ4 originSpatialPlaq
      (pullbackConfig (projPeriodic L (2 * M)) U)) = _
    rw [← wilsonExpect4_timeShift4 L (2 * M) β (M : ℤ)]
    congr 1; funext U; rw [← hpull_shift, hP0_shift]
  have htwo : wilsonPeriodicBoxExpect N β (fun U =>
        plaqNormTraceZ4 originSpatialPlaq U * plaqNormTraceZ4 (timeShiftPlaq 1 originSpatialPlaq) U) =
      wilsonExpect4 L (2 * M) β (fun U => boxP0 hM U * boxP0 hM (thetaLinkPlane hM U)) := by
    unfold wilsonPeriodicBoxExpect
    change wilsonExpect4 L (2 * M) β (fun U =>
      plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U) *
      plaqNormTraceZ4 (timeShiftPlaq 1 originSpatialPlaq) (pullbackConfig (projPeriodic L (2 * M)) U)) = _
    rw [← wilsonExpect4_timeShift4 L (2 * M) β (M - 1 : ℤ)]
    congr 1; funext U
    have hsh1 : pullbackConfig (projPeriodic L (2 * M)) (timeShift4 ((M : ℤ) - 1) U) =
        timeShiftZ4 (-1) (pullbackConfig (projShifted L M) U) := by
      rw [hpull_shift, pullbackConfig_timeShift4, pullbackConfig_timeShift4, timeShiftZ4_add]
      have hsub : ((M : ℤ) - 1) = (-1 : ℤ) + (M : ℤ) := by ring
      rw [hsub]
    rw [hsh1, plaqNormTraceZ4_timeShiftZ4 (-1), plaqNormTraceZ4_timeShiftZ4 (-1)]
    have h10 : timeShiftPlaq (-1) (timeShiftPlaq 1 originSpatialPlaq) = originSpatialPlaq := by
      unfold timeShiftPlaq originSpatialPlaq; simp
    rw [h10, hP0_shift, hP0_theta, mul_comm]
  rw [hmean, htwo]
  exact hlow

end AllBetaLowerBound

section PeriodicLimitsAllBeta

lemma continuous_timeShiftZ4 (k : ℤ) : Continuous (timeShiftZ4 k) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_thetaSiteZ4 : Continuous thetaSiteZ4 :=
  continuous_pi fun e => by
    unfold thetaSiteZ4; split_ifs
    · exact continuous_apply _
    · exact continuous_inv.comp (continuous_apply _)

lemma continuous_thetaLinkZ4 : Continuous thetaLinkZ4 :=
  continuous_pi fun e => by
    unfold thetaLinkZ4; split_ifs
    · exact continuous_apply _
    · exact continuous_inv.comp (continuous_apply _)

lemma continuous_pullbackConfig {L T : ℕ} (π : SiteZ4 → Site4 L T) :
    Continuous (pullbackConfig π) :=
  continuous_pi fun _ => continuous_apply _

def wilsonPeriodicGibbsMeasure (N : ℕ) (β : ℝ) :
    letI : NeZero (2 * N + 3) := ⟨by omega⟩
    letI : NeZero (2 * (N + 2)) := ⟨by omega⟩
    Measure (Config4 (2 * N + 3) (2 * (N + 2))) :=
  letI : NeZero (2 * N + 3) := ⟨by omega⟩
  letI : NeZero (2 * (N + 2)) := ⟨by omega⟩
  (configHaar4 (2 * N + 3) (2 * (N + 2))).withDensity fun U =>
    ENNReal.ofReal ((wilsonPartition4 (2 * N + 3) (2 * (N + 2)) β)⁻¹ * wilsonWeight4 β U)

lemma isProbabilityMeasure_wilsonPeriodicGibbsMeasure (N : ℕ) (β : ℝ) :
    letI : NeZero (2 * N + 3) := ⟨by omega⟩
    letI : NeZero (2 * (N + 2)) := ⟨by omega⟩
    IsProbabilityMeasure (wilsonPeriodicGibbsMeasure N β) := by
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  constructor
  unfold wilsonPeriodicGibbsMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hWcont : Continuous (wilsonWeight4 (L := 2 * N + 3) (T := 2 * (N + 2)) β) :=
    Real.continuous_exp.comp (continuous_wilsonAction4 β)
  have hZpos := wilsonPartition4_pos (2 * N + 3) (2 * (N + 2)) β
  have hint : Integrable (fun U : Config4 (2 * N + 3) (2 * (N + 2)) =>
      (wilsonPartition4 (2 * N + 3) (2 * (N + 2)) β)⁻¹ * wilsonWeight4 β U)
      (configHaar4 (2 * N + 3) (2 * (N + 2))) :=
    (hWcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun U => mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le)]
  rw [integral_const_mul]
  change ENNReal.ofReal ((wilsonPartition4 (2 * N + 3) (2 * (N + 2)) β)⁻¹ *
    wilsonPartition4 (2 * N + 3) (2 * (N + 2)) β) = 1
  rw [inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]

def wilsonPeriodicProbMeasure (N : ℕ) (β : ℝ) : ProbabilityMeasure ConfigZ4 :=
  letI : NeZero (2 * N + 3) := ⟨by omega⟩
  letI : NeZero (2 * (N + 2)) := ⟨by omega⟩
  letI : IsProbabilityMeasure (wilsonPeriodicGibbsMeasure N β) :=
    isProbabilityMeasure_wilsonPeriodicGibbsMeasure N β
  ⟨Measure.map (pullbackConfig (projPeriodic (2 * N + 3) (2 * (N + 2))))
      (wilsonPeriodicGibbsMeasure N β),
    ⟨by rw [Measure.map_apply (measurable_pullbackConfig _) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩

theorem integral_wilsonPeriodicProbMeasure (N : ℕ) (β : ℝ) {F : ConfigZ4 → ℝ}
    (hF : Continuous F) :
    ∫ U, F U ∂(wilsonPeriodicProbMeasure N β : Measure ConfigZ4) =
      wilsonPeriodicBoxExpect N β F := by
  have : NeZero (2 * N + 3) := ⟨by omega⟩
  have : NeZero (2 * (N + 2)) := ⟨by omega⟩
  let π := projPeriodic (2 * N + 3) (2 * (N + 2))
  change ∫ U, F U ∂Measure.map (pullbackConfig π) (wilsonPeriodicGibbsMeasure N β) =
    wilsonPeriodicBoxExpect N β F
  rw [MeasureTheory.integral_map (measurable_pullbackConfig π).aemeasurable hF.aestronglyMeasurable]
  unfold wilsonPeriodicGibbsMeasure
  have hZpos := wilsonPartition4_pos (2 * N + 3) (2 * (N + 2)) β
  have hWcont : Continuous (wilsonWeight4 (L := 2 * N + 3) (T := 2 * (N + 2)) β) :=
    Real.continuous_exp.comp (continuous_wilsonAction4 β)
  have hf_meas : Measurable (fun U : Config4 (2 * N + 3) (2 * (N + 2)) =>
      ENNReal.ofReal ((wilsonPartition4 (2 * N + 3) (2 * (N + 2)) β)⁻¹ * wilsonWeight4 β U)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hWcont.measurable)
  rw [_root_.integral_withDensity_eq_integral_toReal_smul hf_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold wilsonPeriodicBoxExpect wilsonExpect4
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only [π, wilsonWeight4]
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le), smul_eq_mul]
  ring

def IsWilson4DPeriodicLimit (β : ℝ) (μ : ProbabilityMeasure ConfigZ4) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n : ℕ => wilsonPeriodicProbMeasure (φ n) β) atTop (𝓝 μ)

theorem exists_wilson4D_periodic_subseq_limit (β : ℝ) :
    ∃ μ : ProbabilityMeasure ConfigZ4, IsWilson4DPeriodicLimit β μ := by
  have : CompactSpace ConfigZ4 := inferInstance
  have : T2Space ConfigZ4 := inferInstance
  have : SecondCountableTopology ConfigZ4 := inferInstance
  have : BorelSpace ConfigZ4 := inferInstance
  have : TopologicalSpace.MetrizableSpace ConfigZ4 :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable ConfigZ4
  have : CompactSpace (ProbabilityMeasure ConfigZ4) := inferInstance
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure ConfigZ4) := inferInstance
  obtain ⟨μ, _, φ, hφ, hlim⟩ := isCompact_univ.isSeqCompact
    (fun n : ℕ => Set.mem_univ (wilsonPeriodicProbMeasure n β))
  exact ⟨μ, φ, hφ, hlim⟩

lemma IsWilson4DPeriodicLimit.tendsto_integral {β : ℝ} {μ : ProbabilityMeasure ConfigZ4}
    {φ : ℕ → ℕ} (hlim : Tendsto (fun n => wilsonPeriodicProbMeasure (φ n) β) atTop (𝓝 μ))
    {F : ConfigZ4 → ℝ} (hF : Continuous F) :
    Tendsto (fun n => wilsonPeriodicBoxExpect (φ n) β F) atTop
      (𝓝 (∫ U, F U ∂(μ : Measure ConfigZ4))) := by
  let f : BoundedContinuousFunction ConfigZ4 ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
  have hcont : Continuous (fun Q : ProbabilityMeasure ConfigZ4 => ∫ U, f U ∂(Q : Measure ConfigZ4)) :=
    ProbabilityMeasure.continuous_integral f
  have ht := (hcont.tendsto μ).comp hlim
  refine ht.congr fun n => ?_
  exact integral_wilsonPeriodicProbMeasure (φ n) β hF

theorem wilson4DPeriodicLimit_eq_infExpect {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {μ : ProbabilityMeasure ConfigZ4} (hμ : IsWilson4DPeriodicLimit β μ)
    {F : ConfigZ4 → ℝ} (hF_cont : Continuous F) (hF_loc : IsLocalObs4 F) :
    ∫ U, F U ∂(μ : Measure ConfigZ4) = wilson4DInfExpect β hβ F := by
  rcases hμ with ⟨φ, hφ, hlim⟩
  have h1 := IsWilson4DPeriodicLimit.tendsto_integral hlim hF_cont
  have h2 := (wilson4D_infinite_volume_exists hβ hF_loc).1.comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

theorem wilson4DPeriodicLimit_timeShift {β : ℝ} {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) (k : ℤ) {F : ConfigZ4 → ℝ} (hF : Continuous F) :
    ∫ U, F (timeShiftZ4 k U) ∂(μ : Measure ConfigZ4) = ∫ U, F U ∂(μ : Measure ConfigZ4) := by
  rcases hμ with ⟨φ, _, hlim⟩
  have h1 := IsWilson4DPeriodicLimit.tendsto_integral hlim (hF.comp (continuous_timeShiftZ4 k))
  have h2 := IsWilson4DPeriodicLimit.tendsto_integral hlim hF
  have heq : ∀ n : ℕ, wilsonPeriodicBoxExpect (φ n) β (fun U => F (timeShiftZ4 k U)) =
      wilsonPeriodicBoxExpect (φ n) β F := fun n => by
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * φ n + 3) := ⟨by omega⟩
    have : NeZero (2 * (φ n + 2)) := ⟨by omega⟩
    have hpull : (fun U : Config4 (2 * φ n + 3) (2 * (φ n + 2)) =>
        F (timeShiftZ4 k (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) U))) =
        fun U => F (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) (timeShift4 k U)) := by
      funext U; rw [pullbackConfig_timeShift4]
    rw [hpull]
    convert wilsonExpect4_timeShift4 (2 * φ n + 3) (2 * (φ n + 2)) β k
      (fun U => F (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) U))
  exact tendsto_nhds_unique (h1.congr heq) h2

theorem wilson4DPeriodicLimit_thetaSite {β : ℝ} {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) {F : ConfigZ4 → ℝ} (hF : Continuous F) :
    ∫ U, F (thetaSiteZ4 U) ∂(μ : Measure ConfigZ4) = ∫ U, F U ∂(μ : Measure ConfigZ4) := by
  rcases hμ with ⟨φ, _, hlim⟩
  have h1 := IsWilson4DPeriodicLimit.tendsto_integral hlim (hF.comp continuous_thetaSiteZ4)
  have h2 := IsWilson4DPeriodicLimit.tendsto_integral hlim hF
  have heq : ∀ n : ℕ, wilsonPeriodicBoxExpect (φ n) β (fun U => F (thetaSiteZ4 U)) =
      wilsonPeriodicBoxExpect (φ n) β F := fun n => by
    unfold wilsonPeriodicBoxExpect
    have : NeZero (2 * φ n + 3) := ⟨by omega⟩
    have : NeZero (2 * (φ n + 2)) := ⟨by omega⟩
    have hM : 1 ≤ φ n + 2 := by omega
    have hpull : (fun U : Config4 (2 * φ n + 3) (2 * (φ n + 2)) =>
        F (thetaSiteZ4 (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) U))) =
        fun U => F (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) (thetaLinkSite hM U)) := by
      funext U; rw [pullbackConfig_thetaLinkSite hM]
    rw [hpull]
    have hmp := measurePreserving_linkTimeReflect (L := 2 * φ n + 3) (T := 2 * (φ n + 2))
      (thetaSite hM) (thetaSite_involutive hM) (thetaSite_step hM)
    unfold wilsonExpect4; congr 1
    rw [← hmp.integral_comp' (g := fun U =>
      F (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) U) * wilsonWeight4 β U)]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    have hact : wilsonAction4 β (thetaLinkSite hM U) = wilsonAction4 β U :=
      wilsonAction4_linkTimeReflect (thetaSite_involutive hM) (thetaSite_step hM) β U
    change F (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) (thetaLinkSite hM U)) *
        Real.exp (wilsonAction4 β U) =
      F (pullbackConfig (projPeriodic (2 * φ n + 3) (2 * (φ n + 2))) (thetaLinkSite hM U)) *
        Real.exp (wilsonAction4 β (thetaLinkSite hM U))
    rw [hact]
  exact tendsto_nhds_unique (h1.congr heq) h2

theorem wilson4DPeriodicLimit_site_rp {β : ℝ} {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) {F : ConfigZ4 → ℝ}
    (hF_cont : Continuous F) (hF_loc : IsLocalObs4 F)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V) :
    0 ≤ ∫ U, F (thetaSiteZ4 U) * F U ∂(μ : Measure ConfigZ4) := by
  rcases hμ with ⟨φ, hφ, hlim⟩
  have hprod_cont : Continuous (fun U => F (thetaSiteZ4 U) * F U) :=
    (hF_cont.comp continuous_thetaSiteZ4).mul hF_cont
  have ht := IsWilson4DPeriodicLimit.tendsto_integral hlim hprod_cont
  rcases hF_loc with ⟨R, MF, hFm, hFb, hFd⟩
  refine ge_of_tendsto ht ?_
  rw [Filter.eventually_atTop]
  refine ⟨R, fun n hn => ?_⟩
  have hN : R ≤ φ n := hn.trans (hφ.id_le n)
  unfold wilsonPeriodicBoxExpect
  have : NeZero (2 * φ n + 3) := ⟨by omega⟩
  have : NeZero (2 * (φ n + 2)) := ⟨by omega⟩
  have hM : 1 ≤ φ n + 2 := by omega
  let π := projPeriodic (2 * φ n + 3) (2 * (φ n + 2))
  let Fbox : Config4 (2 * φ n + 3) (2 * (φ n + 2)) → ℝ := fun U => F (pullbackConfig π U)
  have hfun : (fun U => F (thetaSiteZ4 (pullbackConfig π U)) * F (pullbackConfig π U)) =
      fun U => Fbox U * Fbox (thetaLinkSite hM U) := by
    funext U; dsimp only [Fbox]; rw [pullbackConfig_thetaLinkSite hM, mul_comm]
  rw [hfun]
  refine wilson4D_site_reflection_positive (2 * φ n + 3) (φ n + 2) hM β
    (hFm.comp (measurable_pullbackConfig π)) ⟨MF, fun U => hFb _⟩ ?_
  intro U V hUV
  dsimp only [Fbox]
  let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig π U e else pullbackConfig π V e
  have h1 : F (pullbackConfig π U) = F W := hF_pos _ _ fun e he => by simp [W, he]
  have h2 : F W = F (pullbackConfig π V) := by
    refine hFd _ _ fun ⟨z, α⟩ hz => ?_
    dsimp only at hz
    by_cases ht' : 0 ≤ z.2.2.2
    · simp only [W, ht', ↓reduceIte, pullbackConfig]
      refine hUV (π z, α) ?_
      have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
      have ht_val : (π z).2.2.2.val < φ n + 2 := by
        dsimp only [π, projPeriodic, intModFin]
        have hlt : z.2.2.2 < ((2 * (φ n + 2) : ℕ) : ℤ) := by omega
        rw [Int.emod_eq_of_lt ht' hlt]; omega
      dsimp only [isSiteNegLink]; omega
    · simp only [W, ht', ↓reduceIte]
  exact h1.trans h2

theorem wilson4DPeriodicLimit_link_rp {β : ℝ} (hβ : 0 ≤ β) {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) {F : ConfigZ4 → ℝ}
    (hF_cont : Continuous F) (hF_loc : IsLocalObs4 F)
    (hF_pos : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V)
    (hF_ginv : ∀ g U, F (gaugeTransformZ4 g U) = F U) :
    0 ≤ ∫ U, F (thetaLinkZ4 U) * F U ∂(μ : Measure ConfigZ4) := by
  rcases hμ with ⟨φ, hφ, hlim⟩
  have hprod_cont : Continuous (fun U => F (thetaLinkZ4 U) * F U) :=
    (hF_cont.comp continuous_thetaLinkZ4).mul hF_cont
  have ht := IsWilson4DPeriodicLimit.tendsto_integral hlim hprod_cont
  rcases hF_loc with ⟨R, MF, hFm, hFb, hFd⟩
  refine ge_of_tendsto ht ?_
  rw [Filter.eventually_atTop]
  refine ⟨R, fun n hn => ?_⟩
  have hN : R ≤ φ n := hn.trans (hφ.id_le n)
  let L := 2 * φ n + 3
  let M := φ n + 2
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * M) := ⟨by omega⟩
  have hM2 : 2 ≤ M := by omega
  have hM : 1 ≤ M := by omega
  let πs := projShifted L M
  let Fbox : Config4 L (2 * M) → ℝ := fun U => F (pullbackConfig πs U)
  have hpull_shift : ∀ U : Config4 L (2 * M),
      pullbackConfig πs U = pullbackConfig (projPeriodic L (2 * M)) (timeShift4 (M : ℤ) U) := fun U => by
    funext ⟨⟨x0, x1, x2, t⟩, μ⟩
    simp [πs, pullbackConfig, projShifted, projPeriodic, timeShift4, intModFin_add_intModFin]
  have heq : wilsonPeriodicBoxExpect (φ n) β (fun U => F (thetaLinkZ4 U) * F U) =
      wilsonExpect4 L (2 * M) β (fun U => Fbox U * Fbox (thetaLinkPlane hM U)) := by
    unfold wilsonPeriodicBoxExpect
    change wilsonExpect4 L (2 * M) β (fun U =>
      F (thetaLinkZ4 (pullbackConfig (projPeriodic L (2 * M)) U)) *
      F (pullbackConfig (projPeriodic L (2 * M)) U)) = _
    rw [← wilsonExpect4_timeShift4 L (2 * M) β (M : ℤ)]
    congr 1; funext U
    dsimp only [Fbox]
    rw [← hpull_shift, pullbackConfig_thetaLinkPlane hM, mul_comm]
  rw [heq]
  refine wilson4D_periodic_link_reflection_positive L M hM2 hβ
    (hFm.comp (measurable_pullbackConfig πs)) ⟨MF, fun U => hFb _⟩ ?_ ?_
  · intro U V hUV
    dsimp only [Fbox]
    let W : ConfigZ4 := fun e => if 0 ≤ e.1.2.2.2 then pullbackConfig πs U e else pullbackConfig πs V e
    have h1 : F (pullbackConfig πs U) = F W := hF_pos _ _ fun e he => by simp [W, he]
    have h2 : F W = F (pullbackConfig πs V) := by
      refine hFd _ _ fun ⟨z, α⟩ hz => ?_
      dsimp only at hz
      by_cases ht' : 0 ≤ z.2.2.2
      · simp only [W, ht', ↓reduceIte, pullbackConfig]
        refine hUV (πs z, α) ?_
        have ht_le : z.2.2.2.natAbs ≤ R := ((siteZ4Norm_le_iff z R).mp hz).2.2.2
        have ht_val : M ≤ (πs z).2.2.2.val ∧ (πs z).2.2.2.val < 2 * M - 1 := by
          dsimp only [πs, projShifted, intModFin, M]
          have hnn : 0 ≤ z.2.2.2 + ((φ n + 2 : ℕ) : ℤ) := by omega
          have hlt : z.2.2.2 + ((φ n + 2 : ℕ) : ℤ) < ((2 * (φ n + 2) : ℕ) : ℤ) := by omega
          rw [Int.emod_eq_of_lt hnn hlt]; omega
        by_cases hα : α.val < 3
        · exact Or.inl ⟨hα, ht_val.1⟩
        · exact Or.inr ⟨hα, ht_val.1, ht_val.2⟩
      · simp only [W, ht', ↓reduceIte]
    exact h1.trans h2
  · intro g U
    dsimp only [Fbox]
    rw [pullbackConfig_gaugeTransform4 (stepSite4_projShifted L M), hF_ginv]

def posContLocalGaugeSubmodule4 : Submodule ℝ (ConfigZ4 → ℝ) where
  carrier := { F : ConfigZ4 → ℝ |
    Continuous F ∧
    IsLocalObs4 F ∧
    (∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) → F U = F V) ∧
    (∀ g U, F (gaugeTransformZ4 g U) = F U) }
  zero_mem' := ⟨continuous_const, isLocalObs4_const 0, fun _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hFc, hFl, hFp, hFg⟩ ⟨hGc, hGl, hGp, hGg⟩
    refine ⟨hFc.add hGc, isLocalObs4_add hFl hGl, fun U V hUV => ?_, fun g U => ?_⟩
    · change F U + G U = F V + G V; rw [hFp U V hUV, hGp U V hUV]
    · change F (gaugeTransformZ4 g U) + G (gaugeTransformZ4 g U) = F U + G U; rw [hFg g U, hGg g U]
  smul_mem' := by
    rintro c F ⟨hFc, hFl, hFp, hFg⟩
    refine ⟨continuous_const.mul hFc, isLocalObs4_const_mul c hFl, fun U V hUV => ?_, fun g U => ?_⟩
    · change c * F U = c * F V; rw [hFp U V hUV]
    · change c * F (gaugeTransformZ4 g U) = c * F U; rw [hFg g U]

abbrev PosContLocalGaugeObs4 : Type := posContLocalGaugeSubmodule4

def posContLocalGaugeVac4 : PosContLocalGaugeObs4 :=
  ⟨fun _ => 1, continuous_const, isLocalObs4_const 1, fun _ _ _ => rfl, fun _ _ => rfl⟩

def posContLocalGaugeShift4 : PosContLocalGaugeObs4 →ₗ[ℝ] PosContLocalGaugeObs4 where
  toFun F :=
    ⟨fun U => F.1 (timeShiftZ4 1 U),
      F.2.1.comp (continuous_timeShiftZ4 1),
      isLocalObs4_timeShiftZ4 1 F.2.2.1,
      fun U V hUV => F.2.2.2.1 _ _ fun ⟨⟨x0, x1, x2, t⟩, μ⟩ ht => by
        dsimp only at ht
        exact hUV ((x0, x1, x2, t + 1), μ) (by dsimp only; omega),
      fun g U => by dsimp only; rw [timeShiftZ4_gaugeTransformZ4, F.2.2.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma posContLocalGaugeShift4_iterate (k : ℕ) (F : PosContLocalGaugeObs4) :
    (posContLocalGaugeShift4^[k] F).1 = fun U => F.1 (timeShiftZ4 (k : ℤ) U) := by
  induction k generalizing F with
  | zero => funext U; simp [timeShiftZ4_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext U
    dsimp only [posContLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [timeShiftZ4_add, h1]

def wilson4DPeriodicLimitOS {β : ℝ} (hβ : 0 ≤ β) {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) : DiscreteOSSystem where
  Obs := PosContLocalGaugeObs4
  vac := posContLocalGaugeVac4
  osForm F G := ∫ U, F.1 (thetaSiteZ4 U) * G.1 U ∂(μ : Measure ConfigZ4)
  osForm_add_left F G H := by
    have hfun : (fun U => (F + G).1 (thetaSiteZ4 U) * H.1 U) =
        fun U => F.1 (thetaSiteZ4 U) * H.1 U + G.1 (thetaSiteZ4 U) * H.1 U := by
      funext U; change (F.1 (thetaSiteZ4 U) + G.1 (thetaSiteZ4 U)) * H.1 U = _; ring
    rw [hfun]
    exact integral_add
      (((F.2.1.comp continuous_thetaSiteZ4).mul H.2.1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((G.2.1.comp continuous_thetaSiteZ4).mul H.2.1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  osForm_smul_left c F G := by
    have hfun : (fun U => (c • F).1 (thetaSiteZ4 U) * G.1 U) =
        fun U => c * (F.1 (thetaSiteZ4 U) * G.1 U) := by
      funext U; change (c * F.1 (thetaSiteZ4 U)) * G.1 U = _; ring
    rw [hfun, integral_const_mul]
  osForm_symm F G := by
    have h1 := wilson4DPeriodicLimit_thetaSite hμ
      (F := fun U => F.1 (thetaSiteZ4 U) * G.1 U) ((F.2.1.comp continuous_thetaSiteZ4).mul G.2.1)
    have hfun : (fun U => F.1 (thetaSiteZ4 (thetaSiteZ4 U)) * G.1 (thetaSiteZ4 U)) =
        fun U => G.1 (thetaSiteZ4 U) * F.1 U := by
      funext U; rw [thetaSiteZ4_involutive, mul_comm]
    rw [hfun] at h1
    exact h1.symm
  osForm_nonneg F := wilson4DPeriodicLimit_site_rp hμ F.2.1 F.2.2.1 F.2.2.2.1
  osForm_vac := by
    have hfun : (fun U => posContLocalGaugeVac4.1 (thetaSiteZ4 U) * posContLocalGaugeVac4.1 U) =
        fun _ => (1 : ℝ) := by funext U; simp [posContLocalGaugeVac4]
    rw [hfun, integral_const, probReal_univ, one_smul]
  shift := posContLocalGaugeShift4
  shift_vac := by apply Subtype.ext; funext U; rfl
  shift_symm F G := by
    have h1 := wilson4DPeriodicLimit_timeShift hμ 1
      (F := fun U => (posContLocalGaugeShift4 F).1 (thetaSiteZ4 U) * G.1 U)
      (((posContLocalGaugeShift4 F).2.1.comp continuous_thetaSiteZ4).mul G.2.1)
    have hfun : (fun U => (posContLocalGaugeShift4 F).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
          G.1 (timeShiftZ4 1 U)) =
        fun U => F.1 (thetaSiteZ4 U) * (posContLocalGaugeShift4 G).1 U := by
      funext U
      dsimp only [posContLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    exact h1.symm
  shift_nonneg F := by
    have h1 := wilson4DPeriodicLimit_timeShift hμ (-1)
      (F := fun U => F.1 (thetaSiteZ4 U) * (posContLocalGaugeShift4 F).1 U)
      ((F.2.1.comp continuous_thetaSiteZ4).mul (posContLocalGaugeShift4 F).2.1)
    have hfun : (fun U => F.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
          (posContLocalGaugeShift4 F).1 (timeShiftZ4 (-1) U)) =
        fun U => F.1 (thetaLinkZ4 U) * F.1 U := by
      funext U
      dsimp only [posContLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
      rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
      have h0 : (1 : ℤ) + (-1) = 0 := by omega
      rw [h0, timeShiftZ4_zero]
    rw [hfun] at h1
    rw [← h1]
    exact wilson4DPeriodicLimit_link_rp hβ hμ F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
  shift_le F := by
    let B : PosContLocalGaugeObs4 → PosContLocalGaugeObs4 → ℝ :=
      fun X Y => ∫ U, X.1 (thetaSiteZ4 U) * Y.1 U ∂(μ : Measure ConfigZ4)
    have hB_add : ∀ X Y Z, B (X + Y) Z = B X Z + B Y Z := fun X Y Z => by
      dsimp only [B]
      have hfun : (fun U => (X + Y).1 (thetaSiteZ4 U) * Z.1 U) =
          fun U => X.1 (thetaSiteZ4 U) * Z.1 U + Y.1 (thetaSiteZ4 U) * Z.1 U := by
        funext U; change (X.1 (thetaSiteZ4 U) + Y.1 (thetaSiteZ4 U)) * Z.1 U = _; ring
      rw [hfun]
      exact integral_add
        (((X.2.1.comp continuous_thetaSiteZ4).mul Z.2.1).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((Y.2.1.comp continuous_thetaSiteZ4).mul Z.2.1).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    have hB_smul : ∀ (c : ℝ) X Y, B (c • X) Y = c * B X Y := fun c X Y => by
      dsimp only [B]
      have hfun : (fun U => (c • X).1 (thetaSiteZ4 U) * Y.1 U) =
          fun U => c * (X.1 (thetaSiteZ4 U) * Y.1 U) := by
        funext U; change (c * X.1 (thetaSiteZ4 U)) * Y.1 U = _; ring
      rw [hfun, integral_const_mul]
    have hB_symm : ∀ X Y, B X Y = B Y X := fun X Y => by
      dsimp only [B]
      have h1 := wilson4DPeriodicLimit_thetaSite hμ
        (F := fun U => X.1 (thetaSiteZ4 U) * Y.1 U) ((X.2.1.comp continuous_thetaSiteZ4).mul Y.2.1)
      have hfun : (fun U => X.1 (thetaSiteZ4 (thetaSiteZ4 U)) * Y.1 (thetaSiteZ4 U)) =
          fun U => Y.1 (thetaSiteZ4 U) * X.1 U := by
        funext U; rw [thetaSiteZ4_involutive, mul_comm]
      rw [hfun] at h1
      exact h1.symm
    have hB_nn : ∀ X, 0 ≤ B X X := fun X => wilson4DPeriodicLimit_site_rp hμ X.2.1 X.2.2.1 X.2.2.2.1
    have hB_shift_symm : ∀ X Y, B (posContLocalGaugeShift4 X) Y = B X (posContLocalGaugeShift4 Y) := by
      intro X Y; dsimp only [B]
      have h1 := wilson4DPeriodicLimit_timeShift hμ 1
        (F := fun U => (posContLocalGaugeShift4 X).1 (thetaSiteZ4 U) * Y.1 U)
        (((posContLocalGaugeShift4 X).2.1.comp continuous_thetaSiteZ4).mul Y.2.1)
      have hfun : (fun U => (posContLocalGaugeShift4 X).1 (thetaSiteZ4 (timeShiftZ4 1 U)) *
            Y.1 (timeShiftZ4 1 U)) =
          fun U => X.1 (thetaSiteZ4 U) * (posContLocalGaugeShift4 Y).1 U := by
        funext U
        dsimp only [posContLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [timeShiftZ4_thetaSiteZ4, timeShiftZ4_add]
        have h0 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1; exact h1.symm
    have hB_shift_nn : ∀ X, 0 ≤ B X (posContLocalGaugeShift4 X) := by
      intro X; dsimp only [B]
      have h1 := wilson4DPeriodicLimit_timeShift hμ (-1)
        (F := fun U => X.1 (thetaSiteZ4 U) * (posContLocalGaugeShift4 X).1 U)
        ((X.2.1.comp continuous_thetaSiteZ4).mul (posContLocalGaugeShift4 X).2.1)
      have hfun : (fun U => X.1 (thetaSiteZ4 (timeShiftZ4 (-1) U)) *
            (posContLocalGaugeShift4 X).1 (timeShiftZ4 (-1) U)) =
          fun U => X.1 (thetaLinkZ4 U) * X.1 U := by
        funext U
        dsimp only [posContLocalGaugeShift4, LinearMap.coe_mk, AddHom.coe_mk]
        rw [thetaSiteZ4_timeShiftZ4_neg_one, timeShiftZ4_add]
        have h0 : (1 : ℤ) + (-1) = 0 := by omega
        rw [h0, timeShiftZ4_zero]
      rw [hfun] at h1; rw [← h1]
      exact wilson4DPeriodicLimit_link_rp hβ hμ X.2.1 X.2.2.1 X.2.2.2.1 X.2.2.2.2
    have hiter_symm : ∀ (m n : ℕ) (X Y : PosContLocalGaugeObs4),
        B (posContLocalGaugeShift4^[m] X) (posContLocalGaugeShift4^[n] Y) =
          B X (posContLocalGaugeShift4^[m + n] Y) := by
      intro m
      induction m with
      | zero => intro n X Y; simp
      | succ m ih =>
        intro n X Y
        rw [Function.iterate_succ_apply', hB_shift_symm]
        have h1 : posContLocalGaugeShift4 (posContLocalGaugeShift4^[n] Y) =
            posContLocalGaugeShift4^[n + 1] Y := (Function.iterate_succ_apply' _ _ _).symm
        rw [h1, ih (n + 1) X Y]
        have h2 : m + (n + 1) = m + 1 + n := by omega
        rw [h2]
    let a : ℕ → ℝ := fun k => B F (posContLocalGaugeShift4^[k] F)
    have ha_nn : ∀ k : ℕ, 0 ≤ a k := by
      intro k
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hq
        change 0 ≤ B F (posContLocalGaugeShift4^[q + q] F)
        rw [← hiter_symm q q F F]; exact hB_nn _
      · subst hq
        change 0 ≤ B F (posContLocalGaugeShift4^[2 * q + 1] F)
        have h2q : 2 * q + 1 = q + (q + 1) := by omega
        rw [h2q, ← hiter_symm q (q + 1) F F, Function.iterate_succ_apply']
        exact hB_shift_nn _
    have hcs : ∀ m : ℕ, (a m) ^ 2 ≤ a 0 * a (2 * m) := by
      intro m; dsimp only [a]; rw [Function.iterate_zero_apply]
      have h := psdBilin_cauchy_schwarz B hB_add hB_smul hB_symm hB_nn F (posContLocalGaugeShift4^[m] F)
      rw [hiter_symm m m F F, ← two_mul] at h
      exact h
    rcases F.2.2.1 with ⟨_, MF, _, hFb, _⟩
    have hbd : ∀ k : ℕ, a k ≤ (max MF 0) ^ 2 * Real.exp (-0 * (k : ℝ)) := by
      intro k
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      dsimp only [a, B]; rw [posContLocalGaugeShift4_iterate]
      have hint_k : Integrable (fun U => F.1 (thetaSiteZ4 U) * F.1 (timeShiftZ4 (k : ℤ) U))
          (μ : Measure ConfigZ4) :=
        ((F.2.1.comp continuous_thetaSiteZ4).mul (F.2.1.comp (continuous_timeShiftZ4 (k : ℤ)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ U, F.1 (thetaSiteZ4 U) * F.1 (timeShiftZ4 (k : ℤ) U) ∂(μ : Measure ConfigZ4)
          ≤ ∫ _U, (max MF 0) ^ 2 ∂(μ : Measure ConfigZ4) :=
            integral_mono hint_k (integrable_const _) fun U => by
              refine (le_abs_self _).trans ?_
              rw [abs_mul, sq]
              exact mul_le_mul ((hFb _).trans (le_max_left _ _)) ((hFb _).trans (le_max_left _ _))
                (abs_nonneg _) (le_max_right _ _)
        _ = (max MF 0) ^ 2 := by simp [integral_const]
    have hle := psd_one_le_exp_of_exp_decay ha_nn hcs hbd
    simpa only [a, Function.iterate_one, Function.iterate_zero_apply, neg_zero, Real.exp_zero,
      one_mul] using hle

end PeriodicLimitsAllBeta

section SalvagedTimeAxisAllBeta

def originSpatialFullPlaqObs : PosContLocalGaugeObs4 :=
  ⟨plaqTraceZ4 originSpatialPlaq,
    plaqTraceZ4_continuous originSpatialPlaq,
    plaqTraceZ4_isLocalObs4 originSpatialPlaq,
    fun U V hUV => by
      unfold plaqTraceZ4 plaqNormTraceZ4 plaquetteHolZ4 originSpatialPlaq
      have h1 := hUV ((0, 0, 0, 0), 0) (by decide)
      have h2 := hUV (stepSiteZ4 (0, 0, 0, 0) 0, 1) (by decide)
      have h3 := hUV (stepSiteZ4 (0, 0, 0, 0) 1, 0) (by decide)
      have h4 := hUV ((0, 0, 0, 0), 1) (by decide)
      rw [h1, h2, h3, h4],
    plaqTraceZ4_gauge_invariant originSpatialPlaq⟩

def periodicPlaqTimeCov (μ : ProbabilityMeasure ConfigZ4) (k : ℕ) : ℝ :=
  (∫ U, plaqTraceZ4 originSpatialPlaq U * plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U
      ∂(μ : Measure ConfigZ4)) -
    (∫ U, plaqTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4)) *
    (∫ U, plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U ∂(μ : Measure ConfigZ4))

lemma periodicPlaqTimeCov_eq_four_mul_normTrace {β : ℝ} {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) (k : ℕ) :
    periodicPlaqTimeCov μ k =
      4 * ((∫ U, plaqNormTraceZ4 originSpatialPlaq U *
          plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U ∂(μ : Measure ConfigZ4)) -
        (∫ U, plaqNormTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4)) ^ 2) := by
  unfold periodicPlaqTimeCov plaqTraceZ4
  have h1 : (fun U => (2 * plaqNormTraceZ4 originSpatialPlaq U) *
      (2 * plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U)) =
      fun U => 4 * (plaqNormTraceZ4 originSpatialPlaq U *
        plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U) := by funext U; ring
  have hsh : ∫ U, plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U ∂(μ : Measure ConfigZ4) =
      ∫ U, plaqNormTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4) := by
    have heq : (fun U => plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U) =
        fun U => plaqNormTraceZ4 originSpatialPlaq (timeShiftZ4 (k : ℤ) U) := by
      funext U; exact (plaqNormTraceZ4_timeShiftZ4 (k : ℤ) originSpatialPlaq U).symm
    rw [heq]
    exact wilson4DPeriodicLimit_timeShift hμ (k : ℤ) (plaqNormTraceZ4_continuous originSpatialPlaq)
  rw [h1, integral_const_mul, integral_const_mul, integral_const_mul, hsh]; ring

theorem periodicPlaqTimeCov_eq_osConnected {β : ℝ} (hβ : 0 ≤ β) {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit β μ) (k : ℕ) :
    periodicPlaqTimeCov μ k =
      OSConnectedTwoPoint (wilson4DPeriodicLimitOS hβ hμ)
        originSpatialFullPlaqObs originSpatialFullPlaqObs k := by
  unfold periodicPlaqTimeCov OSConnectedTwoPoint wilson4DPeriodicLimitOS
  dsimp only [originSpatialFullPlaqObs]
  rw [posContLocalGaugeShift4_iterate]
  have hθ0 : ∀ U, plaqTraceZ4 originSpatialPlaq (thetaSiteZ4 U) = plaqTraceZ4 originSpatialPlaq U := by
    intro U; unfold plaqTraceZ4
    have h := plaqNormTraceZ4_thetaSiteZ4_spatial originSpatialPlaq (by decide) (by decide) U
    change 2 * plaqNormTraceZ4 originSpatialPlaq (thetaSiteZ4 U) = _
    rw [h]; rfl
  have hsh : ∀ U, plaqTraceZ4 originSpatialPlaq (timeShiftZ4 (k : ℤ) U) =
      plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U := fun U => by
    unfold plaqTraceZ4; rw [plaqNormTraceZ4_timeShiftZ4]
  have hvacL : (fun U => plaqTraceZ4 originSpatialPlaq (thetaSiteZ4 U) * posContLocalGaugeVac4.1 U) =
      plaqTraceZ4 originSpatialPlaq := by
    funext U; rw [hθ0]; simp [posContLocalGaugeVac4]
  have hvacR : (fun U => posContLocalGaugeVac4.1 (thetaSiteZ4 U) *
      plaqTraceZ4 originSpatialPlaq U) =
      plaqTraceZ4 originSpatialPlaq := by
    funext U; simp [posContLocalGaugeVac4]
  have hshift_int :
      ∫ U, plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U ∂(μ : Measure ConfigZ4) =
      ∫ U, plaqTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4) := by
    have heq : (fun U => plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U) =
        fun U => plaqTraceZ4 originSpatialPlaq (timeShiftZ4 (k : ℤ) U) := by
      funext U; exact (hsh U).symm
    rw [heq]
    exact wilson4DPeriodicLimit_timeShift hμ (k : ℤ) (plaqTraceZ4_continuous originSpatialPlaq)
  have htwo : (fun U => plaqTraceZ4 originSpatialPlaq (thetaSiteZ4 U) *
      plaqTraceZ4 originSpatialPlaq (timeShiftZ4 (k : ℤ) U)) =
      fun U => plaqTraceZ4 originSpatialPlaq U *
        plaqTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U := by
    funext U; rw [hθ0, hsh]
  rw [htwo, hvacL, hvacR, hshift_int]

theorem wilson4DPeriodicLimit_plaq_one_step_lower {β : ℝ} (hβ : 0 < β)
    {μ : ProbabilityMeasure ConfigZ4} (hμ : IsWilson4DPeriodicLimit β μ) :
    (β ^ 4 / (4 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ periodicPlaqTimeCov μ 1 := by
  rw [periodicPlaqTimeCov_eq_four_mul_normTrace hμ 1]
  have hnorm : (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤
      (∫ U, plaqNormTraceZ4 originSpatialPlaq U *
          plaqNormTraceZ4 (timeShiftPlaq 1 originSpatialPlaq) U ∂(μ : Measure ConfigZ4)) -
        (∫ U, plaqNormTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4)) ^ 2 := by
    rcases hμ with ⟨φ, _, hlim⟩
    have ht1 := IsWilson4DPeriodicLimit.tendsto_integral hlim
      ((plaqNormTraceZ4_continuous originSpatialPlaq).mul
        (plaqNormTraceZ4_continuous (timeShiftPlaq 1 originSpatialPlaq)))
    have ht2 := IsWilson4DPeriodicLimit.tendsto_integral hlim
      (plaqNormTraceZ4_continuous originSpatialPlaq)
    have hsub := ht1.sub (ht2.pow 2)
    refine ge_of_tendsto hsub (Filter.Eventually.of_forall fun n => ?_)
    exact wilsonPeriodicBoxExpect_plaq_one_step_lower_all_beta (φ n) hβ
  have h4 : (β ^ 4 / (4 * (64 + β ^ 4))) * Real.exp (-28 * β) =
      4 * ((β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β)) := by
    field_simp; ring
  rw [h4]
  linarith

theorem wilson4D_salvaged_time_axis_all_beta {β : ℝ} (hβ : 0 < β)
    {μ : ProbabilityMeasure ConfigZ4} (hμ : IsWilson4DPeriodicLimit β μ) :
    ∃! ν : Measure I01, ∃ (_ : IsFiniteMeasure ν),
      (∀ k : ℕ, periodicPlaqTimeCov μ k = moment ν k) ∧
      (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ rEdge ν ∧
      0 < rEdge ν ∧
      rEdge ν ≤ 1 ∧
      (∀ k : ℕ, 0 < periodicPlaqTimeCov μ k) ∧
      (∀ k : ℕ, 1 ≤ k → (periodicPlaqTimeCov μ k) ^ 2 ≤
        periodicPlaqTimeCov μ (k - 1) * periodicPlaqTimeCov μ (k + 1)) ∧
      Monotone (fun k : ℕ => periodicPlaqTimeCov μ (k + 1) / periodicPlaqTimeCov μ k) ∧
      Tendsto (fun k : ℕ => periodicPlaqTimeCov μ (k + 1) / periodicPlaqTimeCov μ k)
        atTop (𝓝 (rEdge ν)) ∧
      Tendsto (fun k : ℕ => Real.log (periodicPlaqTimeCov μ k) / (k : ℝ))
        atTop (𝓝 (Real.log (rEdge ν))) := by
  let S := wilson4DPeriodicLimitOS hβ.le hμ
  let B := discreteOS_block S
  let ψ : OSHilbert S := osEmbed S (osCenter S originSpatialFullPlaqObs)
  obtain ⟨ν, hν_fin, _, hν_mom⟩ := exists_spectralMeasure B ψ
  have hmom_eq : ∀ k : ℕ, periodicPlaqTimeCov μ k = moment ν k := fun k => by
    rw [periodicPlaqTimeCov_eq_osConnected hβ.le hμ k, hν_mom k]
    exact (osEmbed_center_iter_eq S originSpatialFullPlaqObs k).symm
  have hm0_le4 : moment ν 0 ≤ 4 := by
    rw [← hmom_eq 0]
    unfold periodicPlaqTimeCov
    have h0 : timeShiftPlaq (0 : ℤ) originSpatialPlaq = originSpatialPlaq := by
      unfold timeShiftPlaq originSpatialPlaq; simp
    rw [Nat.cast_zero, h0]
    have hsq : ∫ U, plaqTraceZ4 originSpatialPlaq U * plaqTraceZ4 originSpatialPlaq U
        ∂(μ : Measure ConfigZ4) ≤ 4 := by
      calc ∫ U, plaqTraceZ4 originSpatialPlaq U * plaqTraceZ4 originSpatialPlaq U
            ∂(μ : Measure ConfigZ4)
          ≤ ∫ _U, (4 : ℝ) ∂(μ : Measure ConfigZ4) :=
            integral_mono
              (((plaqTraceZ4_continuous originSpatialPlaq).mul
                (plaqTraceZ4_continuous originSpatialPlaq)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun U => by
                have h2 := plaqTraceZ4_abs_le_two originSpatialPlaq U
                have hsq2 : (plaqTraceZ4 originSpatialPlaq U) ^ 2 ≤ 4 := by
                  calc (plaqTraceZ4 originSpatialPlaq U) ^ 2 = |plaqTraceZ4 originSpatialPlaq U| ^ 2 :=
                        (sq_abs _).symm
                    _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                    _ = 4 := by norm_num
                linarith [sq (plaqTraceZ4 originSpatialPlaq U)]
        _ = 4 := by simp [integral_const]
    nlinarith [sq_nonneg (∫ U, plaqTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4))]
  have hm1_low : (β ^ 4 / (4 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ moment ν 1 := by
    rw [← hmom_eq 1]; exact wilson4DPeriodicLimit_plaq_one_step_lower hβ hμ
  have hm1_up : moment ν 1 ≤ rEdge ν * moment ν 0 := by
    simpa only [pow_one] using moment_le_rEdge_pow (ν := ν) 1
  have hr_low : (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ rEdge ν := by
    have h4r : (β ^ 4 / (4 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ 4 * rEdge ν := by
      calc (β ^ 4 / (4 * (64 + β ^ 4))) * Real.exp (-28 * β)
          ≤ rEdge ν * moment ν 0 := hm1_low.trans hm1_up
        _ ≤ rEdge ν * 4 := mul_le_mul_of_nonneg_left hm0_le4 (rEdge_nonneg ν)
        _ = 4 * rEdge ν := mul_comm _ _
    have hdiv : (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) =
        ((β ^ 4 / (4 * (64 + β ^ 4))) * Real.exp (-28 * β)) / 4 := by
      field_simp; ring
    linarith
  have hr_pos : 0 < rEdge ν := lt_of_lt_of_le (by positivity) hr_low
  refine ⟨ν, ⟨hν_fin, hmom_eq, hr_low, hr_pos, rEdge_le_one ν, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k; rw [hmom_eq k]; exact moment_pos_of_rEdge_pos hr_pos k
  · intro k hk; rw [hmom_eq k, hmom_eq (k - 1), hmom_eq (k + 1)]; exact moment_log_convex hk
  · simp_rw [hmom_eq]; exact moment_ratio_mono hr_pos
  · simp_rw [hmom_eq]; exact moment_ratio_tendsto_rEdge hr_pos
  · simp_rw [hmom_eq]; exact tendsto_log_moment_div_eq_log_rEdge hr_pos
  · rintro ν' ⟨hν'_fin, hmom', _⟩
    exact spectralMeasure_unique fun k => (hmom' k).symm.trans (hmom_eq k)

theorem wilson4D_beta_zero_calibration {μ : ProbabilityMeasure ConfigZ4}
    (hμ : IsWilson4DPeriodicLimit 0 μ) :
    periodicPlaqTimeCov μ 0 = 1 ∧
    (∀ k : ℕ, 1 ≤ k → periodicPlaqTimeCov μ k = 0) ∧
    (∀ (ν : Measure I01) [IsFiniteMeasure ν],
      (∀ k : ℕ, periodicPlaqTimeCov μ k = moment ν k) → rEdge ν = 0) := by
  have hmean0 : ∀ N : ℕ, wilsonPeriodicBoxExpect N 0 (plaqNormTraceZ4 originSpatialPlaq) = 0 := by
    intro N
    unfold wilsonPeriodicBoxExpect wilsonExpect4 wilsonPartition4 wilsonWeight4 wilsonAction4
    let L := 2 * N + 3
    let M := N + 2
    have : NeZero L := ⟨by omega⟩
    have : NeZero (2 * M) := ⟨by omega⟩
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, inv_one, one_mul, mul_one]
    let x0 : Site4 L (2 * M) := ((0 : Fin L), 0, 0, (0 : Fin (2 * M)))
    let e0 : Link4 L (2 * M) := (x0, 0)
    have hL01 : finSuccMod (0 : Fin L) ≠ (0 : Fin L) := finSuccMod_ne_self (by omega) 0
    have hbox : ∀ U : Config4 L (2 * M),
        plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U) =
          SU2.normTrace (plaquetteHol4 U x0 0 1) := fun U => by
      unfold plaqNormTraceZ4 plaquetteHolZ4 originSpatialPlaq plaquetteHol4
      simp only [pullbackConfig, stepSite4_projPeriodic]
      have h0 : projPeriodic L (2 * M) (0, 0, 0, 0) = x0 := by
        simp only [projPeriodic, x0, intModFin, Int.zero_emod, Int.toNat_zero]; rfl
      rw [h0]
    change (∫ U : Config4 L (2 * M),
      plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U)
      ∂piHaar (Link4 L (2 * M))) = 0
    simp_rw [hbox]
    rw [integral_piHaar_single_link e0 (fun U => SU2.normTrace (plaquetteHol4 U x0 0 1))
      (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x0 0 1)).measurable
      (M := 1) (fun _ => SU2.abs_normTrace_le_one _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
    let A : SU2 := U (stepSite4 x0 0, 1) * (U (stepSite4 x0 1, 0))⁻¹ * (U (x0, 1))⁻¹
    have hupd : ∀ u : SU2,
        SU2.normTrace (plaquetteHol4 (Function.update U e0 u) x0 0 1) = SU2.normTrace (u * A) := fun u => by
      unfold plaquetteHol4
      have hne2 : (stepSite4 x0 0, (1 : Fin 4)) ≠ e0 := fun h => by
        have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
      have hne3 : (stepSite4 x0 1, (0 : Fin 4)) ≠ e0 := fun h =>
        hL01 (congrArg (fun p : Link4 L (2 * M) => p.1.2.1) h)
      have hne4 : (x0, (1 : Fin 4)) ≠ e0 := fun h => by
        have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
      change SU2.normTrace (Function.update U e0 u e0 *
        Function.update U e0 u (stepSite4 x0 0, 1) *
        (Function.update U e0 u (stepSite4 x0 1, 0))⁻¹ *
        (Function.update U e0 u (x0, 1))⁻¹) = _
      rw [Function.update_self, Function.update_of_ne hne2,
        Function.update_of_ne hne3, Function.update_of_ne hne4]
      dsimp only [A]; simp only [mul_assoc]
    simp_rw [hupd]
    rw [integral_su2Haar_mul_right A SU2.normTrace, integral_su2Haar_normTrace]; rfl
  have hsq0 : ∀ N : ℕ, wilsonPeriodicBoxExpect N 0
      (fun U => plaqNormTraceZ4 originSpatialPlaq U * plaqNormTraceZ4 originSpatialPlaq U) = 1 / 4 := by
    intro N
    unfold wilsonPeriodicBoxExpect wilsonExpect4 wilsonPartition4 wilsonWeight4 wilsonAction4
    let L := 2 * N + 3
    let M := N + 2
    have : NeZero L := ⟨by omega⟩
    have : NeZero (2 * M) := ⟨by omega⟩
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, inv_one, one_mul, mul_one]
    let x0 : Site4 L (2 * M) := ((0 : Fin L), 0, 0, (0 : Fin (2 * M)))
    let e0 : Link4 L (2 * M) := (x0, 0)
    have hL01 : finSuccMod (0 : Fin L) ≠ (0 : Fin L) := finSuccMod_ne_self (by omega) 0
    have hbox : ∀ U : Config4 L (2 * M),
        plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U) =
          SU2.normTrace (plaquetteHol4 U x0 0 1) := fun U => by
      unfold plaqNormTraceZ4 plaquetteHolZ4 originSpatialPlaq plaquetteHol4
      simp only [pullbackConfig, stepSite4_projPeriodic]
      have h0 : projPeriodic L (2 * M) (0, 0, 0, 0) = x0 := by
        simp only [projPeriodic, x0, intModFin, Int.zero_emod, Int.toNat_zero]; rfl
      rw [h0]
    change (∫ U : Config4 L (2 * M),
      plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U) *
      plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U)
      ∂piHaar (Link4 L (2 * M))) = 1 / 4
    simp_rw [hbox]
    rw [integral_piHaar_single_link e0
      (fun U => SU2.normTrace (plaquetteHol4 U x0 0 1) * SU2.normTrace (plaquetteHol4 U x0 0 1))
      (((SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x0 0 1)).mul
        (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x0 0 1))).measurable)
      (M := 1) (fun _ => by rw [abs_mul]; exact (mul_le_mul (SU2.abs_normTrace_le_one _)
        (SU2.abs_normTrace_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))]
    have hinner : ∀ U : Config4 L (2 * M),
        (∫ u : SU2, SU2.normTrace (plaquetteHol4 (Function.update U e0 u) x0 0 1) *
          SU2.normTrace (plaquetteHol4 (Function.update U e0 u) x0 0 1) ∂su2Haar) = 1 / 4 := fun U => by
      let A : SU2 := U (stepSite4 x0 0, 1) * (U (stepSite4 x0 1, 0))⁻¹ * (U (x0, 1))⁻¹
      have hupd : ∀ u : SU2,
          SU2.normTrace (plaquetteHol4 (Function.update U e0 u) x0 0 1) = SU2.normTrace (u * A) := fun u => by
        unfold plaquetteHol4
        have hne2 : (stepSite4 x0 0, (1 : Fin 4)) ≠ e0 := fun h => by
          have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
        have hne3 : (stepSite4 x0 1, (0 : Fin 4)) ≠ e0 := fun h =>
          hL01 (congrArg (fun p : Link4 L (2 * M) => p.1.2.1) h)
        have hne4 : (x0, (1 : Fin 4)) ≠ e0 := fun h => by
          have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
        change SU2.normTrace (Function.update U e0 u e0 *
          Function.update U e0 u (stepSite4 x0 0, 1) *
          (Function.update U e0 u (stepSite4 x0 1, 0))⁻¹ *
          (Function.update U e0 u (x0, 1))⁻¹) = _
        rw [Function.update_self, Function.update_of_ne hne2,
          Function.update_of_ne hne3, Function.update_of_ne hne4]
        dsimp only [A]; simp only [mul_assoc]
      simp_rw [hupd, ← sq]
      rw [integral_su2Haar_mul_right A (fun g => (SU2.normTrace g) ^ 2), integral_su2Haar_normTrace_sq]
    simp_rw [hinner]; simp [integral_const]
  have htwo0 : ∀ (k N : ℕ), 1 ≤ k → k < 2 * (N + 2) →
      wilsonPeriodicBoxExpect N 0 (fun U =>
        plaqNormTraceZ4 originSpatialPlaq U * plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U) = 0 := by
    intro k N hk1 hkT
    unfold wilsonPeriodicBoxExpect wilsonExpect4 wilsonPartition4 wilsonWeight4 wilsonAction4
    let L := 2 * N + 3
    let M := N + 2
    have : NeZero L := ⟨by omega⟩
    have : NeZero (2 * M) := ⟨by omega⟩
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, inv_one, one_mul, mul_one]
    let x0 : Site4 L (2 * M) := ((0 : Fin L), 0, 0, (0 : Fin (2 * M)))
    let xk : Site4 L (2 * M) := ((0 : Fin L), 0, 0, ⟨k, hkT⟩)
    let e0 : Link4 L (2 * M) := (x0, 0)
    have hL01 : finSuccMod (0 : Fin L) ≠ (0 : Fin L) := finSuccMod_ne_self (by omega) 0
    have hbox0 : ∀ U : Config4 L (2 * M),
        plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U) =
          SU2.normTrace (plaquetteHol4 U x0 0 1) := fun U => by
      unfold plaqNormTraceZ4 plaquetteHolZ4 originSpatialPlaq plaquetteHol4
      simp only [pullbackConfig, stepSite4_projPeriodic]
      have h0 : projPeriodic L (2 * M) (0, 0, 0, 0) = x0 := by
        simp only [projPeriodic, x0, intModFin, Int.zero_emod, Int.toNat_zero]; rfl
      rw [h0]
    have hboxk : ∀ U : Config4 L (2 * M),
        plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) (pullbackConfig (projPeriodic L (2 * M)) U) =
          SU2.normTrace (plaquetteHol4 U xk 0 1) := fun U => by
      unfold plaqNormTraceZ4 plaquetteHolZ4 timeShiftPlaq originSpatialPlaq plaquetteHol4
      simp only [pullbackConfig, stepSite4_projPeriodic]
      have hk : projPeriodic L (2 * M) (0, 0, 0, (0 : ℤ) + (k : ℤ)) = xk := by
        simp only [zero_add, projPeriodic, xk, intModFin, Int.zero_emod, Int.toNat_zero]
        apply Prod.ext; · rfl
        apply Prod.ext; · rfl
        apply Prod.ext; · rfl
        apply Fin.ext; dsimp only
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      rw [hk]
    change (∫ U : Config4 L (2 * M),
      plaqNormTraceZ4 originSpatialPlaq (pullbackConfig (projPeriodic L (2 * M)) U) *
      plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) (pullbackConfig (projPeriodic L (2 * M)) U)
      ∂piHaar (Link4 L (2 * M))) = 0
    simp_rw [hbox0, hboxk]
    rw [integral_piHaar_single_link e0
      (fun U => SU2.normTrace (plaquetteHol4 U x0 0 1) * SU2.normTrace (plaquetteHol4 U xk 0 1))
      (((SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x0 0 1)).mul
        (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 xk 0 1))).measurable)
      (M := 1) (fun _ => by rw [abs_mul]; exact (mul_le_mul (SU2.abs_normTrace_le_one _)
        (SU2.abs_normTrace_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))]
    refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
    have hxk_unch : ∀ u : SU2,
        plaquetteHol4 (Function.update U e0 u) xk 0 1 = plaquetteHol4 U xk 0 1 := fun u => by
      unfold plaquetteHol4
      have ht_ne : (⟨k, hkT⟩ : Fin (2 * M)) ≠ (0 : Fin (2 * M)) := fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
      have h1 : (xk, (0 : Fin 4)) ≠ e0 := fun h => ht_ne (congrArg (fun p : Link4 L (2 * M) => p.1.2.2.2) h)
      have h2 : (stepSite4 xk 0, (1 : Fin 4)) ≠ e0 := fun h => by
        have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
      have h3 : (stepSite4 xk 1, (0 : Fin 4)) ≠ e0 := fun h =>
        ht_ne (congrArg (fun p : Link4 L (2 * M) => p.1.2.2.2) h)
      have h4 : (xk, (1 : Fin 4)) ≠ e0 := fun h => by
        have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
      rw [Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, Function.update_of_ne h4]
    let A : SU2 := U (stepSite4 x0 0, 1) * (U (stepSite4 x0 1, 0))⁻¹ * (U (x0, 1))⁻¹
    have hupd : ∀ u : SU2,
        SU2.normTrace (plaquetteHol4 (Function.update U e0 u) x0 0 1) = SU2.normTrace (u * A) := fun u => by
      unfold plaquetteHol4
      have hne2 : (stepSite4 x0 0, (1 : Fin 4)) ≠ e0 := fun h => by
        have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
      have hne3 : (stepSite4 x0 1, (0 : Fin 4)) ≠ e0 := fun h =>
        hL01 (congrArg (fun p : Link4 L (2 * M) => p.1.2.1) h)
      have hne4 : (x0, (1 : Fin 4)) ≠ e0 := fun h => by
        have := congrArg Prod.snd h; dsimp only [e0] at this; exact absurd this (by decide)
      change SU2.normTrace (Function.update U e0 u e0 *
        Function.update U e0 u (stepSite4 x0 0, 1) *
        (Function.update U e0 u (stepSite4 x0 1, 0))⁻¹ *
        (Function.update U e0 u (x0, 1))⁻¹) = _
      rw [Function.update_self, Function.update_of_ne hne2,
        Function.update_of_ne hne3, Function.update_of_ne hne4]
      dsimp only [A]; simp only [mul_assoc]
    simp_rw [hxk_unch, hupd, integral_mul_const, integral_su2Haar_mul_right A SU2.normTrace,
      integral_su2Haar_normTrace, zero_mul]; rfl
  rcases hμ with ⟨φ, hφ, hlim⟩
  have hmean_μ : ∫ U, plaqNormTraceZ4 originSpatialPlaq U ∂(μ : Measure ConfigZ4) = 0 := by
    have ht := IsWilson4DPeriodicLimit.tendsto_integral hlim (plaqNormTraceZ4_continuous originSpatialPlaq)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hmean0 (φ n)).symm)
  have hcov0 : periodicPlaqTimeCov μ 0 = 1 := by
    rw [periodicPlaqTimeCov_eq_four_mul_normTrace ⟨φ, hφ, hlim⟩ 0, hmean_μ]
    have h0 : timeShiftPlaq (0 : ℤ) originSpatialPlaq = originSpatialPlaq := by
      unfold timeShiftPlaq originSpatialPlaq; simp
    rw [Nat.cast_zero, h0]
    have ht := IsWilson4DPeriodicLimit.tendsto_integral hlim
      ((plaqNormTraceZ4_continuous originSpatialPlaq).mul (plaqNormTraceZ4_continuous originSpatialPlaq))
    have hsq_μ : ∫ U, plaqNormTraceZ4 originSpatialPlaq U * plaqNormTraceZ4 originSpatialPlaq U
        ∂(μ : Measure ConfigZ4) = 1 / 4 :=
      tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hsq0 (φ n)).symm)
    rw [hsq_μ]; norm_num
  have hcovk : ∀ k : ℕ, 1 ≤ k → periodicPlaqTimeCov μ k = 0 := by
    intro k hk
    rw [periodicPlaqTimeCov_eq_four_mul_normTrace ⟨φ, hφ, hlim⟩ k, hmean_μ]
    have ht := IsWilson4DPeriodicLimit.tendsto_integral hlim
      ((plaqNormTraceZ4_continuous originSpatialPlaq).mul
        (plaqNormTraceZ4_continuous (timeShiftPlaq (k : ℤ) originSpatialPlaq)))
    have htwo_μ : ∫ U, plaqNormTraceZ4 originSpatialPlaq U *
        plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U ∂(μ : Measure ConfigZ4) = 0 := by
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨k, fun n hn => ?_⟩
      have hφn : n ≤ φ n := hφ.id_le n
      have hkT : k < 2 * (φ n + 2) := by omega
      exact (htwo0 k (φ n) hk hkT).symm
    rw [htwo_μ]; norm_num
  refine ⟨hcov0, hcovk, fun ν _ hmom => ?_⟩
  by_contra hne
  have hpos : 0 < rEdge ν := lt_of_le_of_ne (rEdge_nonneg ν) (Ne.symm hne)
  have hm1 := (rEdge_pos_iff_moment_one_pos (ν := ν)).mp hpos
  rw [← hmom 1, hcovk 1 le_rfl] at hm1
  exact lt_irrefl 0 hm1

theorem wilson4D_strong_coupling_time_axis_xi {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72)
    {μ : ProbabilityMeasure ConfigZ4} (hμ : IsWilson4DPeriodicLimit β μ) :
    ∃ (ν : Measure I01) (_ : IsFiniteMeasure ν) (ξ_axis : ℝ),
      (∀ k : ℕ, periodicPlaqTimeCov μ k = moment ν k) ∧
      (β ^ 4 / (16 * (64 + β ^ 4))) * Real.exp (-28 * β) ≤ rEdge ν ∧
      0 < rEdge ν ∧
      rEdge ν ≤ 72 * β ∧
      rEdge ν < 1 ∧
      0 < ξ_axis ∧
      ξ_axis = (-Real.log (rEdge ν))⁻¹ ∧
      (∀ k : ℕ, 0 < periodicPlaqTimeCov μ k) ∧
      Tendsto (fun k : ℕ => Real.log (periodicPlaqTimeCov μ k) / (k : ℝ))
        atTop (𝓝 (-1 / ξ_axis)) := by
  obtain ⟨ν, ⟨hν_fin, hmom, hr_low, hr_pos, _, hpos_cov, _, _, _, hlog⟩, _⟩ :=
    wilson4D_salvaged_time_axis_all_beta hβ.1 hμ

  have hcov_inf : ∀ k : ℕ, periodicPlaqTimeCov μ k =
      4 * (wilson4DInfExpect β hβ (fun U =>
            plaqNormTraceZ4 originSpatialPlaq U *
            plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U) -
          (wilson4DInfExpect β hβ (plaqNormTraceZ4 originSpatialPlaq)) ^ 2) := fun k => by
    rw [periodicPlaqTimeCov_eq_four_mul_normTrace hμ k,
      wilson4DPeriodicLimit_eq_infExpect hβ hμ
        (F := fun U => plaqNormTraceZ4 originSpatialPlaq U *
          plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U)
        ((plaqNormTraceZ4_continuous originSpatialPlaq).mul
          (plaqNormTraceZ4_continuous (timeShiftPlaq (k : ℤ) originSpatialPlaq)))
        (isLocalObs4_mul (plaqNormTraceZ4_isLocalObs4 _) (plaqNormTraceZ4_isLocalObs4 _)),
      wilson4DPeriodicLimit_eq_infExpect hβ hμ
        (plaqNormTraceZ4_continuous originSpatialPlaq) (plaqNormTraceZ4_isLocalObs4 _)]
  have hdec_72 : ∃ C : ℝ, ∀ k : ℕ, moment ν k ≤ C * (72 * β) ^ k := by
    have hpos_p0 : ∀ U V, (∀ e : LinkZ4, 0 ≤ e.1.2.2.2 → U e = V e) →
        plaqNormTraceZ4 originSpatialPlaq U = plaqNormTraceZ4 originSpatialPlaq V := fun U V hUV => by
      unfold plaqNormTraceZ4 plaquetteHolZ4 originSpatialPlaq
      rw [hUV ((0, 0, 0, 0), 0) (by decide), hUV (stepSiteZ4 (0, 0, 0, 0) 0, 1) (by decide),
        hUV (stepSiteZ4 (0, 0, 0, 0) 1, 0) (by decide), hUV ((0, 0, 0, 0), 1) (by decide)]
    obtain ⟨C, hC⟩ := wilson4DInfExpect_time_cov_decay hβ
      (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq) (plaqNormTraceZ4_isLocalObs4 originSpatialPlaq)
      hpos_p0 hpos_p0
    refine ⟨4 * C, fun k => ?_⟩
    rw [← hmom k, hcov_inf k]
    have hCk := hC k
    have hθ0 : ∀ U, plaqNormTraceZ4 originSpatialPlaq (thetaSiteZ4 U) = plaqNormTraceZ4 originSpatialPlaq U :=
      fun U => plaqNormTraceZ4_thetaSiteZ4_spatial originSpatialPlaq (by decide) (by decide) U
    have hsh : ∀ U, plaqNormTraceZ4 originSpatialPlaq (timeShiftZ4 (k : ℤ) U) =
        plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U :=
      fun U => plaqNormTraceZ4_timeShiftZ4 (k : ℤ) originSpatialPlaq U
    simp_rw [hθ0, hsh] at hCk
    have hexp72 : Real.exp (-(-Real.log (72 * β)) * (k : ℝ)) = (72 * β) ^ k := by
      rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith)]
    rw [hexp72, ← sq] at hCk
    linarith [(le_abs_self _).trans hCk]
  have hr_le_72 : rEdge ν ≤ 72 * β := by
    by_contra hgt; push Not at hgt
    obtain ⟨C, hC⟩ := hdec_72
    let a : ℝ := (72 * β + rEdge ν) / 2
    have ha0 : 0 ≤ a := by dsimp only [a]; linarith [hβ.1, hr_pos]
    have ha_gt : 72 * β < a := by dsimp only [a]; linarith
    have ha_lt : a < rEdge ν := by dsimp only [a]; linarith
    have hthick : 0 < (ν {x : I01 | a ≤ (x : ℝ)}).toReal :=
      ENNReal.toReal_pos (rEdge_thick ha0 ha_lt).ne' (measure_ne_top ν _)
    have hge : ∀ k : ℕ, (ν {x : I01 | a ≤ (x : ℝ)}).toReal * a ^ k ≤ C * (72 * β) ^ k := fun k => by
      rw [mul_comm]; exact (moment_ge_of_lt_rEdge (ν := ν) ha0 k).trans (hC k)
    have hratio_gt : 1 < a / (72 * β) := (one_lt_div (by linarith : (0 : ℝ) < 72 * β)).mpr ha_gt
    have hpow_le : ∀ k : ℕ, (a / (72 * β)) ^ k ≤ C / (ν {x : I01 | a ≤ (x : ℝ)}).toReal := fun k => by
      rw [div_pow, div_le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < 72 * β) k) hthick]
      linarith [hge k]
    obtain ⟨n, hn⟩ := exists_nat_gt ((C / (ν {x : I01 | a ≤ (x : ℝ)}).toReal) / (a / (72 * β) - 1))
    have hbern := one_add_mul_le_pow (a := a / (72 * β) - 1) (by linarith) n
    have h1 : 1 + (a / (72 * β) - 1) = a / (72 * β) := by ring
    rw [h1] at hbern
    have hgt2 : C / (ν {x : I01 | a ≤ (x : ℝ)}).toReal < (n : ℝ) * (a / (72 * β) - 1) :=
      (div_lt_iff₀ (by linarith)).mp hn
    linarith [hbern.trans (hpow_le n)]
  have hr_lt1 : rEdge ν < 1 := lt_of_le_of_lt hr_le_72 (by linarith)
  have hlog_neg : Real.log (rEdge ν) < 0 := Real.log_neg hr_pos hr_lt1
  let ξ_axis : ℝ := (-Real.log (rEdge ν))⁻¹
  have hξ_pos : 0 < ξ_axis := inv_pos.mpr (neg_pos.mpr hlog_neg)
  have hneg_inv : -1 / ξ_axis = Real.log (rEdge ν) := by
    dsimp only [ξ_axis]; rw [neg_div, one_div, inv_inv, neg_neg]
  refine ⟨ν, hν_fin, ξ_axis, hmom, hr_low, hr_pos, hr_le_72, hr_lt1, hξ_pos, rfl, hpos_cov, ?_⟩
  rwa [hneg_inv]

end SalvagedTimeAxisAllBeta

end YMMassGap.PlaquetteDecay
end
