module

public import Gromov.Physics.YangMills.Inverse
public import Gromov.Physics.Core.NashMoser

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics

namespace Gromov.Physics.YangMills

variable {n d : ℕ}

lemma ymGauss_add_perturbation (L : MetricLieAlg d) {A E a e : YMField n d} {x : Vec n}
    (hE : ContDiffAt ℝ ∞ E x) (he : ContDiffAt ℝ ∞ e x) :
    ymGauss L (A + a) (E + e) x =
      ymGauss L A E x - (∑ i : Fin n, L.bracket (a x i) (E x i)) + ymGauss L (A + a) e x := by
  unfold ymGauss
  have hterm : ∀ i : Fin n,
      pderiv i (fun y => (E + e) y i) x + L.bracket ((A + a) x i) ((E + e) x i) =
      (pderiv i (fun y => E y i) x + L.bracket (A x i) (E x i)) +
      L.bracket (a x i) (E x i) +
      (pderiv i (fun y => e y i) x + L.bracket ((A + a) x i) (e x i)) := fun i => by
    have hdE : DifferentiableAt ℝ (fun y => E y i) x :=
      (contDiffAt_pi.mp hE i).differentiableAt (by simp)
    have hde : DifferentiableAt ℝ (fun y => e y i) x :=
      (contDiffAt_pi.mp he i).differentiableAt (by simp)
    have hpd : pderiv i (fun y => (E + e) y i) x =
        pderiv i (fun y => E y i) x + pderiv i (fun y => e y i) x :=
      pderiv_add i hdE hde
    have hbr : L.bracket ((A + a) x i) ((E + e) x i) =
        L.bracket (A x i) (E x i) + L.bracket (a x i) (E x i) +
        L.bracket ((A + a) x i) (e x i) := by
      change L.bracket (A x i + a x i) (E x i + e x i) = _
      rw [L.bracket_add_right, L.bracket_add_left (A x i) (a x i) (E x i)]
      rfl
    rw [hpd, hbr]
    abel
  simp_rw [hterm, Finset.sum_add_distrib]
  abel

theorem ym_nonlinear_localized_correction (L : MetricLieAlg d)
    {U K : Set (Vec n)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {A E a : YMField n d} {ρ : YMGauge n d}
    (hA : ContDiff ℝ ∞ A) (hE : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ a) (hρ : ContDiff ℝ ∞ ρ)
    (ha_off : Off K a) (hρ_off : Off K ρ)
    (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L (A + a) x) :
    ∃ e : YMField n d,
      ContDiff ℝ ∞ e ∧
      Off K e ∧
      (∀ x : Vec n, ymGauss L (A + a) (E + e) x = ymGauss L A E x + ρ x) ∧
      (a = 0 → ρ = 0 → e = 0) := by
  let ρ_eff : YMGauge n d := fun x => ρ x + ∑ i : Fin n, L.bracket (a x i) (E x i)
  have hρ_eff_cd : ContDiff ℝ ∞ ρ_eff :=
    hρ.add (ContDiff.sum fun i _ => L.bracket_contDiff (contDiff_pi.mp ha i) (contDiff_pi.mp hE i))
  have hρ_eff_off : Off K ρ_eff := fun x hx => by
    simp only [ρ_eff, hρ_off x hx, ha_off x hx, Pi.zero_apply, L.bracket_zero_left,
      Finset.sum_const_zero, add_zero]
  let e : YMField n d := ymRightInv L (A + a) ρ_eff
  have hAa_cd : ContDiff ℝ ∞ (A + a) := hA.add ha
  have he_cd : ContDiff ℝ ∞ e :=
    ymRightInv_contDiff_of_off L hK hKU (fun _ _ => hAa_cd.contDiffAt) hirr hρ_eff_cd hρ_eff_off
  have he_off : Off K e := ymRightInv_off L (A + a) hK hρ_eff_off
  have he_solves_U : ∀ x ∈ U, ymGauss L (A + a) e x = ρ_eff x :=
    ymRightInv_solves L hU (fun _ _ => hAa_cd.contDiffAt) hirr (fun _ _ => hρ_eff_cd.contDiffAt)
  refine ⟨e, he_cd, he_off, fun x => ?_, ?_⟩
  · rw [ymGauss_add_perturbation L hE.contDiffAt he_cd.contDiffAt]
    by_cases hx : x ∈ U
    · rw [he_solves_U x hx]
      simp only [ρ_eff]
      abel
    · have hxK : x ∉ K := fun hm => hx (hKU hm)
      have ha0 : a x = 0 := ha_off x hxK
      have hρ0 : ρ x = 0 := hρ_off x hxK
      have he_near : e =ᶠ[𝓝 x] fun _ => (0 : Fin n → Vec d) := by
        filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
        exact he_off y hy
      have hGe0 : ymGauss L (A + a) e x = 0 := by
        unfold ymGauss
        have hsum0 : ∑ i : Fin n, (pderiv i (fun y => e y i) x + L.bracket ((A + a) x i) (e x i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hni : (fun y => e y i) =ᶠ[𝓝 x] fun _ => (0 : Vec d) :=
              he_near.mono fun y hy => congrFun hy i
            have hni0 : e x i = 0 := hni.self_of_nhds
            rw [pderiv_congr i hni, pderiv_const, hni0, L.bracket_zero_right, add_zero]
        rw [hsum0, neg_zero]
      have hbr0 : ∑ i : Fin n, L.bracket (a x i) (E x i) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [ha0, L.bracket_zero_left]
      rw [hGe0, hbr0, hρ0, sub_zero, add_zero]
  · intro ha0 hρ0
    have hzero_eff : ρ_eff = 0 := by
      funext x
      simp [ρ_eff, ha0, hρ0, L.bracket_zero_left]
    funext x i a_idx
    have h0 : (ymLeftInv L (A + a)).adj.apply ρ_eff x = 0 := by
      rw [hzero_eff]
      exact (ymLeftInv L (A + a)).adj.apply_eq_zero_of_eventuallyEq_zero (Eventually.of_forall fun _ => rfl)
    exact congrFun h0 (i, a_idx)

theorem ym_nonlinear_gauss_restoration (L : MetricLieAlg d)
    {U K : Set (Vec n)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {A E a : YMField n d}
    (hA : ContDiff ℝ ∞ A) (hE : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ a)
    (ha_off : Off K a) (hdef_off : Off K (ymGauss L A E))
    (hirr : ∀ x ∈ U, YMInfinitesimallyIrreducible L (A + a) x) :
    ∃ e : YMField n d,
      ContDiff ℝ ∞ e ∧
      Off K e ∧
      (∀ x : Vec n, ymGauss L (A + a) (E + e) x = 0) := by
  have hdef_cd : ContDiff ℝ ∞ (ymGauss L A E) := by
    unfold ymGauss
    exact (ContDiff.sum fun i _ =>
      (pderiv_contDiff i (contDiff_pi.mp hE i)).add
        (L.bracket_contDiff (contDiff_pi.mp hA i) (contDiff_pi.mp hE i))).neg
  obtain ⟨e, he_cd, he_off, he_eq, _⟩ :=
    ym_nonlinear_localized_correction L hU hK hKU hA hE ha hdef_cd.neg ha_off
      (fun x hx => by simp [hdef_off x hx]) hirr
  refine ⟨e, he_cd, he_off, fun x => ?_⟩
  rw [he_eq x, add_neg_cancel]

private lemma bracket_contDiff_gen (L : MetricLieAlg d) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → Vec d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => L.bracket (f z) (g z)) := by
  have h := (L.bracketCLM.contDiff.comp hf).clm_apply hg
  simpa only [Function.comp_apply, MetricLieAlg.bracketCLM_apply] using h

private lemma pderiv_eval_idx (i j : Fin n) {A : YMField n d} {x : Vec n}
    (hA : DifferentiableAt ℝ A x) :
    pderiv i A x j = pderiv i (fun y => A y j) x := by
  let P : (Fin n → Vec d) →L[ℝ] Vec d :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) j
  have hcomp : HasFDerivAt (P ∘ A) (P.comp (fderiv ℝ A x)) x := P.hasFDerivAt.comp x hA.hasFDerivAt
  change P (fderiv ℝ A x (eVec i)) = fderiv ℝ (P ∘ A) x (eVec i)
  rw [hcomp.fderiv]
  rfl

def ymCurvJet1 (L : MetricLieAlg d) (i j : Fin n) (z : Tower n 1 (Fin n → Vec d)) : Vec d :=
  jetVal1 1 le_rfl i z j - jetVal1 1 le_rfl j z i + L.bracket (jetVal0 1 z i) (jetVal0 1 z j)

lemma ymCurvJet1_contDiff (L : MetricLieAlg d) (i j : Fin n) :
    ContDiff ℝ ∞ (ymCurvJet1 (n := n) L i j) := by
  unfold ymCurvJet1
  have h1 : ContDiff ℝ ∞ (fun z : Tower n 1 (Fin n → Vec d) => jetVal1 1 le_rfl i z j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) j).comp
      (jetVal1 1 le_rfl i)).contDiff
  have h2 : ContDiff ℝ ∞ (fun z : Tower n 1 (Fin n → Vec d) => jetVal1 1 le_rfl j z i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) i).comp
      (jetVal1 1 le_rfl j)).contDiff
  have h0i : ContDiff ℝ ∞ (fun z : Tower n 1 (Fin n → Vec d) => jetVal0 1 z i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) i).comp
      (jetVal0 1)).contDiff
  have h0j : ContDiff ℝ ∞ (fun z : Tower n 1 (Fin n → Vec d) => jetVal0 1 z j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) j).comp
      (jetVal0 1)).contDiff
  exact (h1.sub h2).add (bracket_contDiff_gen L h0i h0j)

lemma ymCurvJet1_jet (L : MetricLieAlg d) (i j : Fin n) {A : YMField n d} {x : Vec n}
    (hA : ContDiffAt ℝ ∞ A x) :
    ymCurvJet1 L i j (jet 1 A x) = ymCurvature L A x i j := by
  unfold ymCurvJet1 ymCurvature
  have hdA : DifferentiableAt ℝ A x := hA.differentiableAt (by simp)
  rw [jetVal0_jet, jetVal1_jet, jetVal1_jet, pderiv_eval_idx i j hdA, pderiv_eval_idx j i hdA]

def ymCurvDerivJet2 (L : MetricLieAlg d) (k i j : Fin n) (z : Tower n 2 (Fin n → Vec d)) : Vec d :=
  jetPDeriv k (ymCurvJet1 L i j) z +
    L.bracket (jetVal0 2 z k) (ymCurvJet1 L i j (truncateTower (Nat.le_succ 1) z))

lemma ymCurvDerivJet2_contDiff (L : MetricLieAlg d) (k i j : Fin n) :
    ContDiff ℝ ∞ (ymCurvDerivJet2 (n := n) L k i j) := by
  unfold ymCurvDerivJet2
  have h1 : ContDiff ℝ ∞ (jetPDeriv (n := n) k (ymCurvJet1 L i j)) := by
    rw [← contDiffOn_univ]
    have h := contDiffOn_jetPDeriv (n := n) isOpen_univ (ymCurvJet1_contDiff L i j).contDiffOn k
    simpa only [preimage_univ] using h
  have h0k : ContDiff ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) => jetVal0 2 z k) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) k).comp (jetVal0 2)).contDiff
  have hF : ContDiff ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
      ymCurvJet1 L i j (truncateTower (Nat.le_succ 1) z)) :=
    (ymCurvJet1_contDiff L i j).comp
      (ContinuousLinearMap.contDiff (truncateTower (n := n) (F := Fin n → Vec d) (Nat.le_succ 1)))
  exact h1.add (bracket_contDiff_gen L h0k hF)

lemma ymCurvDerivJet2_jet (L : MetricLieAlg d) (k i j : Fin n) {A : YMField n d} {x : Vec n}
    (hA : Reg A x) :
    ymCurvDerivJet2 L k i j (jet 2 A x) = ymCurvatureDeriv L A x k i j := by
  unfold ymCurvDerivJet2 ymCurvatureDeriv
  have hpd := jetPDeriv_eval (n := n) (r := 1) isOpen_univ (ymCurvJet1_contDiff L i j).contDiffOn
    hA.atPt (Set.mem_univ _) k
  have hcongr : (fun y => ymCurvJet1 L i j (jet 1 A y)) =ᶠ[𝓝 x] fun y => ymCurvature L A y i j :=
    hA.mono fun y hy => ymCurvJet1_jet L i j hy
  rw [hpd, pderiv_congr k hcongr, jetVal0_jet, truncate_jet, ymCurvJet1_jet L i j hA.atPt]

def ymGramJet (L : MetricLieAlg d) (z : Tower n 2 (Fin n → Vec d)) : SMat d :=
  fun a b =>
    ((∑ i : Fin n, ∑ j : Fin n,
        (L.adMat (ymCurvJet1 L i j (truncateTower (Nat.le_succ 1) z)))ᵀ *
          L.adMat (ymCurvJet1 L i j (truncateTower (Nat.le_succ 1) z))) +
     (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (L.adMat (ymCurvDerivJet2 L k i j z))ᵀ *
          L.adMat (ymCurvDerivJet2 L k i j z))) a b

lemma ymGramJet_contDiff (L : MetricLieAlg d) :
    ContDiff ℝ ∞ (ymGramJet (n := n) L) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  unfold ymGramJet
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hF : ∀ i j, ContDiff ℝ ∞ (fun z : Tower n 2 (Fin n → Vec d) =>
      ymCurvJet1 L i j (truncateTower (Nat.le_succ 1) z)) := fun i j =>
    (ymCurvJet1_contDiff L i j).comp
      (ContinuousLinearMap.contDiff (truncateTower (n := n) (F := Fin n → Vec d) (Nat.le_succ 1)))
  refine (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun c _ => ?_).add
    (ContDiff.sum fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ContDiff.sum fun c _ => ?_)
  · exact (contDiff_pi.mp (bracket_contDiff_gen L (hF i j) contDiff_const) c).mul
      (contDiff_pi.mp (bracket_contDiff_gen L (hF i j) contDiff_const) c)
  · exact (contDiff_pi.mp (bracket_contDiff_gen L (ymCurvDerivJet2_contDiff L k i j) contDiff_const) c).mul
      (contDiff_pi.mp (bracket_contDiff_gen L (ymCurvDerivJet2_contDiff L k i j) contDiff_const) c)

lemma ymGramJet_eq (L : MetricLieAlg d) {A : YMField n d} {x : Vec n} (hA : Reg A x) :
    ymGramJet L (jet 2 A x) = fun a b => ymGram L A x a b := by
  ext a b
  unfold ymGramJet ymGram
  simp_rw [truncate_jet, ymCurvJet1_jet L _ _ hA.atPt, ymCurvDerivJet2_jet L _ _ _ hA]

def ymIrrJetDomain (L : MetricLieAlg d) : Set (Tower n 2 (Fin n → Vec d)) :=
  { z | 0 < matDet (ymGramJet L z) }

lemma isOpen_ymIrrJetDomain (L : MetricLieAlg d) :
    IsOpen (ymIrrJetDomain (n := n) L) :=
  isOpen_Ioi.preimage (contDiff_matrix_det.comp (ymGramJet_contDiff L)).continuous

theorem ym_nonlinear_perturbation_exists (L : MetricLieAlg d)
    {K Lset : Set (Vec n)} (hK : IsClosed K) (hL : IsCompact Lset) (hKL : K ⊆ interior Lset)
    {A : YMField n d} (hA : ContDiff ℝ ∞ A)
    (hirr : ∀ x ∈ Lset, YMInfinitesimallyIrreducible L A x) :
    ∃ ε > 0, ∀ (E a : YMField n d) (ρ : YMGauge n d),
      ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
      Off K a → Small 2 a ε → Off K ρ →
      ∃ e : YMField n d,
        ContDiff ℝ ∞ e ∧
        Off K e ∧
        (∀ x : Vec n, ymGauss L (A + a) (E + e) x = ymGauss L A E x + ρ x) ∧
        (a = 0 → ρ = 0 → e = 0) := by
  let : ProperSpace (Tower n 2 (Fin n → Vec d)) := FiniteDimensional.proper ℝ _
  have himg : IsCompact ((jet 2 A) '' Lset) :=
    hL.image_of_continuousOn fun x _ => (jet_smooth hA.contDiffAt 2).continuousAt.continuousWithinAt
  have hsub : (jet 2 A) '' Lset ⊆ ymIrrJetDomain L := by
    rintro _ ⟨x, hx, rfl⟩
    change 0 < matDet (ymGramJet L (jet 2 A x))
    rw [ymGramJet_eq L (Reg.of_global hA)]
    exact hirr x hx
  obtain ⟨ε, hε, hthick⟩ := himg.exists_cthickening_subset_open (isOpen_ymIrrJetDomain L) hsub
  refine ⟨ε, hε, fun E a ρ hE ha hρ ha_off ha_small hρ_off => ?_⟩
  have hirr_Aa : ∀ x ∈ interior Lset, YMInfinitesimallyIrreducible L (A + a) x := fun x hx => by
    have hxL : x ∈ Lset := interior_subset hx
    have hmem : jet 2 (A + a) x ∈ cthickening ε ((jet 2 A) '' Lset) := by
      apply closedBall_subset_cthickening (mem_image_of_mem _ hxL) ε
      rw [mem_closedBall, dist_eq_norm_sub, jet_add hA.contDiffAt ha.contDiffAt, add_sub_cancel_left]
      exact control_iff.mp (ha_small x)
    have hdom := hthick hmem
    change 0 < matDet (ymGramJet L (jet 2 (A + a) x)) at hdom
    have hAa : ContDiff ℝ ∞ (A + a) := hA.add ha
    rwa [ymGramJet_eq L (Reg.of_global hAa)] at hdom
  exact ym_nonlinear_localized_correction L isOpen_interior hK hKL hA hE ha hρ ha_off hρ_off hirr_Aa

theorem ym_nonlinear_localized_family (L : MetricLieAlg d)
    {Param : Type} [TopologicalSpace Param] [CompactSpace Param]
    {K Lset : Set (Vec n)} (hK : IsClosed K) (hL : IsCompact Lset) (hKL : K ⊆ interior Lset)
    {A : Param → YMField n d}
    (hA_glob : ∀ p, ContDiff ℝ ∞ (A p))
    (hA_fam : OnSet Lset A)
    (hirr : ∀ p, ∀ x ∈ Lset, YMInfinitesimallyIrreducible L (A p) x) :
    ∃ ε > 0, ∀ (E a : Param → YMField n d) (ρ : Param → YMGauge n d),
      (∀ p, ContDiff ℝ ∞ (E p)) → (∀ p, ContDiff ℝ ∞ (a p)) → (∀ p, ContDiff ℝ ∞ (ρ p)) →
      (∀ p, Off K (a p)) → (∀ p, Small 2 (a p) ε) → (∀ p, Off K (ρ p)) →
      ∃ e : Param → YMField n d,
        (∀ p, ContDiff ℝ ∞ (e p)) ∧
        (∀ p, Off K (e p)) ∧
        (∀ p x, ymGauss L (A p + a p) (E p + e p) x = ymGauss L (A p) (E p) x + ρ p x) ∧
        (∀ p, a p = 0 → ρ p = 0 → e p = 0) := by
  let : ProperSpace (Tower n 2 (Fin n → Vec d)) := FiniteDimensional.proper ℝ _
  have hPL : IsCompact ((univ : Set Param) ×ˢ Lset) := isCompact_univ.prod hL
  have himg : IsCompact ((fun z : Param × Vec n => jet 2 (A z.1) z.2) '' (univ ×ˢ Lset)) :=
    hPL.image_of_continuousOn fun z hz => ((hA_fam z.1 z.2 hz.2).jets 2).continuousWithinAt
  have hsub : (fun z : Param × Vec n => jet 2 (A z.1) z.2) '' (univ ×ˢ Lset) ⊆ ymIrrJetDomain L := by
    rintro _ ⟨⟨p, x⟩, ⟨_, hx⟩, rfl⟩
    change 0 < matDet (ymGramJet L (jet 2 (A p) x))
    rw [ymGramJet_eq L (Reg.of_global (hA_glob p))]
    exact hirr p x hx
  obtain ⟨ε, hε, hthick⟩ := himg.exists_cthickening_subset_open (isOpen_ymIrrJetDomain L) hsub
  refine ⟨ε, hε, fun E a ρ hE ha hρ ha_off ha_small hρ_off => ?_⟩
  have hex : ∀ p : Param, ∃ e : YMField n d,
      ContDiff ℝ ∞ e ∧ Off K e ∧
      (∀ x : Vec n, ymGauss L (A p + a p) (E p + e) x = ymGauss L (A p) (E p) x + ρ p x) ∧
      (a p = 0 → ρ p = 0 → e = 0) := fun p => by
    have hirr_Aa : ∀ x ∈ interior Lset, YMInfinitesimallyIrreducible L (A p + a p) x := fun x hx => by
      have hxL : x ∈ Lset := interior_subset hx
      have hmem : jet 2 (A p + a p) x ∈
          cthickening ε ((fun z : Param × Vec n => jet 2 (A z.1) z.2) '' (univ ×ˢ Lset)) := by
        apply closedBall_subset_cthickening
          (mem_image_of_mem _ (show (p, x) ∈ (univ : Set Param) ×ˢ Lset from ⟨trivial, hxL⟩)) ε
        rw [mem_closedBall, dist_eq_norm_sub, jet_add (hA_glob p).contDiffAt (ha p).contDiffAt,
          add_sub_cancel_left]
        exact control_iff.mp (ha_small p x)
      have hdom := hthick hmem
      change 0 < matDet (ymGramJet L (jet 2 (A p + a p) x)) at hdom
      have hAa : ContDiff ℝ ∞ (A p + a p) := (hA_glob p).add (ha p)
      rwa [ymGramJet_eq L (Reg.of_global hAa)] at hdom
    exact ym_nonlinear_localized_correction L isOpen_interior hK hKL (hA_glob p) (hE p) (ha p) (hρ p)
      (ha_off p) (hρ_off p) hirr_Aa
  choose e he_cd he_off he_eq he_stat using hex
  exact ⟨e, he_cd, he_off, he_eq, he_stat⟩

end Gromov.Physics.YangMills
end
