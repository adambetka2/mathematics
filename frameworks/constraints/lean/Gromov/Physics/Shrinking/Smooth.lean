module

public import Gromov.Physics.Shrinking.Support

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Shrinking
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace

open Gromov.Nash Einstein.Augmented

def source (ρ : CcInfB ℝ) (j : CcInfB EuclVec) : Y := (embedL2B ρ, embedL2B j)

theorem smooth_image {t r : ℝ} (hr : |r| ≤ 1/2) (ρ : CcInfB ℝ) (j : CcInfB EuclVec)
    (h k : Test) (he : ∀ x ∈ unitBall,
      linEinstein flatMetric (second t r) (field h) (field k) x = (ρ.1 x, ofE3 (j.1 x))) :
    L t r (test h k) = source ρ j := by
  obtain ⟨h1,h2⟩ := vacuum_agrees t hr h k
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [h1, embedL2B_coeFn ρ, ae_restrict_mem unitBall_measurableSet] with x ha hb hx
    exact ha.trans ((congrArg Prod.fst (he x hx)).trans hb.symm)
  · apply Lp.ext
    filter_upwards [h2, embedL2B_coeFn j, ae_restrict_mem unitBall_measurableSet] with x ha hb hx
    exact ha.trans ((congrArg toE3 (congrArg Prod.snd (he x hx))).trans
      ((toE3.apply_symm_apply _).trans hb.symm))

def SmoothOnto (t r : ℝ) : Prop :=
  ∀ (ρ : CcInfB ℝ) (j : CcInfB EuclVec), ∃ h k : Test,
    L t r (test h k) = source ρ j ∧ tsupport h.1 ⊆ support ρ j ∧ tsupport k.1 ⊆ support ρ j ∧
    ∀ x ∈ unitBall, linEinstein flatMetric (second t r) (field h) (field k) x = (ρ.1 x, ofE3 (j.1 x))

def physical (t r : ℝ) (ρ : CcInfB ℝ) (j : CcInfB EuclVec) :=
  augRightInv vacMetric3 (vacK3 t) vacRows
    (fun x => (r^2)⁻¹ * ρ.1 (r⁻¹ • x)) (fun x => (r^2)⁻¹ • ofE3 (j.1 (r⁻¹ • x)))

def SmoothFormula (t r : ℝ) : Prop :=
  ∀ (ρ : CcInfB ℝ) (j : CcInfB EuclVec), ∃ h k : Test,
    field h = rescale 1 r (fun x => (physical t r ρ j x).1) ∧
    field k = rescale r r (fun x => (physical t r ρ j x).2) ∧
    L t r (test h k) = source ρ j ∧ tsupport h.1 ⊆ support ρ j ∧ tsupport k.1 ⊆ support ρ j ∧
    ∀ x ∈ unitBall, linEinstein flatMetric (second t r) (field h) (field k) x = (ρ.1 x, ofE3 (j.1 x))

theorem smooth_formula : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ → SmoothFormula t r := by
  obtain ⟨δ,hd,-,-,hsol⟩ := vacK3_linear_right_inverse_common
  refine ⟨min δ (1/2), lt_min hd (by norm_num), min_le_right _ _, ?_⟩
  intro t r ht hr hrd ρ j
  have hr' : |r| ≤ 1/2 := by rw [abs_of_pos hr]; exact (le_min_iff.mp hrd).2
  have hball : ∀ x ∈ unitBall, r • x ∈ Metric.ball (0 : Vec 3) δ :=
    fun _ hx => chart_ball hr (le_min_iff.mp hrd).1 hx
  let d (x : Vec 3) := r⁻¹ • x
  let F : Vec 3 → ℝ := fun x => (r^2)⁻¹ * ρ.1 (d x)
  let V : Vec 3 → Vec 3 := fun x => (r^2)⁻¹ • ofE3 (j.1 (d x))
  have hd' : ContDiff ℝ ∞ d := by unfold d; fun_prop
  have hf : ContDiff ℝ ∞ F := contDiff_const.mul ((CcInfB.contDiff ρ).comp hd')
  have hv : ContDiff ℝ ∞ V :=
    (ofE3.contDiff.comp ((CcInfB.contDiff j).comp hd')).const_smul _
  have hK := support_compact ρ j
  have hk := support_subset ρ j
  let K := d ⁻¹' support ρ j
  have hc : IsClosed K := hK.isClosed.preimage hd'.continuous
  have hsub : K ⊆ Metric.ball (0 : Vec 3) δ := by
    intro x hx
    have hh := hball (d x) (hk hx)
    rwa [show r • d x = x from smul_inv_smul₀ hr.ne' x] at hh
  have hf' : Off K F := by
    intro x hx
    have he : d x ∉ tsupport ρ.1 := fun hh => hx (Or.inl hh)
    simp [F, image_eq_zero_of_notMem_tsupport he]
  have hv' : Off K V := by
    intro x hx
    have he : d x ∉ tsupport j.1 := fun hh => hx (Or.inr hh)
    simp [V, image_eq_zero_of_notMem_tsupport he]
  obtain ⟨ha,hs,ho,-,he⟩ := hsol t (abs_le.mp ht) (ρ := F) (J := V)
    (fun _ _ => hf.contDiffAt) (fun _ _ => hv.contDiffAt)
  obtain ⟨h1,h2⟩ := ho hc hf' hv'
  have hu := smooth_off hc hsub (fun x hx => (ha x hx).1) h1
  have hw := smooth_off hc hsub (fun x hx => (ha x hx).2) h2
  obtain ⟨h,hh,hh'⟩ := dilate_to_test hK hk hu (fun x => (hs x).1) hr h1 1
  obtain ⟨k,hp,hp'⟩ := dilate_to_test hK hk hw (fun x => (hs x).2) hr h2 r
  suffices hi : ∀ x ∈ unitBall,
      linEinstein flatMetric (second t r) (field h) (field k) x = (ρ.1 x, ofE3 (j.1 x)) from
    ⟨h,k,hh,hp,smooth_image hr' ρ j h k hi,hh',hp',hi⟩
  intro x hx
  have he' := he _ (hball x hx)
  have hc' : d (r • x) = x := inv_smul_smul₀ hr.ne' x
  change linEinstein flatMetric (rescale r r (vacK3 t)) _ _ x = _
  rw [hh,hp,linEinstein,scale_h _ _ hu,
    scale_m hu hw (vacK3_contDiffAt_patch t (in_chart hr' (unitBall_subset_closedBallE_one hx)))]
  have he1 := congrArg Prod.fst he'
  have he2 := congrArg Prod.snd he'
  simp only [linEinstein] at he1 he2
  change linHamiltonian flatMetric _ _ _ _ = _ at he1
  change linMomentum flatMetric _ _ _ _ = _ at he2
  rw [he1,he2]
  simp [F,V,hc',mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne'),smul_inv_smul₀ (pow_ne_zero 2 hr.ne')]

theorem smooth_onto : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ → SmoothOnto t r := by
  obtain ⟨δ,hd,hd',h⟩ := smooth_formula
  refine ⟨δ,hd,hd',fun t r ht hr hrd ρ j => ?_⟩
  obtain ⟨u,v,-,-,he⟩ := h t r ht hr hrd ρ j
  exact ⟨u,v,he⟩

end Gromov.Physics.Shrinking
