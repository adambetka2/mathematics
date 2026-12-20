module
public import wave3.null_dust.defect
public import gromov.physics.einstein.sharp_cost.nonlinear
@[expose] public section
noncomputable section
namespace Wave3.Dust
open Gromov.Physics.Einstein.FlatCorrection MeasureTheory

def CoreSupported {E : Type} [NormedAddCommGroup E] (f : L2B E) : Prop :=
  ∀ᵐ x ∂volume.restrict unitBall, x ∉ closedBallE (1/2) → f x = 0

lemma core_sum {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset J) (w : J → ℝ) (f : J → L2B E) (hf : ∀ j, CoreSupported (f j)) :
    CoreSupported (∑ j ∈ s, w j • f j) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero E 2 (volume.restrict unitBall)).mono fun x hx _ => hx
  | cons j s _ ih =>
    rw [Finset.sum_cons]
    unfold CoreSupported at ih ⊢
    filter_upwards [Lp.coeFn_add (w j • f j) (∑ k ∈ s, w k • f k),
      Lp.coeFn_smul (w j) (f j),hf j,ih] with x h₁ h₂ h₃ h₄
    intro hx
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃ hx,h₄ hx,smul_zero,add_zero]

theorem projected_core (d : Data) :
    CoreSupported (projH d.1) ∧ CoreSupported (projM d.2) := by
  rw [projH_apply,projM_apply]
  constructor
  · apply core_sum
    intro j
    exact (embedL2B_coeFn (dualBumpHCcInf j)).mono fun x hx h =>
      hx.trans (image_eq_zero_of_notMem_tsupport fun hx' => h (dualBumpH_tsupport_subset j hx'))
  · apply core_sum
    intro j
    refine (embedL2B_coeFn (dualBumpMCcInf j)).mono fun x hx h => hx.trans ?_
    have he : dualBumpM j x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx' => h (dualBumpM_tsupport_subset j hx')
    change toE3 (dualBumpM j x) = 0
    rw [he,map_zero]

/-- Equality of the two weak constraints on the annulus. -/
def OnShell (z : Patch) (d : Data) : Prop :=
  ∀ᵐ x ∂volume.restrict unitBall, x ∉ closedBallE (1/2) →
    (weakLin0 z).1 x = d.1 x ∧ (weakLin0 z).2 x = d.2 x

theorem on_shell (d : Data) : OnShell (S0 d) d := by
  unfold OnShell
  rw [weakLin0_S0]
  have h := projected_core d
  filter_upwards [ae_restrict_mem unitBall_measurableSet,
    ae_restrict_of_ae (zeroExt_coeFn (d.1 - projH d.1)),
    ae_restrict_of_ae (zeroExt_coeFn (d.2 - projM d.2)),
    Lp.coeFn_sub d.1 (projH d.1),Lp.coeFn_sub d.2 (projM d.2),h.1,h.2]
    with x hx h₁ h₂ h₃ h₄ h₅ h₆
  intro ho
  simp only [h₁,h₂,Set.indicator_of_mem hx,h₃,h₄,Pi.sub_apply,h₅ ho,h₆ ho,sub_zero,and_self]

/-- The only remaining sources are the ten compactly supported KID modes. -/
theorem balanced (d : Data) (hd : proj0 d = 0) :
    weakLin0 (S0 d) = (zeroExt d.1,zeroExt d.2) := by
  have hh : projH d.1 = 0 := congrArg Prod.fst hd
  have hm : projM d.2 = 0 := congrArg Prod.snd hd
  rw [weakLin0_S0,hh,hm,sub_zero,sub_zero]

/-- A coupled perturbation may be handled at the same scale under an
explicit local Lipschitz bound in the Sobolev patch norm. -/
theorem nonlinear (d : Data) {r : ℝ} (hr : 0 ≤ r) (hd : ‖S0‖ * ‖d‖ ≤ r / 2)
    (Q : Patch → Data) (h0 : Q 0 = 0)
    (hq : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖S0‖ * ‖Q x - Q y‖ ≤ ‖x - y‖ / 2) :
    ∃ z : Patch, ‖z‖ ≤ r ∧ OnShell z (d - Q z) ∧
      (proj0 (d - Q z) = 0 →
        weakLin0 z = (zeroExt (d - Q z).1,zeroExt (d - Q z).2)) := by
  let F : Patch → Patch := fun z => S0 (d - Q z)
  have hc : ‖F 0‖ ≤ r / 2 := by
    unfold F
    rw [h0,sub_zero]
    exact (S0.le_opNorm _).trans hd
  have hh (x y : Patch) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖F x - F y‖ ≤ ‖x - y‖ / 2 := by
    unfold F
    rw [← map_sub,sub_sub_sub_cancel_left,norm_sub_rev x y]
    exact (S0.le_opNorm _).trans (hq y x hy hx)
  obtain ⟨z,hz,hb,_⟩ := Gromov.Physics.Einstein.SharpCost.half_fixed F hr hc hh
  change S0 (d - Q z) = z at hz
  refine ⟨z,hb,?_,?_⟩
  · simpa only [hz] using on_shell (d - Q z)
  · intro hm
    simpa only [hz] using balanced (d - Q z) hm

/-- The order-two error from all four oscillatory channels can be repaired in
the flat weak constraints on the open shell, with a uniform order-two Sobolev
bound. If the ten moments vanish, the weak equation holds globally. -/
theorem patch_beams {J : Type} [Fintype J] [DecidableEq J] {A : Coeff} {u : J → Field}
    (hA : ∀ s, Smooth (A s)) (hu : Separated A u)
    {h : Harmonic J → Field} {p : I → Harmonic J → Field}
    (hh : ∀ k, Smooth (h k)) (hp : ∀ i k, Smooth (p i k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℝ, 0 < l → l ≤ 1 →
      ∃ d : Data, Represents A (fun c => load u (normalized h p c)) l d ∧
        ‖d‖ ≤ l^2 * B ∧ ‖S0 d‖ ≤ l^2 * (‖S0‖ * B) ∧ OnShell (S0 d) d ∧
          (proj0 d = 0 → weakLin0 (S0 d) = (zeroExt d.1,zeroExt d.2)) := by
  have hm (c : Channels) : ∀ k, Regular A (load u (normalized h p c) k) := by
    apply load_regular hu
    intro k
    cases c with
    | none => exact (hh k).div_const 8
    | some i => exact (hp i k).neg
  obtain ⟨B,hB,hb⟩ := data_bound hA hm
  refine ⟨B,hB,?_⟩
  intro l hl hl'
  obtain ⟨d,hd,hd'⟩ := hb l hl hl'
  refine ⟨d,hd,hd',?_,on_shell d,balanced d⟩
  exact (S0.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hd' (norm_nonneg S0)).trans_eq (mul_left_comm _ _ _))

end Wave3.Dust
