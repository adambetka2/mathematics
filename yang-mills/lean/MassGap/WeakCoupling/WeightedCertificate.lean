module

public import MassGap.WeakCoupling.ActionAlgebra
public import MassGap.WeakCoupling.BoxCriterion
public import MassGap.WeakCoupling.LocalCertificate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

theorem weighted_gap_of_smooth_energy {S : Config4 L T → ℝ} {S1 : Direction L T → Config4 L T → ℝ}
    (hS : Smooth 3 S) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i))
    {ρ : Direction L T → ℝ} (hρ : ∀ i, 0 < ρ i)
    (energy : ∀ (u : Config4 L T → ℝ) (D1 : Direction L T → Config4 L T → ℝ)
      (D2 : Direction L T → Direction L T → Config4 L T → ℝ), Smooth 3 u →
      (∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i)) → (∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) →
      ∫ U, (∑ i, ρ i * D1 i U ^ 2) * Real.exp (-S U) ∂configHaar4 L T ≤
        ∫ U, (∑ i, (-D2 i i U + S1 i U * D1 i U)) ^ 2 * Real.exp (-S U) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-S V) ∂configHaar4 L T) ^ 2 * Real.exp (-S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, 1 / ρ (e, a) * XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T := by
  have cS : Continuous S := (h1 (default, 0)).1
  have cF : Continuous F := (hF default 0).1
  have cw : Continuous fun U => Real.exp (-S U) := Real.continuous_exp.comp cS.neg
  have half : ∀ U, Real.exp (-(1 / 2 * S U)) * Real.exp (-(1 / 2 * S U)) = Real.exp (-S U) := fun U => by
    rw [← Real.exp_add]; congr 1; ring
  obtain ⟨m, hm⟩ : ∃ m, m = (∫ V, F V * Real.exp (-S V) ∂configHaar4 L T) /
    ∫ V, Real.exp (-S V) ∂configHaar4 L T := ⟨_, rfl⟩
  rw [← hm]
  have mass : 0 < ∫ V, Real.exp (-S V) ∂configHaar4 L T :=
    integral_exp_pos (integrable_of_continuous cw)
  obtain ⟨G, hG⟩ : ∃ G : C(Config4 L T, ℝ), ∀ U, G U = (F U - m) * Real.exp (-(1 / 2 * S U)) :=
    ⟨⟨_, (cF.sub continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul cS).neg)⟩,
      fun _ => rfl⟩
  have mean : ∫ U, G U * Real.exp (-(1 / 2 * S U)) ∂configHaar4 L T = 0 := by
    have e : ∀ U, G U * Real.exp (-(1 / 2 * S U)) = F U * Real.exp (-S U) - m * Real.exp (-S U) :=
      fun U => by rw [hG, mul_assoc, half]; ring
    have i1 : Integrable (fun U => F U * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (cF.mul cw)
    have i2 : Integrable (fun U => m * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (continuous_const.mul cw)
    simp_rw [e]
    rw [integral_sub i1 i2, integral_const_mul, hm, div_mul_cancel₀ _ mass.ne', sub_self]
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ U, (∑ e, ∑ a, 1 / ρ (e, a) * XF e a U ^ 2) * Real.exp (-S U)
    ∂configHaar4 L T := ⟨_, rfl⟩
  have bound : ∀ y ∈ poissonImages S S1, 2 * inner ℝ (embed G) y ≤ A + ‖y‖ ^ 2 := by
    rintro y ⟨u, u1, u2, g, su, d1, d2, hg, rfl⟩
    obtain ⟨D1, D2, D3, e1, e2, -⟩ := smooth_data su
    obtain rfl : u1 = D1 := funext fun i => link_unique (d1 i) (e1 i)
    have same : ∀ i, u2 i = D2 i i := fun i => link_unique (d2 i) (e2 i i)
    have low := energy u u1 D2 su d1 e2
    have norm : ‖embed g‖ ^ 2 = ∫ U, (∑ i, (-D2 i i U + S1 i U * u1 i U)) ^ 2 * Real.exp (-S U)
        ∂configHaar4 L T := by
      rw [← real_inner_self_eq_norm_sq, embed_inner]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [hg, ← half]
      simp_rw [same]
      ring
    have dG : ∀ e a, HasLinkLeftDeriv e a (fun U => F U - m) (XF e a) := fun e a =>
      ⟨(hF e a).1.sub continuous_const, (hF e a).2.1, fun U t => ((hF e a).2.2 U t).sub_const m⟩
    have pairing : inner ℝ (embed G) (embed g) =
        ∫ U, (∑ i : Direction L T, XF i.1 i.2 U * u1 i U) * Real.exp (-S U) ∂configHaar4 L T := by
      have form := dirichlet_form (S := S) (XS := fun e a => S1 (e, a)) (fun e a => h1 (e, a)) dG
        (Xu := fun e a => u1 (e, a)) (DXu := fun e a => D2 (e, a) (e, a)) fun e a => e2 (e, a) (e, a)
      rw [embed_inner]
      have e3 : ∀ U, G U * g U = (F U - m) * (∑ e, ∑ a, (-D2 (e, a) (e, a) U +
          S1 (e, a) U * u1 (e, a) U)) * Real.exp (-S U) := fun U => by
        rw [hG, hg, ← half, ← Fintype.sum_prod_type (f := fun i : Direction L T =>
          -D2 i i U + S1 i U * u1 i U)]
        simp_rw [same]
        ring
      simp_rw [e3]
      rw [form]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [← Fintype.sum_prod_type (f := fun i : Direction L T => XF i.1 i.2 U * u1 i U)]
    have c1 : Continuous fun U => ∑ i : Direction L T, 1 / ρ i * XF i.1 i.2 U ^ 2 :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((hF i.1 i.2).2.1.pow 2)
    have c2 : Continuous fun U => ∑ i, ρ i * u1 i U ^ 2 :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((d1 i).2.1.pow 2)
    have c3 : Continuous fun U => ∑ i : Direction L T, XF i.1 i.2 U * u1 i U :=
      continuous_finsetSum _ fun i _ => (hF i.1 i.2).2.1.mul (d1 i).2.1
    have i1 : Integrable (fun U => (∑ i : Direction L T, 1 / ρ i * XF i.1 i.2 U ^ 2) *
        Real.exp (-S U)) (configHaar4 L T) := integrable_of_continuous (c1.mul cw)
    have i2 : Integrable (fun U => (∑ i, ρ i * u1 i U ^ 2) * Real.exp (-S U)) (configHaar4 L T) :=
      integrable_of_continuous (c2.mul cw)
    have i3 : Integrable (fun U => 2 * ((∑ i : Direction L T, XF i.1 i.2 U * u1 i U) *
        Real.exp (-S U))) (configHaar4 L T) :=
      integrable_of_continuous (continuous_const.mul (c3.mul cw))
    have i4 : Integrable (fun U => (∑ i : Direction L T, 1 / ρ i * XF i.1 i.2 U ^ 2) *
        Real.exp (-S U) + (∑ i, ρ i * u1 i U ^ 2) * Real.exp (-S U)) (configHaar4 L T) := i1.add i2
    have young := integral_mono i3 i4 fun U => by
      have h0 : 2 * (∑ i : Direction L T, XF i.1 i.2 U * u1 i U) ≤
          (∑ i : Direction L T, 1 / ρ i * XF i.1 i.2 U ^ 2) + ∑ i, ρ i * u1 i U ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have pos := hρ i
        have e4 : 1 / ρ i * XF i.1 i.2 U ^ 2 + ρ i * u1 i U ^ 2 - 2 * (XF i.1 i.2 U * u1 i U) =
            (XF i.1 i.2 U - ρ i * u1 i U) ^ 2 / ρ i := by field_simp; ring
        have e5 : 0 ≤ (XF i.1 i.2 U - ρ i * u1 i U) ^ 2 / ρ i := by positivity
        linarith
      have h3 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-S U)).le
      dsimp only
      linarith
    rw [integral_add i1 i2, integral_const_mul] at young
    have flat : ∫ U, (∑ i : Direction L T, 1 / ρ i * XF i.1 i.2 U ^ 2) * Real.exp (-S U)
        ∂configHaar4 L T = A := by
      rw [hA]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [Fintype.sum_prod_type (f := fun i : Direction L T => 1 / ρ i * XF i.1 i.2 U ^ 2)]
    rw [flat] at young
    rw [pairing, norm]
    linarith
  have closed : IsClosed {y : SquareIntegrable L T | 2 * inner ℝ (embed G) y ≤ A + ‖y‖ ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_const.inner continuous_id))
      (continuous_const.add (continuous_norm.pow 2))
  have last := closure_minimal (fun y hy => bound y hy) closed (poisson_density hS h1 mean)
  have last' : 2 * inner ℝ (embed G) (embed G) ≤ A + ‖embed G‖ ^ 2 := last
  rw [real_inner_self_eq_norm_sq] at last'
  have value : ‖embed G‖ ^ 2 = ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T := by
    rw [← real_inner_self_eq_norm_sq, embed_inner]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [hG, ← half]
    ring
  rw [← value, ← hA]
  linarith

theorem weighted_energy (A : SmoothAction L T) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    {ρ : Direction L T → ℝ} {Y DY : Direction L T → Direction L T → Config4 L T → ℝ}
    (hY : ∀ j i, HasLinkLeftDeriv i.1 i.2 (Y j i) (DY j i))
    (check : ∀ U v, ∑ j, ρ j * v j ^ 2 ≤
      A.stiffness U v + ∑ j, (2 * (1 - δ) + δ * escape A (Y j) (DY j) U) * v j ^ 2)
    {F : Config4 L T → ℝ} {m : ℝ} (P : Potential A F m) :
    ∫ U, (∑ j, ρ j * P.D1 j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, (-P.D2 (e, a) (e, a) U + A.D1 (e, a) U * P.D1 (e, a) U)) ^ 2 *
        Real.exp (-A.S U) ∂configHaar4 L T := by
  rw [second_order_identity A P]
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cv : ∀ i, Continuous (P.D1 i) := fun i => (P.h1 i).2.1
  have cD : ∀ i j, Continuous (P.D2 i j) := fun i j => (P.h2 i j).2.1
  have cE : ∀ j, Continuous fun U => escape A (Y j) (DY j) U := fun j => by
    unfold escape
    exact continuous_finsetSum _ fun i _ =>
      ((hY j i).2.1.sub ((A.h1 i).2.1.mul (hY j i).1)).sub ((hY j i).1.pow 2)
  have cb : Continuous fun U => ∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((A.continuous_bend i j).mul (cv i)).mul (cv j)
  have cd : Continuous fun U => ∑ i, ∑ j, P.D2 i j U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (cD i j).pow 2
  have ce : Continuous fun U => ∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2 :=
    continuous_finsetSum _ fun j _ => (cE j).mul ((cv j).pow 2)
  have cr : Continuous fun U => ∑ j, ρ j * P.D1 j U ^ 2 :=
    continuous_finsetSum _ fun j _ => continuous_const.mul ((cv j).pow 2)
  have escaped : ∫ U, (∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2) * Real.exp (-A.S U)
      ∂configHaar4 L T ≤ ∫ U, (∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
    have e1 : ∀ U, (∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2) * Real.exp (-A.S U) =
        ∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2 * Real.exp (-A.S U) := fun U =>
      Finset.sum_mul _ _ _
    have e2 : ∀ U, (∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U) =
        ∑ j, (∑ i, P.D2 i j U ^ 2) * Real.exp (-A.S U) := fun U => by
      rw [Finset.sum_comm, Finset.sum_mul]
    simp_rw [e1, e2]
    rw [integral_sum_continuous (fun (j : Direction L T) U =>
        escape A (Y j) (DY j) U * P.D1 j U ^ 2 * Real.exp (-A.S U)) fun j =>
          ((cE j).mul ((cv j).pow 2)).mul cw,
      integral_sum_continuous (fun (j : Direction L T) U =>
        (∑ i, P.D2 i j U ^ 2) * Real.exp (-A.S U)) fun j =>
          (continuous_finsetSum _ fun i _ => (cD i j).pow 2).mul cw]
    exact Finset.sum_le_sum fun j _ => escape_le_energy A (hY j) fun i => P.h2 i j
  have point : ∀ U, (∑ j, ρ j * P.D1 j U ^ 2) * Real.exp (-A.S U) ≤
      ((∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U + ∑ i, ∑ j, P.D2 i j U ^ 2) *
        Real.exp (-A.S U) - δ * ((∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U))) +
      δ * ((∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2) * Real.exp (-A.S U)) := by
    intro U
    have s1 := check U fun i => P.D1 i U
    have s2 := symmetric_square (fun i j => P.D2 i j U) (fun i => P.D1 i U) fun i j => by
      have h := P.comm i j U
      rw [h]
      unfold twist
      by_cases e : i.1 = j.1
      · simp [e]
      · simp [e]
    have s3 : 0 ≤ ∑ i, ∑ j, ((P.D2 j i U + P.D2 i j U) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have s4 : 2 * (1 - δ) * ∑ i, P.D1 i U ^ 2 ≤ (1 - δ) * ∑ i, ∑ j, P.D2 i j U ^ 2 := by
      nlinarith
    have s5 : ∑ j, (2 * (1 - δ) + δ * escape A (Y j) (DY j) U) * P.D1 j U ^ 2 =
        2 * (1 - δ) * ∑ i, P.D1 i U ^ 2 + δ * ∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold SmoothAction.stiffness at s1
    have s6 : ∑ j, ρ j * P.D1 j U ^ 2 ≤
        (∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U + ∑ i, ∑ j, P.D2 i j U ^ 2) -
          δ * (∑ i, ∑ j, P.D2 i j U ^ 2) +
            δ * ∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2 := by linarith
    have s7 := mul_le_mul_of_nonneg_right s6 (Real.exp_pos (-A.S U)).le
    linarith
  have i1 : Integrable (fun U => (∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U +
      ∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U)) (configHaar4 L T) :=
    integrable_of_continuous ((cb.add cd).mul cw)
  have i2 : Integrable (fun U => δ * ((∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U)))
      (configHaar4 L T) := integrable_of_continuous (continuous_const.mul (cd.mul cw))
  have i3 : Integrable (fun U => δ * ((∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2) *
      Real.exp (-A.S U))) (configHaar4 L T) :=
    integrable_of_continuous (continuous_const.mul (ce.mul cw))
  have i4 : Integrable (fun U => (∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U +
      ∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U) -
        δ * ((∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U))) (configHaar4 L T) := i1.sub i2
  have total := integral_mono (integrable_of_continuous (cr.mul cw)) (i4.add i3) point
  have split : ∫ U, (((∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U + ∑ i, ∑ j, P.D2 i j U ^ 2) *
        Real.exp (-A.S U) - δ * ((∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U))) +
      δ * ((∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2) * Real.exp (-A.S U))) ∂configHaar4 L T =
      ∫ U, (∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U + ∑ i, ∑ j, P.D2 i j U ^ 2) *
        Real.exp (-A.S U) ∂configHaar4 L T -
      δ * ∫ U, (∑ i, ∑ j, P.D2 i j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T +
      δ * ∫ U, (∑ j, escape A (Y j) (DY j) U * P.D1 j U ^ 2) * Real.exp (-A.S U)
        ∂configHaar4 L T := by
    rw [integral_add i4 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul]
  have gain := mul_le_mul_of_nonneg_left escaped h0
  refine total.trans (split.le.trans ?_)
  linarith

theorem weighted_certificate_gap (A : SmoothAction L T) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    {ρ : Direction L T → ℝ} (hρ : ∀ j, 0 < ρ j)
    {Y DY : Direction L T → Direction L T → Config4 L T → ℝ}
    (hY : ∀ j i, HasLinkLeftDeriv i.1 i.2 (Y j i) (DY j i))
    (check : ∀ U v, ∑ j, ρ j * v j ^ 2 ≤
      A.stiffness U v + ∑ j, (2 * (1 - δ) + δ * escape A (Y j) (DY j) U) * v j ^ 2)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, 1 / ρ (e, a) * XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  refine weighted_gap_of_smooth_energy (smooth_lower (action_smooth A)) A.h1 hρ
    (fun u D1 D2 hu h1' h2 => ?_) hF
  obtain ⟨P, p1, p2⟩ := potential_of_smooth A hu h1' h2
  have h := weighted_energy A h0 h1 hY check P
  rw [p1, p2] at h
  have e2 : ∀ U, ∑ i, (-D2 i i U + A.D1 i U * D1 i U) =
      ∑ e, ∑ a, (-D2 (e, a) (e, a) U + A.D1 (e, a) U * D1 (e, a) U) := fun U =>
    Fintype.sum_prod_type (f := fun i : Direction L T => -D2 i i U + A.D1 i U * D1 i U)
  simp_rw [e2]
  exact h

end YMMassGap.WeakCoupling
