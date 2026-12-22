module

public import MassGap.WeakCoupling.GaugeAverage
public import MassGap.WeakCoupling.BoxCriterion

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

section Energy

variable {S : Config4 L T → ℝ} {S1 : Direction L T → Config4 L T → ℝ}

lemma dirichlet_young (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) {κ : ℝ} (hκ : 0 < κ)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) (m : ℝ) {D1 : Direction L T → Config4 L T → ℝ}
    {D2 : Direction L T → Direction L T → Config4 L T → ℝ}
    (d2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) :
    2 * ∫ U, (F U - m) * (∑ i, (-D2 i i U + S1 i U * D1 i U)) * Real.exp (-S U) ∂configHaar4 L T ≤
      (1 / κ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T +
        κ * ∫ U, (∑ i, D1 i U ^ 2) * Real.exp (-S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-S U) :=
    Real.continuous_exp.comp (h1 (default, 0)).1.neg
  have dG : ∀ e a, HasLinkLeftDeriv e a (fun U => F U - m) (XF e a) := fun e a =>
    ⟨(hF e a).1.sub continuous_const, (hF e a).2.1, fun U t => ((hF e a).2.2 U t).sub_const m⟩
  have form := dirichlet_form (S := S) (XS := fun e a => S1 (e, a)) (fun e a => h1 (e, a)) dG
    (Xu := fun e a => D1 (e, a)) (DXu := fun e a => D2 (e, a) (e, a)) fun e a => d2 (e, a) (e, a)
  have flat : ∀ U, ∑ i, (-D2 i i U + S1 i U * D1 i U) =
      ∑ e, ∑ a, (-D2 (e, a) (e, a) U + S1 (e, a) U * D1 (e, a) U) := fun U =>
    Fintype.sum_prod_type (f := fun i : Direction L T => -D2 i i U + S1 i U * D1 i U)
  simp_rw [flat]
  rw [form]
  have flat1 : ∀ U, ∑ i, D1 i U ^ 2 = ∑ e, ∑ a, D1 (e, a) U ^ 2 := fun U =>
    Fintype.sum_prod_type (f := fun i : Direction L T => D1 i U ^ 2)
  simp_rw [flat1]
  have c1 : Continuous fun U => ∑ e, ∑ a, XF e a U ^ 2 := continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun a _ => (hF e a).2.1.pow 2
  have c2 : Continuous fun U => ∑ e, ∑ a, D1 (e, a) U ^ 2 := continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun a _ => (d2 (e, a) (e, a)).1.pow 2
  have c3 : Continuous fun U => ∑ e, ∑ a, XF e a U * D1 (e, a) U := continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun a _ => (hF e a).2.1.mul (d2 (e, a) (e, a)).1
  have i1 : Integrable (fun U => 1 / κ * ((∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U)))
      (configHaar4 L T) := integrable_of_continuous (continuous_const.mul (c1.mul cw))
  have i2 : Integrable (fun U => κ * ((∑ e, ∑ a, D1 (e, a) U ^ 2) * Real.exp (-S U)))
      (configHaar4 L T) := integrable_of_continuous (continuous_const.mul (c2.mul cw))
  have i3 : Integrable (fun U => 2 * ((∑ e, ∑ a, XF e a U * D1 (e, a) U) * Real.exp (-S U)))
      (configHaar4 L T) := integrable_of_continuous (continuous_const.mul (c3.mul cw))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono i3 (i1.add i2) fun U => ?_
  have h0 : 2 * ∑ e, ∑ a, XF e a U * D1 (e, a) U ≤
      1 / κ * ∑ e, ∑ a, XF e a U ^ 2 + κ * ∑ e, ∑ a, D1 (e, a) U ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have e4 : 1 / κ * XF e a U ^ 2 + κ * D1 (e, a) U ^ 2 - 2 * (XF e a U * D1 (e, a) U) =
        (XF e a U - κ * D1 (e, a) U) ^ 2 / κ := by field_simp; ring
    have e5 : 0 ≤ (XF e a U - κ * D1 (e, a) U) ^ 2 / κ := by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-S U)).le
  dsimp only [Pi.add_apply]
  linarith

theorem gap_of_invariant_energy {C : Finset (Site4 L T)} (hS : Smooth 3 S)
    (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 S (S1 i)) (inv : InvariantOff C S) {κ : ℝ} (hκ : 0 < κ)
    (energy : ∀ (u : Config4 L T → ℝ) (D1 : Direction L T → Config4 L T → ℝ)
      (D2 : Direction L T → Direction L T → Config4 L T → ℝ), Smooth 3 u → InvariantOff C u →
      (∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i)) → (∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) →
      κ * ∫ U, (∑ i, D1 i U ^ 2) * Real.exp (-S U) ∂configHaar4 L T ≤
        ∫ U, (∑ i, (-D2 i i U + S1 i U * D1 i U)) ^ 2 * Real.exp (-S U) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) (invF : InvariantOff C F) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-S V) ∂configHaar4 L T) ^ 2 * Real.exp (-S U) ∂configHaar4 L T ≤
      (1 / κ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T := by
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
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-S U) ∂configHaar4 L T :=
    ⟨_, rfl⟩
  have invw : InvariantOff C fun U => Real.exp (-S U) := fun g hg U => by
    dsimp only; rw [inv g hg U]
  have invG : InvariantOff C fun U => (F U - m) * Real.exp (-S U) := fun g hg U => by
    dsimp only; rw [inv g hg U, invF g hg U]
  have bound : ∀ y ∈ poissonImages S S1, 2 * inner ℝ (embed G) y ≤ 1 / κ * A + ‖y‖ ^ 2 := by
    rintro y ⟨u, u1, u2, k, su, d1, d2, hk, rfl⟩
    obtain ⟨D1, D2, D3, e1, e2, -⟩ := smooth_data su
    obtain rfl : u1 = D1 := funext fun i => link_unique (d1 i) (e1 i)
    have same : ∀ i, u2 i = D2 i i := fun i => link_unique (d2 i) (e2 i i)
    obtain ⟨φ, hφ⟩ : ∃ φ : Config4 L T → ℝ, ∀ U, φ U = ∑ i, (-D2 i i U + S1 i U * u1 i U) :=
      ⟨_, fun _ => rfl⟩
    have cφ : Continuous φ := by
      rw [funext hφ]
      exact continuous_finsetSum _ fun i _ => (e2 i i).2.1.neg.add ((h1 i).2.1.mul (d1 i).2.1)
    have sv : Smooth 3 (gaugeMean C (fun _ => 1) u) := smooth_gaugeMean continuous_const su
    obtain ⟨E1, E2, E3, f1, f2, -⟩ := smooth_data sv
    have gen : ∀ U, ∑ i, (-E2 i i U + S1 i U * E1 i U) = gaugeMean C (fun _ => 1) φ U := fun U => by
      rw [generator_gaugeMean h1 inv d1 e2 f1 f2 U, ← funext hφ]
    have low := energy _ E1 E2 sv (gaugeMean_invariant u) f1 f2
    have young := dirichlet_young h1 hκ hF m f2
    simp_rw [gen] at low young
    have norm : ‖embed k‖ ^ 2 = ∫ U, φ U ^ 2 * Real.exp (-S U) ∂configHaar4 L T := by
      rw [← real_inner_self_eq_norm_sq, embed_inner]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [hk, hφ, ← half]
      simp_rw [same]
      ring
    have pairing : inner ℝ (embed G) (embed k) =
        ∫ U, (F U - m) * gaugeMean C (fun _ => 1) φ U * Real.exp (-S U) ∂configHaar4 L T := by
      have cp : Continuous fun U => (F U - m) * Real.exp (-S U) * φ U :=
        ((cF.sub continuous_const).mul cw).mul cφ
      rw [embed_inner]
      calc _ = ∫ U, (F U - m) * Real.exp (-S U) * φ U ∂configHaar4 L T :=
            integral_congr_ae (Eventually.of_forall fun U => by
              dsimp only
              rw [hG, hk, hφ, ← half]
              simp_rw [same]
              ring)
        _ = _ := (integral_gaugeMean C cp).symm
        _ = _ := integral_congr_ae (Eventually.of_forall fun U => by
              rw [gaugeMean_pull invG φ U]
              ring)
    have shrink : ∫ U, gaugeMean C (fun _ => 1) φ U ^ 2 * Real.exp (-S U) ∂configHaar4 L T ≤
        ∫ U, φ U ^ 2 * Real.exp (-S U) ∂configHaar4 L T := by
      have cq : Continuous fun U => Real.exp (-S U) * φ U ^ 2 := cw.mul (cφ.pow 2)
      have cm : Continuous (gaugeMean C (fun _ => 1) φ) := continuous_gaugeMean continuous_const cφ
      calc _ ≤ ∫ U, gaugeMean C (fun _ => 1) (fun V => Real.exp (-S V) * φ V ^ 2) U
            ∂configHaar4 L T := by
            refine integral_mono (integrable_of_continuous ((cm.pow 2).mul cw))
              (integrable_of_continuous (continuous_gaugeMean continuous_const cq)) fun U => ?_
            dsimp only
            rw [gaugeMean_pull invw (fun V => φ V ^ 2) U, mul_comm]
            exact mul_le_mul_of_nonneg_left (gaugeMean_sq_le cφ U) (Real.exp_pos _).le
        _ = _ := integral_gaugeMean C cq
        _ = _ := integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
    rw [pairing, norm]
    rw [← hA] at young
    linarith
  have closed : IsClosed {y : SquareIntegrable L T | 2 * inner ℝ (embed G) y ≤ 1 / κ * A + ‖y‖ ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_const.inner continuous_id))
      (continuous_const.add (continuous_norm.pow 2))
  have last := closure_minimal (fun y hy => bound y hy) closed (poisson_density hS h1 mean)
  have last' : 2 * inner ℝ (embed G) (embed G) ≤ 1 / κ * A + ‖embed G‖ ^ 2 := last
  rw [real_inner_self_eq_norm_sq] at last'
  have value : ‖embed G‖ ^ 2 = ∫ U, (F U - m) ^ 2 * Real.exp (-S U) ∂configHaar4 L T := by
    rw [← real_inner_self_eq_norm_sq, embed_inner]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [hG, ← half]
    ring
  rw [← value, ← hA]
  linarith

end Energy

theorem gap_of_invariant_potential (A : SmoothAction L T) {C : Finset (Site4 L T)}
    (inv : InvariantOff C A.S) {κ : ℝ} (hκ : 0 < κ)
    (energy : ∀ (G : Config4 L T → ℝ) (P : Potential A G 0), InvariantOff C P.u →
      κ * ∫ U, (∑ e, ∑ a, P.D1 (e, a) U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
        ∫ U, (∑ e, ∑ a, (-P.D2 (e, a) (e, a) U + A.D1 (e, a) U * P.D1 (e, a) U)) ^ 2 *
          Real.exp (-A.S U) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) (invF : InvariantOff C F) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / κ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  refine gap_of_invariant_energy (smooth_lower (action_smooth A)) A.h1 inv hκ
    (fun u D1 D2 hu iu h1 h2 => ?_) hF invF
  obtain ⟨E1, E2, E3, e1, e2, e3, b1, b2⟩ := smooth_data hu
  obtain rfl : D1 = E1 := funext fun i => link_unique (h1 i) (e1 i)
  obtain rfl : D2 = E2 := funext fun i => funext fun j => link_unique (h2 i j) (e2 i j)
  have h := energy _ ⟨u, D1, D2, E3, h1, h2, e3, b1, fun i j k U => b2 k i j U,
    fun U => (sub_zero _).symm⟩ iu
  have f1 : ∀ U, ∑ i, D1 i U ^ 2 = ∑ e, ∑ a, D1 (e, a) U ^ 2 := fun U =>
    Fintype.sum_prod_type (f := fun i : Direction L T => D1 i U ^ 2)
  have f2 : ∀ U, ∑ i, (-D2 i i U + A.D1 i U * D1 i U) =
      ∑ e, ∑ a, (-D2 (e, a) (e, a) U + A.D1 (e, a) U * D1 (e, a) U) := fun U =>
    Fintype.sum_prod_type (f := fun i : Direction L T => -D2 i i U + A.D1 i U * D1 i U)
  simp_rw [f1, f2]
  exact h

theorem box_energy (A : SmoothAction L T) {ι : Type*} [Fintype ι] {κ δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (w : ι → Direction L T → ℝ) (hw : ∀ a j, 0 ≤ w a j) (cover : ∀ j, ∑ a, w a j = 1)
    (near : ι → Finset (Direction L T)) (H : ι → Direction L T → Direction L T → Config4 L T → ℝ)
    (cH : ∀ a j k, Continuous (H a j k)) {G : Config4 L T → ℝ} (P : Potential A G 0)
    (share : ∀ U : Config4 L T, ∑ a, ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U ≤
      ∑ j, ∑ k, A.bend U j k * P.D1 j U * P.D1 k U)
    (box : ∀ a, κ * ∫ U, (∑ j, w a j * P.D1 j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
        ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U) ∂configHaar4 L T) :
    (2 * (1 - δ) + κ) * ∫ U, (∑ e, ∑ a, P.D1 (e, a) U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, (-P.D2 (e, a) (e, a) U + A.D1 (e, a) U * P.D1 (e, a) U)) ^ 2 *
        Real.exp (-A.S U) ∂configHaar4 L T := by
  rw [second_order_identity A P]
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cv : ∀ i, Continuous (P.D1 i) := fun i => (P.h1 i).2.1
  have cD : ∀ i j, Continuous (P.D2 i j) := fun i j => (P.h2 i j).2.1
  have flat : ∀ U, ∑ e, ∑ a, P.D1 (e, a) U ^ 2 = ∑ i, P.D1 i U ^ 2 := fun U =>
    (Fintype.sum_prod_type (f := fun i : Direction L T => P.D1 i U ^ 2)).symm
  simp_rw [flat]
  have c1 : Continuous fun U => ∑ i, P.D1 i U ^ 2 := continuous_finsetSum _ fun i _ => (cv i).pow 2
  have cl : ∀ a, Continuous fun U => ∑ j, w a j * P.D1 j U ^ 2 := fun a =>
    continuous_finsetSum _ fun j _ => continuous_const.mul ((cv j).pow 2)
  have cr : ∀ a, Continuous fun U => δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
      ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U := fun a =>
    (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_finsetSum _ fun i _ => (cD i j).pow 2))).add
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        ((cH a j k).mul (cv j)).mul (cv k))
  have cb : Continuous fun U => ∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((((A.h2 j i).2.1.add (A.h2 i j).2.1).div_const 2).mul (cv i)).mul (cv j)
  have cd : Continuous fun U => ∑ i, ∑ j, P.D2 i j U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (cD i j).pow 2
  have total := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset ι)) => box a
  rw [← Finset.mul_sum, ← integral_sum_continuous (fun a U => (∑ j, w a j * P.D1 j U ^ 2) *
      Real.exp (-A.S U)) fun a => (cl a).mul cw,
    ← integral_sum_continuous (fun a U => (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
      ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U)) fun a => (cr a).mul cw] at total
  have left : ∀ U, ∑ a, (∑ j, w a j * P.D1 j U ^ 2) * Real.exp (-A.S U) =
      (∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U) := fun U => by
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, cover j, one_mul]
  simp_rw [left] at total
  have point : ∀ U, 2 * (1 - δ) * ((∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U)) +
      ∑ a, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
        ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U) ≤
      (∑ i, ∑ j, A.bend U i j * P.D1 i U * P.D1 j U + ∑ i, ∑ j, P.D2 i j U ^ 2) *
        Real.exp (-A.S U) := by
    intro U
    have s1 := share U
    have s2 := symmetric_square (fun i j => P.D2 i j U) (fun i => P.D1 i U) fun i j => by
      rw [P.comm i j U]
      unfold twist
      by_cases e : i.1 = j.1
      · simp [e]
      · simp [e]
    have s3 : 0 ≤ ∑ i, ∑ j, ((P.D2 j i U + P.D2 i j U) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have s4 : ∑ a, ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 ≤ ∑ i, ∑ j, P.D2 i j U ^ 2 := by
      calc _ ≤ ∑ a, ∑ j, w a j * ∑ i, P.D2 i j U ^ 2 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (hw a j)
        _ = ∑ j, ∑ i, P.D2 i j U ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, cover j, one_mul]
        _ = _ := Finset.sum_comm
    have s5 : 2 * (1 - δ) * ∑ i, P.D1 i U ^ 2 ≤ (1 - δ) * ∑ i, ∑ j, P.D2 i j U ^ 2 := by
      nlinarith
    have s6 := mul_le_mul_of_nonneg_left s4 h0
    rw [← Finset.sum_mul, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have i1 : Integrable (fun U => 2 * (1 - δ) * ((∑ i, P.D1 i U ^ 2) * Real.exp (-A.S U)))
      (configHaar4 L T) := integrable_of_continuous (continuous_const.mul (c1.mul cw))
  have i2 : Integrable (fun U => ∑ a, (δ * ∑ j, w a j * ∑ i ∈ near a, P.D2 i j U ^ 2 +
      ∑ j, ∑ k, H a j k U * P.D1 j U * P.D1 k U) * Real.exp (-A.S U)) (configHaar4 L T) :=
    integrable_of_continuous (continuous_finsetSum _ fun a _ => (cr a).mul cw)
  have final := integral_mono (i1.add i2) (integrable_of_continuous ((cb.add cd).mul cw)) point
  refine le_trans ?_ final
  refine le_trans ?_ (integral_add i1 i2).ge
  rw [integral_const_mul, add_mul]
  linarith

theorem invariant_box_gap (A : SmoothAction L T) (C : Finset (Site4 L T)) (inv : InvariantOff C A.S)
    {ι : Type*} [Fintype ι] {κ δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hκ : 0 < 2 * (1 - δ) + κ)
    (w : ι → Direction L T → ℝ) (hw : ∀ a j, 0 ≤ w a j) (cover : ∀ j, ∑ a, w a j = 1)
    (near : ι → Finset (Direction L T)) (H : ι → Direction L T → Direction L T → Config4 L T → ℝ)
    (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤
        ∑ j, ∑ k, A.bend U j k * v j * v k + s * ∑ x ∈ Cᶜ, ∑ c, turn U v x c ^ 2)
    (box : ∀ (a : ι) (f : Direction L T → Config4 L T → ℝ)
      (Df : Direction L T → Direction L T → Config4 L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ U, (∑ j, w a j * f j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
        ∫ U, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j U ^ 2 + ∑ j, ∑ k, H a j k U * f j U * f k U) *
          Real.exp (-A.S U) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) (invF : InvariantOff C F) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / (2 * (1 - δ) + κ)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U)
        ∂configHaar4 L T := by
  refine gap_of_invariant_potential A inv hκ (fun G P iP => ?_) hF invF
  refine box_energy A h0 h1 w hw cover near H cH P (fun U => ?_) fun a => box a P.D1 P.D2 P.h2
  have h := share U fun i => P.D1 i U
  have z : ∑ x ∈ Cᶜ, ∑ c, turn U (fun i => P.D1 i U) x c ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun c _ => by
      rw [turn_gradient P.h1 iP U (Finset.mem_compl.mp hx) c, sq, mul_zero]
  rwa [z, mul_zero, add_zero] at h

lemma box_of_frozen (A : SmoothAction L T) {κ δ : ℝ} (w : Direction L T → ℝ)
    (free : Finset (Link4 L T)) (near : Finset (Direction L T))
    (H : Direction L T → Direction L T → Config4 L T → ℝ) (cH : ∀ j k, Continuous (H j k))
    {f : Direction L T → Config4 L T → ℝ} {Df : Direction L T → Direction L T → Config4 L T → ℝ}
    (hf : ∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j))
    (box : ∀ U : Config4 L T,
      κ * ∫ W, (∑ j, w j * f j (mix free U W) ^ 2) * Real.exp (-A.S (mix free U W))
          ∂configHaar4 L T ≤
        ∫ W, (δ * ∑ j, w j * ∑ i ∈ near, Df i j (mix free U W) ^ 2 +
          ∑ j, ∑ k, H j k (mix free U W) * f j (mix free U W) * f k (mix free U W)) *
            Real.exp (-A.S (mix free U W)) ∂configHaar4 L T) :
    κ * ∫ U, (∑ j, w j * f j U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (δ * ∑ j, w j * ∑ i ∈ near, Df i j U ^ 2 + ∑ j, ∑ k, H j k U * f j U * f k U) *
        Real.exp (-A.S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cf : ∀ j, Continuous (f j) := fun j => (hf (default, 0) j).1
  have cD : ∀ i j, Continuous (Df i j) := fun i j => (hf i j).2.1
  have cl : Continuous fun U => (∑ j, w j * f j U ^ 2) * Real.exp (-A.S U) :=
    (continuous_finsetSum _ fun j _ => continuous_const.mul ((cf j).pow 2)).mul cw
  have cr : Continuous fun U => (δ * ∑ j, w j * ∑ i ∈ near, Df i j U ^ 2 +
      ∑ j, ∑ k, H j k U * f j U * f k U) * Real.exp (-A.S U) :=
    ((continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_finsetSum _ fun i _ => (cD i j).pow 2))).add
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        ((cH j k).mul (cf j)).mul (cf k))).mul cw
  rw [← integral_mix free cl, ← integral_mix free cr, ← integral_const_mul]
  exact integral_mono ((integrable_mix free cl).integral_prod_left.const_mul κ)
    (integrable_mix free cr).integral_prod_left box

theorem frozen_invariant_box_gap (A : SmoothAction L T) (C : Finset (Site4 L T))
    (inv : InvariantOff C A.S) {ι : Type*} [Fintype ι] {κ δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hκ : 0 < 2 * (1 - δ) + κ) (w : ι → Direction L T → ℝ) (hw : ∀ a j, 0 ≤ w a j)
    (cover : ∀ j, ∑ a, w a j = 1) (free : ι → Finset (Link4 L T))
    (near : ι → Finset (Direction L T)) (H : ι → Direction L T → Direction L T → Config4 L T → ℝ)
    (cH : ∀ a j k, Continuous (H a j k))
    (share : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      ∑ a, ∑ j, ∑ k, H a j k U * v j * v k ≤
        ∑ j, ∑ k, A.bend U j k * v j * v k + s * ∑ x ∈ Cᶜ, ∑ c, turn U v x c ^ 2)
    (box : ∀ (a : ι) (U : Config4 L T) (f : Direction L T → Config4 L T → ℝ)
      (Df : Direction L T → Direction L T → Config4 L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      κ * ∫ W, (∑ j, w a j * f j (mix (free a) U W) ^ 2) * Real.exp (-A.S (mix (free a) U W))
          ∂configHaar4 L T ≤
        ∫ W, (δ * ∑ j, w a j * ∑ i ∈ near a, Df i j (mix (free a) U W) ^ 2 +
          ∑ j, ∑ k, H a j k (mix (free a) U W) * f j (mix (free a) U W) * f k (mix (free a) U W)) *
            Real.exp (-A.S (mix (free a) U W)) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) (invF : InvariantOff C F) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / (2 * (1 - δ) + κ)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U)
        ∂configHaar4 L T :=
  invariant_box_gap A C inv h0 h1 hκ w hw cover near H cH share (fun a f Df hf =>
    box_of_frozen A (w a) (free a) (near a) (H a) (cH a) hf fun U => box a U f Df hf) hF invF

end YMMassGap.WeakCoupling
