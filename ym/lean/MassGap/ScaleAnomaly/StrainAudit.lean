module

public import MassGap.ScaleAnomaly.DynamicalCheck
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace BigOperators
open Set Real Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.WeakCouplingScaling
open YMMassGap.QuantumRigidity.CouplingFlowStrain

namespace YMMassGap.ScaleAnomaly

section HilbertGromovAudit

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def StrainFlow.add {G : H →L[ℝ] K} (F W : StrainFlow G) : StrainFlow G where
  D := F.D + W.D
  D_grad := F.D_grad + W.D_grad
  strain := F.strain + W.strain
  leibniz x := by
    change G (F.D x + W.D x) - (F.D_grad (G x) + W.D_grad (G x)) =
      F.strain (G x) + W.strain (G x)
    rw [map_add, ← F.leibniz x, ← W.leibniz x]
    abel

theorem gromov_div_free_eigenmode_invariance_and_reduction
    {G : H →L[ℝ] K} {L : H →L[ℝ] H}
    (hDir : ∀ x y : H, ⟪x, L y⟫ = ⟪G x, G y⟫)
    (F W : StrainFlow G) (hW_free : ∀ x : H, ⟪x, W.D x⟫ = 0)
    (hW_grad_free : ∀ y : K, ⟪y, W.D_grad y⟫ = 0)
    {h : H} {f : ℝ} (hunit : ‖h‖ = 1) (heig : L h = f • h) :
    ⟪G h, (F.add W).strain (G h)⟫ = ⟪G h, F.strain (G h)⟫ ∧
    ∀ {c : ℝ}, (∀ k ∈ Set.range G, ⟪k, (F.strain + W.strain) k⟫ ≤ c * ‖k‖ ^ 2) →
      2 * ⟪G h, F.strain (G h)⟫ ≤ 2 * c * f ∧
      -(2 * c * f) ≤ -(2 * ⟪G h, F.strain (G h)⟫) := by
  have hzero : ⟪G h, W.strain (G h)⟫ = 0 := strain_div_free_zero hDir W hW_free hW_grad_free heig
  have hinv : ⟪G h, (F.add W).strain (G h)⟫ = ⟪G h, F.strain (G h)⟫ := by
    change ⟪G h, F.strain (G h) + W.strain (G h)⟫ = _
    rw [inner_add_right, hzero, add_zero]
  refine ⟨hinv, fun {c} hbound => ?_⟩
  have hnorm_sq : ‖G h‖ ^ 2 = f := dirichlet_grad_norm_sq hDir hunit heig
  have h1 : ⟪G h, (F.add W).strain (G h)⟫ ≤ c * ‖G h‖ ^ 2 := hbound (G h) ⟨h, rfl⟩
  rw [hinv, hnorm_sq] at h1
  exact ⟨by linarith, by linarith⟩

theorem gromov_all_mode_bound_iff_range_bound {G : H →L[ℝ] K} (S_op : K →L[ℝ] K) (c : ℝ) :
    (∀ h : H, ⟪G h, S_op (G h)⟫ ≤ c * ‖G h‖ ^ 2) ↔
    (∀ k ∈ Set.range G, ⟪k, S_op k⟫ ≤ c * ‖k‖ ^ 2) := by
  constructor
  · rintro hall _ ⟨h, rfl⟩
    exact hall h
  · intro hrange h
    exact hrange (G h) ⟨h, rfl⟩

theorem div_free_increases_l2_flow_cost
    {G : H →L[ℝ] K} {G_adj : K →L[ℝ] H}
    (hadj : ∀ (x : H) (v : K), ⟪x, G_adj v⟫ = ⟪G x, v⟫)
    (u : H) {w : K} (hw : G_adj w = 0) :
    ‖G u + w‖ ^ 2 = ‖G u‖ ^ 2 + ‖w‖ ^ 2 ∧ ‖G u‖ ^ 2 ≤ ‖G u + w‖ ^ 2 := by
  have horth : ⟪G u, w⟫ = 0 := by
    rw [← hadj u w, hw, inner_zero_right]
  have hpyth : ‖G u + w‖ ^ 2 = ‖G u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    ring
  exact ⟨hpyth, by linarith [sq_nonneg ‖w‖]⟩

theorem gromov_continuity_repair_iff_poincare_gap
    {G : H →L[ℝ] K} {G_adj : K →L[ℝ] H}
    (hadj : ∀ (x : H) (v : K), ⟪x, G_adj v⟫ = ⟪G x, v⟫)
    (Ω : H) {f₀ ε : ℝ} (hf₀ : 0 < f₀) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ((∀ s : H, ⟪s, Ω⟫ = 0 →
        ∃ v : K, ‖s - G_adj v‖ ≤ ε * ‖s‖ ∧ Real.sqrt f₀ * ‖v‖ ≤ (1 - ε) * ‖s‖) →
      (∀ x : H, ⟪x, Ω⟫ = 0 → f₀ * ‖x‖ ^ 2 ≤ ‖G x‖ ^ 2)) ∧
    (((∀ x : H, ⟪x, Ω⟫ = 0 → f₀ * ‖x‖ ^ 2 ≤ ‖G x‖ ^ 2) ∧
        (∀ s : H, ⟪s, Ω⟫ = 0 → ∃ u : H, ⟪u, Ω⟫ = 0 ∧ G_adj (G u) = s)) →
      (∀ s : H, ⟪s, Ω⟫ = 0 →
        ∃ v : K, ‖s - G_adj v‖ ≤ ε * ‖s‖ ∧ Real.sqrt f₀ * ‖v‖ ≤ (1 - ε) * ‖s‖)) := by
  have hsf : 0 < Real.sqrt f₀ := Real.sqrt_pos.mpr hf₀
  have h1me : 0 < 1 - ε := by linarith
  constructor
  · intro hrep x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨v, hres, hcost⟩ := hrep x hx
      have hdecomp : ‖x‖ ^ 2 = ⟪x, x - G_adj v⟫ + ⟪G x, v⟫ := by
        rw [inner_sub_right, hadj x v, real_inner_self_eq_norm_sq]
        ring
      have hcs1 : ⟪x, x - G_adj v⟫ ≤ ‖x‖ * ‖x - G_adj v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm x (x - G_adj v))
      have hcs2 : ⟪G x, v⟫ ≤ ‖G x‖ * ‖v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm (G x) v)
      have hv_le : ‖v‖ ≤ ((1 - ε) / Real.sqrt f₀) * ‖x‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsf]
        linarith
      have hineq : ‖x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 + ‖G x‖ * (((1 - ε) / Real.sqrt f₀) * ‖x‖) := by
        calc ‖x‖ ^ 2 = ⟪x, x - G_adj v⟫ + ⟪G x, v⟫ := hdecomp
          _ ≤ ‖x‖ * ‖x - G_adj v‖ + ‖G x‖ * ‖v‖ := add_le_add hcs1 hcs2
          _ ≤ ‖x‖ * (ε * ‖x‖) + ‖G x‖ * (((1 - ε) / Real.sqrt f₀) * ‖x‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hres hxn.le)
                (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
          _ = ε * ‖x‖ ^ 2 + ‖G x‖ * (((1 - ε) / Real.sqrt f₀) * ‖x‖) := by ring
      have hsub : (1 - ε) * ‖x‖ ^ 2 ≤ ((1 - ε) / Real.sqrt f₀) * (‖G x‖ * ‖x‖) := by
        linarith
      have hmul_sf : Real.sqrt f₀ * ((1 - ε) * ‖x‖ ^ 2) ≤ (1 - ε) * (‖G x‖ * ‖x‖) := by
        have h := mul_le_mul_of_nonneg_left hsub hsf.le
        have hcancel : Real.sqrt f₀ * (((1 - ε) / Real.sqrt f₀) * (‖G x‖ * ‖x‖)) =
            (1 - ε) * (‖G x‖ * ‖x‖) := by
          field_simp [hsf.ne']
        rwa [hcancel] at h
      have hsqrt_le : Real.sqrt f₀ * ‖x‖ ≤ ‖G x‖ := by
        apply le_of_mul_le_mul_right _ (mul_pos h1me hxn)
        calc (Real.sqrt f₀ * ‖x‖) * ((1 - ε) * ‖x‖)
            = Real.sqrt f₀ * ((1 - ε) * ‖x‖ ^ 2) := by ring
          _ ≤ (1 - ε) * (‖G x‖ * ‖x‖) := hmul_sf
          _ = ‖G x‖ * ((1 - ε) * ‖x‖) := by ring
      have hsq := pow_le_pow_left₀ (by positivity) hsqrt_le 2
      rwa [mul_pow, Real.sq_sqrt hf₀.le] at hsq
  · rintro ⟨hgap, hpoiss⟩ s hs
    obtain ⟨u, hu_orth, hu_eq⟩ := hpoiss s hs
    refine ⟨(1 - ε) • G u, ?_, ?_⟩
    · have hrew : s - G_adj ((1 - ε) • G u) = ε • s := by
        rw [map_smul, hu_eq, sub_smul, one_smul]
        abel
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
    · have hu_gap := hgap u hu_orth
      have hGu_sq : ‖G u‖ ^ 2 ≤ ‖u‖ * ‖s‖ := by
        calc ‖G u‖ ^ 2 = ⟪G u, G u⟫ := (real_inner_self_eq_norm_sq (G u)).symm
          _ = ⟪u, G_adj (G u)⟫ := (hadj u (G u)).symm
          _ = ⟪u, s⟫ := by rw [hu_eq]
          _ ≤ ‖u‖ * ‖s‖ := (le_abs_self _).trans (abs_real_inner_le_norm u s)
      have hu_norm : Real.sqrt f₀ * ‖u‖ ≤ ‖G u‖ := by
        have h1 : (Real.sqrt f₀ * ‖u‖) ^ 2 ≤ ‖G u‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hf₀.le]
          exact hu_gap
        exact le_of_sq_le_sq h1 (norm_nonneg _)
      have hGu_bound : Real.sqrt f₀ * ‖G u‖ ≤ ‖s‖ := by
        by_cases hGu0 : ‖G u‖ = 0
        · rw [hGu0, mul_zero]; exact norm_nonneg s
        · have hGu_pos : 0 < ‖G u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hGu0)
          apply le_of_mul_le_mul_right _ hGu_pos
          calc (Real.sqrt f₀ * ‖G u‖) * ‖G u‖
              = Real.sqrt f₀ * ‖G u‖ ^ 2 := by ring
            _ ≤ Real.sqrt f₀ * (‖u‖ * ‖s‖) := mul_le_mul_of_nonneg_left hGu_sq hsf.le
            _ = (Real.sqrt f₀ * ‖u‖) * ‖s‖ := by ring
            _ ≤ ‖G u‖ * ‖s‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg s)
            _ = ‖s‖ * ‖G u‖ := by ring
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1me]
      calc Real.sqrt f₀ * ((1 - ε) * ‖G u‖)
          = (1 - ε) * (Real.sqrt f₀ * ‖G u‖) := by ring
        _ ≤ (1 - ε) * ‖s‖ := mul_le_mul_of_nonneg_left hGu_bound h1me.le

end HilbertGromovAudit

section TwoStageCasimirWilson

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

theorem two_stage_casimir_wilson_strain_split {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P : A} {β cF : ℝ} (hcF : cF ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hcasimir : lap C.X P = -((4 * cF) • P)) :
    let v₀ : LieAxis Link d → A := fun i => (1 / (4 * cF)) • C.X i P
    (-lieDiv C v₀ = P - (β / (4 * cF)) • grad C.X P P) ∧
    ((4 * cF) * C.avg P = β * C.avg (grad C.X P P)) ∧
    (∀ {h R_err : A} {f : ℝ} (v_IR : LieAxis Link d → A),
      C.H h = f • h →
      -lieDiv C v_IR =
        (β / (4 * cF)) • (grad C.X P P - C.avg (grad C.X P P) • (1 : A)) - R_err →
      C.avg ((grad C.X h h - f • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v₀ h - strainForm C v_IR h +
          C.avg ((grad C.X h h - f • (h * h)) * R_err)) := by
  intro v₀
  have h4ne : 4 * cF ≠ 0 := mul_ne_zero (by norm_num) hcF

  have hdiv_v0 : -lieDiv C v₀ = P - (β / (4 * cF)) • grad C.X P P := by
    have hpos_div : lieDiv C v₀ = (1 / (4 * cF)) • lap C.X P + (β / (4 * cF)) • grad C.X P P := by
      unfold lieDiv lap grad
      simp only [v₀, map_smul, hscore]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [smul_mul_smul_comm, smul_smul]
      congr 1
      ring
    rw [hpos_div, hcasimir, smul_neg, smul_smul,
      show (1 / (4 * cF)) * (4 * cF) = 1 by field_simp [h4ne], one_smul]
    abel

  have havg_div_zero : ∀ v : LieAxis Link d → A, C.avg (lieDiv C v) = 0 := by
    intro v
    have hibp := lieDiv_ibp C (1 : A) v
    rw [one_mul] at hibp
    have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
      have h := C.product i 1 1
      simpa using h
    simp [hX1] at hibp
    exact hibp
  have hsd : (4 * cF) * C.avg P = β * C.avg (grad C.X P P) := by
    have h0 : C.avg (-lieDiv C v₀) = 0 := by rw [map_neg, havg_div_zero, neg_zero]
    rw [hdiv_v0, map_sub, map_smul, smul_eq_mul] at h0
    have havgP : C.avg P = (β / (4 * cF)) * C.avg (grad C.X P P) := by linarith
    calc (4 * cF) * C.avg P
        = (4 * cF) * ((β / (4 * cF)) * C.avg (grad C.X P P)) := by rw [havgP]
      _ = β * C.avg (grad C.X P P) := by field_simp [h4ne]

  refine ⟨hdiv_v0, hsd, fun {h R_err f} v_IR heig hvIR => ?_⟩
  have havgP_eq : C.avg P = (β / (4 * cF)) * C.avg (grad C.X P P) := by
    apply mul_left_cancel₀ h4ne
    rw [hsd]
    field_simp [h4ne]
  have hsum_cont :
      lieDiv C (fun i => v₀ i + v_IR i) =
        -((P - C.avg P • (1 : A)) - R_err) := by
    have hadd_div : lieDiv C (fun i => v₀ i + v_IR i) = lieDiv C v₀ + lieDiv C v_IR := by
      unfold lieDiv
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, mul_add, smul_add]
      abel
    have hneg_sum : -(lieDiv C v₀ + lieDiv C v_IR) = (P - C.avg P • (1 : A)) - R_err := by
      have h1 : -(lieDiv C v₀ + lieDiv C v_IR) = (-lieDiv C v₀) + (-lieDiv C v_IR) := by abel
      rw [h1, hdiv_v0, hvIR, havgP_eq, smul_sub, smul_smul]
      abel
    rw [hadd_div]
    have := congrArg Neg.neg hneg_sum
    simpa using this
  have htot := lieFrame_coupling_flow_strain hF (fun i => v₀ i + v_IR i) heig hsum_cont
  have hstrain_add : strainForm C (fun i => v₀ i + v_IR i) h =
      strainForm C v₀ h + strainForm C v_IR h := by
    unfold strainForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]
    congr 1
    rw [map_add, map_add]
    ring
  rw [mul_sub, map_sub, hstrain_add] at htot
  linarith

end TwoStageCasimirWilson

section GromovObstructionAudit

theorem intrinsic_strain_cartan_rigid_deficit {D : ℕ} (hD : 2 ≤ D) :
    D < D * (D + 1) / 2 ∧
    1 ≤ D * (D - 1) / 2 ∧
    D + D * (D - 1) / 2 = D * (D + 1) / 2 := by
  have hmul_even : 2 ∣ D * (D - 1) := by
    rcases Nat.even_or_odd D with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have : 2 * m + 1 - 1 = 2 * m := by omega
      rw [this]; ring
  obtain ⟨k, hk⟩ := hmul_even
  have hk_pos : 1 ≤ k := by
    have hprod : 2 ≤ D * (D - 1) := by
      have : 1 ≤ D - 1 := by omega
      nlinarith
    omega
  have hdiv1 : D * (D - 1) / 2 = k := by
    rw [hk, Nat.mul_div_right _ (by norm_num)]
  have hsum : D * (D + 1) = 2 * (D + k) := by
    have h1 : D * (D + 1) = 2 * D + D * (D - 1) := by
      cases D with
      | zero => omega
      | succ n => simp; ring
    rw [h1, hk]; ring
  have hdiv2 : D * (D + 1) / 2 = D + k := by
    rw [hsum, Nat.mul_div_right _ (by norm_num)]
  rw [hdiv1, hdiv2]
  exact ⟨by omega, hk_pos, rfl⟩

theorem constant_kernel_blocks_local_right_inverse
    {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) :
    (∀ i : LieAxis Link d, C.X i (1 : A) = 0) ∧
    (∀ B : (LieAxis Link d → A) →ₗ[ℝ] A, B (fun i => C.X i (1 : A)) ≠ (1 : A)) ∧
    (∀ v : LieAxis Link d → A, -lieDiv C v ≠ (1 : A)) := by
  have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
    have h := C.product i 1 1
    simpa using h
  have hone_ne : (1 : A) ≠ 0 := by
    intro h10
    have h := C.one
    rw [h10, map_zero] at h
    norm_num at h
  refine ⟨hX1, fun B hB => ?_, fun v hv => ?_⟩
  · have hfun : (fun i : LieAxis Link d => C.X i (1 : A)) = 0 := funext hX1
    rw [hfun, map_zero] at hB
    exact hone_ne hB.symm
  · have hibp := lieDiv_ibp C (1 : A) v
    rw [one_mul] at hibp
    simp [hX1] at hibp
    have havg := congrArg C.avg hv
    rw [map_neg, hibp, neg_zero, C.one] at havg
    norm_num at havg

end GromovObstructionAudit

section HorizontalTraceRazor

theorem equivariant_horizontal_trace_floor
    {ι_hor ι_vert : Type} [Fintype ι_hor] [Fintype ι_vert]
    [DecidableEq ι_hor] [DecidableEq ι_vert]
    (hcard : 0 < Fintype.card ι_hor)
    (S : (ι_hor ⊕ ι_vert) → (ι_hor ⊕ ι_vert) → ℝ)
    (ΔP lam_hor : ℝ)
    (htrace : ∑ k : ι_hor ⊕ ι_vert, S k k = ΔP)
    (hvert_zero : ∀ v : ι_vert, S (Sum.inr v) (Sum.inr v) = 0)
    (hhor_upper : ∀ ξ : ι_hor → ℝ,
      ∑ i : ι_hor, ∑ j : ι_hor, S (Sum.inl i) (Sum.inl j) * ξ i * ξ j ≤
        lam_hor * ∑ i : ι_hor, (ξ i) ^ 2) :
    ΔP / (Fintype.card ι_hor : ℝ) ≤ lam_hor := by
  have hhor_trace : ∑ i : ι_hor, S (Sum.inl i) (Sum.inl i) = ΔP := by
    rw [← htrace, Fintype.sum_sum_type]
    have hv : ∑ v : ι_vert, S (Sum.inr v) (Sum.inr v) = 0 :=
      Finset.sum_eq_zero fun v _ => hvert_zero v
    rw [hv, add_zero]
  exact flow_critical_point_trace_floor hcard
    (fun i j => S (Sum.inl i) (Sum.inl j)) ΔP lam_hor hhor_trace hhor_upper

theorem suN_horizontal_trace_enhancement {N L : ℕ} (hN : 2 ≤ N) (hL : 2 ≤ L) :
    let d_G : ℝ := (N : ℝ) ^ 2 - 1
    let V : ℝ := (L : ℝ) ^ 4
    let D_tot : ℝ := 4 * d_G * V
    let D_vert : ℝ := d_G * (V - 1)
    let D_hor : ℝ := d_G * (3 * V + 1)
    let ΔP_max : ℝ := 12 * V
    D_tot - D_vert = D_hor ∧
    ΔP_max / D_tot < ΔP_max / D_hor ∧
    Tendsto (fun M : ℕ => (12 * ((M : ℝ) ^ 4)) / (d_G * (3 * ((M : ℝ) ^ 4) + 1)))
      atTop (nhds (4 / d_G)) := by
  intro d_G V D_tot D_vert D_hor ΔP_max
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdG : 0 < d_G := by dsimp only [d_G]; nlinarith
  have hV2 : (16 : ℝ) ≤ V := by
    dsimp only [V]
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hp := pow_le_pow_left₀ (by norm_num) hL2 4
    norm_num at hp
    exact hp
  have hV_pos : 0 < V := by linarith
  have hdim_split : D_tot - D_vert = D_hor := by
    dsimp only [D_tot, D_vert, D_hor]; ring
  have hstrict : ΔP_max / D_tot < ΔP_max / D_hor := by
    have hhor_pos : 0 < D_hor := by dsimp only [D_hor]; positivity
    have hhor_lt_tot : D_hor < D_tot := by
      have hdiff : D_tot - D_hor = d_G * (V - 1) := by
        dsimp only [D_tot, D_hor]; ring
      have hpos_diff : 0 < d_G * (V - 1) := mul_pos hdG (by linarith)
      linarith
    exact div_lt_div_of_pos_left (by dsimp only [ΔP_max]; positivity) hhor_pos hhor_lt_tot

  have hlim : Tendsto (fun M : ℕ => (12 * ((M : ℝ) ^ 4)) / (d_G * (3 * ((M : ℝ) ^ 4) + 1)))
      atTop (nhds (4 / d_G)) := by
    have hinv4 : Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) ^ 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun M : ℕ => d_G * (3 + (1 : ℝ) / ((M : ℝ) ^ 4)))
        atTop (nhds (d_G * (3 + 0))) :=
      (tendsto_const_nhds.add hinv4).const_mul d_G
    have hquot : Tendsto (fun M : ℕ => (12 : ℝ) / (d_G * (3 + (1 : ℝ) / ((M : ℝ) ^ 4))))
        atTop (nhds ((12 : ℝ) / (d_G * (3 + 0)))) :=
      tendsto_const_nhds.div hden (by positivity)
    have htarget : (12 : ℝ) / (d_G * (3 + 0)) = 4 / d_G := by
      field_simp [hdG.ne']; ring
    rw [htarget] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM4 : ((M : ℝ) ^ 4) ≠ 0 := by
      have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    field_simp [hdG.ne', hM4]
  exact ⟨hdim_split, hstrict, hlim⟩

theorem su2_horizontal_floor_razor_margin :
    (8 / 3 : ℝ) < suNAsympRate 2 ∧
    suNAsympRate 2 < (8 / 3 : ℝ) + 3 / 100 := by
  unfold suNAsympRate
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor <;> nlinarith

end HorizontalTraceRazor

end YMMassGap.ScaleAnomaly
