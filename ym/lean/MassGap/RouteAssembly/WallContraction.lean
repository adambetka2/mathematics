module

public import MassGap.RouteAssembly.WilsonSlab

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus YMMassGap.VolumeGap

namespace YMMassGap.MasterAssembly

section AllBetaFiniteBoxGap

variable (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]

theorem wilsonKernelLevel (β : ℝ) :
    RigidityStep.Level (spaceHaar a b c) (wilsonKernel a b c β)
      (wilsonRawVac a b c β) (wilsonTopEig a b c β) where
  cont := continuous_wilsonKernel a b c β
  pos := wilsonKernel_pos a b c β
  sym := wilsonKernel_symm a b c β
  state := (wilsonRawVac_spec a b c β).1
  lp := (wilsonRawVac_spec a b c β).2.1
  eig := funext (wilsonRawVac_spec a b c β).2.2

theorem wilsonExcRatio_le_tanh_all_beta {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    wilsonExcRatio a b c β n ≤ Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * β) := by
  have hlam := wilsonTopEig_pos a b c β
  have htanh_nn : 0 ≤ Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * β) := by
    have h := tanh_div_four_nonneg (show (0 : ℝ) ≤ 12 * ((a * b * c : ℕ) : ℝ) * β by positivity)
    rwa [show 12 * ((a * b * c : ℕ) : ℝ) * β / 4 = 3 * ((a * b * c : ℕ) : ℝ) * β by ring] at h
  unfold wilsonExcRatio wilsonExcEig
  split_ifs with h
  · set j := Classical.choose h
    set μ_j := eigVal a b c β j.1
    set ψ_j := eigVec a b c β j.1
    have hμ_bounds := eigVal_bounds a b c hβ j.1
    have hμ_pos : 0 < μ_j := hμ_bounds.1
    have hμ_ne_top : μ_j ≠ wilsonTopEig a b c β := j.2

    let u : SpaceRect a b c → ℝ :=
      kernelApply (μ := spaceHaar a b c) (wilsonKernel a b c β) (continuous_wilsonKernel a b c β) ψ_j
    have hu_cont : Continuous u := continuous_kernelApply _ _ ψ_j
    have hu_lp : toLpCont (μ := spaceHaar a b c) u hu_cont = μ_j • ψ_j := by
      have heig := wilsonTransferCLM_eigVec a b c β j.1
      rw [wilsonTransferCLM, kernelCLM_apply] at heig
      exact heig

    have hu_eig : RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u = μ_j • u := by
      have hact_cont : Continuous (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u) :=
        act_cont (continuous_wilsonKernel a b c β) hu_cont
      have hlp_eq : toLpCont (μ := spaceHaar a b c)
          (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u) hact_cont =
          toLpCont (μ := spaceHaar a b c) (fun x => μ_j * u x) (continuous_const.mul hu_cont) := by
        have h1 : toLpCont (μ := spaceHaar a b c)
            (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u) hact_cont =
            wilsonTransferCLM a b c β (toLpCont (μ := spaceHaar a b c) u hu_cont) := by
          rw [wilsonTransferCLM, kernelCLM_apply]
          refine toLpCont_congr _ _ fun x => ?_
          exact (kernelApply_toLpCont (μ := spaceHaar a b c) (wilsonKernel a b c β)
            (continuous_wilsonKernel a b c β) u hu_cont x).symm
        rw [h1, hu_lp, map_smul, wilsonTransferCLM_eigVec, ← hu_lp, toLpCont_smul]
      funext x
      have hsub : toLpCont (μ := spaceHaar a b c)
          (fun y => RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u y - μ_j * u y)
          (hact_cont.sub (continuous_const.mul hu_cont)) = 0 := by
        rw [toLpCont_sub (RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u)
          (fun y => μ_j * u y) hact_cont (continuous_const.mul hu_cont), hlp_eq, sub_self]
      have hz := continuous_eq_zero_of_toLpCont_eq_zero
        (f := fun y => RigidityStep.act (spaceHaar a b c) (wilsonKernel a b c β) u y - μ_j * u y)
        (hact_cont.sub (continuous_const.mul hu_cont)) hsub x
      simpa only [Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mp hz

    have hψ_orth : inner ℝ (wilsonVac a b c β) ψ_j = 0 := by
      have hsym := wilsonTransferCLM_symm a b c β (wilsonVac a b c β) ψ_j
      rw [wilsonTransferCLM_vac, wilsonTransferCLM_eigVec,
        real_inner_smul_left, real_inner_smul_right] at hsym
      have hdiff : (wilsonTopEig a b c β - μ_j) * inner ℝ (wilsonVac a b c β) ψ_j = 0 := by
        linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact absurd (sub_eq_zero.mp h0).symm hμ_ne_top
      · exact h0
    have hu_orth : dot (spaceHaar a b c) (wilsonRawVac a b c β) u = 0 := by
      have hraw_eq : wilsonRawVac a b c β = fun x =>
          Real.sqrt (∫ y, (wilsonRawVac a b c β y) ^ 2 ∂spaceHaar a b c) * wilsonVacFn a b c β x := by
        funext x
        unfold wilsonVacFn
        have hpos : 0 < Real.sqrt (∫ y, (wilsonRawVac a b c β y) ^ 2 ∂spaceHaar a b c) := by
          refine Real.sqrt_pos.mpr ?_
          have hd := (wilsonRawVac_spec a b c β).1
          exact cp_pos (a := fun _ => 1) (hd.cont.pow 2) (fun _ => sq_nonneg _)
            (sq_pos_of_pos (hd.pos _))
        field_simp [hpos.ne']
      unfold dot
      rw [hraw_eq]
      have hpull : (∫ x, Real.sqrt (∫ y, (wilsonRawVac a b c β y) ^ 2 ∂spaceHaar a b c) *
          wilsonVacFn a b c β x * u x ∂spaceHaar a b c) =
          Real.sqrt (∫ y, (wilsonRawVac a b c β y) ^ 2 ∂spaceHaar a b c) *
            ∫ x, wilsonVacFn a b c β x * u x ∂spaceHaar a b c := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
      rw [hpull, ← inner_toLpCont_toLpCont (wilsonVacFn a b c β) u
        (continuous_wilsonVacFn a b c β) hu_cont]
      change Real.sqrt _ * inner ℝ (wilsonVac a b c β) (toLpCont u hu_cont) = 0
      rw [hu_lp, real_inner_smul_right, hψ_orth, mul_zero, mul_zero]

    have hu_ne : ∃ x₀ : SpaceRect a b c, u x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : toLpCont (μ := spaceHaar a b c) u hu_cont = 0 := by
        rw [toLpCont_congr hu_cont continuous_const hall, toLpCont_zero]
      rw [hu_lp] at h0
      have hnorm := congrArg norm h0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ_pos,
        (eigVec_orthonormal a b c β).1 j.1, mul_one, norm_zero] at hnorm
      exact hμ_pos.ne' hnorm

    have hbd := (wilsonKernel_birkhoff_eig_bound a b c β (wilsonKernelLevel a b c β)
      hu_cont hu_orth hu_eig hu_ne).1
    rw [abs_of_pos hμ_pos, abs_of_nonneg hβ] at hbd
    exact (div_le_iff₀ hlam).mpr hbd
  · rw [zero_div]
    exact htanh_nn

theorem wilson_all_beta_finite_box_transferGap {β a_time : ℝ} (hβ : 0 < β) (ha : 0 < a_time) :
    TransferGap (wilsonPhysTransfer a b c β) (wilsonPhysVac a b c β)
      (wilsonTopEig a b c β) a_time
      (-Real.log (Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * β)) / a_time) := by
  have habc : (0 : ℝ) < ((a * b * c : ℕ) : ℝ) := by
    have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
    have hc0 : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
    exact_mod_cast Nat.mul_pos (Nat.mul_pos ha0 hb0) hc0
  set x : ℝ := 3 * ((a * b * c : ℕ) : ℝ) * β
  have hx_pos : 0 < x := by positivity
  have htanh_pos : 0 < Real.tanh x := by
    have h := tanh_div_four_eq (4 * x)
    rw [show 4 * x / 4 = x by ring, show 4 * x / 2 = 2 * x by ring] at h
    rw [h]
    exact div_pos (by linarith [Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 2 * x)]) (by positivity)
  have htanh_lt : Real.tanh x < 1 := by
    have h := tanh_div_four_lt_one (4 * x)
    rwa [show 4 * x / 4 = x by ring] at h
  have hlog_neg : Real.log (Real.tanh x) < 0 := Real.log_neg htanh_pos htanh_lt
  have hm_pos : 0 < -Real.log (Real.tanh x) / a_time := div_pos (neg_pos.mpr hlog_neg) ha
  refine TransferGap.of_quadratic (wilsonTopEig_pos a b c β) ha hm_pos
    (wilsonPhysVac_norm a b c β) (wilsonPhysTransfer_vac a b c β)
    (wilsonPhysTransfer_symm a b c β) (wilsonPhysTransfer_nonneg a b c hβ.le) ?_
  intro ψ hψ
  have hexp : Real.exp (-a_time * (-Real.log (Real.tanh x) / a_time)) = Real.tanh x := by
    have harg : -a_time * (-Real.log (Real.tanh x) / a_time) = Real.log (Real.tanh x) := by
      field_simp [ha.ne']
    rw [harg, Real.exp_log htanh_pos]
  rw [hexp]
  exact wilsonTransferCLM_quad_le_of_exc_le a b c hβ.le
    (fun n => wilsonExcRatio_le_tanh_all_beta a b c hβ.le n) hψ

theorem wilson_all_beta_finite_box_fluxSectorGap {β a_time : ℝ} (hβ : 0 < β) (ha : 0 < a_time)
    (e : Fin 3 → Bool) (he : e ≠ fun _ => false) :
    SelectedSectorGap (wilsonPhysTransfer a b c β) (fluxSector a b c e)
      (wilsonTopEig a b c β) a_time
      (-Real.log (Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * β)) / a_time) :=
  (wilson_all_beta_finite_box_transferGap a b c hβ ha).toSelectedSectorGap
    (fun _ hψ => wilsonPhysTransfer_preserves_fluxSector a b c β e hψ)
    (fun _ hψ => fluxSector_orth_vac a b c β he hψ)

omit [NeZero a] [NeZero b] [NeZero c] in
lemma continuous_centerTwist (α : Fin 3 → Bool) :
    Continuous (centerTwist (a := a) (b := b) (c := c) α) := by
  refine continuous_pi fun e => continuous_const.mul (continuous_apply e)

omit [NeZero a] [NeZero b] [NeZero c] in
def centerTwistMeasEquiv (α : Fin 3 → Bool) : SpaceRect a b c ≃ᵐ SpaceRect a b c where
  toFun := centerTwist α
  invFun := centerTwist α
  left_inv := centerTwist_invol α
  right_inv := centerTwist_invol α
  measurable_toFun := (continuous_centerTwist a b c α).measurable
  measurable_invFun := (continuous_centerTwist a b c α).measurable

lemma wilsonKernel_iter_centerTwist (β : ℝ) (α : Fin 3 → Bool) :
    ∀ (n : ℕ) (x y : SpaceRect a b c),
      Torus.iter (spaceHaar a b c) (wilsonKernel a b c β) n
        (centerTwist α x) (centerTwist α y) =
      Torus.iter (spaceHaar a b c) (wilsonKernel a b c β) n x y
  | 0, x, y => wilsonKernel_centerTwist a b c β α x y
  | n + 1, x, y => by
    change (∫ z, wilsonKernel a b c β (centerTwist α x) z *
        Torus.iter (spaceHaar a b c) (wilsonKernel a b c β) n z (centerTwist α y)
        ∂spaceHaar a b c) =
      ∫ z, wilsonKernel a b c β x z *
        Torus.iter (spaceHaar a b c) (wilsonKernel a b c β) n z y ∂spaceHaar a b c
    have hmp : MeasurePreserving (centerTwistMeasEquiv a b c α) (spaceHaar a b c) (spaceHaar a b c) :=
      measurePreserving_centerTwist a b c α
    rw [← hmp.integral_comp'
      (g := fun z => wilsonKernel a b c β (centerTwist α x) z *
        Torus.iter (spaceHaar a b c) (wilsonKernel a b c β) n z (centerTwist α y))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change wilsonKernel a b c β (centerTwist α x) (centerTwist α z) *
        Torus.iter (spaceHaar a b c) (wilsonKernel a b c β) n (centerTwist α z) (centerTwist α y) = _
    rw [wilsonKernel_centerTwist a b c β α x z, wilsonKernel_iter_centerTwist β α n z y]

theorem wilsonKernel_centerTwist_flux_ratio (β : ℝ) (α : Fin 3 → Bool) (M : ℕ) :
    let S := Torus.chain (spaceHaar a b c) (wilsonKernel a b c β) M
    let D_M := 12 * ((a * b * c : ℕ) : ℝ) * |β| *
      (Real.tanh (3 * ((a * b * c : ℕ) : ℝ) * |β|)) ^ (M - 1)
    (∫ x, ∫ y, (S x y - S (centerTwist α x) y) ^ 2 ∂spaceHaar a b c ∂spaceHaar a b c) ≤
      (Real.tanh (D_M / 4)) ^ 2 *
        (∫ x, ∫ y, (S x y + S (centerTwist α x) y) ^ 2 ∂spaceHaar a b c ∂spaceHaar a b c) := by
  dsimp only
  refine symm_involution_flux_ratio_le_tanh_sq
    (Torus.iter_cont (continuous_wilsonKernel a b c β) (M - 1))
    (Torus.iter_pos (continuous_wilsonKernel a b c β) (wilsonKernel_pos a b c β) (M - 1))
    (continuous_centerTwist a b c α)
    (centerTwist_invol α)
    (wilsonKernel_iter_centerTwist a b c β α (M - 1))
    (wilsonKernel_chain_projDiam a b c β M)

end AllBetaFiniteBoxGap

section MeasureWallCorrelations

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]

omit [SecondCountableTopology X] [SecondCountableTopology Y] in

theorem measure_cross_ratio_to_marginal_ratio
    {q : X → Y → ℝ} {lam : ℝ}
    (hq_cont : Continuous (fun p : X × Y => q p.1 p.2))
    (hq_sum : ∫ x, ∫ y, q x y ∂ν ∂μ = 1)
    (hD : HasProjDiam q lam) (x : X) (y : Y) :
    let q₁ : X → ℝ := fun a => ∫ b, q a b ∂ν
    let q₂ : Y → ℝ := fun b => ∫ a, q a b ∂μ
    Real.exp (-lam) * (q₁ x * q₂ y) ≤ q x y ∧ q x y ≤ Real.exp lam * (q₁ x * q₂ y) := by
  dsimp only
  have hq_x : ∀ a, Continuous (q a) := fun a => hq_cont.comp (continuous_const.prodMk continuous_id)
  have hq_y : ∀ b, Continuous (fun a => q a b) := fun b =>
    hq_cont.comp (continuous_id.prodMk continuous_const)
  have hq1_cont : Continuous (fun a => ∫ b, q a b ∂ν) := cp hq_cont

  have hupper : q x y ≤ Real.exp lam * ((∫ b, q x b ∂ν) * (∫ a, q a y ∂μ)) := by
    have hstep1 : ∀ a : X, q x y * (∫ b, q a b ∂ν) ≤ Real.exp lam * ((∫ b, q x b ∂ν) * q a y) := by
      intro a
      rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
      refine integral_mono ((ci (hq_x a)).const_mul _)
        (((ci (hq_x x)).mul_const _).const_mul _) fun b => ?_
      simpa only [mul_assoc] using hD.2 x a y b
    have hstep2 : q x y * (∫ a, ∫ b, q a b ∂ν ∂μ) ≤
        Real.exp lam * ((∫ b, q x b ∂ν) * (∫ a, q a y ∂μ)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono ((ci hq1_cont).const_mul _)
        (((ci (hq_y y)).const_mul _).const_mul _) fun a => ?_
      simpa only [mul_assoc] using hstep1 a
    rwa [hq_sum, mul_one] at hstep2

  have hlower : Real.exp (-lam) * ((∫ b, q x b ∂ν) * (∫ a, q a y ∂μ)) ≤ q x y := by
    have hstep1 : ∀ a : X, (∫ b, q x b ∂ν) * q a y ≤ Real.exp lam * (q x y * (∫ b, q a b ∂ν)) := by
      intro a
      rw [← integral_mul_const, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono ((ci (hq_x x)).mul_const _)
        (((ci (hq_x a)).const_mul _).const_mul _) fun b => ?_
      have h1 := hD.2 x a b y
      linarith only [h1]
    have hstep2 : (∫ b, q x b ∂ν) * (∫ a, q a y ∂μ) ≤
        Real.exp lam * (q x y * (∫ a, ∫ b, q a b ∂ν ∂μ)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono ((ci (hq_y y)).const_mul _)
        (((ci hq1_cont).const_mul _).const_mul _) fun a => ?_
      simpa only [mul_assoc] using hstep1 a
    rw [hq_sum, mul_one] at hstep2
    have hmul := mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos (-lam)).le
    have hcancel : Real.exp (-lam) * (Real.exp lam * q x y) = q x y := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  exact ⟨hlower, hupper⟩

private lemma measure_cauchy_schwarz_cont {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {u v : Z → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ z, u z * v z ∂ρ) ^ 2 ≤ (∫ z, u z ^ 2 ∂ρ) * (∫ z, v z ^ 2 ∂ρ) := by
  set A := ∫ z, u z ^ 2 ∂ρ
  set B := ∫ z, u z * v z ∂ρ
  set C := ∫ z, v z ^ 2 ∂ρ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t => by
    have hnn : 0 ≤ ∫ z, (t * u z + v z) ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
    have h1 : Integrable (fun z => t ^ 2 * u z ^ 2) ρ :=
      ci (continuous_const.mul (hu.pow 2))
    have h2 : Integrable (fun z => 2 * t * (u z * v z)) ρ :=
      ci (continuous_const.mul (hu.mul hv))
    have h3 : Integrable (fun z => v z ^ 2) ρ := ci (hv.pow 2)
    have hexp : (∫ z, (t * u z + v z) ^ 2 ∂ρ) =
        (∫ z, t ^ 2 * u z ^ 2 ∂ρ) + ((∫ z, 2 * t * (u z * v z) ∂ρ) + (∫ z, v z ^ 2 ∂ρ)) := by
      calc (∫ z, (t * u z + v z) ^ 2 ∂ρ)
          = ∫ z, (t ^ 2 * u z ^ 2 + (2 * t * (u z * v z) + v z ^ 2)) ∂ρ :=
            integral_congr_ae (Eventually.of_forall fun z => by ring)
        _ = (∫ z, t ^ 2 * u z ^ 2 ∂ρ) + ∫ z, (2 * t * (u z * v z) + v z ^ 2) ∂ρ :=
            integral_add h1 (h2.add h3)
        _ = _ := by rw [integral_add h2 h3]
    rw [hexp, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at h1
      have hcancel : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
      linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have halg : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [halg, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

theorem measure_centered_corr_of_projDiam
    {q : X → Y → ℝ} {f : X → ℝ} {g : Y → ℝ} {lam : ℝ}
    (hq_cont : Continuous (fun p : X × Y => q p.1 p.2))
    (hq_pos : ∀ x y, 0 < q x y)
    (hq_sum : ∫ x, ∫ y, q x y ∂ν ∂μ = 1)
    (hD : HasProjDiam q lam)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_zero : ∫ x, f x * (∫ y, q x y ∂ν) ∂μ = 0) :
    let q₁ : X → ℝ := fun a => ∫ b, q a b ∂ν
    let q₂ : Y → ℝ := fun b => ∫ a, q a b ∂μ
    |∫ x, ∫ y, f x * g y * q x y ∂ν ∂μ| ≤
      (Real.exp lam - 1) * Real.sqrt (∫ x, f x ^ 2 * q₁ x ∂μ) *
        Real.sqrt (∫ y, g y ^ 2 * q₂ y ∂ν) := by
  dsimp only
  let q₁ : X → ℝ := fun a => ∫ b, q a b ∂ν
  let q₂ : Y → ℝ := fun b => ∫ a, q a b ∂μ
  have hq1_cont : Continuous q₁ := cp hq_cont
  have hq2_cont : Continuous q₂ :=
    cp (hq_cont.comp (continuous_snd.prodMk continuous_fst))
  have hq1_nn : ∀ x, 0 ≤ q₁ x := fun x => integral_nonneg fun y => (hq_pos x y).le
  have hq2_nn : ∀ y, 0 ≤ q₂ y := fun y => integral_nonneg fun x => (hq_pos x y).le

  have hprod_zero : ∫ x, ∫ y, f x * g y * (q₁ x * q₂ y) ∂ν ∂μ = 0 := by
    have hinner : ∀ x, ∫ y, f x * g y * (q₁ x * q₂ y) ∂ν =
        (f x * q₁ x) * (∫ y, g y * q₂ y ∂ν) := fun x => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
    simp_rw [hinner]
    rw [integral_mul_const]
    have hfz : ∫ x, f x * q₁ x ∂μ = 0 := hf_zero
    rw [hfz, zero_mul]
  have hdiff_eq : (∫ x, ∫ y, f x * g y * q x y ∂ν ∂μ) =
      ∫ x, ∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν ∂μ := by
    have hsub : (∫ x, ∫ y, f x * g y * q x y ∂ν ∂μ) -
        (∫ x, ∫ y, f x * g y * (q₁ x * q₂ y) ∂ν ∂μ) =
        ∫ x, ∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν ∂μ := by
      have hc1 : Continuous (fun x => ∫ y, f x * g y * q x y ∂ν) :=
        cp (((hf_cont.comp continuous_fst).mul (hg_cont.comp continuous_snd)).mul hq_cont)
      have hc2 : Continuous (fun x => ∫ y, f x * g y * (q₁ x * q₂ y) ∂ν) :=
        cp (((hf_cont.comp continuous_fst).mul (hg_cont.comp continuous_snd)).mul
          ((hq1_cont.comp continuous_fst).mul (hq2_cont.comp continuous_snd)))
      rw [← integral_sub (ci hc1) (ci hc2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have h1 : Continuous (fun y => f x * g y * q x y) :=
        (continuous_const.mul hg_cont).mul (hq_cont.comp (continuous_const.prodMk continuous_id))
      have h2 : Continuous (fun y => f x * g y * (q₁ x * q₂ y)) :=
        (continuous_const.mul hg_cont).mul (continuous_const.mul hq2_cont)
      rw [← integral_sub (ci h1) (ci h2)]
      exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
    rw [hprod_zero, sub_zero] at hsub
    exact hsub

  have hdev : ∀ x y, |q x y - q₁ x * q₂ y| ≤ (Real.exp lam - 1) * (q₁ x * q₂ y) := fun x y => by
    obtain ⟨hlo, hhi⟩ := measure_cross_ratio_to_marginal_ratio hq_cont hq_sum hD x y
    have he1 : 1 ≤ Real.exp lam := Real.one_le_exp hD.1
    have hinv : 1 - Real.exp (-lam) ≤ Real.exp lam - 1 := by
      have hprod : Real.exp (-lam) * Real.exp lam = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsq : 0 ≤ (Real.exp lam - 1) ^ 2 := sq_nonneg _
      have h1 : (Real.exp lam - 1) * Real.exp lam ≥ Real.exp lam - 1 := by nlinarith
      nlinarith [Real.exp_pos lam, Real.exp_pos (-lam)]
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (hq1_nn x) (hq2_nn y)]
    · linarith

  have hL1_f : ∫ x, |f x| * q₁ x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 * q₁ x ∂μ) := by
    have hcs := measure_cauchy_schwarz_cont (ρ := μ)
      (u := fun x => |f x| * Real.sqrt (q₁ x)) (v := fun x => Real.sqrt (q₁ x))
      (hf_cont.abs.mul (Real.continuous_sqrt.comp hq1_cont))
      (Real.continuous_sqrt.comp hq1_cont)
    have hlhs : (∫ x, (|f x| * Real.sqrt (q₁ x)) * Real.sqrt (q₁ x) ∂μ) = ∫ x, |f x| * q₁ x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [mul_assoc, Real.mul_self_sqrt (hq1_nn x)]
    have hrhs1 : (∫ x, (|f x| * Real.sqrt (q₁ x)) ^ 2 ∂μ) = ∫ x, f x ^ 2 * q₁ x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [mul_pow, sq_abs, Real.sq_sqrt (hq1_nn x)]
    have hrhs2 : (∫ x, (Real.sqrt (q₁ x)) ^ 2 ∂μ) = 1 := by
      have h1 : (∫ x, (Real.sqrt (q₁ x)) ^ 2 ∂μ) = ∫ x, q₁ x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => Real.sq_sqrt (hq1_nn x))
      rw [h1]; exact hq_sum
    rw [hlhs, hrhs1, hrhs2, mul_one] at hcs
    have hnn : 0 ≤ ∫ x, |f x| * q₁ x ∂μ := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hq1_nn x)
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hnn] at hsq
  have hL1_g : ∫ y, |g y| * q₂ y ∂ν ≤ Real.sqrt (∫ y, g y ^ 2 * q₂ y ∂ν) := by
    have hcs := measure_cauchy_schwarz_cont (ρ := ν)
      (u := fun y => |g y| * Real.sqrt (q₂ y)) (v := fun y => Real.sqrt (q₂ y))
      (hg_cont.abs.mul (Real.continuous_sqrt.comp hq2_cont))
      (Real.continuous_sqrt.comp hq2_cont)
    have hlhs : (∫ y, (|g y| * Real.sqrt (q₂ y)) * Real.sqrt (q₂ y) ∂ν) = ∫ y, |g y| * q₂ y ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; rw [mul_assoc, Real.mul_self_sqrt (hq2_nn y)]
    have hrhs1 : (∫ y, (|g y| * Real.sqrt (q₂ y)) ^ 2 ∂ν) = ∫ y, g y ^ 2 * q₂ y ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; rw [mul_pow, sq_abs, Real.sq_sqrt (hq2_nn y)]
    have hq2_sum : ∫ y, q₂ y ∂ν = 1 := by
      dsimp only [q₂]
      rw [← hq_sum]
      exact integral_integral_swap (f := fun y x => q x y)
        (ci (hq_cont.comp (continuous_snd.prodMk continuous_fst)))
    have hrhs2 : (∫ y, (Real.sqrt (q₂ y)) ^ 2 ∂ν) = 1 := by
      have h1 : (∫ y, (Real.sqrt (q₂ y)) ^ 2 ∂ν) = ∫ y, q₂ y ∂ν :=
        integral_congr_ae (Eventually.of_forall fun y => Real.sq_sqrt (hq2_nn y))
      rw [h1]; exact hq2_sum
    rw [hlhs, hrhs1, hrhs2, mul_one] at hcs
    have hnn : 0 ≤ ∫ y, |g y| * q₂ y ∂ν := integral_nonneg fun y => mul_nonneg (abs_nonneg _) (hq2_nn y)
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hnn] at hsq
  have hexp_nn : 0 ≤ Real.exp lam - 1 := by linarith [Real.one_le_exp hD.1]
  rw [hdiff_eq]
  have hbound : |∫ x, ∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν ∂μ| ≤
      (Real.exp lam - 1) * (∫ x, |f x| * q₁ x ∂μ) * (∫ y, |g y| * q₂ y ∂ν) := by
    have hinner_bd : ∀ x, |∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν| ≤
        (Real.exp lam - 1) * (|f x| * q₁ x) * (∫ y, |g y| * q₂ y ∂ν) := fun x => by
      calc |∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν|
          ≤ ∫ y, |f x * g y * (q x y - q₁ x * q₂ y)| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ y, (Real.exp lam - 1) * (|f x| * q₁ x) * (|g y| * q₂ y) ∂ν := by
            have hcL : Continuous (fun y => |f x * g y * (q x y - q₁ x * q₂ y)|) :=
              ((continuous_const.mul hg_cont).mul
                ((hq_cont.comp (continuous_const.prodMk continuous_id)).sub
                  (continuous_const.mul hq2_cont))).abs
            have hcR : Continuous (fun y => (Real.exp lam - 1) * (|f x| * q₁ x) * (|g y| * q₂ y)) :=
              continuous_const.mul (hg_cont.abs.mul hq2_cont)
            refine integral_mono (ci hcL) (ci hcR) fun y => ?_
            rw [abs_mul, abs_mul]
            calc |f x| * |g y| * |q x y - q₁ x * q₂ y|
                ≤ |f x| * |g y| * ((Real.exp lam - 1) * (q₁ x * q₂ y)) :=
                  mul_le_mul_of_nonneg_left (hdev x y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              _ = (Real.exp lam - 1) * (|f x| * q₁ x) * (|g y| * q₂ y) := by ring
        _ = (Real.exp lam - 1) * (|f x| * q₁ x) * (∫ y, |g y| * q₂ y ∂ν) := integral_const_mul _ _
    have hc_outer : Continuous (fun x => |∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν|) :=
      (cp (((hf_cont.comp continuous_fst).mul (hg_cont.comp continuous_snd)).mul
        (hq_cont.sub ((hq1_cont.comp continuous_fst).mul (hq2_cont.comp continuous_snd))))).abs
    have hc_rhs : Continuous (fun x => (Real.exp lam - 1) * (|f x| * q₁ x) * (∫ y, |g y| * q₂ y ∂ν)) :=
      (continuous_const.mul (hf_cont.abs.mul hq1_cont)).mul continuous_const
    calc |∫ x, ∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν ∂μ|
        ≤ ∫ x, |∫ y, f x * g y * (q x y - q₁ x * q₂ y) ∂ν| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (Real.exp lam - 1) * (|f x| * q₁ x) * (∫ y, |g y| * q₂ y ∂ν) ∂μ :=
          integral_mono (ci hc_outer) (ci hc_rhs) hinner_bd
      _ = (Real.exp lam - 1) * (∫ x, |f x| * q₁ x ∂μ) * (∫ y, |g y| * q₂ y ∂ν) := by
          rw [integral_mul_const, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hL1_f hexp_nn
  have h2 := mul_le_mul h1 hL1_g (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (hq2_nn y))
    (mul_nonneg hexp_nn (Real.sqrt_nonneg _))
  exact hbound.trans h2

end MeasureWallCorrelations

end YMMassGap.MasterAssembly
