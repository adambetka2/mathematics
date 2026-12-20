module

public import ym_mass_gap.quantum_rigidity.stress_kernel
public import ym_mass_gap.quantum_rigidity.stress_trace
public import ym_mass_gap.quantum_rigidity.stress_pinsker

/-!
The far-pin cost (5) in stress-innovation.md. U x z is the bounded complex
mark averaged inside the short interval at endpoints x,z. The two
predictions use respectively both outer pins and the first pin alone.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open MeasureTheory Real Filter
namespace YMMassGap.StressKernel.Bridge
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (L : Bridge μ)

attribute [local fun_prop] ca cb cc cd ce cp

def both (U : X → X → ℂ) (x y : X) := ∫ z, L.full x y z • U x z ∂μ
def onePin (U : X → X → ℂ) (x : X) := ∫ z, L.near x z • U x z ∂μ
def loss (U : X → X → ℂ) :=
  (∫ x, ∫ y, L.C (x,y)^2 * ‖L.both U x y - L.onePin U x‖^2 ∂μ ∂μ) / L.Z

private def entropy (t : X × X × X) := L.w t * log (L.f t * L.g t)

private theorem ci : Continuous L.entropy :=
  L.cw.mul ((L.cf.mul L.cg).log fun t => (mul_pos (L.pf t) (L.pg t)).ne')

theorem condition (x y z : X) :
    L.C (x,y)^2 * L.full x y z = L.w (x,y,z) := by
  simp only [full,w]
  field_simp [(L.pc (x,y)).ne']

theorem marginal (x z : X) : (∫ y, L.w (x,y,z) ∂μ) = L.E x * L.near x z := by
  have e (y : X) : L.w (x,y,z) = L.A (x,z) * (L.C (x,y) * L.B (z,y)) := by
    simp only [w]
    ring
  simp_rw [e, integral_const_mul, L.long]
  unfold near
  field_simp [(L.pe x).ne']

private theorem bounded {b : ℝ} {U : X → ℂ} {p : X → ℝ}
    (cp : Continuous p) (m : Measurable U) (hu : ∀ z, ‖U z‖ ≤ b) :
    Integrable (fun z => p z • U z) μ := by
  have i : Integrable p μ := cp.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (i.norm.mul_const b).mono' ((cp.measurable.smul m).aestronglyMeasurable)
  filter_upwards with z
  change ‖p z • U z‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hu z) (norm_nonneg _)

theorem conditional {U : X → X → ℂ} {b : ℝ} (m : ∀ x, Measurable (U x))
    (hu : ∀ x z, ‖U x z‖ ≤ b) (x y : X) :
    L.C (x,y)^2 * ‖L.both U x y - L.onePin U x‖^2 ≤
      2*b^2 * ∫ z, L.w (x,y,z) * log (L.f (x,y,z) * L.g (x,y,z)) ∂μ := by
  have cp : Continuous (L.full x y) := by unfold full; fun_prop
  have cq : Continuous (L.near x) := by unfold near; fun_prop
  have pp (z : X) : 0 < L.full x y z :=
    div_pos (mul_pos (L.pa _) (L.pb _)) (L.pc _)
  have pq (z : X) : 0 < L.near x z :=
    div_pos (mul_pos (L.pa _) (L.pd _)) (L.pe _)
  have p := StressPinsker.pinsker cp cq pp pq (L.full_norm x y) (L.near_norm x) (hu x)
  simp_rw [sub_smul, L.ratio] at p
  rw [integral_sub (bounded cp (m x) (hu x)) (bounded cq (m x) (hu x))] at p
  apply (mul_le_mul_of_nonneg_left p (sq_nonneg (L.C (x,y)))).trans_eq
  rw [mul_left_comm, ← integral_const_mul]
  simp_rw [← mul_assoc, L.condition]

theorem loss_information {U : X → X → ℂ} {b : ℝ} (m : ∀ x, Measurable (U x))
    (hu : ∀ x z, ‖U x z‖ ≤ b) : L.loss U ≤ 2*b^2 * L.info := by
  have i : Integrable L.entropy (μ.prod (μ.prod μ)) :=
    L.ci.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold loss info
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ L.Z_pos.le
  change _ ≤ 2*b^2 * ∫ t, L.entropy t ∂μ.prod (μ.prod μ)
  rw [integral_prod _ i, ← integral_const_mul]
  apply integral_mono_of_nonneg _ (i.integral_prod_left.const_mul _)
  · filter_upwards with x
    have j : Integrable (fun t : X × X => L.entropy (x,t)) (μ.prod μ) :=
      (L.ci.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_prod _ j, ← integral_const_mul]
    apply integral_mono_of_nonneg _ (j.integral_prod_left.const_mul _)
    · exact Eventually.of_forall (L.conditional m hu x)
    · exact Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem mean_bound {U : X → ℂ} {b : ℝ} {p : X → ℝ} (cp : Continuous p)
    (pp : ∀ z, 0 < p z) (n : ∫ z, p z ∂μ = 1) (hu : ∀ z, ‖U z‖ ≤ b) :
    ‖∫ z, p z • U z ∂μ‖ ≤ b := by
  have i : Integrable p μ := cp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h : ‖∫ z, p z • U z ∂μ‖ ≤ ∫ z, p z * b ∂μ := by
    apply norm_integral_le_of_norm_le (i.mul_const b)
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (pp z).le]
    exact mul_le_mul_of_nonneg_left (hu z) (pp z).le
  rwa [integral_mul_const, n, one_mul] at h

theorem loss_integrable {U : X → X → ℂ} {b : ℝ} (m : Measurable (Function.uncurry U))
    (hu : ∀ x z, ‖U x z‖ ≤ b) :
    Integrable (fun t : X × X =>
      L.C t ^ 2 * ‖L.both U t.1 t.2 - L.onePin U t.1‖^2) (μ.prod μ) := by
  have h₁ : StronglyMeasurable (fun t : X × X => L.both U t.1 t.2) := by
    apply StronglyMeasurable.integral_prod_right
    have d : Measurable (fun t : (X × X) × X => L.full t.1.1 t.1.2 t.2) := by
      unfold full
      exact ((L.ca.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (L.cb.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).div
        (L.cc.measurable.comp measurable_fst)
    exact (d.smul (m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  have h₂ : StronglyMeasurable (L.onePin U) := by
    apply StronglyMeasurable.integral_prod_right
    exact (((L.ca.measurable.mul L.cd.measurable).div
      (L.ce.measurable.comp measurable_fst)).smul m).stronglyMeasurable
  have h : Integrable (fun t => L.C t ^ 2) (μ.prod μ) :=
    (L.cc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (h.mul_const ((b+b)^2)).mono'
    (((L.cc.pow 2).stronglyMeasurable.mul
      ((h₁.sub (h₂.comp_measurable measurable_fst)).norm.pow 2)).aestronglyMeasurable)
  filter_upwards with t
  change ‖L.C t ^ 2 * ‖L.both U t.1 t.2 - L.onePin U t.1‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  exact add_le_add (mean_bound (by unfold full; fun_prop)
    (fun z => div_pos (mul_pos (L.pa _) (L.pb _)) (L.pc _)) (L.full_norm _ _) (hu _))
    (mean_bound (by unfold near; fun_prop)
    (fun z => div_pos (mul_pos (L.pa _) (L.pd _)) (L.pe _)) (L.near_norm _) (hu _))

theorem trace_bound {U : X → X → ℂ} {b : ℝ} (m : Measurable (Function.uncurry U))
    (hu : ∀ x z, ‖U x z‖ ≤ b)
    {ι : Type*} {lam : ι → ℝ} {T s : ℕ} {ZT : ℝ}
    (hl : ∀ i, 0 ≤ lam i) (hT : 0 < T) (hs : 2*s ≤ T) (ht : 0 < ZT)
    (sumshort : HasSum (fun i => lam i ^ (2*T-2*s)) L.short)
    (sumz : HasSum (fun i => lam i ^ (2*T)) L.Z)
    (sumt : HasSum (fun i => lam i ^ T) ZT) :
    L.loss U ≤ 4*b^2*((s:ℝ)/T)*log (ZT/L.Z) := by
  have h := StressTrace.log_bound hl hT hs L.short_pos L.Z_pos ht sumshort sumz sumt
  have a : ∀ x, Measurable (U x) := fun x => m.comp (measurable_const.prodMk measurable_id)
  apply (L.loss_information a hu).trans
  exact (mul_le_mul_of_nonneg_left (L.information.trans h)
    (by positivity : 0 ≤ 2*b^2)).trans_eq (by ring)

end YMMassGap.StressKernel.Bridge
