module

public import ym_mass_gap.opposite.angular_budget
public import ym_mass_gap.quantum_rigidity.continuum_spectrum_bridge

/-! Spectral exclusion from consecutive differences at integer multiples of
one physical separation. No prior support restriction on the positive spectrum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set Filter Topology
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge

namespace YMMassGap.Opposite.Moments

def sample (μ : Measure ℝ) (τ : ℝ) (j : ℕ) := ∫ E, exp (-τ*E)^j ∂μ

def drop (μ : Measure ℝ) (τ : ℝ) (j : ℕ) := sample μ τ j - sample μ τ (j+1)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {τ δ q : ℝ}

lemma integrable (hn : ∀ᵐ E ∂μ, 0 ≤ E) (ht : 0 < τ) (j : ℕ) :
    Integrable (fun E => exp (-τ*E)^j) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [hn] with E hE
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith))

lemma diff_eq (hn : ∀ᵐ E ∂μ, 0 ≤ E) (ht : 0 < τ) (j : ℕ) :
    drop μ τ j = ∫ E, (exp (-τ*E)^j-exp (-τ*E)^(j+1)) ∂μ :=
  (integral_sub (integrable hn ht j) (integrable hn ht (j+1))).symm

lemma band (hn : ∀ᵐ E ∂μ, 0 ≤ E) (ht : 0 < τ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    μ.real (Icc s (δ-s)) * ((1-exp (-τ*s))*exp (-τ*(δ-s))^j) ≤ drop μ τ j := by
  let B := Icc s (δ-s)
  let f := fun E => exp (-τ*E)^j-exp (-τ*E)^(j+1)
  have nn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hn] with E hE
    change 0 ≤ exp (-τ*E)^j-exp (-τ*E)^(j+1)
    rw [pow_succ]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by nlinarith)))
  have hi : Integrable f μ := (integrable hn ht j).sub (integrable hn ht (j+1))
  rw [diff_eq hn ht]
  apply le_trans _ (setIntegral_le_integral hi nn (s:=B))
  rw [← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrable_const _) hi.integrableOn
  filter_upwards [ae_restrict_mem (μ:=μ) (measurableSet_Icc (a:=s) (b:=δ-s))] with E hE
  change _ ≤ exp (-τ*E)^j-exp (-τ*E)^(j+1)
  rw [pow_succ,← mul_one_sub,mul_comm (1-_)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (exp_le_exp.mpr (by nlinarith [hE.2])) _)
    (sub_le_sub_left (exp_le_exp.mpr (by nlinarith [hE.1])) _)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) (by positivity)

theorem exclusion (hn : ∀ᵐ E ∂μ, 0 ≤ E) (ht : 0 < τ) (cut : exp (-τ*δ) = q)
    (bound : ∀ j, drop μ τ (j+2) ≤ q * drop μ τ (j+1)) :
    μ (Ioo 0 δ) = 0 := by
  have pq : 0 < q := cut ▸ exp_pos _
  have geo (j : ℕ) : drop μ τ (j+1) ≤ q^j*drop μ τ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (bound j).trans (mul_le_mul_of_nonneg_left ih pq.le)
  apply open_strip_null_of_compact_test
  intro k
  let s := ((k:ℝ)+1)⁻¹
  let B := Icc s (δ-s)
  let w := exp (-τ*(δ-s))
  have hs : 0 < s := by unfold s;positivity
  have hw : q < w := by unfold w;rw [← cut,exp_lt_exp];nlinarith
  have wp := pq.trans hw
  have a : 0 < 1-exp (-τ*s) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  have small : μ.real B * (1-exp (-τ*s)) * w ≤ 0 := by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_pos pq wp).le ((div_lt_one wp).mpr hw)).mul_const (drop μ τ 1)
    rw [zero_mul] at lim
    apply ge_of_tendsto' lim
    intro j
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos wp j),mul_assoc,mul_comm w,← pow_succ,mul_assoc]
    exact (band hn ht hs (j+1)).trans (geo j)
  have z : μ.real B = 0 := le_antisymm (le_of_mul_le_mul_right (by simpa [mul_assoc] using small :
    μ.real B * ((1-exp (-τ*s))*w) ≤ 0*((1-exp (-τ*s))*w)) (mul_pos a wp)) ENNReal.toReal_nonneg
  refine ⟨B.indicator (fun _ => 1),fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _,
    fun E h => (Set.indicator_of_mem (show E ∈ B from h) (fun _ => (1:ℝ))).ge,(integrable_const _).indicator measurableSet_Icc,?_⟩
  rw [integral_indicator measurableSet_Icc,setIntegral_const,z,zero_smul]

end YMMassGap.Opposite.Moments
