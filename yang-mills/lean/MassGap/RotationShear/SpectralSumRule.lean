module

public import MassGap.ContinuumTarget.Assembly.LabelsStress
public import MassGap.ContinuumTarget.Target
public import MassGap.Vacuum.Detector
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Finset
open scoped ContDiff
open YMMassGap.ContinuumTarget
open YMMassGap.ContinuumTarget.Assembly

namespace YMMassGap.RotationShear

private lemma sign_mul_self (i : Index) : sign i * sign i = 1 := by
  fin_cases i <;> simp [sign]

private lemma eta_symm (i j : Index) : eta i j = eta j i := by
  unfold eta
  split_ifs with h1 h2 <;> simp_all

def transProj (q : X) (μ ν : Index) : ℝ :=
  mink q q * eta μ ν - q μ * q ν

theorem transProj_symm (q : X) (μ ν : Index) :
    transProj q μ ν = transProj q ν μ := by
  unfold transProj
  rw [eta_symm]
  ring

theorem transProj_ward (q : X) (ν : Index) :
    ∑ μ : Index, sign μ * q μ * transProj q μ ν = 0 := by
  unfold transProj mink eta
  fin_cases ν <;> simp [Fin.sum_univ_four, sign] <;> ring

theorem transProj_trace (q : X) :
    ∑ μ : Index, sign μ * transProj q μ μ = 3 * mink q q := by
  unfold transProj mink eta
  simp [Fin.sum_univ_four, sign]
  ring

theorem transProj_sq (q : X) (ρ σ : Index) :
    ∑ μ : Index, sign μ * transProj q μ ρ * transProj q μ σ =
      mink q q * transProj q ρ σ := by
  unfold transProj mink eta
  fin_cases ρ <;> fin_cases σ <;> simp [Fin.sum_univ_four, sign] <;> ring

def spin0Tensor (q : X) (μ ν ρ σ : Index) : ℝ :=
  transProj q μ ν * transProj q ρ σ

def spin2Tensor (q : X) (μ ν ρ σ : Index) : ℝ :=
  (1 / 2 : ℝ) * (transProj q μ ρ * transProj q ν σ + transProj q μ σ * transProj q ν ρ) -
    (1 / 3 : ℝ) * transProj q μ ν * transProj q ρ σ

def klKernel (ρ₂ ρ₀ : ℝ) (q : X) (μ ν ρ σ : Index) : ℝ :=
  ρ₂ * spin2Tensor q μ ν ρ σ + ρ₀ * spin0Tensor q μ ν ρ σ

def doubleTrace (T : Index → Index → Index → Index → ℝ) : ℝ :=
  ∑ μ : Index, ∑ ρ : Index, sign μ * sign ρ * T μ μ ρ ρ

theorem spin0Tensor_ward (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * spin0Tensor q μ ν ρ σ = 0 := by
  unfold spin0Tensor
  have h : (∑ μ : Index, sign μ * q μ * (transProj q μ ν * transProj q ρ σ)) =
      (∑ μ : Index, sign μ * q μ * transProj q μ ν) * transProj q ρ σ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, transProj_ward, zero_mul]

theorem spin2Tensor_ward (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * spin2Tensor q μ ν ρ σ = 0 := by
  unfold spin2Tensor
  have h : (∑ μ : Index, sign μ * q μ *
        ((1 / 2 : ℝ) * (transProj q μ ρ * transProj q ν σ + transProj q μ σ * transProj q ν ρ) -
          (1 / 3 : ℝ) * transProj q μ ν * transProj q ρ σ)) =
      (1 / 2 : ℝ) * ((∑ μ : Index, sign μ * q μ * transProj q μ ρ) * transProj q ν σ +
        (∑ μ : Index, sign μ * q μ * transProj q μ σ) * transProj q ν ρ) -
      (1 / 3 : ℝ) * (∑ μ : Index, sign μ * q μ * transProj q μ ν) * transProj q ρ σ := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, transProj_ward, transProj_ward, transProj_ward]
  ring

theorem klKernel_ward (ρ₂ ρ₀ : ℝ) (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * klKernel ρ₂ ρ₀ q μ ν ρ σ = 0 := by
  unfold klKernel
  have h : (∑ μ : Index, sign μ * q μ *
        (ρ₂ * spin2Tensor q μ ν ρ σ + ρ₀ * spin0Tensor q μ ν ρ σ)) =
      ρ₂ * (∑ μ : Index, sign μ * q μ * spin2Tensor q μ ν ρ σ) +
      ρ₀ * (∑ μ : Index, sign μ * q μ * spin0Tensor q μ ν ρ σ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, spin2Tensor_ward, spin0Tensor_ward]
  ring

theorem spin2Tensor_traceless (q : X) (ρ σ : Index) :
    ∑ μ : Index, sign μ * spin2Tensor q μ μ ρ σ = 0 := by
  unfold spin2Tensor
  have h : (∑ μ : Index, sign μ *
        ((1 / 2 : ℝ) * (transProj q μ ρ * transProj q μ σ + transProj q μ σ * transProj q μ ρ) -
          (1 / 3 : ℝ) * transProj q μ μ * transProj q ρ σ)) =
      (∑ μ : Index, sign μ * transProj q μ ρ * transProj q μ σ) -
        (1 / 3 : ℝ) * (∑ μ : Index, sign μ * transProj q μ μ) * transProj q ρ σ := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, transProj_sq, transProj_trace]
  ring

theorem spin2Tensor_double_trace (q : X) :
    doubleTrace (spin2Tensor q) = 0 := by
  unfold doubleTrace
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  have h : (∑ μ : Index, sign μ * sign ρ * spin2Tensor q μ μ ρ ρ) =
      sign ρ * ∑ μ : Index, sign μ * spin2Tensor q μ μ ρ ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, spin2Tensor_traceless, mul_zero]

theorem spin0Tensor_double_trace (q : X) :
    doubleTrace (spin0Tensor q) = 9 * (mink q q) ^ 2 := by
  unfold doubleTrace spin0Tensor
  have h : (∑ μ : Index, ∑ ρ : Index, sign μ * sign ρ * (transProj q μ μ * transProj q ρ ρ)) =
      (∑ μ : Index, sign μ * transProj q μ μ) * (∑ ρ : Index, sign ρ * transProj q ρ ρ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [h, transProj_trace]
  ring

theorem klKernel_double_trace (ρ₂ ρ₀ : ℝ) (q : X) :
    doubleTrace (klKernel ρ₂ ρ₀ q) = 9 * (mink q q) ^ 2 * ρ₀ := by
  unfold doubleTrace klKernel
  have hsplit : (∑ μ : Index, ∑ ρ : Index, sign μ * sign ρ *
        (ρ₂ * spin2Tensor q μ μ ρ ρ + ρ₀ * spin0Tensor q μ μ ρ ρ)) =
      ρ₂ * doubleTrace (spin2Tensor q) + ρ₀ * doubleTrace (spin0Tensor q) := by
    unfold doubleTrace
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by ring
  rw [hsplit, spin2Tensor_double_trace, spin0Tensor_double_trace]
  ring

theorem spin0Tensor_shear_nonneg (q : X) : 0 ≤ spin0Tensor q 1 2 1 2 := by
  unfold spin0Tensor transProj eta
  simp only [show (1 : Index) ≠ 2 by decide, ↓reduceIte, mul_zero, zero_sub]
  nlinarith [sq_nonneg (q 1 * q 2)]

theorem spin2Tensor_shear_nonneg {q : X} (hs : 0 ≤ mink q q) :
    0 ≤ spin2Tensor q 1 2 1 2 := by
  unfold spin2Tensor transProj eta
  simp only [show (1 : Index) ≠ 2 by decide, show (2 : Index) ≠ 1 by decide,
    show (1 : Index) ≠ 0 by decide, show (2 : Index) ≠ 0 by decide,
    ↓reduceIte, mul_zero, zero_sub, sign]
  have hid : (1 / 2 : ℝ) * ((mink q q * -1 - q 1 * q 1) * (mink q q * -1 - q 2 * q 2) +
        -(q 1 * q 2) * -(q 2 * q 1)) - (1 / 3 : ℝ) * -(q 1 * q 2) * -(q 1 * q 2) =
      (1 / 2 : ℝ) * (mink q q + q 1 ^ 2) * (mink q q + q 2 ^ 2) + (1 / 6 : ℝ) * (q 1 * q 2) ^ 2 := by
    ring
  rw [hid]
  positivity

theorem spin0Tensor_mom_nonneg (q : X) : 0 ≤ spin0Tensor q 0 1 0 1 := by
  unfold spin0Tensor transProj eta
  simp only [show (0 : Index) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_sub]
  nlinarith [sq_nonneg (q 0 * q 1)]

theorem spin2Tensor_mom_nonneg {q : X} (hs : 0 ≤ mink q q) :
    0 ≤ spin2Tensor q 0 1 0 1 := by
  unfold spin2Tensor transProj eta
  simp only [show (0 : Index) ≠ 1 by decide, show (1 : Index) ≠ 0 by decide,
    ↓reduceIte, mul_zero, zero_sub, sign]
  have hmink : mink q q - q 0 * q 0 = -(q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    unfold mink; simp [Fin.sum_univ_four, sign]; ring
  have hid : (1 / 2 : ℝ) * ((mink q q * 1 - q 0 * q 0) * (mink q q * -1 - q 1 * q 1) +
        -(q 0 * q 1) * -(q 1 * q 0)) - (1 / 3 : ℝ) * -(q 0 * q 1) * -(q 0 * q 1) =
      (1 / 2 : ℝ) * (-(mink q q - q 0 * q 0)) * (mink q q + q 1 ^ 2) +
        (1 / 6 : ℝ) * (q 0 * q 1) ^ 2 := by
    ring
  rw [hid, hmink, neg_neg]
  positivity

def axisMom (E p : ℝ) : X := ![E, p, 0, 0]

theorem mink_axisMom (E p : ℝ) : mink (axisMom E p) (axisMom E p) = E ^ 2 - p ^ 2 := by
  unfold mink axisMom
  simp [Fin.sum_univ_four, sign]
  ring

theorem klKernel_axis_trace (ρ₂ ρ₀ E p : ℝ) :
    doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) = 9 * (E ^ 2 - p ^ 2) ^ 2 * ρ₀ := by
  rw [klKernel_double_trace, mink_axisMom]

theorem klKernel_axis_shear (ρ₂ ρ₀ E p : ℝ) :
    klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 = (1 / 2 : ℝ) * E ^ 2 * (E ^ 2 - p ^ 2) * ρ₂ := by
  unfold klKernel spin2Tensor spin0Tensor transProj eta
  rw [mink_axisMom]
  simp [axisMom, sign]
  ring

theorem klKernel_axis_mom (ρ₂ ρ₀ E p : ℝ) :
    klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 = E ^ 2 * p ^ 2 * ((2 / 3 : ℝ) * ρ₂ + ρ₀) := by
  unfold klKernel spin2Tensor spin0Tensor transProj eta
  rw [mink_axisMom]
  simp [axisMom, sign]
  ring

theorem klKernel_axis_channel_identity (ρ₂ ρ₀ E p : ℝ) :
    9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 =
      12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 +
      E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) := by
  rw [klKernel_axis_mom, klKernel_axis_shear, klKernel_axis_trace]
  ring

theorem klKernel_axis_bounds {ρ₂ ρ₀ E p : ℝ}
    (h2 : 0 ≤ ρ₂) (h0 : 0 ≤ ρ₀) (htime : p ^ 2 ≤ E ^ 2) :
    12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 ≤
      9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 ∧
    E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) ≤
      9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 := by
  have hid := klKernel_axis_channel_identity ρ₂ ρ₀ E p
  have hs : 0 ≤ E ^ 2 - p ^ 2 := sub_nonneg.mpr htime
  have hshear_nn : 0 ≤ 12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 := by
    rw [klKernel_axis_shear]; positivity
  have htrace_nn : 0 ≤ E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) := by
    rw [klKernel_axis_trace]; positivity
  exact ⟨by linarith, by linarith⟩

theorem klKernel_axis_traceless_collapse (ρ₂ E p : ℝ) :
    3 * (E ^ 2 - p ^ 2) * klKernel ρ₂ 0 (axisMom E p) 0 1 0 1 =
      4 * p ^ 2 * klKernel ρ₂ 0 (axisMom E p) 1 2 1 2 := by
  rw [klKernel_axis_mom, klKernel_axis_shear]
  ring

structure StressSpectralMeasure where
  μ₂ : Measure ℝ
  μ₀ : Measure ℝ
  supp₂ : ∀ᵐ s ∂μ₂, 0 ≤ s
  supp₀ : ∀ᵐ s ∂μ₀, 0 ≤ s

theorem integrated_kl_channel_sum_rule (M : StressSpectralMeasure) (w : ℝ → ℝ) (p : ℝ)
    (hw : ∀ s ≥ 0, 0 ≤ w s)
    (h2 : Integrable (fun s => w s * (6 * s ^ 2 * (s + p ^ 2) * p ^ 2)) M.μ₂)
    (h0 : Integrable (fun s => w s * (9 * s ^ 2 * (s + p ^ 2) * p ^ 2)) M.μ₀) :
    ((∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ))) ∂M.μ₂) +
      (∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2)) ∂M.μ₀)) =
    (∫ s, w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s)) ∂M.μ₂) +
      (∫ s, w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2)) ∂M.μ₀) ∧
    (∫ s, w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s)) ∂M.μ₂) ≤
      ((∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ))) ∂M.μ₂) +
        (∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2)) ∂M.μ₀)) ∧
    (∫ s, w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2)) ∂M.μ₀) ≤
      ((∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ))) ∂M.μ₂) +
        (∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2)) ∂M.μ₀)) := by
  have h2eq : (fun s => w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ)))) =
      (fun s => w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s))) := by
    ext s; ring
  have h0eq : (fun s => w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2))) =
      (fun s => w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2))) := by
    ext s; ring
  have h2nn : 0 ≤ ∫ s, w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s)) ∂M.μ₂ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [M.supp₂] with s hs
    have hws := hw s hs
    have : 12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s) = 6 * s ^ 2 * (s + p ^ 2) * p ^ 2 := by
      ring
    rw [this]
    positivity
  have h0nn : 0 ≤ ∫ s, w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2)) ∂M.μ₀ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [M.supp₀] with s hs
    have hws := hw s hs
    positivity
  have _ := h2
  have _ := h0
  rw [h2eq, h0eq]
  exact ⟨rfl, by linarith, by linarith⟩

theorem trace_integral_zero_of_no_massive_spin0 (M : StressSpectralMeasure) (w : ℝ → ℝ)
    (hnull : M.μ₀ (Ioi 0) = 0) :
    ∫ s, w s * (9 * s ^ 2) ∂M.μ₀ = 0 := by
  have hae : ∀ᵐ s ∂M.μ₀, w s * (9 * s ^ 2) = 0 := by
    have hnot : ∀ᵐ s ∂M.μ₀, s ∉ Ioi (0 : ℝ) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hnull
    filter_upwards [M.supp₀, hnot] with s hs hnpos
    have hs0 : s = 0 := le_antisymm (not_lt.mp hnpos) hs
    simp [hs0]
  rw [integral_congr_ae hae, integral_zero]

theorem spin0_pos_of_nonzero_trace_integral (M : StressSpectralMeasure) (w : ℝ → ℝ)
    (hne : ∫ s, w s * (9 * s ^ 2) ∂M.μ₀ ≠ 0) :
    0 < M.μ₀ (Ioi 0) := by
  by_contra! hle
  have hnull : M.μ₀ (Ioi 0) = 0 := le_antisymm hle bot_le
  exact hne (trace_integral_zero_of_no_massive_spin0 M w hnull)

theorem theory_stress_not_traceless {g : Gauge} {R : Reference g} (Q : Theory R) :
    (¬ ∀ (P : Gromov.Physics.YangMills.YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        ∑ i : Index, sign i * (Q.stress.B i i).val (g.jet P x) = 0) ∧
    (∃ f h : Test, Q.stress.connected f h ≠ 0) :=
  ⟨fun h => Stress.traceless_impossible Q.stress h Q.trace_law,
   Q.stress.nonzero_trace Q.trace_law⟩

theorem theory_trace_adjoint {g : Gauge} {R : Reference g} (Q : Theory R) (f : Test) :
    ∃ f_star : Test, (∀ x, f_star x = star (f x)) ∧
      ∀ v w : Q.fields.D,
        inner ℂ (v : Q.H) (Q.stress.trace f w : Q.H) =
          inner ℂ (Q.stress.trace f_star v : Q.H) (w : Q.H) := by
  obtain ⟨f_star, hstar, _⟩ := Q.fields.adjoint (Q.stress.B 0 0) f
  refine ⟨f_star, hstar, fun v w => ?_⟩
  have hcomp : ∀ i : Index,
      inner ℂ (v : Q.H) (Q.fields.Φ (Q.stress.B i i) f w : Q.H) =
        inner ℂ (Q.fields.Φ (Q.stress.B i i) f_star v : Q.H) (w : Q.H) := by
    intro i
    obtain ⟨h_i, hh_i, hadj_i⟩ := Q.fields.adjoint (Q.stress.B i i) f
    have heq : h_i = f_star := by
      ext x
      rw [hh_i x, hstar x]
    rw [← heq]
    exact hadj_i v w
  unfold Stress.trace
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_smul, inner_sum, sum_inner,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcomp i]

theorem theory_trace_connected_eq_inner_center {g : Gauge} {R : Reference g} (Q : Theory R)
    (f h f_star : Test)
    (hadj : ∀ v w : Q.fields.D,
      inner ℂ (v : Q.H) (Q.stress.trace f w : Q.H) =
        inner ℂ (Q.stress.trace f_star v : Q.H) (w : Q.H)) :
    Q.stress.connected f h =
      inner ℂ (Q.sector.center (Q.stress.trace f_star Q.fields.vacuum : Q.H))
        (Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H)) := by
  set u : Q.H := (Q.stress.trace f_star Q.fields.vacuum : Q.H)
  set w : Q.H := (Q.stress.trace h Q.fields.vacuum : Q.H)
  have hΩΩ : inner ℂ Q.sector.Ω Q.sector.Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Q.sector.unit]
    simp
  have huw : inner ℂ u w =
      inner ℂ Q.sector.Ω (Q.stress.trace f (Q.stress.trace h Q.fields.vacuum) : Q.H) := by
    exact (hadj Q.fields.vacuum (Q.stress.trace h Q.fields.vacuum)).symm
  have huΩ : inner ℂ u Q.sector.Ω =
      inner ℂ Q.sector.Ω (Q.stress.trace f Q.fields.vacuum : Q.H) := by
    exact (hadj Q.fields.vacuum Q.fields.vacuum).symm
  unfold Stress.connected Sector.center
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hΩΩ, mul_one]
  rw [huw, huΩ]
  ring

theorem theory_exists_nonzero_trace_state {g : Gauge} {R : Reference g} (Q : Theory R) :
    ∃ h : Test, Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0 := by
  obtain ⟨f, h, hne⟩ := Q.stress.nonzero_trace Q.trace_law
  obtain ⟨f_star, _, hadj⟩ := theory_trace_adjoint Q f
  refine ⟨h, fun hz => hne ?_⟩
  rw [theory_trace_connected_eq_inner_center Q f h f_star hadj, hz, inner_zero_right]

theorem theory_trace_detector_edge_bound {g : Gauge} {R : Reference g} (Q : Theory R)
    {h : Test} (ht : Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0) :
    (∀ m : ℝ, Q.sector.HasGap m → m ≤ (Vacuum.detector Q.sector ht).edge) ∧
    ((Vacuum.detector Q.sector ht).edge = 0 → ¬ Q.Massive) := by
  have h1 : ∀ m : ℝ, Q.sector.HasGap m → m ≤ (Vacuum.detector Q.sector ht).edge := by
    intro m hm
    exact le_csSup (Vacuum.bounded Q.sector ht)
      (show m ∈ Vacuum.bounds Q.sector _ from hm.2 _ (Q.sector.centered _))
  refine ⟨h1, fun h0 hmass => ?_⟩
  obtain ⟨m, hm⟩ := Q.massive_iff.mp hmass
  have hle := h1 m hm
  rw [h0] at hle
  linarith [hm.1]

theorem theory_stress_conserved_inner {g : Gauge} {R : Reference g} (Q : Theory R)
    (j : Index) (f : Test) (v w : Q.fields.D) :
    ∑ i : Index, (sign i : ℂ) *
        inner ℂ (v : Q.H) (Q.fields.Φ (Q.stress.B i j) (partialTest i f) w : Q.H) = 0 := by
  have hzero : (∑ i : Index, (sign i : ℂ) • Q.fields.Φ (Q.stress.B i j) (partialTest i f) w : Q.fields.D) = 0 :=
    Q.stress.conserved j f w
  have hcoe : ((∑ i : Index, (sign i : ℂ) • Q.fields.Φ (Q.stress.B i j) (partialTest i f) w : Q.fields.D) : Q.H) = 0 := by
    rw [hzero]; rfl
  have hinner : inner ℂ (v : Q.H)
      ((∑ i : Index, (sign i : ℂ) • Q.fields.Φ (Q.stress.B i j) (partialTest i f) w : Q.fields.D) : Q.H) = 0 := by
    rw [hcoe, inner_zero_right]
  simpa only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right] using hinner

theorem kl_laplace_massive_decay {μ : Measure ℝ} {m L₀ L : ℝ} (k : ℕ)
    (hm : 0 < m) (hL : L₀ ≤ L)
    (hsupp : ∀ᵐ s ∂μ, m ^ 2 ≤ s)
    (hint₀ : Integrable (fun s => s ^ k * Real.exp (-L₀ * Real.sqrt s)) μ) :
    ∫ s, s ^ k * Real.exp (-L * Real.sqrt s) ∂μ ≤
      Real.exp (-(L - L₀) * m) * ∫ s, s ^ k * Real.exp (-L₀ * Real.sqrt s) ∂μ := by
  have hbound_ae : ∀ᵐ s ∂μ,
      s ^ k * Real.exp (-L * Real.sqrt s) ≤
        Real.exp (-(L - L₀) * m) * (s ^ k * Real.exp (-L₀ * Real.sqrt s)) := by
    filter_upwards [hsupp] with s hs
    have hs0 : 0 ≤ s := le_trans (sq_nonneg m) hs
    have hsqrt : m ≤ Real.sqrt s := by
      rw [← Real.sqrt_sq hm.le]
      exact Real.sqrt_le_sqrt hs
    have hexp_le : Real.exp (-L * Real.sqrt s) ≤
        Real.exp (-(L - L₀) * m) * Real.exp (-L₀ * Real.sqrt s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hs0 k)
    linarith [hmul, show s ^ k * (Real.exp (-(L - L₀) * m) * Real.exp (-L₀ * Real.sqrt s)) =
      Real.exp (-(L - L₀) * m) * (s ^ k * Real.exp (-L₀ * Real.sqrt s)) by ring]
  have hintL : Integrable (fun s => s ^ k * Real.exp (-L * Real.sqrt s)) μ := by
    refine (hint₀.const_mul (Real.exp (-(L - L₀) * m))).mono'
      (by fun_prop : Continuous fun s : ℝ => s ^ k * Real.exp (-L * Real.sqrt s)).aestronglyMeasurable ?_
    filter_upwards [hsupp, hbound_ae] with s hs hb
    have hs0 : 0 ≤ s := le_trans (sq_nonneg m) hs
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb
  rw [← integral_const_mul]
  exact integral_mono_ae hintL (hint₀.const_mul _) hbound_ae

theorem kl_laplace_massless_scale_invariant {L : ℝ} (hL : 0 < L) :
    (∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-L * Real.sqrt s)) = 10080 / L ^ 8 ∧
    L ^ 8 * (∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-L * Real.sqrt s)) = 10080 := by
  let P : ℝ → ℝ := fun u =>
    u ^ 7 + 7 * u ^ 6 + 42 * u ^ 5 + 210 * u ^ 4 + 840 * u ^ 3 + 2520 * u ^ 2 + 5040 * u + 5040
  let F : ℝ → ℝ := fun s => -(2 / L ^ 8) * Real.exp (-L * Real.sqrt s) * P (L * Real.sqrt s)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (s ^ 3 * Real.exp (-L * Real.sqrt s)) s := by
    intro s hs
    have hspos : 0 < s := hs
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hspos
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hspos.le
    have hu_deriv : HasDerivAt (fun x : ℝ => L * Real.sqrt x) (L / (2 * Real.sqrt s)) s := by
      have h1 := (Real.hasDerivAt_sqrt hspos.ne').const_mul L
      convert h1 using 1
      field_simp [hsqrt_pos.ne']
    have hexp_deriv : HasDerivAt (fun x : ℝ => Real.exp (-L * Real.sqrt x))
        (Real.exp (-L * Real.sqrt s) * -(L / (2 * Real.sqrt s))) s := by
      have harg : HasDerivAt (fun x : ℝ => -L * Real.sqrt x) (-(L / (2 * Real.sqrt s))) s := by
        have h1 := (Real.hasDerivAt_sqrt hspos.ne').const_mul (-L)
        convert h1 using 1
        field_simp [hsqrt_pos.ne']
      exact harg.exp
    have hP_deriv : ∀ u : ℝ, HasDerivAt P
        (7 * u ^ 6 + 42 * u ^ 5 + 210 * u ^ 4 + 840 * u ^ 3 + 2520 * u ^ 2 + 5040 * u + 5040) u := by
      intro u
      have h7 := (hasDerivAt_pow 7 u)
      have h6 := (hasDerivAt_pow 6 u).const_mul (7 : ℝ)
      have h5 := (hasDerivAt_pow 5 u).const_mul (42 : ℝ)
      have h4 := (hasDerivAt_pow 4 u).const_mul (210 : ℝ)
      have h3 := (hasDerivAt_pow 3 u).const_mul (840 : ℝ)
      have h2 := (hasDerivAt_pow 2 u).const_mul (2520 : ℝ)
      have h1 := (hasDerivAt_id' u).const_mul (5040 : ℝ)
      have h0 := hasDerivAt_const u (5040 : ℝ)
      have hsum := ((((((h7.add h6).add h5).add h4).add h3).add h2).add h1).add h0
      convert hsum using 1
      norm_num; ring
    have hPu_deriv : HasDerivAt (fun x : ℝ => P (L * Real.sqrt x))
        ((7 * (L * Real.sqrt s) ^ 6 + 42 * (L * Real.sqrt s) ^ 5 + 210 * (L * Real.sqrt s) ^ 4 +
          840 * (L * Real.sqrt s) ^ 3 + 2520 * (L * Real.sqrt s) ^ 2 + 5040 * (L * Real.sqrt s) + 5040) *
          (L / (2 * Real.sqrt s))) s := by
      simpa only [Function.comp_def] using (hP_deriv (L * Real.sqrt s)).comp s hu_deriv
    have hprod := (hexp_deriv.const_mul (-(2 / L ^ 8))).fun_mul hPu_deriv
    convert hprod using 1
    have hLne : L ≠ 0 := hL.ne'
    have hsrne : Real.sqrt s ≠ 0 := hsqrt_pos.ne'
    dsimp only [P]
    have hs3 : s ^ 3 = Real.sqrt s ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hsq]
    rw [hs3]
    field_simp [hLne, hsrne]
    ring
  have hcont : ContinuousAt F 0 := by unfold F P; fun_prop
  have hsqrt_top : Tendsto (fun s : ℝ => L * Real.sqrt s) atTop atTop := by
    have hsr : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
      calc
        b ≤ max 0 b := le_max_right _ _
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact Tendsto.const_mul_atTop hL hsr
  have hterm_zero : ∀ k : ℕ,
      Tendsto (fun s : ℝ => (L * Real.sqrt s) ^ k * Real.exp (-L * Real.sqrt s)) atTop (𝓝 0) := by
    intro k
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hsqrt_top
    refine h1.congr fun s => ?_
    simp only [Function.comp_def, neg_mul]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsum : Tendsto (fun s : ℝ =>
        (L * Real.sqrt s) ^ 7 * Real.exp (-L * Real.sqrt s) +
        7 * ((L * Real.sqrt s) ^ 6 * Real.exp (-L * Real.sqrt s)) +
        42 * ((L * Real.sqrt s) ^ 5 * Real.exp (-L * Real.sqrt s)) +
        210 * ((L * Real.sqrt s) ^ 4 * Real.exp (-L * Real.sqrt s)) +
        840 * ((L * Real.sqrt s) ^ 3 * Real.exp (-L * Real.sqrt s)) +
        2520 * ((L * Real.sqrt s) ^ 2 * Real.exp (-L * Real.sqrt s)) +
        5040 * ((L * Real.sqrt s) ^ 1 * Real.exp (-L * Real.sqrt s)) +
        5040 * ((L * Real.sqrt s) ^ 0 * Real.exp (-L * Real.sqrt s))) atTop (𝓝 0) := by
      simpa using (((((((hterm_zero 7).add ((hterm_zero 6).const_mul 7)).add
        ((hterm_zero 5).const_mul 42)).add ((hterm_zero 4).const_mul 210)).add
        ((hterm_zero 3).const_mul 840)).add ((hterm_zero 2).const_mul 2520)).add
        ((hterm_zero 1).const_mul 5040)).add ((hterm_zero 0).const_mul 5040)
    have hmul := hsum.const_mul (-(2 / L ^ 8))
    rw [mul_zero] at hmul
    refine hmul.congr fun s => ?_
    dsimp only [F, P]
    ring
  have hint : IntegrableOn (fun s : ℝ => s ^ 3 * Real.exp (-L * Real.sqrt s)) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hderiv
      (fun s hs => by have : 0 < s := hs; positivity) htend
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    hcont.continuousWithinAt hderiv hint htend
  have hF0 : F 0 = -(10080 / L ^ 8) := by
    dsimp only [F, P]
    simp only [Real.sqrt_zero, mul_zero, Real.exp_zero, zero_pow (by decide : 7 ≠ 0),
      zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0)]
    ring
  rw [hF0, sub_neg_eq_add, zero_add] at hval
  refine ⟨hval, ?_⟩
  rw [hval]
  field_simp [hL.ne']

end YMMassGap.RotationShear
