module

public import ym_mass_gap.strand.collar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The reference measure may contain arbitrary nonnegative boundary
amplitudes. The marks in separate windows need joint bounds, not independence. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Finset
namespace YMMassGap.Strand

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]

/-- A defect can be paid by decreasing a single plaquette coupling. -/
theorem witness {b s d : ℝ} (hb : 0 ≤ b) (hd : d ≤ s) :
    1 ≤ Real.exp (-(b*d/2)) * Real.exp (b*s/2) := by
  rw [← Real.exp_add,Real.one_le_exp_iff]
  nlinarith

/-- Keeping every mixed term is essential when the observables carry
unbounded boundary amplitudes. -/
theorem mixed (s : Finset ι) (D : ι → Ω → ℝ)
    {g p M : ℝ} (hg : 0 ≤ g)
    (hi : ∀ t ⊆ s, Integrable (fun x => ∏ i ∈ t, D i x) μ)
    (hm : ∀ t ⊆ s, (∫ x, ∏ i ∈ t, D i x ∂μ) ≤ M * p^t.card) :
    (∫ x, ∏ i ∈ s, (D i x + g) ∂μ) ≤ M * (p+g)^s.card := by
  have ex (x : Ω) : (∏ i ∈ s, (D i x + g)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, D i x) * g^(s \ t).card := by
    rw [prod_add]
    simp
  simp_rw [ex]
  rw [integral_finsetSum]
  · have c : (p+g)^s.card = ∑ t ∈ s.powerset, p^t.card * g^(s \ t).card := by
      simpa using prod_add (fun _ : ι => p) (fun _ : ι => g) s
    rw [c,mul_sum]
    apply sum_le_sum
    intro t ht
    rw [integral_mul_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm t (mem_powerset.mp ht)) (pow_nonneg hg _)
  · exact fun t ht => (hi t (mem_powerset.mp ht)).mul_const _

/-- Apply the mixed estimate to clipped endpoint diameters. -/
theorem windows (s : Finset ι) (D : ι → Ω → ℝ) (W : Ω → ℝ)
    {g p M : ℝ} (hg : 0 ≤ g)
    (hi : ∀ t ⊆ s, Integrable (fun x => ∏ i ∈ t, D i x) μ)
    (hm : ∀ t ⊆ s, (∫ x, ∏ i ∈ t, D i x ∂μ) ≤ M * p^t.card)
    (hw : Integrable W μ)
    (hc : ∀ x, W x ≤ ∏ i ∈ s, (D i x + g)) :
    (∫ x, W x ∂μ) ≤ M * (p+g)^s.card := by
  apply le_trans _ (mixed s D hg hi hm)
  apply integral_mono hw _ hc
  have ex (x : Ω) : (∏ i ∈ s, (D i x + g)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, D i x) * g^(s \ t).card := by
    rw [prod_add]; simp
  simp_rw [ex]
  exact integrable_finsetSum _ fun t ht => (hi t (mem_powerset.mp ht)).mul_const _

end YMMassGap.Strand
