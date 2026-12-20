module

public import ym_mass_gap.windows.detector

/-! The two bounds for the same finite linear combination of readings.
The weights are chosen before either spectral measure is given. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Polynomial Polynomial.Chebyshev Finset Filter Topology
namespace YMMassGap.Windows
variable {n j : ℕ} {x h t : ℝ}

open MeasureTheory
variable {D : ℕ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem stress_test (hh : 0 < h) (hs : h ≤ 1/2) (scale : h*D = 1)
    (gain : 2 ≤ cosh (n * √h)) :
    ∃ P : ℝ[X], P.natDegree ≤ 10*n ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1) →
        μ.real (Set.Ici (exp (-(h/2)))) * (1 + cosh (n * √h)) ≤ scan (10*n) P (moment μ)) ∧
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) (exp (-h))) →
        ∀ B : ℝ, (∀ j < D, ((j:ℝ)+1)^8 * h^8 * moment ν j ≤ B) →
        scan (10*n) P (moment ν) ≤ 4 * 48^9 * B) := by
  obtain ⟨P,deg,good⟩ := detector hh hs scale gain
  refine ⟨P,deg,?_,?_⟩
  · intro μ _ supp
    obtain ⟨int,eq⟩ := scan_eq supp deg
    let A := Set.Ici (exp (-(h/2)))
    let c := 1 + cosh (n * √h)
    have ha : MeasurableSet A := measurableSet_Ici
    have le : ∀ᵐ z ∂μ, A.indicator (fun _ => c) z ≤ P.eval z := by
      filter_upwards [supp] with z hz
      by_cases a : z ∈ A
      · rw [Set.indicator_of_mem a]
        exact (good z hz).2.1 a
      · rw [Set.indicator_of_notMem a]
        exact (good z hz).1
    have z := integral_mono_ae ((integrable_const c).indicator ha) int le
    rw [integral_indicator_const _ ha,smul_eq_mul,eq] at z
    exact z
  · intro ν _ gap B growth
    have supp : ∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) 1 :=
      gap.mono fun _ hz => ⟨hz.1,hz.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hh.le))⟩
    obtain ⟨int,eq⟩ := scan_eq supp deg
    obtain ⟨im,bound⟩ := majorant_bound hh scale supp growth
    have cmp : ∀ᵐ z ∂ν, P.eval z ≤ 4 * 48^9 * majorant D h z := by
      filter_upwards [supp,gap] with z a b
      exact (good z a).2.2 b.2
    have u := integral_mono_ae int (im.const_mul (4*48^9)) cmp
    rw [eq,integral_const_mul] at u
    exact u.trans (mul_le_mul_of_nonneg_left bound (by norm_num))

/-- If two spectra with and without a putative threshold have matching
samples, there is a uniform upper bound on the hidden weight. No factor
of D⁸ survives. -/
theorem stress_separation (hh : 0 < h) (hs : h ≤ 1/2) (scale : h*D = 1)
    (gain : 2 ≤ cosh (n * √h))
    (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1)
    (gap : ∀ᵐ z ∂ν, z ∈ Set.Icc (0:ℝ) (exp (-h)))
    {B : ℝ} (growth : ∀ j < D, ((j:ℝ)+1)^8 * h^8 * moment ν j ≤ B)
    (data : ∀ j ≤ 10*n, moment μ j = moment ν j) :
    μ.real (Set.Ici (exp (-(h/2)))) * (1 + cosh (n * √h)) ≤ 4 * 48^9 * B := by
  obtain ⟨P,_,l,r⟩ := stress_test hh hs scale gain
  have eq : scan (10*n) P (moment μ) = scan (10*n) P (moment ν) :=
    sum_congr rfl fun j hj => by rw [data j (mem_range_succ_iff.mp hj)]
  exact (l μ supp).trans (eq.le.trans (r ν gap B growth))

/-- A direct time-domain consequence for an arbitrary finite spectral
measure. The early measurements need not determine the measure. -/
theorem tail (h : ℝ) (supp : ∀ᵐ z ∂μ, z ∈ Set.Icc (0:ℝ) 1) (a j : ℕ) :
    moment μ (a+j) ≤ μ.real (Set.Ici (exp (-(h/2)))) + exp (-(h/2)*j) * moment μ a := by
  let A := Set.Ici (exp (-(h/2)))
  have ha : MeasurableSet A := measurableSet_Ici
  let b := exp (-(h/2)*j)
  have bd : ∀ᵐ z ∂μ, z^(a+j) ≤ A.indicator (fun _ => (1:ℝ)) z + b*z^a := by
    filter_upwards [supp] with z hz
    by_cases v : z ∈ A
    · rw [Set.indicator_of_mem v]
      exact (pow_le_one₀ hz.1 hz.2).trans (le_add_of_nonneg_right
        (mul_nonneg (exp_pos _).le (pow_nonneg hz.1 a)))
    · have l : z ≤ exp (-(h/2)) := le_of_not_ge v
      rw [Set.indicator_of_notMem v,zero_add,pow_add,mul_comm (z^a)]
      unfold b
      rw [mul_comm (-(h/2)),exp_natCast_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.1 l j) (pow_nonneg hz.1 a)
  have w := (integrable_const (1:ℝ) (μ:=μ)).indicator ha
  have r := (power_int supp a).const_mul b
  have e := integral_mono_ae (power_int supp (a+j)) (w.add r) bd
  simp only [Pi.add_apply] at e
  rw [integral_add w r,integral_indicator_const _ ha,smul_eq_mul,mul_one,integral_const_mul] at e
  exact e

end YMMassGap.Windows
