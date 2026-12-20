module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import ym_mass_gap.quantum_rigidity.bridge_loss

/-!
The moment variant of stress-shortening.md §2. Use the measure with density
p_{T+s}² and f = |BP^s / p_{T+s}|². E is the adverse set of (1).
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace YMMassGap.BridgeHolder
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {p L J : ℝ} {E : Set X} {f : X → ℝ}

omit [IsFiniteMeasure μ] in
theorem moment_sq {u : X → ℂ}
    (bound : (∫ x, ‖u x‖ ^ p ∂μ) ^ (1 / p) ≤ L) :
    (∫ x, (‖u x‖^2) ^ (p/2) ∂μ) ^ (1 / (p/2)) ≤ L^2 := by
  have a (x : X) : (‖u x‖^2) ^ (p/2) = ‖u x‖ ^ p := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _), show (↑(2:ℕ):ℝ) * (p/2) = p by push_cast; ring]
  simp_rw [a]
  have n : 0 ≤ ∫ x, ‖u x‖ ^ p ∂μ := integral_nonneg fun x => by positivity
  rw [show 1 / (p/2) = (1/p) * (↑(2:ℕ):ℝ) by push_cast; ring, Real.rpow_mul_natCast n]
  exact pow_le_pow_left₀ (by positivity) bound 2

theorem uniform_arm {r s : ℕ} (hr : 0 < r) {C : ℝ} (A : ℕ → ℝ)
    (pos : ∀ i, 0 < A i)
    (convex : ∀ i, 2 * log (A (i+1)) ≤ log (A i) + log (A (i+2)))
    (control : A 0 ≤ C * A r) :
    (A r - A (r+s)) / A r ≤ (s:ℝ) / r * log C := by
  have a := BridgeLoss.propagate A pos convex (s := s) hr control
  rw [mul_div_cancel_right₀ _ (pos r).ne'] at a
  rw [div_le_iff₀ (pos r)]
  linarith

theorem tail (hp : 2 < p) (hJ : 0 ≤ J) (m : MeasurableSet E)
    (nn : ∀ x, 0 ≤ f x) (lp : MemLp f (ENNReal.ofReal (p/2)) μ)
    (moment : (∫ x, f x ^ (p/2) ∂μ) ^ (1 / (p/2)) ≤ L^2)
    (mass : μ.real E ≤ J^2) :
    (∫ x in E, f x ∂μ) ≤ L^2 * J ^ (2 - 4/p) := by
  let q := Real.conjExponent (p/2)
  have hc : (p/2).HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hq : 0 < q := by unfold q Real.conjExponent; exact div_pos (by linarith) (by linarith)
  let g := E.indicator (fun _ => (1:ℝ))
  have hg : MemLp g (ENNReal.ofReal q) μ := (memLp_const (1:ℝ)).indicator m.nullMeasurableSet
  have n : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have a := integral_mul_le_Lp_mul_Lq_of_nonneg hc (Filter.Eventually.of_forall nn) n lp hg
  have u (x : X) : f x * g x = E.indicator f x := by
    by_cases h : x ∈ E <;> simp [g,h]
  have v (x : X) : g x ^ q = g x := by
    by_cases h : x ∈ E <;> simp [g,h,Real.zero_rpow hq.ne']
  simp_rw [u, v, integral_indicator m] at a
  have b : (∫ x, g x ∂μ) = μ.real E := by simp [g, integral_indicator m]
  rw [b] at a
  apply a.trans
  apply mul_le_mul moment _ (by positivity) (sq_nonneg _)
  apply (Real.rpow_le_rpow (by positivity) mass (by positivity : 0 ≤ 1/q)).trans
  rw [← Real.rpow_natCast_mul hJ]
  have r : 1 / (p/2) + 1 / q = 1 := by simpa using hc.one_div_add_one_div
  rw [show (2:ℕ) * (1/q) = (2:ℝ) - 4/p by push_cast; rw [div_div_eq_mul_div] at r; rw [show 1/q = 1 - 1*2/p by linarith]; ring]

theorem far_pin (hp : 2 < p) (hJ : 0 ≤ J) (m : MeasurableSet E)
    (nn : ∀ x, 0 ≤ f x) (lp : MemLp f (ENNReal.ofReal (p/2)) μ)
    (moment : (∫ x, f x ^ (p/2) ∂μ) ^ (1 / (p/2)) ≤ L^2)
    (mass : μ.real E ≤ J^2)
    (w : X → ℝ) (A : ℕ → ℝ) {δ N G Z : ℝ} {r s : ℕ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : 0 < r)
    (hn : 0 < N) (hz : 0 < Z)
    (hw : ∀ x, 0 ≤ w x) (good : ∀ x ∉ E, 1-δ ≤ w x)
    (iG : Integrable (fun x => f x * w x) μ)
    (pos : ∀ i, 0 < A i)
    (convex : ∀ i, 2 * log (A (i+1)) ≤ log (A i) + log (A (i+2)))
    (dec : A r ≤ A 0)
    (initial : A r = N * Z) (moved : A (r+s) = ∫ x, f x ∂μ)
    (projected : G * Z = ∫ x, f x * w x ∂μ) :
    (N-G)/N ≤ δ + (s:ℝ)/r * log (A 0/(N*Z)) + L^2*J^(2-4/p)/(N*Z) := by
  have cap := tail hp hJ m nn lp moment mass
  have i : Integrable f μ := lp.integrable (by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ p/2)]
    linarith)
  have compare : (1-δ)*(A (r+s) - L^2*J^(2-4/p)) ≤ G * Z := by
    rw [moved, projected]
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left cap _) (sub_nonneg.mpr hd'))
    rw [← integral_indicator m, ← integral_sub i (i.indicator m), ← integral_const_mul]
    apply integral_mono ((i.sub (i.indicator m)).const_mul _) iG
    intro x
    by_cases h : x ∈ E
    · simpa [h] using mul_nonneg (nn x) (hw x)
    simpa [h,mul_comm] using mul_le_mul_of_nonneg_left (good x h) (nn x)
  have e := BridgeLoss.propagate A pos convex (s := s) hr le_rfl
  have l := Real.log_nonneg ((one_le_div (pos r)).mpr dec)
  have g := BridgeShortening.far hd'
    (mul_nonneg (pos r).le (mul_nonneg (by positivity : 0 ≤ (s:ℝ)/r) l))
    e compare (by positivity) hd
  rw [initial] at g
  apply le_of_mul_le_mul_left _ (mul_pos hn hz)
  convert g using 1 <;> field_simp

end YMMassGap.BridgeHolder
