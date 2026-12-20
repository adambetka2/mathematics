module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Amplification by parity of independent replicas

Formalization of ym/notes/wightman/shift-bits.md §4. A single disagreement
event may include a fresh random translation in its probability space.
Conditioning on a shared shift instead applies the formula separately
at each shift. For the window error we need only a union bound.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Finset Real
namespace YMMassGap.Replica

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def sign (S : Set X) (x : X) := 1 - 2 * S.indicator (fun _ => (1:ℝ)) x

omit [MeasurableSpace X] in
theorem sign_sq (S : Set X) (x : X) : sign S x ^ 2 = 1 := by
  by_cases h : x ∈ S <;> norm_num [sign, h]

theorem sign_mean {S : Set X} (hs : MeasurableSet S) :
    (∫ x, sign S x ∂μ) = 1 - 2 * μ.real S := by
  unfold sign
  rw [integral_sub (integrable_const _) (((integrable_const (1:ℝ)).indicator hs).const_mul 2),
    integral_const_mul, integral_indicator hs]
  simp [measureReal_def]

def copies (k : ℕ) := Measure.pi (fun _ : Fin k => μ)

def vote (S : Set X) {k : ℕ} (x : Fin k → X) := ∏ i, sign S (x i)

def odd (S : Set X) (k : ℕ) := {x : Fin k → X | vote S x = -1}

theorem measurable_odd {S : Set X} (hs : MeasurableSet S) (k : ℕ) :
    MeasurableSet (odd S k) := by
  have sm : Measurable (sign S) :=
    measurable_const.sub (measurable_const.mul (measurable_const.indicator hs))
  exact measurableSet_eq_fun
    (Finset.measurable_prod _ fun i _ => sm.comp (measurable_pi_apply i)) measurable_const

theorem parity {S : Set X} (hs : MeasurableSet S) (k : ℕ) :
    (copies μ k).real (odd S k) = (1 - (1-2*μ.real S)^k)/2 := by
  have eq (x : Fin k → X) : sign (odd S k) x = vote S x := by
    have h : vote S x ^ 2 = 1 := by
      simp only [vote, ← prod_pow, sign_sq, prod_const_one]
    rcases sq_eq_one_iff.mp h with e|e
    · have a : x ∉ odd S k := by norm_num [odd,e]
      simp only [sign, Set.indicator_of_notMem a, mul_zero, sub_zero, e]
    · have a : x ∈ odd S k := e
      rw [e, sign, Set.indicator_of_mem a]
      norm_num
  have : IsProbabilityMeasure (copies μ k) := by unfold copies; infer_instance
  have h := sign_mean (copies μ k) (measurable_odd hs k)
  simp_rw [eq] at h
  have p : (∫ x, vote S x ∂copies μ k) = (1-2*μ.real S)^k := by
    unfold vote copies
    rw [integral_fintype_prod_eq_pow (sign S), Fintype.card_fin, sign_mean μ hs]
  linarith only [h,p]

/-- At every time the local error is contained in the same window event.
Any number of times can be covered, provided the parity failure is measurable. -/
theorem window {I : Type*} (k : ℕ) {bad : Set X} (hb : MeasurableSet bad)
    {f g : I → X → ℝ} (agree : ∀ i x, x ∉ bad → f i x = g i x) :
    (copies μ k).real {x | ∃ i, (∏ j, f i (x j)) ≠ ∏ j, g i (x j)} ≤
      k * μ.real bad := by
  have : IsProbabilityMeasure (copies μ k) := by unfold copies; infer_instance
  let E (j : Fin k) := {x : Fin k → X | x j ∈ bad}
  have eq (j : Fin k) : (copies μ k).real (E j) = μ.real bad := by
    simp only [E, copies, measureReal_def]
    exact congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin k => μ) j).measure_preimage
      hb.nullMeasurableSet)
  apply le_trans _ (show (copies μ k).real (⋃ j, E j) ≤ k * μ.real bad by
    apply (measureReal_iUnion_fintype_le E).trans
    simp [eq])
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro x ⟨i,hi⟩
  by_contra h
  exact hi (prod_congr rfl fun j _ => agree i (x j) fun hx => h (Set.mem_iUnion.mpr ⟨j,hx⟩))

/-- If q is the average of orbit fractions a, the difference between
2q(1-q) and average disagreement is twice their variance. -/
theorem orbit {a : X → ℝ} (hi : Integrable a μ) (hs : Integrable (fun x => a x ^ 2) μ)
    {q D : ℝ} (mean : (∫ x, a x ∂μ) = q)
    (disagree : (∫ x, 2*a x*(1-a x) ∂μ) = D) :
    D ≤ 2*q*(1-q) := by
  have v : q^2 ≤ ∫ x, a x ^ 2 ∂μ := by
    have z : 0 ≤ ∫ x, a x^2 - 2*q*a x + q^2 ∂μ := by
      apply integral_nonneg
      intro x
      change 0 ≤ a x^2 - 2*q*a x + q^2
      linarith only [sq_nonneg (a x-q)]
    have hsub : Integrable (fun x => a x^2 - 2*q*a x) μ := hs.sub (hi.const_mul _)
    rw [integral_add hsub (integrable_const _),
      integral_sub hs (hi.const_mul _), integral_const_mul, mean] at z
    simp at z
    linarith
  have e : (fun x => 2*a x*(1-a x)) = fun x => 2*a x - 2*a x^2 := by funext x; ring
  rw [e, integral_sub (hi.const_mul _) (hs.const_mul _), integral_const_mul,
    integral_const_mul, mean] at disagree
  linarith only [disagree,v]

theorem power_bound {x c : ℝ} (hx : 0 ≤ x) (h : x ≤ 1-c) (k : ℕ) :
    x^k ≤ exp (-(k:ℝ)*c) := by
  rw [neg_mul, ← mul_neg, exp_natCast_mul]
  exact pow_le_pow_left₀ hx (by linarith only [h,add_one_le_exp (-c)]) k

/-- Both amplification inequalities, with the integer ceiling retained. -/
theorem amplify {D q L : ℝ} (hd : 0 < D) (hl : 0 ≤ L)
    (orbitBound : D ≤ 2*q*(1-q)) :
    let k := ⌈L/D⌉₊
    (1-exp (-2*L))/2 ≤ (1-(1-2*D)^k)/2 ∧
    |1-2*q|^k ≤ exp (-L) ∧ (k:ℝ)*D ≤ L+1 := by
  let k := ⌈L/D⌉₊
  have lo : L ≤ k*D := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hi : (k:ℝ)*D < L+D := by
    have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hl hd.le)) hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at b
    exact b
  have half : D ≤ 1/2 := by linarith only [orbitBound,sq_nonneg (2*q-1)]
  have bias : |1-2*q| ≤ 1-D := by
    rw [abs_le]
    constructor <;> linarith only [orbitBound,sq_nonneg q,sq_nonneg (1-q)]
  refine ⟨?_,?_,by change (k:ℝ)*D ≤ _; linarith⟩
  · have b := power_bound (by linarith : 0 ≤ 1-2*D) (le_refl _) k
    have c := b.trans (exp_le_exp.mpr (by linarith only [lo] :
      -(k:ℝ)*(2*D) ≤ -2*L))
    exact div_le_div_of_nonneg_right (sub_le_sub_left c _) (by norm_num)
  · exact (power_bound (abs_nonneg _) bias k).trans (exp_le_exp.mpr (by linarith only [lo]))

theorem error_budget {D L ε : ℝ} (hd : 0 < D) (hl : 0 ≤ L) (he : 0 ≤ ε)
    {q : ℝ} (orbitBound : D ≤ 2*q*(1-q)) {bad : Set X} (hb : MeasurableSet bad)
    (small : μ.real bad ≤ ε*D) {I : Type*} {f g : I → X → ℝ}
    (agree : ∀ i x, x ∉ bad → f i x = g i x) :
    (copies μ ⌈L/D⌉₊).real {x | ∃ i, (∏ j, f i (x j)) ≠ ∏ j, g i (x j)} ≤ (L+1)*ε := by
  apply (window μ _ hb agree).trans
  apply (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans
  rw [mul_comm ε D, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (amplify hd hl orbitBound).2.2 he

/-- Shared translation. Conditional on j the replicas still have
product law, but they now all see the same event S j. -/
theorem shared {J : Type*} [Fintype J] (w : J → ℝ)
    (S : J → Set X) (hs : ∀ j, MeasurableSet (S j)) (k : ℕ) :
    ∑ j, w j * (copies μ k).real (odd (S j) k) =
      ∑ j, w j * ((1-(1-2*μ.real (S j))^k)/2) := by
  exact sum_congr rfl fun j _ => by rw [parity μ (hs j)]

/-- Independent shifts, with all the randomness of one shift already
included in μ. -/
theorem independent {S : Set X} (hs : MeasurableSet S) {q L : ℝ} (hl : 0 ≤ L)
    (hd : 0 < μ.real S) (ho : μ.real S ≤ 2*q*(1-q)) :
    (1-exp (-2*L))/2 ≤ (copies μ ⌈L/μ.real S⌉₊).real (odd S ⌈L/μ.real S⌉₊) := by
  rw [parity μ hs]
  exact (amplify hd hl ho).1

end YMMassGap.Replica
