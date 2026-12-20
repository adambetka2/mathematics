module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform shell estimates in stress-dilation.md. The finite measure μ
absorbs c⁻⁶ and has mass ρ. The variable y equals (c-1)tm. The first
moment below is t(m-h) times the denominator, the second is the first
numerator of t²R. No lower bound on m is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
namespace YMMassGap.DilationBounds

theorem first (y : ℝ) : y * exp (-y) ≤ exp (-1) := by
  have a : y ≤ exp (y-1) := by linarith [add_one_le_exp (y-1)]
  refine (mul_le_mul_of_nonneg_right a (exp_pos (-y)).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem second (y : ℝ) (hy : 0 ≤ y) : y^2 * exp (-y) ≤ 4 * exp (-1)^2 := by
  have e : y^2 * exp (-y) = 4 * ((y/2) * exp (-(y/2)))^2 := by
    rw [mul_pow, sq (exp _), ← exp_add, show -(y/2) + -(y/2) = -y by ring]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (first _) 2) (by norm_num)

theorem normalized {a b d ρ : ℝ} (h : ρ < 1) (ha : a ≤ ρ) (hr : 0 ≤ ρ)
    (hb : 0 ≤ b) (bmax : b ≤ exp (-1)*ρ) (hd : 0 ≤ d)
    (dmax : d ≤ 4 * exp (-1)^2*ρ) :
    0 ≤ b/(1-a) ∧ b/(1-a) ≤ exp (-1)*ρ/(1-ρ) ∧
    0 ≤ d/(1-a) + (b/(1-a))^2 ∧
    d/(1-a) + (b/(1-a))^2 ≤ 4 * exp (-1)^2*ρ/(1-ρ)^2 := by
  have p := sub_pos.mpr h
  have q := sub_le_sub_left ha 1
  have s := p.trans_le q
  have u := div_nonneg hb s.le
  have v := div_le_div₀ (by positivity) bmax p q
  refine ⟨u,v,add_nonneg (div_nonneg hd s.le) (sq_nonneg _), ?_⟩
  refine (add_le_add (div_le_div₀ (by positivity) dmax p q)
    (pow_le_pow_left₀ u v 2)).trans ?_
  field_simp
  nlinarith only [sq_nonneg ρ]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem uniform (y : X → ℝ) (my : Measurable y) (hy : ∀ q, 0 ≤ y q)
    (small : μ.real Set.univ < 1) :
    let ρ := μ.real Set.univ
    let a := ∫ q, exp (-y q) ∂μ
    let b := ∫ q, y q * exp (-y q) ∂μ
    let d := ∫ q, y q ^ 2 * exp (-y q) ∂μ
    0 ≤ b/(1-a) ∧ b/(1-a) ≤ exp (-1)*ρ/(1-ρ) ∧
    0 ≤ d/(1-a) + (b/(1-a))^2 ∧
    d/(1-a) + (b/(1-a))^2 ≤ 4 * exp (-1)^2*ρ/(1-ρ)^2 := by
  have cap (f : X → ℝ) (mf : Measurable f) (hf : ∀ q, 0 ≤ f q)
      (c : ℝ) (hc : ∀ q, f q ≤ c) : (∫ q, f q ∂μ) ≤ c * μ.real Set.univ := by
    have i : Integrable f μ := (integrable_const c).mono' mf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs,abs_of_nonneg (hf q)]; exact hc q)
    simpa [integral_const,mul_comm] using integral_mono i (integrable_const c) hc
  intro ρ a b d
  apply normalized small _ measureReal_nonneg
  · exact integral_nonneg fun q => mul_nonneg (hy q) (exp_pos _).le
  · exact cap _ (by fun_prop) (fun q => mul_nonneg (hy q) (exp_pos _).le) _ (fun q => first _)
  · exact integral_nonneg fun q => by positivity
  · exact cap _ (by fun_prop) (fun q => by positivity) _ (fun q => second _ (hy q))
  · simpa [a] using cap (fun q => exp (-y q)) (by fun_prop) (fun q => (exp_pos _).le)
      1 (fun q => exp_le_one_iff.mpr (neg_nonpos.mpr (hy q)))

theorem mixture [IsProbabilityMeasure μ] (x z : X → ℝ)
    (ix : Integrable x μ) (ix2 : Integrable (fun q => x q ^ 2) μ) (iz : Integrable z μ) :
    let m := ∫ q, x q ∂μ
    m^2 - (∫ q, z q ∂μ) =
      (∫ q, x q ^ 2 - z q ∂μ) - ∫ q, (x q - m)^2 ∂μ := by
  intro m
  have e (q : X) : (x q - m)^2 = x q^2 - 2*m*x q + m^2 := by ring
  simp_rw [e]
  rw [integral_sub ix2 iz,
    integral_add (f := fun q => x q^2 - 2*m*x q)
      (ix2.sub (ix.const_mul (2*m))) (integrable_const _),
    integral_sub ix2 (ix.const_mul (2*m)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  unfold m
  ring

/-- The measure is the pushforward of the weighted dilation variable.
Only positive times occur in the recursion. -/
def iterate (c : X → ℝ) (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F
  | n+1 => fun t => ∫ q, iterate c F n (c q * t) ∂μ

theorem reconstruction (c : X → ℝ) (F : ℝ → ℝ) (hc : ∀ q, 1 ≤ c q)
    (pos : ∀ t, 0 < t → 0 ≤ F t)
    (mono : ∀ t u, 0 < t → t ≤ u → F u ≤ F t)
    (ints : ∀ n t, 0 < t → Integrable (fun q => iterate μ c F n (c q * t)) μ)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    let Q := fun u => F u - iterate μ c F 1 u
    let r := iterate μ c F n t
    F t - (∑ j ∈ Finset.range n, iterate μ c Q j t) = r ∧
    0 ≤ r ∧ r ≤ μ.real Set.univ ^ n * F t := by
  intro Q r
  have up (u : ℝ) (hu : 0 < u) (q : X) : u ≤ c q * u :=
    le_mul_of_one_le_left hu.le (hc q)
  have diff (j : ℕ) (u : ℝ) (hu : 0 < u) :
      iterate μ c Q j u = iterate μ c F j u - iterate μ c F (j+1) u := by
    induction j generalizing u with
    | zero => rfl
    | succ j ih =>
      change (∫ q, iterate μ c Q j (c q * u) ∂μ) =
        (∫ q, iterate μ c F j (c q * u) ∂μ) - ∫ q, iterate μ c F (j+1) (c q * u) ∂μ
      rw [← integral_sub (ints j u hu) (ints (j+1) u hu)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => ih _ (hu.trans_le (up u hu q)))
  constructor
  · simp_rw [fun j => diff j t ht]
    rw [Finset.sum_range_sub']
    change F t - (F t - r) = r
    ring
  · unfold r
    induction n generalizing t with
    | zero => exact ⟨pos t ht, by simp [iterate]⟩
    | succ n ih =>
      rw [iterate]
      constructor
      · exact integral_nonneg fun q => (ih _ (ht.trans_le (up t ht q))).1
      · have step (q : X) : iterate μ c F n (c q*t) ≤ μ.real Set.univ ^ n * F t :=
          (ih _ (ht.trans_le (up t ht q))).2.trans
            (mul_le_mul_of_nonneg_left (mono _ _ ht (up t ht q)) (by positivity))
        refine (integral_mono (ints n t ht) (integrable_const _) step).trans_eq ?_
        rw [integral_const,smul_eq_mul,pow_succ]
        ring

end YMMassGap.DilationBounds
