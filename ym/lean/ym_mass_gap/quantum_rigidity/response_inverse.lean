module

public import ym_mass_gap.quantum_rigidity.response_field
public import Mathlib.Tactic.NoncommRing

/-!
# Measurable coefficients without a uniform inverse estimate

For stress-response.md (2), only G H G = G matters. Eliminate a row
with its conjugate divided by the squared row norm. Division by zero
gives zero, so the resulting choice is measurable even across rank jumps.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace YMMassGap.ResponseInverse

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

private def pivot [DecidableEq ι] (G : Matrix ι ι ℂ) (i : ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b => if b = i then conj (G i a) / (∑ j, ‖G i j‖^2 : ℝ) else 0

private theorem clear [DecidableEq ι] (G : Matrix ι ι ℂ) (i b : ι) :
    (G - G * pivot G i * G) i b = 0 := by
  by_cases h : ∀ j, G i j = 0
  · simp [Matrix.mul_apply, h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hp : 0 < ∑ j, ‖G i j‖^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr hj) 2⟩
  have e : (G * pivot G i) i i = 1 := by
    simp only [Matrix.mul_apply, pivot, of_apply, ite_true, ← mul_div_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← sum_div, ← Complex.ofReal_sum]
    exact div_self (by exact_mod_cast hp.ne')
  rw [Matrix.sub_apply, Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i), e,
    one_mul, sub_self]
  intro j _ hj
  simp [Matrix.mul_apply, pivot, hj]

private def Entries (G : X → Matrix ι ι ℂ) := ∀ i j, Measurable (fun x => G x i j)

private theorem Entries.prod {G H : X → Matrix ι ι ℂ} (g : Entries G) (h : Entries H) :
    Entries (fun x => G x * H x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ => (g i k).mul (h k j)

private theorem eliminate (s : Finset ι) (G : X → Matrix ι ι ℂ) (g : Entries G)
    (support : ∀ i ∉ s, ∀ x j, G x i j = 0) :
    ∃ H : X → Matrix ι ι ℂ, Entries H ∧ ∀ x, G x * H x * G x = G x := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty =>
    refine ⟨fun _ => 0, fun _ _ => measurable_const, fun x => ?_⟩
    have e : G x = 0 := Matrix.ext fun i j => support i (notMem_empty _) x j
    rw [e, zero_mul, zero_mul]
  | @insert i s hi ih =>
    let P := fun x => pivot (G x) i
    have p : Entries P := by
      intro a b
      by_cases h : b = i
      · simp only [P, pivot, of_apply, h, ite_true]
        apply Measurable.div
        · exact Complex.continuous_conj.measurable.comp (g i a)
        · exact Complex.continuous_ofReal.measurable.comp
            (Finset.measurable_fun_sum _ fun j _ => (g i j).norm.pow_const 2)
      · simp [P, pivot, h]
    let B := fun x => G x - G x * P x * G x
    have m : Entries B := fun a b => (g a b).sub (((g.prod p).prod g) a b)
    have z : ∀ a ∉ s, ∀ x b, B x a b = 0 := by
      intro a ha x b
      by_cases e : a = i
      · subst a; exact clear _ _ _
      · have row := support a (by simp [e,ha]) x
        simp [B, Matrix.mul_apply, row]
    obtain ⟨H,mh,inv⟩ := ih B m z
    refine ⟨fun x => P x + (1 - P x * G x) * H x * (1 - G x * P x), ?_, ?_⟩
    · have l : Entries (fun x => 1 - P x * G x) :=
        fun a b => measurable_const.sub ((p.prod g) a b)
      have r : Entries (fun x => 1 - G x * P x) :=
        fun a b => measurable_const.sub ((g.prod p) a b)
      exact fun a b => (p a b).add (((l.prod mh).prod r) a b)
    · intro x
      calc
        _ = G x * P x * G x + B x * H x * B x := by unfold B; noncomm_ring
        _ = _ := by rw [inv]; unfold B; abel

theorem inverse (G : X → Matrix ι ι ℂ) (g : ∀ i j, Measurable (fun x => G x i j)) :
    ∃ H : X → Matrix ι ι ℂ, (∀ i j, Measurable (fun x => H x i j)) ∧
      ∀ x, G x * H x * G x = G x :=
  eliminate univ G g (by simp)

open StressResponse ResponseField
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Z : X → ι → E} {A : X → E} {μ : Measure X}

/-- Formula (2). The displayed value can use any pointwise generalized
inverse. A separate measurable choice attains it. -/
theorem optimal (hz : ∀ i, Measurable (fun x => Z x i))
    (ha : Measurable A) (hi : MemLp A 2 μ) (H : X → Matrix ι ι ℂ)
    (inv : ∀ x, gram (Z x) * H x * gram (Z x) = gram (Z x)) :
    IsGreatest {r | ∃ v : X → ι → ℂ, Measurable v ∧ MemLp (field Z v) 2 μ ∧
      ratio μ A (field Z v) = r}
      (2 * ∫ x, (pair (response (Z x) (A x)) (H x *ᵥ response (Z x) (A x))).re ∂μ) := by
  obtain ⟨J,mj,j⟩ := inverse (fun x => gram (Z x)) fun i k =>
    (continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp ((hz i).prodMk (hz k))
  have h := ResponseField.maximum hz ha hi J mj j
  simp_rw [fun x => quadratic (Z x) (A x) (J x) (j x)] at h
  simp_rw [fun x => quadratic (Z x) (A x) (H x) (inv x)]
  exact h

end YMMassGap.ResponseInverse
