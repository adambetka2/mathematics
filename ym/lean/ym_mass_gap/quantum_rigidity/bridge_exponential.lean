module

public import ym_mass_gap.quantum_rigidity.bridge_grid
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
Scalar exponential interpolation for stress-shortening.md §4.
Expand around the base length m. The refinement has 4pv ≤ m eventually
at every fixed order p, so the Taylor errors fit in the exponential decay.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real Finset
namespace YMMassGap.BridgeExponential
open BridgeGrid

theorem remainder (x : ℝ) (p : ℕ) :
    |exp x - ∑ j ∈ range p, x ^ j / j.factorial| ≤ |x|^p * exp |x| := by
  have a := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) p
  have c : (∑ j ∈ range p, (x:ℂ)^j / j.factorial) =
      ((∑ j ∈ range p, x^j / j.factorial : ℝ):ℂ) := by simp
  rw [← Complex.ofReal_exp, c, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at a
  exact a

theorem reproduce {p j : ℕ} (hj : j < p) (x : ℝ) :
    ∑ i ∈ range p, coeff p i x * (i:ℝ)^j = (-x)^j := by
  simpa using exact_poly (p := p) (Polynomial.X ^ j) (by simpa using hj) x

def poly (p : ℕ) (d t : ℝ) := ∑ j ∈ range p, (d*t)^j / j.factorial

theorem expand (p : ℕ) (d x : ℝ) :
    ∑ i ∈ range p, coeff p i x * poly p d i = poly p d (-x) := by
  unfold poly
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mul_pow, ← reproduce (mem_range.mp hj), mul_sum, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_pow]
  ring

theorem absorb {p : ℕ} (hp : 0 < p) {m v E : ℝ} (hm : 0 < m)
    (hv : 0 ≤ v) (he : 0 ≤ E) (small : 4*p*v ≤ m)
    {t : ℝ} (ht : |t| ≤ p) :
    exp (-m*E) * |exp (-v*E*t) - poly p (-v*E) t| ≤
      (4*(p:ℝ)^2)^p * (v/m)^p * exp (-m*E/2) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have a : |(-v)*E*t| ≤ v*E*p := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hv, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have b : v*E*p ≤ m*E/4 := by linarith only [mul_le_mul_of_nonneg_right small he]
  have c : v*E*p ≤ (4*(p:ℝ)^2)*(v/m)*exp (m*E/(4*p)) := by
    have le : m*E/(4*p) ≤ exp (m*E/(4*p)) := by linarith [add_one_le_exp (m*E/(4*p))]
    apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 4*(p:ℝ)^2*(v/m)))
    apply le_of_eq
    field_simp
  apply (mul_le_mul_of_nonneg_left (remainder (-v*E*t) p) (exp_pos (-m*E)).le).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) (a.trans c) p)
    (exp_le_exp.mpr (a.trans b)) (by positivity) (by positivity)) (exp_pos _).le)
  rw [mul_pow, mul_pow, ← exp_natCast_mul,
    show (p:ℝ) * (m*E/(4*p)) = m*E/4 by field_simp]
  apply le_of_eq
  rw [mul_assoc _ (exp _) (exp _), ← exp_add, mul_left_comm, ← exp_add]
  ring_nf

theorem interpolate {p : ℕ} (hp : 0 < p) {m v E x : ℝ} (hm : 0 < m)
    (hv : 0 ≤ v) (he : 0 ≤ E) (small : 4*p*v ≤ m) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |exp (-(m-x*v)*E) - ∑ i ∈ range p, coeff p i x * exp (-(m+i*v)*E)| ≤
      (1 + ∑ i ∈ range p, |coeff p i x|) *
        ((4*(p:ℝ)^2)^p * (v/m)^p * exp (-m*E/2)) := by
  let d := -v*E
  let R := fun t => exp (-m*E) * (exp (d*t) - poly p d t)
  have e (t : ℝ) : exp (-(m+t*v)*E) = R t + exp (-m*E)*poly p d t := by
    unfold R
    rw [show -(m+t*v)*E = -m*E+d*t by unfold d; ring, exp_add]
    ring
  have b (t : ℝ) (ht : |t| ≤ p) :
      |R t| ≤ (4*(p:ℝ)^2)^p * (v/m)^p * exp (-m*E/2) := by
    unfold R
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact absorb hp hm hv he small ht
  have c : (∑ i ∈ range p, coeff p i x * exp (-(m+i*v)*E)) =
      (∑ i ∈ range p, coeff p i x * R i) + exp (-m*E)*poly p d (-x) := by
    rw [← expand, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [e]
    ring
  rw [c, sub_eq_add_neg m, ← neg_mul, e, add_sub_add_right_eq_sub, add_mul, one_mul, sum_mul]
  apply (abs_sub _ _).trans
  apply add_le_add (b _ (by rw [abs_neg,abs_of_nonneg hx.1]; exact hx.2.trans (by exact_mod_cast hp)))
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b i (by rw [abs_of_nonneg (by positivity)]
                                           exact_mod_cast (mem_range.mp hi).le)) (abs_nonneg _)

/-- Squaring and summing the scalar estimate. Zero modes of the transfer
are omitted from the energy list since all the lengths are positive. -/
theorem trace {ι : Type*} {p : ℕ} (hp : 0 < p) {m v x Z : ℝ} (hm : 0 < m)
    (hv : 0 ≤ v) (small : 4*p*v ≤ m) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (E : ι → ℝ) (he : ∀ j, 0 ≤ E j) (hz : HasSum (fun j => exp (-m*E j)) Z) :
    √(∑' j, (exp (-(m-x*v)*E j) -
      ∑ i ∈ range p, coeff p i x * exp (-(m+i*v)*E j))^2) ≤
      (1 + ∑ i ∈ range p, |coeff p i x|) * ((4*(p:ℝ)^2)^p * (v/m)^p) * √Z := by
  let C := (1 + ∑ i ∈ range p, |coeff p i x|) * ((4*(p:ℝ)^2)^p * (v/m)^p)
  let r (j : ι) := exp (-(m-x*v)*E j) -
      ∑ i ∈ range p, coeff p i x * exp (-(m+i*v)*E j)
  have a (j : ι) : (r j)^2 ≤ C^2 * exp (-m*E j) := by
    have b : |r j| ≤ C * exp (-m*E j/2) := by
      unfold C
      rw [mul_assoc]
      exact interpolate hp hm hv (he j) small hx
    have d := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs, mul_pow, sq (exp _), ← exp_add, add_halves] at d
    exact d
  have h := hz.mul_left (C^2)
  have i := Summable.of_nonneg_of_le (fun j => sq_nonneg _) a h.summable
  have b := hasSum_le a i.hasSum h
  have c : 0 ≤ C := by unfold C; positivity
  exact (Real.sqrt_le_sqrt b).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c])

theorem uniform {p : ℕ} (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type} {m v x Z : ℝ}, 0 < m → 0 ≤ v →
      4*p*v ≤ m → x ∈ Set.Icc (0:ℝ) 1 → ∀ E : ι → ℝ, (∀ j, 0 ≤ E j) →
      HasSum (fun j => exp (-m*E j)) Z →
      √(∑' j, (exp (-(m-x*v)*E j) -
        ∑ i ∈ range p, coeff p i x * exp (-(m+i*v)*E j))^2) ≤ B * (v/m)^p * √Z := by
  obtain ⟨C,c,h⟩ := variation p
  refine ⟨(2+C)*(4*(p:ℝ)^2)^p, by positivity, ?_⟩
  intro ι m v x Z hm hv small hx E he hz
  have b : (∑ i ∈ range p, |coeff p i x|) ≤ C + 1 := by
    have d : (∑ i ∈ range p, |coeff p i 0|) = 1 := by simp [origin hp, apply_ite abs, hp]
    have a := (h x hx).trans (mul_le_of_le_one_right c hx.2)
    apply le_trans _ (add_le_add a d.le)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _))
  apply (trace hp hm hv small hx E he hz).trans
  rw [mul_assoc (2+C)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (Real.sqrt_nonneg _)

end YMMassGap.BridgeExponential
