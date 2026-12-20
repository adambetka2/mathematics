module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Scalar kernel coefficients in stress-odd-finite.md

Here n = J-1, T = (n+1)h and the right eigenvalue x is positive.
There is no division by the smaller eigenvalue y or by a spectral gap.
All coefficients are before the common partition normalization.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
namespace YMMassGap.OddSpectral

variable {x y : ℝ} {a b T n h k : ℕ}

private theorem move (hx : 0 < x) (y : ℝ) {p q l : ℕ} (hl : l ≤ p) :
    x^(p-l)*y^(q+l) = (y/x)^l * (x^p*y^q) := by
  rw [div_pow,pow_add,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  have t : x^(p-l)*x^l = x^p := by rw [← pow_add,Nat.sub_add_cancel hl]
  calc
    _ = x^(p-l)*x^l * (y^q*y^l) := by ring
    _ = _ := by rw [t]; ring

theorem ratios (hx : 0 < x) (hy : 0 ≤ y) (le : y ≤ x) (ht : T = (n+1)*h)
    (fit : a+b+h+k*h ≤ T) :
    ((y/x)^h)^n ≤ (y/x)^(T-a-b-h) ∧ (y/x)^(T-a-b-h) ≤ ((y/x)^h)^k := by
  rw [← pow_mul,← pow_mul]
  have r := div_nonneg hy hx.le
  have t := (div_le_one hx).mpr le
  rw [Nat.succ_mul,Nat.mul_comm n] at ht
  rw [Nat.mul_comm k] at fit
  exact ⟨pow_le_pow_of_le_one r t (by omega),pow_le_pow_of_le_one r t (by omega)⟩

theorem orientation (hx : 0 < x) (y : ℝ) (fit : a+b+h ≤ T) :
    let r := (y/x)^h
    let s := (y/x)^(T-a-b-h)
    let w := x^(T-b)*y^a
    x^a*y^(T-b) = r*s*w ∧
      x^(T-(b+h))*y^(a+h) = r*w ∧ x^(a+h)*y^(T-(b+h)) = s*w := by
  intro r s w
  have first := move hx y (p := T-b) (q := a) (l := h + (T-a-b-h)) (by omega)
  have last := move hx y (p := T-b) (q := a) (l := T-a-b-h) (by omega)
  rw [show T-b-(h+(T-a-b-h)) = a by omega,show a+(h+(T-a-b-h))=T-b by omega,
    pow_add (y/x)] at first
  rw [show T-b-(T-a-b-h)=a+h by omega,show a+(T-a-b-h)=T-(b+h) by omega] at last
  refine ⟨first,?_,last⟩
  rw [← Nat.sub_sub]
  exact move hx y (by omega)

theorem mixed (hx : 0 < x) (y : ℝ) (ht : T = (n+1)*h) (fit : a+b+h ≤ T)
    (hh : 2*h ≤ T) :
    let r := (y/x)^h
    let s := (y/x)^(T-a-b-h)
    let w := x^(T-b)*y^a
    x^(2*T-2*h-b)*y^a = x^(T-2*h)*w ∧
      x^a*y^(2*T-2*h-b) = r^n*s*(x^(T-2*h)*w) := by
  intro r s w
  have e : x^(2*T-2*h-b)*y^a = x^(T-2*h)*w := by
    unfold w
    rw [← mul_assoc,← pow_add,show T-2*h+(T-b)=2*T-2*h-b by omega]
  rw [Nat.succ_mul,Nat.mul_comm n] at ht
  have h₁ := move hx y (p := 2*T-2*h-b) (q := a) (l := h*n+(T-a-b-h)) (by omega)
  rw [show 2*T-2*h-b-(h*n+(T-a-b-h)) = a by omega,
    show a+(h*n+(T-a-b-h)) = 2*T-2*h-b by omega,pow_add (y/x),pow_mul,e] at h₁
  exact ⟨e,h₁⟩

theorem geometric (hx : 0 < x) (y : ℝ) (ht : T = (n+1)*h) :
    ∑ i ∈ range n, x^(2*T-4*h-2*h*i)*y^(2*h*i) =
      x^(2*T-4*h) * ∑ i ∈ range n, (((y/x)^h)^2)^i := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have e := Nat.mul_le_mul_right h (mem_range.mp hi)
  rw [Nat.succ_mul,Nat.mul_comm i,Nat.mul_comm n] at e
  rw [Nat.succ_mul,Nat.mul_comm n] at ht
  have f : 2*h*i ≤ 2*T-4*h := by rw [Nat.mul_assoc]; omega
  have u := move hx y (q := 0) f
  simpa only [zero_add,pow_zero,mul_one,one_mul,← pow_mul,Nat.mul_comm h 2,
    mul_comm (x^(2*T-4*h))] using u

theorem paired (u v : ℂ) (r s : ℝ) :
    let c := ‖u‖^2 + ‖v‖^2
    (‖u‖^2 + (r*s)^2*‖v‖^2) + (‖v‖^2 + (r*s)^2*‖u‖^2) = c*(1+(r*s)^2) ∧
    (r^2*‖u‖^2+s^2*‖v‖^2) + (r^2*‖v‖^2+s^2*‖u‖^2) = c*(r^2+s^2) := by
  dsimp only
  constructor <;> ring

theorem both (hx : 0 < x) (y : ℝ) (ht : T = (n+1)*h) :
    let f := fun i : ℕ => x^(2*T-4*h-2*h*i)*y^(2*h*i)
    ∑ i ∈ range n, (f i + f (n-1-i)) =
      2*x^(2*T-4*h) * ∑ i ∈ range n, (((y/x)^h)^2)^i := by
  intro f
  rw [sum_add_distrib,sum_range_reflect f n,← two_mul, mul_assoc]
  exact congrArg (fun z : ℝ => 2*z) (geometric hx y ht)

open scoped ComplexInnerProductSpace

/-- No normalization is required. The off-diagonal trace identity feeds
the budget even for a null trial, without dividing by its variance. -/
theorem tiled {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : ℕ} [NeZero J] (W : Fin J → E) (B : ι → ℂ) (S : ι → ℝ)
    (hs : ∀ i, 0 ≤ S i)
    (stationary : ∀ i j : Fin J, (⟪W i,W (i+j)⟫).re = (⟪W 0,W j⟫).re)
    (trace : HasSum (fun i => 2*(‖B i‖^2 * S i))
      (-(∑ j ∈ univ.erase 0, (⟪W 0,W j⟫).re))) (I : Finset ι) :
    2 * (∑ i ∈ I, ‖B i‖^2 * S i) ≤ ‖W 0‖^2 := by
  have row (i : Fin J) : (⟪W i, ∑ j, W j⟫).re = ∑ j, (⟪W 0,W j⟫).re := by
    rw [inner_sum]
    change Complex.reCLM _ = _
    rw [map_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => (stationary i j).symm).symm
  have t := sq_nonneg ‖∑ j, W j‖
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner] at t
  change 0 ≤ Complex.reCLM _ at t
  rw [map_sum] at t
  change 0 ≤ ∑ i, (⟪W i,∑ j, W j⟫).re at t
  simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have h := nonneg_of_mul_nonneg_right t
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J))
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin J))] at h
  have self : (⟪W 0,W 0⟫).re = ‖W 0‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [self] at h
  rw [mul_sum]
  exact (trace.summable.sum_le_tsum I (fun i _ => mul_nonneg (by norm_num)
    (mul_nonneg (sq_nonneg _) (hs i)))).trans (by rw [trace.tsum_eq]; linarith only [h])

end YMMassGap.OddSpectral
