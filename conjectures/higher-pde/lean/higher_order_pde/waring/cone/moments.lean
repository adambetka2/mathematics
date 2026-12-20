module

public import higher_order_pde.waring.cone.realize

@[expose] public section

/-! Two moments recover the original line coordinate and the radial
coordinate to the pth power. No division by an individual knot is needed. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact (node)

def center (p : ℕ) (t : ℝ) := (p:ℝ) + 2 + Real.exp t

variable (K : Knots p)

def Knots.mixed (t : ℝ) (k l : ℕ) :=
  ∑ i, K.c i ^ p * (node i)^k * (gap t i)^l

def Knots.next := ∑ i, K.c i ^ p * (node i)^(p+1)

lemma Knots.recur (t : ℝ) (k l : ℕ) :
    K.mixed t k (l+1) = center p t * K.mixed t k l - K.mixed t (k+1) l := by
  unfold mixed
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ,pow_succ]
  unfold gap center
  ring

lemma Knots.diagonal (t : ℝ) {k l : ℕ} (h : k+l = p) :
    K.mixed t k l = (-1:ℝ)^l := by
  induction l generalizing k with
  | zero =>
    have hk : k = p := by omega
    subst k
    simp [mixed,K.moments p le_rfl]
  | succ l ih =>
    have hz : K.mixed t k l = 0 := K.cancel _ _ _ (by omega)
    rw [K.recur,hz,ih (k := k+1) (by omega),pow_succ]
    ring

lemma Knots.next_diagonal (t : ℝ) {k l : ℕ} (h : k+l = p+1) :
    K.mixed t k l = (-1:ℝ)^l * (K.next - l * center p t) := by
  induction l generalizing k with
  | zero =>
    have hk : k = p+1 := by omega
    subst k
    simp [mixed,next]
  | succ l ih =>
    rw [K.recur,K.diagonal t (show k+l = p by omega),ih (k := k+1) (by omega),
      pow_succ,Nat.cast_succ]
    ring

def moment (k : ℕ) (y : R (p+1)) := ∑ i, y i ^ p * (node i)^k

theorem moment_smooth (p k : ℕ) : ContDiff ℝ ∞ (@moment p k) := by
  unfold moment
  fun_prop

lemma Knots.moment_raw (hp : 0 < p) (z : Plane) (k : ℕ) :
    moment k (K.raw z) = z.2 ^ p * K.mixed z.1 k (p-1) := by
  unfold mixed moment
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [raw,mul_pow,K.curve_pow hp]
  ring

theorem Knots.first (hp : 0 < p) (z : Plane) :
    moment 1 (K.raw z) = z.2 ^ p * (-1:ℝ)^(p-1) := by
  rw [K.moment_raw hp,K.diagonal _ (by omega)]

theorem Knots.second (hp : 0 < p) (z : Plane) :
    moment 2 (K.raw z) = moment 1 (K.raw z) * (K.next - (↑(p-1 : ℕ) : ℝ) * center p z.1) := by
  rw [K.moment_raw hp,K.next_diagonal _ (by omega),K.first hp,mul_assoc]

lemma Knots.first_ne (hp : 2 ≤ p) {z : Plane} (hz : z.2 ≠ 0) :
    moment 1 (K.raw z) ≠ 0 := by
  rw [K.first (by omega)]
  exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (by norm_num))

def Knots.signal (y : R (p+1)) :=
  (K.next - moment 2 y / moment 1 y) / (↑(p-1 : ℕ) : ℝ) - p - 2

theorem Knots.signal_raw (hp : 2 ≤ p) {z : Plane} (hz : z.2 ≠ 0) :
    K.signal (K.raw z) = Real.exp z.1 := by
  have hh : (↑(p-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  rw [signal,K.second (by omega),mul_div_cancel_left₀ _ (K.first_ne hp hz),
    sub_sub_cancel,mul_div_cancel_left₀ _ hh]
  unfold center
  ring

def Knots.decode (y : R (p+1)) := Real.log (K.signal y)

lemma Knots.radial_ne (hp : 2 ≤ p) (ho : Odd p) {z : Plane} (hz : z.2 ≠ 0) :
    (K.normalize z).2 ≠ 0 := by
  intro h
  have hh := root_pow ho (z.2 / K.scale z.1)
  change root p (z.2 / K.scale z.1) = 0 at h
  rw [h,zero_pow ho.pos.ne'] at hh
  exact div_ne_zero hz (K.scale_ne hp _) hh.symm

theorem Knots.decoded (hp : 2 ≤ p) (ho : Odd p) {z : Plane} (hz : z.2 ≠ 0) :
    K.decode (K.realize z) = z.1 := by
  rw [decode,realize,Function.comp_apply,K.signal_raw hp (K.radial_ne hp ho hz),Real.log_exp]
  rfl

theorem Knots.decode_smooth (hp : 2 ≤ p) (ho : Odd p) {z : Plane} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ K.decode (K.realize z) := by
  have hh : K.signal (K.realize z) ≠ 0 := by
    rw [realize,Function.comp_apply,K.signal_raw hp (K.radial_ne hp ho hz)]
    exact (Real.exp_pos _).ne'
  have hm : moment 1 (K.realize z) ≠ 0 := K.first_ne hp (K.radial_ne hp ho hz)
  have h₁ := (moment_smooth p 1).contDiffAt (x := K.realize z)
  have h₂ := (moment_smooth p 2).contDiffAt (x := K.realize z)
  apply ContDiffAt.log _ hh
  unfold signal
  simp only [div_eq_mul_inv]
  fun_prop (disch := assumption)

end HigherOrderPDE.Waring.Cone
