module

public import ym_mass_gap.quantum_rigidity.bridge_shortening
public import ym_mass_gap.quantum_rigidity.stress_chord
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# The scalar spectral bound and the far-pin estimate in stress-shortening.md

The kernel identities, the adverse-set Hilbert–Schmidt bound (1) and
discrete log convexity of the propagated norm are explicit inputs to (2).
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace YMMassGap.BridgeLoss

private theorem geometric {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    n * x^n * (1-x) ≤ 1 - x^n ∧ 1 - x^n ≤ n * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hx h1 (Nat.le_succ n)) (sub_nonneg.mpr h1)
    have h := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α := ℝ) n)
    have h' := mul_le_mul_of_nonneg_right (pow_le_one₀ hx h1 (n := n)) (sub_nonneg.mpr h1)
    simp only [Nat.cast_succ, pow_succ] at h step ⊢
    constructor
    · linarith only [ih.1,h,step]
    · linarith only [ih.2,h']

/-- The factor cost in §1, including a zero eigenvalue and odd b. -/
theorem spectral {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) {u b i : ℕ}
    (hu : 0 < u) (hb : 4*u ≤ b) (hi : b ≤ i) :
    x^(i-u) * (1-x^u) ≤ (4*(u:ℝ)/b) * √(x^b) := by
  let q := b/4
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have diff : 0 ≤ 1-x := sub_nonneg.mpr h1
  have a : ((q:ℝ)+1) * (x^q * (1-x)) ≤ 1 := by
    have hh := (geometric hx h1 q).1
    linarith only [hh, pow_nonneg hx (q+1), pow_succ x q]
  have hq : (b:ℝ) ≤ 4*((q:ℝ)+1) := by exact_mod_cast (show b ≤ 4*(q+1) by unfold q; omega)
  have c : x^q * (1-x) ≤ 4/(b:ℝ) := by
    rw [le_div_iff₀ hb']
    linarith only [a,mul_le_mul_of_nonneg_right hq (mul_nonneg (pow_nonneg hx q) diff)]
  have l : x^(i-u-q) ≤ √(x^b) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hx h1 (by unfold q; omega)
  calc
    _ ≤ x^(i-u) * (u * (1-x)) :=
      mul_le_mul_of_nonneg_left (geometric hx h1 u).2 (by positivity)
    _ = x^(i-u-q) * u * (x^q * (1-x)) := by
      have e : x^(i-u-q)*x^q = x^(i-u) := by rw [← pow_add]; congr 1; unfold q; omega
      rw [← e]; ring
    _ ≤ √(x^b) * u * (4/(b:ℝ)) := mul_le_mul
      (mul_le_mul_of_nonneg_right l (by positivity)) c (by positivity) (by positivity)
    _ = _ := by ring

/-- Extrapolate the squared norm A along the empty arm, using only
integer log convexity. H bounds the initial squared norm. -/
theorem propagate (A : ℕ → ℝ) (pos : ∀ i, 0 < A i)
    (convex : ∀ i, 2 * log (A (i+1)) ≤ log (A i) + log (A (i+2)))
    {r s : ℕ} (hr : 0 < r) {H : ℝ} (cap : A 0 ≤ H) :
    A r - A r * ((s:ℝ) / r * log (H / A r)) ≤ A (r+s) := by
  have cv : ∀ n : ℕ, 0 < n → 2 * log (A (n+1-1)) ≤ log (A (n-1)) + log (A (n+2-1)) := by
    rintro (_|n) hn
    · omega
    · simpa only [Nat.succ_sub_one,Nat.add_sub_cancel] using convex n
  have e := StressChord.interval (fun n => log (A (n-1))) cv (m := 1) one_pos
    (T := r+s+1) (s := s) (by omega) (by omega)
  simp only [show r+s+1-s = r+1 by omega,Nat.add_sub_cancel, Nat.sub_self,
    Nat.cast_add] at e
  have rp : 0 < (r:ℝ) := by positivity
  have sp : 0 ≤ (s:ℝ) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at e
  have h : log (A r) - log (A (r+s)) ≤ (s:ℝ)/r * log (H/A r) := by
    rw [log_div ((pos 0).trans_le cap).ne' (pos r).ne', div_mul_eq_mul_div, le_div_iff₀ rp]
    linarith only [e,mul_le_mul_of_nonneg_left (log_le_log (pos 0) cap) sp]
  have v := log_le_sub_one_of_pos (div_pos (pos (r+s)) (pos r))
  rw [log_div (pos (r+s)).ne' (pos r).ne'] at v
  have b : 1 - (s:ℝ)/r * log (H/A r) ≤ A (r+s)/A r := by linarith only [v,h]
  linarith only [(le_div_iff₀ (pos r)).mp b]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Squared unmarked kernel restricted to the adverse set E. -/
def adverse (p short : X → ℝ) (δ : ℝ) (x : X) :=
  if short x < (1-δ)*p x then (p x)^2 else 0

/-- B is the propagated marked kernel and p, short the two unmarked
kernels at lengths T+s and T-s. -/
theorem discard (p short : X → ℝ) (B : X → ℂ) {δ L J : ℝ}
    (hd : δ ≤ 1) (hp : ∀ x, 0 < p x) (hs : ∀ x, 0 ≤ short x)
    (bound : ∀ x, ‖B x‖ ≤ L * p x)
    (iB : Integrable (fun x => ‖B x‖^2) μ)
    (iG : Integrable (fun x => ‖B x‖^2 * (short x / p x)) μ)
    (iE : Integrable (adverse p short δ) μ)
    (tail : (∫ x, adverse p short δ x ∂μ) ≤ J^2) :
    (1-δ) * ((∫ x, ‖B x‖^2 ∂μ) - L^2*J^2) ≤ ∫ x, ‖B x‖^2 * (short x / p x) ∂μ := by
  have hh : 0 ≤ 1-δ := sub_nonneg.mpr hd
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left tail (sq_nonneg L)) _) hh)
  rw [← integral_const_mul, ← integral_sub iB (iE.const_mul _), ← integral_const_mul]
  apply integral_mono ((iB.sub (iE.const_mul _)).const_mul _) iG
  intro x
  simp only [Pi.sub_apply, adverse]
  split
  · have e := pow_le_pow_left₀ (norm_nonneg _) (bound x) 2
    rw [mul_pow] at e
    exact (mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr e)).trans
      (mul_nonneg (sq_nonneg _) (div_nonneg (hs x) (hp x).le))
  · rename_i h
    rw [mul_zero,sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hp x)).mpr (not_lt.mp h)) (sq_nonneg _)

/-- Equation (2) for the original path norm. N and G are the squared
prediction norms. Pythagoras identifies their difference with the loss. -/
theorem far_pin (p short : X → ℝ) (B : X → ℂ) (A : ℕ → ℝ)
    {δ L J N G Z Zshort : ℝ} {r s : ℕ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : 0 < r)
    (hn : 0 < N) (hz : 0 < Z)
    (hp : ∀ x, 0 < p x) (hs : ∀ x, 0 ≤ short x) (bound : ∀ x, ‖B x‖ ≤ L*p x)
    (iB : Integrable (fun x => ‖B x‖^2) μ)
    (iG : Integrable (fun x => ‖B x‖^2 * (short x / p x)) μ)
    (iE : Integrable (adverse p short δ) μ)
    (tail : (∫ x, adverse p short δ x ∂μ) ≤ J^2)
    (pos : ∀ i, 0 < A i)
    (convex : ∀ i, 2 * log (A (i+1)) ≤ log (A i) + log (A (i+2)))
    (cap : A 0 ≤ L^2 * Zshort) (dec : A r ≤ A 0)
    (initial : A r = N * Z) (moved : A (r+s) = ∫ x, ‖B x‖^2 ∂μ)
    (projected : G * Z = ∫ x, ‖B x‖^2 * (short x / p x) ∂μ) :
    (N-G)/N ≤ δ + (s:ℝ)/r * log (L^2 * Zshort/(N*Z)) + L^2*J^2/(N*Z) := by
  have e := propagate A pos convex (s := s) hr cap
  have h := discard p short B hd' hp hs bound iB iG iE tail
  rw [← projected, ← moved] at h
  have l := Real.log_nonneg ((one_le_div (pos r)).mpr (dec.trans cap))
  have g := BridgeShortening.far hd'
    (mul_nonneg (pos r).le (mul_nonneg (by positivity : 0 ≤ (s:ℝ)/r) l))
    e h (by positivity) hd
  rw [initial] at g
  apply le_of_mul_le_mul_left _ (mul_pos hn hz)
  convert g using 1 <;> field_simp

end YMMassGap.BridgeLoss
