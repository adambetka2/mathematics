module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite detector certificates

See ym/notes/wightman/detector-coupling.md, tests 1, 2, 5 through 9.
All sums here use actual probabilities. The detector need not be normalized.
The finite stationary process is separate from the periodic two-pin law.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.DetectorStationary
variable {X : Type*} [Fintype X]

def avg (w f : X → ℝ) := ∑ x, w x * f x

def energy (w f : X → ℝ) := ∑ x, w x * f x ^ 2

def spread (w f : X → ℝ) (a : ℝ) := ∑ x, w x * (f x - a)^2

theorem shift (w f : X → ℝ) (a : ℝ) :
    spread w f a = energy w f - 2*a*avg w f + a^2*∑ x, w x := by
  unfold spread energy avg
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem center {w : X → ℝ} (hw : ∑ x, w x = 1) (f : X → ℝ) :
    spread w f (avg w f) = energy w f - (avg w f)^2 := by
  rw [shift, hw]
  ring

theorem jensen {w : X → ℝ} (hw : ∑ x, w x = 1) (hp : ∀ x, 0 ≤ w x)
    (f : X → ℝ) : (avg w f)^2 ≤ energy w f := by
  apply sub_nonneg.mp
  rw [← center hw]
  exact sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)

/-- Test 2. For any coupling of opposite rows, the squared difference
of their means is bounded by the mean squared cost. No optimum is needed. -/
theorem transport {Z : Type*} [Fintype Z] (w : Z → ℝ) (hw : ∑ z, w z = 1)
    (hp : ∀ z, 0 ≤ w z) (u v : Z → ℝ) {a : ℝ}
    (hu : avg w u = a) (hv : avg w v = -a) :
    4*a^2 ≤ energy w (fun z => u z - v z) := by
  have h := jensen hw hp (fun z => u z - v z)
  have e : avg w (fun z => u z - v z) = avg w u - avg w v := by
    simp only [avg, mul_sub, sum_sub_distrib]
  rw [e, hu, hv] at h
  linarith only [h]

structure Chain (X : Type*) [Fintype X] where
  π : X → ℝ
  K : X → X → ℝ
  prob : ∑ x, π x = 1
  pos : ∀ x, 0 ≤ π x
  row : ∀ x, ∑ y, K x y = 1
  entry : ∀ x y, 0 ≤ K x y
  stationary : ∀ y, ∑ x, π x * K x y = π y

namespace Chain
variable (P : Chain X) (f : X → ℝ)

def step (x : X) := avg (P.K x) f
def loss := energy P.π f - energy P.π (P.step f)

theorem invariant (g : X → ℝ) :
    avg P.π (fun x => avg (P.K x) g) = avg P.π g := by
  unfold avg
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, P.stationary]

theorem decomposition :
    P.loss f = avg P.π (fun x => spread (P.K x) f (P.step f x)) := by
  have h (x : X) : spread (P.K x) f (P.step f x) =
      avg (P.K x) (fun y => f y ^ 2) - (P.step f x)^2 := center (P.row x) f
  simp_rw [h]
  rw [loss, show energy P.π f = avg P.π (fun y => f y ^ 2) from rfl, ← P.invariant]
  simp only [avg, energy, mul_sub, sum_sub_distrib]

/-- Test 1. Subtract the same subprobability w in every row.
Stationarity and centering cancel the mixed term even for asymmetric w. -/
theorem reset [Nonempty X] (hf : avg P.π f = 0) (w : X → ℝ)
    (hw : ∀ y, 0 ≤ w y) (dom : ∀ x y, w y ≤ P.K x y) :
    (∑ y, w y) * energy P.π f ≤ P.loss f := by
  let m := ∑ y, w y
  have rest (x : X) : (P.step f x - avg w f)^2 ≤
      (1-m)*(energy (P.K x) f - energy w f) := by
    let a := P.step f x - avg w f
    let r := fun y => P.K x y - w y
    have q : 0 ≤ ∑ y, r y * ((1-m)*f y-a)^2 :=
      sum_nonneg fun y _ => mul_nonneg (sub_nonneg.mpr (dom x y)) (sq_nonneg _)
    have er : ∑ y, r y = 1-m := by simp [r, m, sum_sub_distrib, P.row]
    have ea : avg r f = a := by simp only [r, a, step, avg, sub_mul, sum_sub_distrib]
    have ec : energy r f = energy (P.K x) f - energy w f := by
      simp only [r, energy, sub_mul, sum_sub_distrib]
    have p : 0 ≤ 1-m := er ▸ sum_nonneg (s := univ) (f := r)
      (fun y _ => sub_nonneg.mpr (dom x y))
    rcases p.eq_or_lt with h|h
    · have ez (y : X) : r y = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun z _ => sub_nonneg.mpr (dom x z))).mp
          (er.trans h.symm) y (mem_univ _)
      have az : a = 0 := by rw [← ea]; simp [avg, ez]
      change a^2 ≤ _
      rw [az, ← h]
      simp
    have ex : ∑ y, r y * ((1-m)*f y-a)^2 =
        (1-m)^2*energy r f - 2*(1-m)*a*avg r f + a^2*(∑ y, r y) := by
      unfold energy avg
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [ex, er, ea, ec] at q
    change a^2 ≤ _
    apply le_of_mul_le_mul_left _ h
    linarith only [q]
  have z : avg P.π (P.step f) = 0 := (P.invariant f).trans hf
  have b : spread P.π (P.step f) (avg w f) ≤
      (1-m)*(energy P.π f - energy w f) := by
    have s := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (rest x) (P.pos x)
    apply s.trans
    have e : ∑ x, P.π x * energy (P.K x) f = energy P.π f :=
      P.invariant (fun y => f y^2)
    simp_rw [mul_left_comm (P.π _) (1-m), ← mul_sum, mul_sub (P.π _),
      sum_sub_distrib, e, ← sum_mul, P.prob, one_mul]
    exact le_rfl
  rw [shift, z, P.prob] at b
  have mp : m ≤ 1 := (sum_le_sum (s := univ) (fun y _ => dom
    (Classical.choice (inferInstance : Nonempty X)) y)).trans_eq (P.row _)
  have wp : 0 ≤ energy w f := sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _)
  unfold loss
  change m * _ ≤ _
  linarith only [b, sq_nonneg (avg w f), mul_nonneg (sub_nonneg.mpr mp) wp]

/-- Product-independent version of test 2. Only the two output means
must match. Extra spectator variables have no role in the cost. -/
theorem coupled {Z : Type*} [Fintype Z] (w u v : X → Z → ℝ)
    (hw : ∀ x, ∑ z, w x z = 1) (hp : ∀ x z, 0 ≤ w x z)
    (hu : ∀ x, avg (w x) (u x) = P.step f x)
    (hv : ∀ x, avg (w x) (v x) = -P.step f x) :
    energy P.π f - avg P.π (fun x => energy (w x) (fun z => u x z - v x z))/4 ≤
      P.loss f := by
  have b := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (transport _ (hw x) (hp x) _ _ (hu x) (hv x)) (P.pos x)
  simp_rw [mul_left_comm (P.π _) 4, ← mul_sum] at b
  change 4 * energy P.π (P.step f) ≤ avg P.π (fun x => energy (w x) (fun z => u x z - v x z)) at b
  unfold loss
  linarith only [b]

/-- Test 7. The part opposite the conditional mean contributes at
least its entire second moment to the row variance. -/
theorem signs :
    avg P.π (fun x => min (energy (P.K x) (fun y => max (f y) 0))
      (energy (P.K x) (fun y => max (-f y) 0))) ≤ P.loss f := by
  rw [decomposition]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (P.pos x)
  rcases le_total (P.step f x) 0 with h|h
  · apply min_le_of_left_le
    apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (P.entry x y)
    dsimp only
    rcases le_total (f y) 0 with a|a
    · rw [max_eq_right a, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left a]
      exact pow_le_pow_left₀ a (by linarith) _
  · apply min_le_of_right_le
    apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (P.entry x y)
    dsimp only
    rcases le_total (-f y) 0 with a|a
    · rw [max_eq_right a, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left a, ← neg_sq (f y - P.step f x)]
      exact pow_le_pow_left₀ a (by linarith) _

/-- Test 6. Split every row into nonnegative subrows, one per fiber.
Its conditional means are specified without division, so empty fibers
are allowed. The discarded term is the between-fiber variance. -/
theorem fibers {Z : Type*} [Fintype Z] (w : X → Z → X → ℝ) (m : X → Z → ℝ)
    (hw : ∀ x z y, 0 ≤ w x z y) (split : ∀ x y, ∑ z, w x z y = P.K x y)
    (means : ∀ x z, avg (w x z) f = m x z * ∑ y, w x z y) :
    avg P.π (fun x => ∑ z, spread (w x z) f (m x z)) ≤ P.loss f := by
  rw [decomposition]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (P.pos x)
  calc
    _ ≤ ∑ z, spread (w x z) f (P.step f x) := by
      apply sum_le_sum
      intro z _
      rw [shift, shift, means]
      have h := mul_nonneg (sq_nonneg (m x z - P.step f x))
        (sum_nonneg (s := univ) fun y _ => hw x z y)
      linarith only [h]
    _ = _ := by
      unfold spread
      rw [sum_comm]
      simp_rw [← sum_mul, split]

/-- Test 9. A nonnegative contractive transfer with H² ≤ H as a
quadratic form controls the squared prediction error by the loss.
The final assumption needs to hold only on f. -/
theorem contraction_event (s : Finset X) {q : ℝ} (hq : q ≤ 1)
    (win : ∀ x ∈ s, |P.step f x| ≤ q * |f x|)
    (pos : energy P.π (P.step f) ≤ ∑ x, P.π x * (f x * P.step f x)) :
    (1-q)^2 * ∑ x ∈ s, P.π x * f x ^ 2 ≤ P.loss f := by
  have ez : ∑ x, P.π x * (f x - P.step f x)^2 ≤ P.loss f := by
    have e : ∑ x, P.π x * (f x - P.step f x)^2 = energy P.π f -
        2*(∑ x, P.π x * (f x * P.step f x)) + energy P.π (P.step f) := by
      unfold energy
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e, loss]
    linarith only [pos]
  apply le_trans _ ez
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun x _ _ => mul_nonneg (P.pos x) (sq_nonneg (f x - P.step f x))))
  apply sum_le_sum
  intro x hx
  have b : (1-q)* |f x| ≤ |f x - P.step f x| := by
    linarith only [win x hx, abs_sub_abs_le_abs_sub (f x) (P.step f x)]
  have l := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg _)) b 2
  rw [mul_pow, sq_abs, sq_abs] at l
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left l (P.pos x)


theorem loss_nonneg : 0 ≤ P.loss f := by
  rw [P.decomposition]
  exact sum_nonneg fun x _ => mul_nonneg (P.pos x)
    (sum_nonneg fun y _ => mul_nonneg (P.entry x y) (sq_nonneg _))

/-- Polarization of the stationary variance loss. -/
def mixed (v : X → ℝ) :=
  ∑ x, P.π x * (v x * f x - P.step v x * P.step f x)

/-- Test 8. The best scalar multiple of one trial gives this quotient.
Reversibility rewrites the mixed term using I−H². -/
theorem trial (v : X → ℝ) : (P.mixed f v)^2 / P.loss v ≤ P.loss f := by
  rcases (P.loss_nonneg v).eq_or_lt with h|h
  · rw [← h, div_zero]
    exact P.loss_nonneg f
  have quad (t : ℝ) : 0 ≤ P.loss f - 2*t*P.mixed f v + t^2*P.loss v := by
    have e (x : X) : P.step (fun y => f y - t*v y) x = P.step f x - t*P.step v x := by
      simp only [step, avg, mul_sub, sum_sub_distrib, mul_left_comm (P.K x _) t, mul_sum]
    apply (P.loss_nonneg (fun y => f y - t*v y)).trans_eq
    unfold loss energy mixed
    simp_rw [e]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have b := quad (P.mixed f v/P.loss v)
  field_simp at b
  rw [div_le_iff₀ h]
  linarith only [b]

/-- Young's inequality for the signed level transform. -/
theorem level (u v t : ℝ) (ht : 0 ≤ t) :
    2*t* |u*(|u|) - v*(|v|)| ≤ (u-v)^2 + 2*t^2*(u^2+v^2) := by
  have l : |u*(|u|) - v*(|v|)| ≤ |u-v| *(|u| + |v|) := by
    calc
      _ = |(u-v)* |u| + v*(|u| - |v|)| := by congr 1; ring
      _ ≤ |(u-v)*(|u|)| + |v*(|u| - |v|)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_abs, mul_add, mul_comm |u-v| |v|]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (abs_nonneg _))
  have a := sq_nonneg (|u-v| - t*(|u| + |v|))
  have b := mul_nonneg (sq_nonneg t) (sq_nonneg (|u| - |v|))
  have c := mul_le_mul_of_nonneg_left l (show 0 ≤ 2*t by positivity)
  have e : |u-v| ^2 = (u-v)^2 := sq_abs _
  have g : t^2* |u| ^2 = t^2*u^2 := by rw [sq_abs]
  have k : t^2* |v| ^2 = t^2*v^2 := by rw [sq_abs]
  linarith only [a,b,c,e,g,k]

/-- Test 5 for the joint law of two independent descendants given their
parent. Reversibility identifies this law with a stationary two-step edge.
Only the sum of the two second moments and the disagreement enter. -/
theorem cuts {Z : Type*} [Fintype Z] (w u v : Z → ℝ) (hw : ∀ z, 0 ≤ w z)
    (norm : energy w u + energy w v = 2)
    (disagree : energy w (fun z => u z - v z) = 2 * P.loss f) :
    let A := avg w (fun z => |u z*(|u z|) - v z*(|v z|)|)
    A^2/8 ≤ P.loss f := by
  let A := avg w (fun z => |u z*(|u z|) - v z*(|v z|)|)
  have ha : 0 ≤ A := sum_nonneg fun z _ => mul_nonneg (hw z) (abs_nonneg _)
  let t := A/4
  have b : 2*t*A ≤ energy w (fun z => u z - v z) +
      2*t^2*(energy w u + energy w v) := by
    unfold A avg energy
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [← mul_add, mul_left_comm (2*t), mul_left_comm (2*t^2) (w z), ← mul_add]
    exact mul_le_mul_of_nonneg_left (level _ _ _ (by unfold t; positivity)) (hw z)
  rw [disagree, norm] at b
  change A^2/8 ≤ _
  unfold t at b
  linarith only [b]

/-- Joint law of two independent descendants, marginalized over the parent. -/
def joint (z : X × X) := ∑ x, P.π x * (P.K x z.1 * P.K x z.2)

theorem joint_factor (g : X → ℝ) :
    avg P.joint (fun z => f z.1 * g z.2) =
      avg P.π (fun x => P.step f x * P.step g x) := by
  unfold avg joint
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  unfold step avg
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem joint_marginals :
    energy P.joint (fun z => f z.1) = energy P.π f ∧
    energy P.joint (fun z => f z.2) = energy P.π f := by
  have b := P.invariant (fun x => f x ^ 2)
  have e (x : X) : P.step (fun _ => 1) x = 1 := by simp [step, avg, P.row]
  have h := P.joint_factor (fun x => f x^2) (fun _ => 1)
  have k := P.joint_factor (fun _ => 1) (fun x => f x^2)
  simp only [e, one_mul, mul_one] at h k
  exact ⟨h.trans b,k.trans b⟩

theorem disagreement :
    energy P.joint (fun z => f z.1 - f z.2) = 2 * P.loss f := by
  have h : energy P.joint (fun z => f z.1 - f z.2) =
      energy P.joint (fun z => f z.1) + energy P.joint (fun z => f z.2) -
      2 * avg P.joint (fun z => f z.1 * f z.2) := by
    unfold energy avg
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [h, (P.joint_marginals f).1, (P.joint_marginals f).2, P.joint_factor, loss]
  simp only [← sq]
  change energy P.π f + energy P.π f - 2*energy P.π (P.step f) = _
  ring

theorem reversible_joint (balance : ∀ x y, P.π x * P.K x y = P.π y * P.K y x)
    (y z : X) : P.joint (y,z) = P.π y * ∑ x, P.K y x * P.K x z := by
  unfold joint
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [← mul_assoc, balance x y, mul_assoc]

/-- Test 5, with the normalization and joint-law hypotheses discharged. -/
theorem signed_cuts (hf : energy P.π f = 1) :
    (avg P.joint (fun z => |f z.1 * (|f z.1|) - f z.2 * (|f z.2|)|))^2/8 ≤ P.loss f := by
  apply P.cuts f P.joint (fun z => f z.1) (fun z => f z.2) _ _ (P.disagreement f)
  · exact fun z => sum_nonneg fun x _ =>
      mul_nonneg (P.pos x) (mul_nonneg (P.entry _ _) (P.entry _ _))
  · rw [(P.joint_marginals f).1, (P.joint_marginals f).2, hf]
    norm_num

end Chain
end YMMassGap.DetectorStationary
