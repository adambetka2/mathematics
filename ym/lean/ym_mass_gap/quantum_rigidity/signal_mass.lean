module

public import ym_mass_gap.quantum_rigidity.detector_stationary

/-!
# Ordinary probability versus detector mass

Counterexample to replacing signal mass by ordinary probability in
ym/notes/wightman/detector-coupling.md. This concerns a single step of a
finite stationary chain, with no assertion about Wilson pin laws.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset YMMassGap.DetectorStationary
namespace YMMassGap.SignalMass

-- The first bit marks the common block. The second gives the sign.
private def weight (t : ℝ) (x : Bool × Bool) :=
  if x.1 then (1-t)/2 else t/2

-- Refresh globally with probability t. Otherwise randomize the common
-- block's sign and preserve the rare block's sign.
private def kernel (t : ℝ) (x y : Bool × Bool) :=
  t * weight t y + (1-t) *
    (if x.1 then (if y.1 then 1/2 else 0) else if x = y then 1 else 0)

private theorem positive {t : ℝ} (ht : 0 < t) (hu : t < 1) (x y : Bool × Bool) :
    0 < kernel t x y := by
  have hw : 0 < weight t y := by unfold weight; split <;> linarith
  unfold kernel
  apply add_pos_of_pos_of_nonneg (mul_pos ht hw)
  apply mul_nonneg (sub_nonneg.mpr hu.le)
  split_ifs <;> norm_num

private theorem reversible (t : ℝ) (x y : Bool × Bool) :
    weight t x * kernel t x y = weight t y * kernel t y x := by
  rcases x with ⟨_|_, _|_⟩ <;> rcases y with ⟨_|_, _|_⟩ <;>
    simp [weight, kernel] <;> ring

private def model (t : ℝ) (ht : 0 < t) (hu : t < 1) : Chain (Bool × Bool) :=
  have row : ∀ x, ∑ y, kernel t x y = 1 := by
    rintro ⟨_|_, _|_⟩ <;>
      simp [Fintype.sum_prod_type, kernel, weight] <;> ring
  { π := weight t
    K := kernel t
    prob := by simp [Fintype.sum_prod_type, weight]
    pos := by intro x; unfold weight; split <;> linarith
    row := row
    entry := fun x y => (positive ht hu x y).le
    stationary := by
      intro y
      simp_rw [fun x => reversible t x y]
      rw [← mul_sum, row, mul_one] }

private def detector (t : ℝ) (x : Bool × Bool) :=
  (if x.2 then 1 else -1) * (if x.1 then t else 1)

private theorem predict {t : ℝ} (ht : 0 < t) (hu : t < 1) (x : Bool × Bool) :
    (model t ht hu).step (detector t) x =
      if x.1 then 0 else (1-t) * detector t x := by
  rcases x with ⟨_|_, _|_⟩ <;>
    simp [Chain.step, avg, model, Fintype.sum_prod_type,
      kernel, weight, detector]

/-- Even for strictly positive reversible chains satisfying the quadratic
hypothesis of `Chain.contraction_event`, a complete cancellation on a set
of probability above 1-ε may capture less than ε of the initial energy.
Even the total relative loss can be below ε. -/
theorem rare_signal {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Chain (Bool × Bool)) (f : Bool × Bool → ℝ) (s : Finset (Bool × Bool)),
      (∀ x y, 0 < P.K x y) ∧
      (∀ x y, P.π x * P.K x y = P.π y * P.K y x) ∧
      avg P.π f = 0 ∧ (∀ x, f x ≠ 0) ∧ 0 < energy P.π f ∧
      energy P.π (P.step f) ≤ ∑ x, P.π x * (f x * P.step f x) ∧
      1 - ε < ∑ x ∈ s, P.π x ∧ (∀ x ∈ s, P.step f x = 0) ∧
      0 < ∑ x ∈ s, P.π x * f x ^ 2 ∧
      (∑ x ∈ s, P.π x * f x ^ 2) < ε * energy P.π f ∧
      P.loss f < ε * energy P.π f := by
  obtain ⟨t, ht, h⟩ := exists_between (lt_min zero_lt_one (show 0 < ε/3 by positivity))
  obtain ⟨hu, he⟩ := lt_min_iff.mp h
  let P := model t ht hu
  let f := detector t
  let s : Finset (Bool × Bool) := {(true,true), (true,false)}
  have hA : (∑ x ∈ s, P.π x * f x ^ 2) = (1-t)*t^2 := by
    simp [s, P, model, weight, f, detector]; ring
  have hB : energy P.π f = (1-t)*t^2 + t := by
    simp [energy, P, model, weight, f, detector, Fintype.sum_prod_type]; ring
  have hG : energy P.π (P.step f) = (1-t)^2*t := by
    unfold energy P f
    simp_rw [predict]
    simp [Fintype.sum_prod_type, model, weight, detector]; ring
  have ha := mul_pos (sub_pos.mpr hu) (sq_pos_of_pos ht)
  have bound : 3*t^2 < ε * energy P.π f := by
    rw [hB]
    nlinarith [mul_pos hε ha, mul_pos ht (show 0 < ε-3*t by linarith)]
  refine ⟨P, f, s, positive ht hu, reversible t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [avg, Fintype.sum_prod_type, P, model, weight, f, detector]
  · rintro ⟨_|_, _|_⟩ <;> simp [f, detector, ht.ne']
  · rw [hB]
    exact add_pos ha ht
  · have mixed : (∑ x, P.π x * (f x * P.step f x)) = (1-t)*t := by
      unfold P f
      simp_rw [predict]
      simp [Fintype.sum_prod_type, model, weight, detector]; ring
    rw [hG, mixed]
    linarith
  · simp [s, P, model, weight]
    linarith
  · intro x hx
    rw [show P.step f x = _ from predict ht hu x]
    simp [s] at hx
    rcases hx with rfl | rfl <;> rfl
  · rwa [hA]
  · rw [hA]
    nlinarith [pow_pos ht 3]
  · rw [Chain.loss, hB, hG]
    rw [hB] at bound
    linarith [pow_pos ht 3]

end YMMassGap.SignalMass
