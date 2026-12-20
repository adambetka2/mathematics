module

public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-! Modewise estimate for a translated difference of a stress insertion.
The Wilson transfer expansion is separate from this scalar lemma. -/
@[expose] public section
namespace YMMassGap.FilteredOdd
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- t=r^n, s=(y/x)^d, w=(y/x)^(d-l), z=(y/x)^l with 0 ≤ l ≤ d ≤ nh. -/
theorem filtered {r t s z w S : K}
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (ht : 0 ≤ t) (hts : t ≤ s) (hsz : s ≤ z) (hz : z ≤ 1)
    (hS : 0 < S) (hgeom : S*(1-r^2) = 1-t^2) :
    ((1-z) + t*w*(1-z))^2 / S ≤ (1-r^2)*(1-s^2) := by
  have he := mul_nonneg ht hw
  have hf : t*w ≤ t := by simpa using mul_le_mul_of_nonneg_left hw1 ht
  have h1 : 0 ≤ (1-z)+t*w*(1-z) :=
    add_nonneg (sub_nonneg.mpr hz) (mul_nonneg he (sub_nonneg.mpr hz))
  have h2 : (1-z)+t*w*(1-z) ≤ (1-s)*(1+t) := by
    have := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hz)
    nlinarith [mul_nonneg (sub_nonneg.mpr hsz) ht]
  have h3 := mul_self_le_mul_self h1 h2
  rw [div_le_iff₀ hS, mul_comm _ S, ← mul_assoc, hgeom]
  rw [sq]
  apply h3.trans
  have h4 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hsz.trans hz))
    (add_nonneg (show (0:K) ≤ 1 from zero_le_one) ht)) (sub_nonneg.mpr hts)
  linarith

/-- Sum the mode comparison with nonnegative spectral weights. The bound
on the response from the Wilson kernel expansion is an explicit input. -/
theorem finite_modes {ι : Type*} (I : Finset ι) (r t s z w S c : ι → K)
    (data : ∀ i ∈ I, 0 ≤ c i ∧ 0 ≤ w i ∧ w i ≤ 1 ∧ 0 ≤ t i ∧
      t i ≤ s i ∧ s i ≤ z i ∧ z i ≤ 1 ∧ 0 < S i ∧ S i*(1-r i^2) = 1-t i^2)
    {Q U V : K}
    (response : Q ≤ ∑ i ∈ I, c i * (((1-z i) + t i*w i*(1-z i))^2 / S i))
    (before : U = ∑ i ∈ I, c i * (1+(r i*s i)^2))
    (after : V = ∑ i ∈ I, c i * (r i^2+s i^2)) :
    Q ≤ U - V := by
  rw [before, after, ← Finset.sum_sub_distrib]
  refine response.trans (Finset.sum_le_sum ?_)
  intro i hi
  obtain ⟨hc, hw, hw1, ht, hts, hsz, hz, hS, hg⟩ := data i hi
  exact (mul_le_mul_of_nonneg_left (filtered hw hw1 ht hts hsz hz hS hg) hc).trans_eq
    (by ring)

/-- Accumulated positive tests across a window of H microscopic steps. -/
theorem window (Q U : ℕ → K) (H : ℕ)
    (test : ∀ j < H, Q j ≤ U j - U (j+1)) :
    ∑ j ∈ Finset.range H, Q j ≤ U 0 - U H := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have prev := ih (fun j hj => test j (Nat.lt_succ_of_lt hj))
    linarith [test n (Nat.lt_succ_self n)]

theorem fractional (Q U : ℕ → K) (H : ℕ) (η : K)
    (test : ∀ j < H, Q j ≤ U j - U (j+1))
    (response : η * U 0 ≤ ∑ j ∈ Finset.range H, Q j) :
    U H ≤ (1-η) * U 0 := by
  linarith [window Q U H test]

end YMMassGap.FilteredOdd
