module

public import MassGap.WeakCoupling.NoiseCancellation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

theorem euler_angles (q : SU2) : ∃ r s t : ℝ,
    q = su2ExpAxis 0 r * su2ExpAxis 1 s * su2ExpAxis 0 t := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨q.1 0, q.1 1⟩ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨q.1 2, q.1 3⟩ := ⟨_, rfl⟩
  have nz : ‖z‖ ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz]; ring
  have nw : ‖w‖ ^ 2 = q.1 2 ^ 2 + q.1 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw]; ring
  have one : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by rw [nz, nw]; linarith [q.2]
  have c1 : Real.cos (Real.arccos ‖z‖) = ‖z‖ :=
    Real.cos_arccos (by linarith [norm_nonneg z]) (by nlinarith [sq_nonneg ‖w‖, norm_nonneg z])
  have s1 : Real.sin (Real.arccos ‖z‖) = ‖w‖ := by
    rw [Real.sin_arccos, show 1 - ‖z‖ ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg w)]
  have z0 : ‖z‖ * Real.cos (Complex.arg z) = q.1 0 := by rw [Complex.norm_mul_cos_arg, hz]
  have z1 : ‖z‖ * Real.sin (Complex.arg z) = q.1 1 := by rw [Complex.norm_mul_sin_arg, hz]
  have w0 : ‖w‖ * Real.cos (Complex.arg w) = q.1 2 := by rw [Complex.norm_mul_cos_arg, hw]
  have w1 : ‖w‖ * Real.sin (Complex.arg w) = q.1 3 := by rw [Complex.norm_mul_sin_arg, hw]
  obtain ⟨r, hr⟩ : ∃ r, r = (Complex.arg z + Complex.arg w) / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (Complex.arg z - Complex.arg w) / 2 := ⟨_, rfl⟩
  have ez : Complex.arg z = r + t := by rw [hr, ht]; ring
  have ew : Complex.arg w = r - t := by rw [hr, ht]; ring
  rw [ez, Real.cos_add] at z0
  rw [ez, Real.sin_add] at z1
  rw [ew, Real.cos_sub] at w0
  rw [ew, Real.sin_sub] at w1
  refine ⟨r, Real.arccos ‖z‖, t, ?_⟩
  apply Subtype.ext; funext i
  change q.1 i = SU2.qmul (SU2.qmul (su2ExpAxis 0 r).1 (su2ExpAxis 1 (Real.arccos ‖z‖)).1)
    (su2ExpAxis 0 t).1 i
  fin_cases i <;> simp [SU2.qmul, su2ExpAxis, c1, s1] <;> linarith

lemma constant_on_link {f : Config4 L T → ℝ}
    (h : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2 f fun _ => 0) (e : Link4 L T)
    (U : Config4 L T) (v : SU2) : f (Function.update U e v) = f U := by
  have flow : ∀ (a : Fin 3) (t : ℝ) (V : Config4 L T),
      f (Function.update V e (V e * su2ExpAxis a t)) = f V := by
    intro a t V
    have c := is_const_of_deriv_eq_zero
      (f := fun s => f (Function.update V e (V e * su2ExpAxis a s)))
      (fun s => ((h (e, a)).2.2 V s).differentiableAt) (fun s => ((h (e, a)).2.2 V s).deriv) t 0
    simpa [su2ExpAxis_zero] using c
  obtain ⟨r, s, t, q⟩ := euler_angles ((U e)⁻¹ * v)
  have a1 := flow 0 r U
  have a2 := flow 1 s (Function.update U e (U e * su2ExpAxis 0 r))
  have a3 := flow 0 t (Function.update U e (U e * su2ExpAxis 0 r * su2ExpAxis 1 s))
  simp only [Function.update_self, Function.update_idem] at a2 a3
  rw [show v = U e * su2ExpAxis 0 r * su2ExpAxis 1 s * su2ExpAxis 0 t by
    rw [mul_assoc, mul_assoc, ← mul_assoc (su2ExpAxis 0 r), ← q, mul_inv_cancel_left], a3, a2, a1]

theorem constant_of_deriv {f : Config4 L T → ℝ}
    (h : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2 f fun _ => 0) (U V : Config4 L T) :
    f U = f V := by
  classical
  have step : ∀ s : Finset (Link4 L T), f (s.piecewise U V) = f V := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert e s _ ih => rw [Finset.piecewise_insert, constant_on_link h, ih]
  have h2 := step Finset.univ
  rwa [Finset.piecewise_univ] at h2

end YMMassGap.WeakCoupling
