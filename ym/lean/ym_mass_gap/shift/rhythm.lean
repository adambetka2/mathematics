module

public import ym_mass_gap.shift.phases
public import ym_mass_gap.shift.gram

/-!
# Discrete diagonal tests, continuous separation and individual phases

Arbitrarily late successful readings of the unselected diagonal
suffice. The successful integer separations can depend on the word.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Real Filter
open YMMassGap.Periods

namespace YMMassGap.Shift.Wave

def Dips (γ : ℝ) (u : ℕ → ℝ) := ∃ M : ℝ, ∃ᶠ n : ℕ in atTop, exp (γ*n) * u n ≤ M

structure Reflections (f : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 ≤ f t
  bound : ∃ K : ℝ, ∀ t, 0 ≤ t → f t ≤ K
  square : ∀ t a, 0 ≤ t → 0 ≤ a → ∀ c : ℝ,
    0 ≤ f t - 2*c*f (t+a) + c^2*f (t+2*a)

theorem sparse_anti {v : ℕ → ℝ} (h : Monotone (fun n => v (n+1)-v n))
    {M : ℝ} (hm : ∃ᶠ n : ℕ in atTop, v n ≤ M) (i : ℕ) : v (i+1) ≤ v i := by
  by_contra! hbad
  have large (n : ℕ) : v i + n*(v (i+1)-v i) ≤ v (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      have r : v (i+1) - v i ≤ v (i+n+1) - v (i+n) := h (Nat.le_add_right _ _)
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((M-v i)/(v (i+1)-v i))
  obtain ⟨m,hm',hm''⟩ := (hm.and_eventually (eventually_ge_atTop (i+k))).exists
  have l := large (m-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ m)] at l
  have e : (k:ℝ) ≤ ((m-i:ℕ):ℝ) := by exact_mod_cast (show k ≤ m-i by omega)
  rw [div_lt_iff₀ (sub_pos.mpr hbad)] at hk
  linarith only [hk,hm',l,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hbad.le)]

variable {f : ℝ → ℝ} {γ : ℝ}

theorem Reflections.anti (h : Reflections f) {t s : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    f t ≤ f s := by
  let v (n : ℕ) := f (s+n*(t-s))
  have p := sub_nonneg.mpr ht
  have m : Monotone (fun n => v (n+1) - v n) := by
    apply monotone_nat_of_le_succ
    intro n
    have d := h.square (s+n*(t-s)) (t-s) (by positivity) p 1
    unfold v
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    rw [show s + ((n:ℝ)+1)*(t-s) = s+n*(t-s)+(t-s) by ring,
      show s + ((n:ℝ)+1+1)*(t-s) = s+n*(t-s)+2*(t-s) by ring]
    linarith
  obtain ⟨K,b⟩ := h.bound
  have a := sparse_anti m (M:=K)
    (Eventually.of_forall (fun n : ℕ => b (s+n*(t-s)) (by positivity))).frequently 0
  simpa [v] using a

theorem Reflections.convex (h : Reflections f) (γ : ℝ) :
    ConvexLoss (fun n => exp (γ*n)*f n) := by
  refine ⟨fun n => mul_nonneg (exp_pos _).le (h.pos _ (by positivity)),
    monotone_nat_of_le_succ ?_⟩
  intro n
  have b := mul_nonneg (exp_pos (γ*n)).le
    (h.square n 1 (by positivity) zero_le_one (exp γ))
  simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
  rw [show (n:ℝ)+1+1 = n+2*1 by ring]
  linarith only [b]

theorem Reflections.real_bound (h : Reflections f) (hg : 0 ≤ γ)
    (b : ∀ n : ℕ, exp (γ*n) * f n ≤ f 0) {t : ℝ} (ht : 0 ≤ t) :
    exp (γ*t) * f t ≤ exp γ * f 0 := by
  have a := h.anti (Nat.cast_nonneg _) (Nat.floor_le ht)
  have e : exp (γ*t) ≤ exp γ * exp (γ*⌊t⌋₊) := by
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one t).le hg]
  refine (mul_le_mul e a (h.pos t ht) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b _) (exp_pos _).le

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}
    [ν.IsOpenPosMeasure] {F : X → ℝ → ℝ}

/-- The mixture may pass a sparse test at different separations for
different observables. The estimate in each phase holds at all times. -/
theorem individual (h : ∀ x, Reflections (F x)) (hg : 0 ≤ γ)
    (ct : ∀ n : ℕ, Continuous (fun x => F x n))
    (hi : ∀ n : ℕ, Integrable (fun x => F x n) ν)
    (good : Dips γ (fun n => ∫ x, F x n ∂ν)) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    exp (γ*t)*F x t ≤ exp γ * F x 0 := by
  let u (n : ℕ) (y : X) := exp (γ*n)*F y n
  have cv (y : X) : ConvexLoss (fun n => u n y) := (h y).convex γ
  have i (n : ℕ) : Integrable (u n) ν := (hi n).const_mul _
  have c (n : ℕ) : Continuous (u n) := continuous_const.mul (ct n)
  let v (n : ℕ) := ∫ y, u n y ∂ν
  have m : Monotone (fun n => v (n+1)-v n) := by
    intro a b hab
    dsimp only [v]
    rw [← integral_sub (i _) (i _),← integral_sub (i _) (i _)]
    exact integral_mono ((i _).sub (i _)) ((i _).sub (i _)) (fun y => (cv y).2 hab)
  obtain ⟨M,ok⟩ := good
  have z : ∃ᶠ n in atTop, v n ≤ M := by simpa only [v,u,integral_const_mul] using ok
  have a : ∀ y n, u (n+1) y ≤ u n y :=
    mixture_convex i c cv (Eventually.of_forall (sparse_anti m z)).frequently
  apply (h x).real_bound hg _ ht
  intro n
  have l : u n x ≤ u 0 x := (show Antitone (fun j => u j x) from antitone_nat_of_succ_le (a x)) (Nat.zero_le n)
  simpa [u] using l

end YMMassGap.Shift.Wave
