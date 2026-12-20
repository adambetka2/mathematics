module

public import ym_mass_gap.angular.overlap

/-! A collective obstruction at the running coupling. If a sum has
one-step error of order 1/D, its variance must exceed the sum of the
individual second moments by almost a full power of D. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Filter Topology
variable {s : Finset (Link4 L T)} {m d : ℕ} {ι : Type*}
variable {I : Finset ι} {A : ι → Finset (Link4 L T)} {H : ι → Config4 L T → ℝ}

theorem subpower {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope))
    (m : ℕ) {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (a : ℝ), 0 < a ∧ 4 / 2^k ≤ a^2 ∧
      ∀ᶠ n in atTop, 0 ≤ β n ∧
        (6 * exp ((8*k+9) * (m+1) + 6*a*β n))^d ≤ exp (ε * log (D n:ℝ)) := by
  let a := ε / (6*d)
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4 / a^2) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,a,pa,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hk |>.le
  let c : ℝ := d * (log 6 + (8*k+9) * (m+1))
  have den : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  have large := (tendsto_log_atTop.comp den).const_mul_atTop (show 0 < ε/2 by positivity)
  filter_upwards [rates mono run,large.eventually (eventually_ge_atTop c)] with n rate big
  refine ⟨rate.1,?_⟩
  have step : (d:ℝ) * (6*a*β n) = ε * β n := by
    unfold a
    have nd : (d:ℝ) ≠ 0 := by positivity
    field_simp
  have x : (6 * exp ((8*k+9) * (m+1) + 6*a*β n))^d =
      exp (c + ε * β n) := by
    rw [← step]
    unfold c
    rw [← mul_add,exp_natCast_mul,exp_add,exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 6)]
    ring
  change c ≤ ε/2 * log (D n:ℝ) at big
  rw [x,exp_le_exp]
  linarith only [big,mul_le_mul_of_nonneg_left rate.2.2 hε.le,mul_pos hε rate.2.1]

/-- Every family may vary with the cutoff, including its cardinality. The
positive number of tagged links per term and angular bound are fixed. -/
theorem incoherent {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope))
    (m : ℕ) {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
      ∀ {ι : Type*} (I : Finset ι) (A : ι → Finset (Link4 L T)) (s : Finset (Link4 L T))
        (H : ι → Config4 L T → ℝ) (G : Config4 L T → ℝ),
      Set.InjOn A (I : Set ι) → (∀ j ∈ I, A j ⊆ s ∧ (A j).card = d) →
      (∀ j ∈ I, Tagged s (A j) (H j)) → (∀ j ∈ I, Observable (H j)) →
      (∀ j ∈ I, ∀ e ∈ s, Band e 0 m (H j)) →
      Observable G → (∀ e ∈ s, Blind e G) →
      ∑ j ∈ I, pair (β n) (H j) (H j) ≤ exp (ε * log (D n:ℝ)) * error (β n) (superpose I H) G := by
  obtain ⟨k,a,pa,hk,h⟩ := subpower mono run m hd hε
  filter_upwards [h] with n hn
  intro L T _ _ hL hT ι I A s H G inj sz tags obs bands hg out
  exact (overlap hL hT hn.1 pa.le hk le_rfl inj sz tags obs bands hg out
    (fun z => absurd z hd.ne')).trans (mul_le_mul_of_nonneg_right hn.2 (error_nonneg _ _ _))

/-- The subpower bound and an O(1/D) prediction contradict a nonzero
incoherent fraction, or even a fraction falling as D^(-α) for α < 1-ε. -/
theorem required_power {u E V P C ε : ℝ} (h : P ≤ exp (ε*u) * E)
    (slow : E ≤ C * exp (-u) * V) : exp ((1-ε)*u) * P ≤ C * V := by
  have p := mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left slow (exp_pos _).le)) (exp_pos ((1-ε)*u)).le
  refine p.trans (le_of_eq ?_)
  calc
    _ = exp ((1-ε)*u + ε*u + (-u)) * (C * V) := by rw [exp_add,exp_add]; ring
    _ = _ := by ring_nf; rw [exp_zero,one_mul]

end YMMassGap.Angular
