import ShiftRegister

/-!
Finite periodic error for time-odd probes, pairing a stress token with its
OS adjoint. The spectral decomposition and the physical response estimate
are separated from the scalar inequalities and the continuum implication.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open YangMills YangMills.Wilson YangMills.Reconstruction Filter Set Real Finset
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Odd
open TubeWave Ward

def series (r : ℝ) (n : ℕ) := ∑ i ∈ range n, (r^2)^i

variable {r s : ℝ} {k n : ℕ}

theorem reflected_sum (hs : 0 ≤ s) (h : s ≤ r^k) (kn : k ≤ n) :
    2 * k * s^2 ≤ series r n * (1 + (r*s)^2) := by
  let f := fun i : ℕ => (r^2)^i
  have term (i : ℕ) (hi : i ∈ range k) :
      2*s^2 ≤ f i + f (k-1-i) * (r*s)^2 := by
    have e : r^i * (r^(k-1-i) * (r*s)) = r^k * s := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_succ]
      have := mem_range.mp hi
      rw [show i + (k-1-i) + 1 = k by omega]
    unfold f
    rw [pow_right_comm r 2 i, pow_right_comm r 2 (k-1-i), ← mul_pow]
    nlinarith only [sq_nonneg (r^i - r^(k-1-i)*(r*s)), e, mul_le_mul_of_nonneg_right h hs]
  have z := sum_le_sum term
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← sum_mul, sum_range_reflect f k] at z
  have m : (∑ i ∈ range k, f i) ≤ series r n :=
    sum_le_sum_of_subset_of_nonneg (range_mono kn) (fun i _ _ => by unfold f; positivity)
  linarith only [z, mul_le_mul_of_nonneg_right m (show 0 ≤ 1 + (r*s)^2 by positivity)]

/-- r is a transfer eigenvalue ratio over one physical unit, n+1 is the
half-period, s measures the remaining distance to the middle. Includes r=1. -/
theorem finite_error (hr : 0 ≤ r) (hk : 0 < k) (kn : k ≤ n)
    (low : r^n ≤ s) (high : s ≤ r^k) :
    (1 + r^n*s)^2 / series r n ≤
      (1 - r^2)*(1 - s^2) + 2/(k:ℝ)*(1 + (r*s)^2) := by
  have rn := pow_nonneg hr n
  have hs := rn.trans low
  have knn : 0 < (k:ℝ) := by positivity
  have pos : 0 < series r n := geom_sum_pos (sq_nonneg r) (hk.trans_le kn).ne'
  have e : series r n * (1 - r^2) = 1 - (r^n)^2 := by
    unfold series
    rw [pow_right_comm r n 2]
    linarith only [geom_sum_mul (r^2) n]
  have b : (r^n + s)^2 ≤ 4*s^2 := by
    nlinarith [mul_le_mul_of_nonneg_right low hs, pow_le_pow_left₀ rn low 2]
  have c := reflected_sum hs high kn
  apply (div_le_iff₀ pos).mpr
  field_simp
  linarith only [mul_le_mul_of_nonneg_left b knn.le,
    congrArg (fun x : ℝ => (k:ℝ) * x * (1-s^2)) e, c]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C} {γ : ℝ}

theorem reverse_lift (ph : Phases T) (ad : D.AdjointOn T) (v : Fin 1 → C.Token)
    (hv : (originPin (T:=T) (label T)).lifts v) :
    (originPin (T:=T) (label T)).lifts (D.starToken ∘ v) := by
  let P := ph.source T.selected
  intro i
  change WilsonData.physicalLabel T (D.starToken (v i)) = label T
  have h : WilsonData.physicalLabel T (v i) = label T := hv i
  rw [ad.respects,h,← P.commonAdjoint]
  exact P.stressAdjoint _ _

def both (T : Hierarchy C) (D : WilsonData B C) (hp : StrictMono p)
    (v : Fin 1 → C.Token) (i : ℕ × ℕ) (j : ℕ) :=
  (stressPair T D hp v (2*j)).finite i +
  (stressPair T D hp (D.starToken ∘ v) (2*j)).finite i

/-- Only the sum of the two reflected readings needs a fractional drop.
The orientation that drops may switch with mesh and separation. -/
theorem paired_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T) (hg : 0 < γ)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (good : ∀ L : ℕ, ∃ᶠ i in iterated, ∃ m : ℕ, L ≤ m ∧
      let u := both T D hp v i
      let w := exp (2*γ)
      (∀ j < m, 0 ≤ u j - 2*w*u (j+1) + w^2*u (j+2)) ∧ w*u (m+1) ≤ u m) :
    Edge T (γ/2) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  have hv' := reverse_lift ph lim.adjoints v hv
  by_cases a : FiniteDrops γ (stressPair T D hp v)
  · exact finite_stress_edge hp fixed lim hg v hv a
  by_cases b : FiniteDrops γ (stressPair T D hp (D.starToken ∘ v))
  · exact finite_stress_edge hp fixed lim hg _ hv' b
  unfold FiniteDrops at a b
  push Not at a b
  obtain ⟨L,hL⟩ := eventually_atTop.1 (a.and b)
  have h (l : ℕ) (hl : L ≤ l) := (hL l hl).1.and (hL l hl).2
  obtain ⟨i,⟨m,hm,sq,last⟩,⟨a₁,b₁⟩,a₂,b₂⟩ :=
    ((good L).and_eventually ((h (2*L) (by omega)).and (h (2*L+1) (by omega)))).exists
  have t := Register.retreat (u:=both T D hp v i) (exp_pos (2*γ)).le sq last L hm
  unfold both at t
  rw [show 2*(L+1) = 2*L+1+1 by omega, two_mul γ, exp_add] at t
  linarith only [a₁, b₁, mul_lt_mul_of_pos_left a₂ (exp_pos γ),
    mul_lt_mul_of_pos_left b₂ (exp_pos γ), t]

/-- Spectral data at one placement. The last sum is an upper envelope for
the sum of the two optimized odd responses by the tiled variance bound. -/
structure Modes (k n : ℕ) (u v q : ℝ) where
  r : ℕ → ℝ
  s : ℕ → ℝ
  c : ℕ → ℝ
  len : k ≤ n
  rp : ∀ i, 0 ≤ r i
  cp : ∀ i, 0 ≤ c i
  low : ∀ i, r i ^ n ≤ s i
  high : ∀ i, s i ≤ r i ^ k
  start : HasSum (fun i => c i * (1 + (r i * s i)^2)) u
  next : HasSum (fun i => c i * (r i ^ 2 + s i ^ 2)) v
  budget : HasSum (fun i => c i * ((1 + r i ^ n * s i)^2 / series (r i) n)) q

theorem summed_error {u v q : ℝ} (m : Modes k n u v q) (hk : 0 < k) :
    q ≤ u - v + 2/(k:ℝ)*u := by
  apply hasSum_le _ m.budget ((m.start.sub m.next).add (m.start.mul_left (2/(k:ℝ))))
  intro i
  have a := finite_error (m.rp i) hk m.len (m.low i) (m.high i)
  linarith only [mul_le_mul_of_nonneg_left a (m.cp i)]

/-- A lower bound may come from any odd trial below the envelope.
No comparison at a second remote time enters. -/
theorem odd_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T) (hg : 0 < γ)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (good : ∀ L : ℕ, ∃ᶠ i in iterated, ∃ m : ℕ, L ≤ m ∧
      let u := both T D hp v i
      let w := exp (2*γ)
      (∀ j < m, 0 ≤ u j - 2*w*u (j+1) + w^2*u (j+2)) ∧
      ∃ k n : ℕ, 0 < k ∧ ∃ q : ℝ, Nonempty (Modes k n (u m) (u (m+1)) q) ∧
        (1 - exp (-(2*γ)) + 2/(k:ℝ))*u m ≤ q) :
    Edge T (γ/2) := by
  apply paired_edge hp fixed lim hg v hv
  intro L
  refine (good L).mono ?_
  rintro i ⟨m,hm,sq,k,n,hk,q,⟨a⟩,lo⟩
  refine ⟨m,hm,sq,?_⟩
  have hi := summed_error a hk
  have z : both T D hp v i (m+1) ≤ exp (-(2*γ)) * both T D hp v i m := by
    linarith only [hi,lo]
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _), mul_comm] at z
  exact z

end YMMassGap.Shift.OpenAI.Odd

#print axioms YMMassGap.Shift.OpenAI.Odd.finite_error
#print axioms YMMassGap.Shift.OpenAI.Odd.reverse_lift
#print axioms YMMassGap.Shift.OpenAI.Odd.paired_edge
#print axioms YMMassGap.Shift.OpenAI.Odd.summed_error
#print axioms YMMassGap.Shift.OpenAI.Odd.odd_edge
