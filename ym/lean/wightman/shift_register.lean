import ShiftStress

/-!
Two separated readouts of bounded approximations to one stress difference.
Correlation matching and reflection positivity for the approximants are
explicit inputs. The approximation index is chosen before the separation.
-/
noncomputable section
set_option autoImplicit false
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Register
open TubeWave Ward

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {γ : ℝ}
    {ρ : ℕ → ℕ → ℝ} {a : ℕ → ℝ}

def tilt (γ : ℝ) (u : ℕ → ℝ) (n : ℕ) := exp (γ*n) * u n

/-- Only pointwise convergence is needed. The normalization a k may diverge. -/
structure Matched (r : T.Reconstructed) (γ : ℝ) (a : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < a k
  limit : ∀ n, Tendsto (fun k => a k * ρ k n) atTop (𝓝 (measured (label T) r n))
  reflect : ∀ k, Monotone (fun n => tilt γ (ρ k) (n+1) - tilt γ (ρ k) n)

private theorem grow {r : T.Reconstructed} (M : Matched r γ a ρ)
    (fail : ¬ Drops γ (measured (label T) r)) :
    ∀ᶠ k in atTop, Tendsto (tilt γ (ρ k)) atTop atTop := by
  unfold Drops at fail
  push Not at fail
  obtain ⟨n,hn⟩ := fail.exists
  refine ((M.limit n).eventually_lt ((M.limit (n+1)).const_mul _) hn).mono ?_
  intro k hk
  have step : ρ k n < exp γ * ρ k (n+1) := by
    apply lt_of_mul_lt_mul_left _ (M.pos k).le
    rw [mul_left_comm]
    exact hk
  have rise : tilt γ (ρ k) n < tilt γ (ρ k) (n+1) := by
    unfold tilt
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add,mul_assoc]
    exact mul_lt_mul_of_pos_left step (exp_pos _)
  apply tendsto_atTop.2
  intro b
  have nb : ¬ ∃ᶠ i in atTop, tilt γ (ρ k) i ≤ b :=
    fun h => rise.not_ge (Wave.sparse_anti (M.reflect k) h n)
  push Not at nb
  exact nb.mono fun _ h => h.le

/-- An occupied spectral strip forces persistent correlation for every
sufficiently accurate fixed approximation, even with no rate of matching. -/
theorem persistent (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    (hg : 0 < γ) (M : Matched r γ a ρ)
    (bad : T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 (γ/2)) ≠ 0) :
    ∀ᶠ k in atTop, Tendsto (tilt γ (ρ k)) atTop atTop :=
  grow M fun d => bad (stress_edge r tr ph hg d).1

/-- The constant can depend on the readout and the good separations
can depend on both. -/
theorem edge (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    (hg : 0 < γ) (M : Matched r γ a ρ)
    (sparse : ∃ᶠ k in atTop, ∃ A : ℝ, ∃ᶠ n in atTop, tilt γ (ρ k) n ≤ A) :
    Edge T (γ/2) := by
  apply stress_edge r tr ph hg
  by_contra fail
  obtain ⟨k,⟨A,hA⟩,h⟩ := (sparse.and_eventually (grow M fail)).exists
  obtain ⟨n,lo,hi⟩ := (hA.and_eventually (h.eventually (eventually_gt_atTop A))).exists
  exact hi.not_ge lo

/-- A single relative drop propagates back to all earlier indices. -/
theorem retreat {u : ℕ → ℝ} {w : ℝ} {m : ℕ} (hw : 0 ≤ w)
    (sq : ∀ j < m, 0 ≤ u j - 2*w*u (j+1) + w^2*u (j+2))
    (last : w*u (m+1) ≤ u m) (k : ℕ) (hk : k ≤ m) : w*u (k+1) ≤ u k := by
  induction hk using Nat.decreasingInduction with
  | self => exact last
  | of_succ j hj ih =>
    linarith only [sq j hj, mul_le_mul_of_nonneg_left ih hw]

variable {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

/-- Each box can supply a single test at a separation growing with the box.
The finite reflection inequalities are explicit inputs on that box. -/
def Moving (γ : ℝ) (b : ℕ → Formula C p) : Prop :=
  ∀ K : ℕ, ∃ᶠ i in iterated, ∃ m : ℕ, K ≤ m ∧
    let u := fun j => (b (2*j)).finite i
    let w := exp (2*γ)
    (∀ j < m, 0 ≤ u j - 2*w*u (j+1) + w^2*u (j+2)) ∧ w*u (m+1) ≤ u m

theorem moving_drops {b : ℕ → Formula C p} (h : Moving γ b) : FiniteDrops γ b := by
  by_contra fail
  unfold FiniteDrops at fail
  push Not at fail
  obtain ⟨K,hK⟩ := eventually_atTop.1 fail
  obtain ⟨i,⟨m,hm,sq,last⟩,lo,hi⟩ := ((h K).and_eventually
    ((hK (2*K) (by omega)).and (hK (2*K+1) (by omega)))).exists
  have t := retreat (u:=fun j => (b (2*j)).finite i) (exp_pos (2*γ)).le sq last K hm
  rw [show 2*(K+1) = 2*K+1+1 by omega, two_mul γ, exp_add] at t
  linarith only [lo, mul_lt_mul_of_pos_left hi (exp_pos γ), t]

theorem moving_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T) (hg : 0 < γ)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (h : Moving γ (stressPair T D hp v)) : Edge T (γ/2) :=
  finite_stress_edge hp fixed lim hg v hv (moving_drops h)

end YMMassGap.Shift.OpenAI.Register

#print axioms YMMassGap.Shift.OpenAI.Register.persistent
#print axioms YMMassGap.Shift.OpenAI.Register.edge
#print axioms YMMassGap.Shift.OpenAI.Register.moving_edge
