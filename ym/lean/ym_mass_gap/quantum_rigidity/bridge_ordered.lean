module

public import ym_mass_gap.quantum_rigidity.bridge_reading
public import ym_mass_gap.quantum_rigidity.bridge_refinement

/-!
Ordered refinement for stress-shortening.md §3. Supply actual periodic
Wilson marks with the quantitative thermal, size and support bounds.
The finite shortening inequality and both norm identities are derived.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
open MeasureTheory Real Filter Gromov.Quantum.ThermalScale
namespace YMMassGap.BridgeOrdered
open Torus Shift Shift.Cycle StressTransfer BridgeInteger BridgeReading BridgeRefinement

theorem lower {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty X]
    {F : ℕ → X → X → ℝ} (L : Transfer μ F) (n : ℕ) (hn : 0 < n) :
    1 ≤ H L n := by
  rw [H,L.scale, one_le_div (pow_pos (pow_pos L.pos _) _)]
  exact (L.level n hn).lower

inductive Box (D C η loss : ℝ) (s k : ℕ) : Prop
  | wilson {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
      [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (A : Action G)
      {t m r : ℕ} [NeZero t] (F : Observable G t) (p : 0 < m) (e : m+r = t)
      (loc : Local m F) (hs : 0 < s) (hr : s ≤ r) (hb : 8*s ≤ (t+s)/k)
      (arm : D ≤ C*r) (piece : D ≤ C*(((t+s)/k:ℕ):ℝ))
      (M : ℝ) (pm : 0 < M) (growth : M ≤ D^(4+η/2)) (mark : ∀ u, |F u| ≤ M)
      (thermal : H (W ν A t) m ≤ C) (short : √(H (W ν A t) ((t+s)/k/2)) ≤ C)
      (pos : 0 < mass ν A F t (NeZero.pos _)) (base : 1 ≤ C * mass ν A F t (NeZero.pos _))
      (identify : loss = mean ν A (fun u => (reading ν A F t (NeZero.pos _) u -
        reading ν A F (t+s) (by omega) u)^2) / mass ν A F t (NeZero.pos _))

def Runs (D : ℕ → ℝ) (loss : ℕ → ℕ → ℝ) (α : ℝ) :=
  Tendsto D atTop atTop ∧ ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D n^(1-α) →
      Box (D n) C η (loss n s) s k

theorem period {D : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {α : ℝ} (runs : Runs D loss α) :
    RawPeriod D loss α := by
  refine ⟨runs.1, ?_⟩
  intro δ hd hd' k hk η hp
  obtain ⟨C,hc,h⟩ := runs.2 k hk η hp
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn
  intro s hs size
  cases hn s hs size with
  | @wilson G _ _ _ _ _ _ _ ν _ _ _ A t m r _ F p e loc ps hr hb arm piece M pm growth mark
      thermal short pos base identify =>
    have ht := NeZero.pos t
    have low := lower (W ν A t) t ht
    have c : 0 < C := by linarith
    have b : 0 < (t+s)/k := by omega
    have hpos : 0 < H (W ν A t) t := by linarith
    refine ⟨M, H (W ν A t) m, mass ν A F t ht * H (W ν A t) t, r, ((t+s)/k:ℕ),
      H (W ν A t) ((t+s)/k/2), pm, growth, lower _ m p, thermal, mul_pos pos hpos,
      base.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right pos.le low) c.le),
      by exact_mod_cast (show 0 < r by omega), arm, by exact_mod_cast b, piece, short, ?_, ?_⟩
    · rw [identify]
      apply div_nonneg _ pos.le
      unfold mean
      have z : 0 < Cycle.total ν A t := by
        rw [← total_stack ν A t 0]
        exact stack_Z ν A ht 0
      apply div_nonneg _ z.le
      apply integral_nonneg
      intro u
      apply mul_nonneg _ (sq_nonneg _)
      simp only [Cycle.weight,ContinuousMap.coe_mk]
      apply Finset.prod_nonneg
      intro i _
      exact (exp_pos _).le
    rw [identify]
    exact relative ν A F p e loc ps hr hk hb hd hd'.le mark pos

theorem uniform {D : ℕ → ℕ → ℝ} {loss : ℕ → ℕ → ℕ → ℝ} {α : ℝ} (ha : 0 < α)
    (runs : ∀ᶠ r in atTop, Runs (D r) (loss r) α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (atTop : Filter ℕ).curry atTop,
      ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D i.1 i.2 ^ (1-α) → |loss i.1 i.2 s| < ε :=
  raw_uniform ha (runs.mono fun _ hr => period hr) he

end YMMassGap.BridgeOrdered
