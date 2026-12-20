import ShiftBlock
import ym_mass_gap.quantum_rigidity.stress_boost

/-! The mixture bound (7) of stress-boost-bound.md for the actual unselected
stress readings. Only the scalar loss must be measurable over the phases.
Each phase supplies a tilted representation with the Ward identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

def Transverse (r : T.Reconstructed) (n : ℕ) (b loss : ℝ) :=
  ∃ l : T.Character → ℝ, Integrable l T.phaseMeasure ∧
    loss = (∫ χ, l χ ∂T.phaseMeasure) ∧
    ∀ᵐ χ ∂T.phaseMeasure,
      StressBoost.Phase ((n:ℝ)+3) (b*√((n:ℝ)+3))
        (Block.raw r (originPin (label T)) (some χ) (↑(n+1:ℕ)))
        (Block.raw r (originPin (label T)) (some χ) n) (l χ)

theorem transverse_bound (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    {n : ℕ} {b loss : ℝ} (data : Transverse r n b loss) :
    let d := measured (label T) r
    loss ≤ 3*b^2*d (n+1)*log (d n / d (n+1)) := by
  have := r.normalized
  let U := originPin (T:=T) (label T)
  let d := fun (i : ℕ) (χ : T.Character) => Block.raw r U (some χ) i
  have i (m : ℕ) : Integrable (d m) T.phaseMeasure :=
    (Block.raw_cont r U (Nat.cast_nonneg m)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have e (m : ℕ) : (∫ χ, d m χ ∂T.phaseMeasure) = measured (label T) r m :=
    Block.raw_mix r U (Nat.cast_nonneg m)
  have p (m : ℕ) : 0 < ∫ χ, d m χ ∂T.phaseMeasure := by
    rw [e]; exact stress_pos r tr ph m
  obtain ⟨l,il,rfl,h⟩ := data
  have a := StressBoost.mixture (by positivity : 0 < (n:ℝ)+3) _ _ l (i (n+1)) (i n) il h
    (p (n+1)) (p n)
  rw [e,e,mul_pow, sq_sqrt (by positivity : 0 ≤ (n:ℝ)+3), ← mul_assoc,
    mul_div_cancel_right₀ _ (by positivity : (n:ℝ)+3 ≠ 0)] at a
  exact a

theorem transverse_edge (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    {b δ : ℝ} (hb : 0 < b) (hd : 0 < δ)
    (hit : ∃ᶠ n in atTop, ∃ l, Transverse r n b l ∧
      δ * measured (label T) r (n+1) ≤ l) :
    Edge T (δ/(6*b^2)) := by
  rw [show δ/(6*b^2) = δ/(3*b^2)/2 by ring]
  apply stress_edge r tr ph (by positivity)
  apply hit.mono
  rintro n ⟨l,h,le⟩
  have p := stress_pos r tr ph
  apply StressBoost.drop (by positivity : 0 < (n:ℝ)+3) hb (p (n+1)) (p n) _ le
  rw [mul_pow,sq_sqrt (by positivity : 0 ≤ (n:ℝ)+3), ← mul_assoc,
    mul_div_cancel_right₀ _ (by positivity : (n:ℝ)+3 ≠ 0)]
  exact transverse_bound r tr ph h

theorem transverse_block {B : Maxwell.Reference g} {D : WilsonData B C}
    {p : ℕ → ℕ} {F : PeriodPointTable C}
    (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    {K : ℕ} {a b : ℝ} (hk : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (L : ℕ → ℕ × ℕ → ℝ) (l : ℕ → ℝ)
    (limit : ∀ n, Tendsto (L n) iterated (𝓝 (l n)))
    (data : ∀ n, Transverse lim.reconstruction n b (l n))
    (hit : ∃ᶠ n in atTop, ∃ᶠ i in iterated,
      Nonempty (BlockTrial K a ((stressPair T D hp v (n+1)).finite i) (L n i))) :
    Edge T (a^2 / (6*b^2)) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  exact block_edge hp fixed lim v hv hk ha hb L l limit
    (fun n => transverse_bound lim.reconstruction lim.trace ph (data n)) hit

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.transverse_bound
#print axioms YMMassGap.Shift.OpenAI.Ward.transverse_edge
#print axioms YMMassGap.Shift.OpenAI.Ward.transverse_block
