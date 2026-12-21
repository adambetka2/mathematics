import ShiftEdge
import PhysicalDecayCheck
import ym_mass_gap.strip_response.energy
import ym_mass_gap.scale_anomaly.continuum_log2_wiring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A finite sequence of pressure comparisons on the same Wilson family.
The initial bound and a signed energy estimate before the first crossing
are hypotheses. The stopping index is independent of period and mesh. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open YangMills YangMills.Wilson MeasureTheory Filter Real
open Gromov.Quantum.Thermal
open YMMassGap.Torus YMMassGap.StripResponse YMMassGap.ThermalBridge
open YMMassGap.Shift.OpenAI YMMassGap.Shift.OpenAI.TubeWave

namespace YMMassGap.PressureDescent

variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
  {run : Construction g}

def boxes (C : WilsonFamily g) (p N : ℕ) :=
  table (action g (C.beta N p)) C.haar

theorem setup (r : run.Realizes B) :
    WilsonTrajectory B run.family ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ p,
      |run.family.beta N p / log (den run.family N) - 2 * wilsonOneLoop B| < ε) ∧
    (∀ᶠ N in atTop, 2000 ≤ den run.family N) ∧
    ∀ p h, (run.refine p h).hierarchy.theory.Axioms := by
  obtain ⟨D,_,_,lim⟩ := r.2
  refine ⟨r.1,?_,run.family.denominatorStrict.tendsto_atTop.eventually
    (eventually_ge_atTop 2000),fun p h => (lim p h).reconstruction.axioms⟩
  intro ε he
  simpa only [WilsonFamily.mesh,inv_inv,den] using D.running ε he

/-- Cancel an arbitrary extensive term. Its value need never be estimated. -/
theorem initial {Z : ThermalBridge.Table} {t : ℕ} {f U : ℝ}
    (upper : cube Z t - f ≤ U) (lower : 0 ≤ cube Z (3*t) - 81*f) :
    pressure Z t ≤ 81*U := by
  unfold pressure
  linarith

theorem triple {Z : ThermalBridge.Table} (t : ℕ) :
    pressure Z (3*t) = 81 * pressure Z t -
      (6561*cube Z t - 162*cube Z (3*t) + cube Z (3*(3*t))) := by
  unfold pressure
  ring

section Energy
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν]

theorem integrable_energy (n : ℕ) :
    IntervalIntegrable (meanEnergy A ν n) volume 0 1 := by
  obtain ⟨M,_,bd⟩ := A.bounded
  have eq : meanEnergy A ν n = fun b => -deriv
      (fun x => log (torus (A.at x) ν (2*n) (2*n) (2*n) (2*n))) b := by
    funext b
    rw [(log_torus_deriv (ν:=ν) A n b).deriv,neg_neg]
  refine (intervalIntegrable_const (c:=load M n)).mono_fun ?_ ?_
  · rw [eq]
    exact (measurable_deriv _).neg.aestronglyMeasurable
  · exact Eventually.of_forall fun b => by
      simp only [Real.norm_eq_abs]
      exact (meanEnergy_abs (ν:=ν) A bd n b).trans (le_abs_self _)

theorem integrated_energy (n : ℕ) :
    (∫ b in (0:ℝ)..1, meanEnergy A ν n b) = -cube (table A ν) n := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun b _ => log_torus_deriv (ν:=ν) A n b) (integrable_energy A ν n).neg
  have zero : cube (table (A.at 0) ν) n = 0 := by
    unfold cube table torus part
    simp [energy_at]
  have one : cube (table (A.at 1) ν) n = cube (table A ν) n := by
    unfold cube table torus part
    simp [energy_at]
  rw [intervalIntegral.integral_neg] at h
  change -(∫ b in (0:ℝ)..1, meanEnergy A ν n b) =
    cube (table (A.at 1) ν) n - cube (table (A.at 0) ν) n at h
  rw [one,zero,sub_zero] at h
  rw [← h,neg_neg]

/-- All three means use the same scaled action b A. -/
def gain (t : ℕ) (b : ℝ) :=
  82 * meanEnergy A ν (3*t) b - 81 * meanEnergy A ν t b -
    meanEnergy A ν (3*(3*t)) b

theorem gain_exact (t : ℕ) :
    (∫ b in (0:ℝ)..1, gain A ν t b) =
      pressure (table A ν) t - pressure (table A ν) (3*t) := by
  have i := integrable_energy A ν
  unfold gain
  rw [intervalIntegral.integral_sub (((i (3*t)).const_mul 82).sub ((i t).const_mul 81))
        (i (3*(3*t))),
      intervalIntegral.integral_sub ((i (3*t)).const_mul 82) ((i t).const_mul 81),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integrated_energy,integrated_energy,integrated_energy]
  unfold pressure
  ring

end Energy

section Transfer
variable {Z : ThermalBridge.Table} (H : Tori Z) {t : ℕ}

private theorem stretch_three {X : ℕ → ℕ → ℝ} (s : Slice X) (ht : 3 ≤ t) :
    X (3*(3*t)) t ≤ 9/2 * X (3*t) t := by
  have he := s.grow (p:=3*t) (a:=3*(3*t)) ht (by omega) (by omega)
  push_cast at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by exact_mod_cast (show 0 < t by omega))
  linarith only [he]

include H in
theorem growth (ht : 3 ≤ t) :
    0 ≤ pressure Z t ∧ pressure Z (3*t) ≤ 330 * pressure Z t := by
  have hn : 3 ≤ 3*t := by omega
  have hm : 3 ≤ 3*(3*t) := by omega
  have s := H.box.nonneg ht
  have hp := (partition H ht).1
  unfold seed at s hp
  have z : 0 ≤ pressure Z t := by linarith only [s,hp,pressure_controls H ht]
  have last : 2 * H.thermal (3*t) (3*t) (3*t) t ≤ pressure Z t := by
    have pos (i j k : ℕ) (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) :
        0 ≤ stretch Z i j k t :=
      (mul_nonneg (by norm_num) ((H.box.first j k hj hk).pos i t hi ht)).trans
        (stretch_bounds H hi hj hk ht).1
    rw [telescope H ht]
    linarith only [(stretch_bounds H hn hn hn ht).1,pos t t t ht ht ht,
      pos (3*t) t t hn ht ht,pos (3*t) (3*t) t hn hn ht]
  have e₁ := stretch_three (H.box.first _ _ hn hn) ht
  have e₂ := stretch_three (H.box.second _ _ hm hn) ht
  have e₃ := stretch_three (H.box.third _ _ hm hm) ht
  have b (a b c : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) :
      stretch Z a b c (3*t) ≤ 3 * H.thermal a b c t :=
    (stretch_bounds H ha hb hc hn).2.trans
      (mul_le_mul_of_nonneg_left ((H.box.first b c hb hc).anti a t (3*t) ha ht (by omega))
        (by norm_num))
  refine ⟨z,?_⟩
  rw [telescope H hn]
  linarith only [last,z,e₁,e₂,e₃,b _ _ _ hn hn hn,
    b _ _ _ hm hn hn,b _ _ _ hm hm hn,b _ _ _ hm hm hm]

include H in
theorem activate (ht : 2000 ≤ t) (h : pressure Z t ≤ 3/100) :
    pressure Z (444*t) ≤ 1/2000 := by
  rw [show 444*t = 3*(148*t) by ring]
  exact symmetric_of_standard H (by omega) (symmetric_standard H ht h)

include H in
theorem activate_4corner (ht : 3 ≤ t) (h : pressure Z t ≤ 8/135) :
    pressure Z (192*t) ≤ 1/2000 :=
  (YMMassGap.ScaleAnomaly.ContinuumLog2Wiring.defect_and_pressure_of_pressure_eight_135 H ht h).2

end Transfer

/-- The measured loss when the two-link parameter is tripled.
The action here already includes the trajectory coupling. -/
def loss (C : WilsonFamily g) (p N k : ℕ) :=
  ∫ b in (0:ℝ)..1, gain (action g (C.beta N p)) C.haar (3^k * den C N) b

def P (C : WilsonFamily g) (p N k : ℕ) :=
  pressure (boxes C p N) (3^k * den C N)

theorem loss_eq (C : WilsonFamily g) (p N k : ℕ) :
    loss C p N k = P C p N k - P C p N (k+1) := by
  unfold loss P boxes
  rw [gain_exact,pow_succ',mul_assoc]

/-- Errors may be concentrated on arbitrary scales or depend on the box.
Only the total budget through K matters. The inequality is required
only while the pressure is above the entry threshold. -/
def Window (C : WilsonFamily g) (p N K : ℕ) (M δ E : ℝ) : Prop :=
  P C p N 0 ≤ M ∧ ∃ err : ℕ → ℝ, (∑ k ∈ Finset.range K, err k) ≤ E ∧
    ∀ k < K, 3/100 < P C p N k → δ ≤ loss C p N k + err k

theorem stop {p N K : ℕ} {M δ E : ℝ} (ht : 2000 ≤ den C N)
    (win : Window C p N K M δ E) (budget : M + E ≤ K * δ + 3/100) :
    pressure (boxes C p N) ((444 * 3^K) * den C N) ≤ 1/2000 := by
  obtain ⟨H⟩ := exists_tori (ν:=C.haar) (action g (C.beta N p))
  change Tori (boxes C p N) at H
  obtain ⟨base,err,cap,step⟩ := win
  have large (k : ℕ) : 2000 ≤ 3^k * den C N :=
    ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have aux (k : ℕ) (hk : k ≤ K) :
      pressure (boxes C p N) (444 * (3^k * den C N)) ≤ 1/2000 ∨
      P C p N k + k * δ ≤ M + ∑ j ∈ Finset.range k, err j := by
    induction k with
    | zero => right; simpa using base
    | succ k ih =>
      have advance : 444 * (3^(k+1) * den C N) = 3 * (444 * (3^k * den C N)) := by ring
      have carry (h : pressure (boxes C p N) (444 * (3^k * den C N)) ≤ 1/2000) :
          pressure (boxes C p N) (444 * (3^(k+1) * den C N)) ≤ 1/2000 := by
        rw [advance]
        exact reserve H (by have := large k; omega) (by linarith only [h])
      rcases ih (by omega) with cold|warm
      · exact Or.inl (carry cold)
      by_cases good : P C p N k ≤ 3/100
      · exact Or.inl (carry (activate H (large k) good))
      have drop := step k hk (lt_of_not_ge good)
      rw [loss_eq] at drop
      right
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith only [warm,drop]
  rw [Nat.mul_assoc]
  rcases aux K le_rfl with h|h
  · exact h
  · apply activate H (large K)
    change P C p N K ≤ 3/100
    linarith only [h,cap,budget]

/-- A common finite horizon suffices. No uniform mesh cutoff over periods. -/
def Descent (C : WilsonFamily g) : Prop :=
  ∃ (K : ℕ) (M δ E : ℝ), M + E ≤ K * δ + 3/100 ∧
    ∃ᶠ p in atTop, ∃ᶠ N in atTop, Window C p N K M δ E

theorem finish (r : run.Realizes B) (d : Descent run.family) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p) (m : ℝ), 0 < m ∧
      PhysicalDecayAt (run.refine p h).hierarchy m := by
  obtain ⟨K,M,δ,E,budget,many⟩ := d
  let L : ℕ := 444*3^K
  have hl : 0 < L := by unfold L; positivity
  have test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      pressure (boxes run.family p N) (L * den run.family N) ≤ 151/100000 := by
    refine many.mono fun p hp => (hp.and_eventually (setup r).2.2.1).mono ?_
    exact fun N hn => (stop hn.2 hn.1 budget).trans (by norm_num)
  obtain ⟨p,h,_,edge⟩ := pressure_edge r hl test
  have hm : 0 < log (1900/96)/(2*(L:ℝ)) := div_pos (log_pos (by norm_num)) (by positivity)
  exact ⟨p,h,_,hm,(physicalDecayAt_iff_edge r p h hm).mpr edge⟩

theorem all_groups (input : ∀ g : GaugeGroup, g.IsSimple →
    ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ Descent run.family) :
    PositivePhysicalDecay := by
  intro g hg
  obtain ⟨B,run,r,d⟩ := input g hg
  exact ⟨B,run,r,finish r d⟩

/-- 4-Corner upgraded window with nearly `2×` wider entry threshold `8/135` (vs `3/100`)
and `t ≥ 3` (no `2000 ≤ den` needed for `stop_4corner`). -/
def Window4Corner (C : WilsonFamily g) (p N K : ℕ) (M δ E : ℝ) : Prop :=
  P C p N 0 ≤ M ∧ ∃ err : ℕ → ℝ, (∑ k ∈ Finset.range K, err k) ≤ E ∧
    ∀ k < K, 8/135 < P C p N k → δ ≤ loss C p N k + err k

theorem stop_4corner {p N K : ℕ} {M δ E : ℝ} (ht : 3 ≤ den C N)
    (win : Window4Corner C p N K M δ E) (budget : M + E ≤ K * δ + 8/135) :
    pressure (boxes C p N) ((192 * 3^K) * den C N) ≤ 1/2000 := by
  obtain ⟨H⟩ := exists_tori (ν:=C.haar) (action g (C.beta N p))
  change Tori (boxes C p N) at H
  obtain ⟨base,err,cap,step⟩ := win
  have large (k : ℕ) : 3 ≤ 3^k * den C N :=
    ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have aux (k : ℕ) (hk : k ≤ K) :
      pressure (boxes C p N) (192 * (3^k * den C N)) ≤ 1/2000 ∨
      P C p N k + k * δ ≤ M + ∑ j ∈ Finset.range k, err j := by
    induction k with
    | zero => right; simpa using base
    | succ k ih =>
      have advance : 192 * (3^(k+1) * den C N) = 3 * (192 * (3^k * den C N)) := by ring
      have carry (h : pressure (boxes C p N) (192 * (3^k * den C N)) ≤ 1/2000) :
          pressure (boxes C p N) (192 * (3^(k+1) * den C N)) ≤ 1/2000 := by
        rw [advance]
        exact reserve H (by have := large k; omega) (by linarith only [h])
      rcases ih (by omega) with cold|warm
      · exact Or.inl (carry cold)
      by_cases good : P C p N k ≤ 8/135
      · exact Or.inl (carry (activate_4corner H (large k) good))
      have drop := step k hk (lt_of_not_ge good)
      rw [loss_eq] at drop
      right
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith only [warm,drop]
  rw [Nat.mul_assoc]
  rcases aux K le_rfl with h|h
  · exact h
  · apply activate_4corner H (large K)
    change P C p N K ≤ 8/135
    linarith only [h,cap,budget]

/-- 4-Corner upgraded finite-horizon descent (`8/135` entry threshold, `2.3125×` larger gap). -/
def Descent4Corner (C : WilsonFamily g) : Prop :=
  ∃ (K : ℕ) (M δ E : ℝ), M + E ≤ K * δ + 8/135 ∧
    ∃ᶠ p in atTop, ∃ᶠ N in atTop, Window4Corner C p N K M δ E

theorem finish_4corner (r : run.Realizes B) (d : Descent4Corner run.family) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p) (m : ℝ), 0 < m ∧
      PhysicalDecayAt (run.refine p h).hierarchy m := by
  obtain ⟨K,M,δ,E,budget,many⟩ := d
  let L : ℕ := 192*3^K
  have hl : 0 < L := by unfold L; positivity
  have test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      pressure (boxes run.family p N) (L * den run.family N) ≤ 151/100000 := by
    refine many.mono fun p hp => (hp.and_eventually (setup r).2.2.1).mono ?_
    exact fun N hn => (stop_4corner (by have := hn.2; omega) hn.1 budget).trans (by norm_num)
  obtain ⟨p,h,_,edge⟩ := pressure_edge r hl test
  have hm : 0 < log (1900/96)/(2*(L:ℝ)) := div_pos (log_pos (by norm_num)) (by positivity)
  exact ⟨p,h,_,hm,(physicalDecayAt_iff_edge r p h hm).mpr edge⟩

theorem all_groups_4corner (input : ∀ g : GaugeGroup, g.IsSimple →
    ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ Descent4Corner run.family) :
    PositivePhysicalDecay := by
  intro g hg
  obtain ⟨B,run,r,d⟩ := input g hg
  exact ⟨B,run,r,finish_4corner r d⟩

end YMMassGap.PressureDescent
#print axioms YMMassGap.PressureDescent.setup
#print axioms YMMassGap.PressureDescent.initial
#print axioms YMMassGap.PressureDescent.triple
#print axioms YMMassGap.PressureDescent.integrated_energy
#print axioms YMMassGap.PressureDescent.gain_exact
#print axioms YMMassGap.PressureDescent.growth
#print axioms YMMassGap.PressureDescent.activate
#print axioms YMMassGap.PressureDescent.activate_4corner
#print axioms YMMassGap.PressureDescent.loss_eq
#print axioms YMMassGap.PressureDescent.stop
#print axioms YMMassGap.PressureDescent.stop_4corner
#print axioms YMMassGap.PressureDescent.finish
#print axioms YMMassGap.PressureDescent.finish_4corner
#print axioms YMMassGap.PressureDescent.all_groups
#print axioms YMMassGap.PressureDescent.all_groups_4corner
