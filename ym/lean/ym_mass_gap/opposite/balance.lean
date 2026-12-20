module

public import ym_mass_gap.opposite.power

/-! Scale by scale bounds on all measurement scores. No derivative
bound is assumed between 0 and the Wilson endpoint. A signed integral
is needed on each coupling step of the chosen interpolation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus ThermalBridge.Wilson
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {t : ℕ}

theorem fourfold (ht : 2000 ≤ t) (dt : 3 ∣ t)
    (h : ThermalBridge.pressure (table A ν) t ≤ 3/2000) :
    AllScores A ν (4*t) (1/4096) := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  have hp := pressure_power H ht dt (by decide : 3 ≤ 4) h
  have nn : 0 ≤ ThermalBridge.pressure (table A ν) t := by
    have low : 0 ≤ seed H.thermal t := H.box.nonneg (by omega)
    linarith only [low,(ThermalBridge.partition H (by omega : 3 ≤ t)).1,
      ThermalBridge.pressure_controls H (by omega : 3 ≤ t)]
  intro I inst M
  apply (pressure_bound A ν (by omega : 3 ≤ 4*t) I M).trans
  linarith only [hp,pow_le_pow_left₀ nn h 4]

omit [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    [ν.IsOpenPosMeasure] in
theorem all_resolved
    (h : AllScores A ν t (1/4096)) : Resolved A ν t := by
  obtain ⟨I,inst,⟨M⟩⟩ := fine_exists A t
  exact ⟨I,inst,M,h I M.obs⟩

theorem su2_power (ht : 2000 ≤ t) (dt : 3 ∣ t) {L : ℕ} (hL : 3 ≤ L)
    {a : ℝ} (h : P (2*t) a ≤ 3/2000) :
    P (2*(L*t)) a ≤ 4 * (34 * P (2*t) a)^L := by
  obtain ⟨H⟩ := exists_tori (ν := su2Haar) (su2 a)
  have he := matches_pressure (table_matches a) (by omega : 3 ≤ t)
  have sz : 3 ≤ L*t := (by omega : 3 ≤ t).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [← he] at h
  rw [← matches_pressure (table_matches a) sz,← he]
  exact pressure_power H ht dt hL h

/-- Credit at the new size is computed before changing the coupling. -/
theorem signed_step (ht : 2000 ≤ t) (dt : 3 ∣ t) {L : ℕ} (hL : 3 ≤ L)
    {a r : ℝ} (h : P (2*t) a ≤ r) (cap : r ≤ 3/2000) (b : ℝ) :
    P (2*(L*t)) b ≤ 4*(34*r)^L + ∫ x in a..b, force (2*(L*t)) x := by
  have pn : 3 ≤ t := by omega
  have sn := pn.trans (Nat.le_mul_of_pos_left t (by omega : 0 < L))
  have p := su2_power ht dt hL (h.trans cap)
  obtain ⟨H⟩ := exists_tori (ν := su2Haar) (su2 a)
  have nn : 0 ≤ P (2*t) a := by
    rw [← matches_pressure (table_matches a) pn]
    linarith only [H.box.nonneg pn,(ThermalBridge.partition H pn).1,
      ThermalBridge.pressure_controls H pn]
  rw [force_increment (by omega)]
  have l := pow_le_pow_left₀ (by positivity : 0 ≤ 34 * P (2*t) a)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 34)) L
  linarith only [p,l]

/-- At each step b may go either way. Only its endpoint must agree with
the desired Wilson law. The scalar credit can vary with the step. -/
structure Path (t : ℕ → ℕ) (b r : ℕ → ℝ) (N : ℕ) : Prop where
  start : b 0 = 0
  base : 0 ≤ r 0
  cap : ∀ i, i ≤ N → r i ≤ 3/2000
  size : ∀ i, i ≤ N → 2000 ≤ t i ∧ 3 ∣ t i
  step : ∀ i, i < N → ∃ L : ℕ, 3 ≤ L ∧ t (i+1) = L*t i ∧
    4*(34*r i)^L + (∫ x in b i..b (i+1), force (2*t (i+1)) x) ≤ r (i+1)

namespace Path
variable {T : ℕ → ℕ} {b r : ℕ → ℝ} {N : ℕ}

theorem bound (h : Path T b r N) : ∀ i, i ≤ N → P (2*T i) (b i) ≤ r i := by
  intro i
  induction i with
  | zero => intro _; rw [h.start,zero]; exact h.base
  | succ i ih =>
    intro hi
    obtain ⟨L,hl,eq,c⟩ := h.step i hi
    rw [eq] at c ⊢
    obtain ⟨sz,d⟩ := h.size i (by omega)
    exact (signed_step sz d hl (ih (by omega)) (h.cap i (by omega)) _).trans c

theorem all_scores (h : Path T b r N) : AllScores (su2 (b N)) su2Haar (4*T N) (1/4096) := by
  obtain ⟨sz,d⟩ := h.size N le_rfl
  apply fourfold sz d
  rw [matches_pressure (table_matches _) (by omega)]
  exact (h.bound N le_rfl).trans (h.cap N le_rfl)

end Path

end YMMassGap.Opposite
