module

public import MassGap.Derived.SharpReading
public import MassGap.Derived.ReadingStep
public import MassGap.Derived.ReadingGap

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Set YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity.ReciprocalRigidity
namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def difference (U : X → H ≃ₗᵢ[ℂ] H) (Ω : H) (v : ℕ → H) (a n : ℕ) : ℝ :=
  reading U Ω v (a*n) (a*(n+1)) - (1/2 : ℝ) * reading U Ω v (a*n) (a*n)

theorem gap_iff_halving (S : Sector H) (v : ℕ → H)
    (ht : Dense (Submodule.span ℂ (range v) : Set H)) {a : ℕ} (ha : 0 < a) :
    S.HasGap (Real.log 2 / a) ↔ ∃ᶠ n in atTop, difference S.U S.Ω v a n ≤ 0 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have he : Real.exp (-(Real.log 2 / a) * a) = 1/2 := by
    rw [neg_mul, div_mul_cancel₀ _ ha'.ne', Real.exp_neg, Real.exp_log (by norm_num), one_div]
  simp only [difference, sub_nonpos]
  constructor
  · intro h
    exact (Eventually.of_forall fun n => he ▸ reading_of_gap S v (a*n) a n h).frequently
  intro h
  have pos := div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) ha'
  apply (gap_iff_reading S v ht (k := id) tendsto_id pos).mpr
  rw [frequently_atTop]
  intro r
  obtain ⟨n, hn, hn'⟩ := frequently_atTop.mp h r
  refine ⟨a*n, hn.trans (Nat.le_mul_of_pos_left _ ha), ?_⟩
  rw [Nat.cast_mul, ← mul_assoc, mul_comm _ (n:ℝ), Real.exp_natCast_mul, he]
  exact reading_decay S v _ _ _ (by norm_num : (0:ℝ) < 1/2) hn'

variable {g : Gauge} {R : Reference g} (Q : Theory R)

def samples : ℕ → Q.H := (compact_samples Q).choose

theorem samples_spec :
    (∀ j, samples Q j ∈ AxisContinuum.compactStates Q.fields) ∧
      Dense (Submodule.span ℂ (range (samples Q)) : Set Q.H) :=
  (compact_samples Q).choose_spec

theorem massive_iff_halving :
    Q.Massive ↔ ∃ a : ℕ, 0 < a ∧
      ∃ᶠ n in atTop, difference Q.sector.U Q.sector.Ω (samples Q) a n ≤ 0 := by
  rw [Q.massive_iff]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨a,ha,hh⟩ := reading_half Q.sector (samples Q) h
    exact ⟨a,ha,(Eventually.of_forall fun n => sub_nonpos.mpr (hh (a*n) n)).frequently⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,(gap_iff_halving Q.sector _ (samples_spec Q).2 ha).mpr h⟩

variable (v : ℕ → Q.H) (ht : Dense (Submodule.span ℂ (range v) : Set Q.H))

include ht in

include ht in

theorem problem_iff_halving (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ M : RealTimeModel (tables g),
      ∃ a : ℕ, 0 < a ∧ ∃ᶠ n in atTop, difference M.D.U M.Ω (samples M.toTheory) a n ≤ 0 := by
  rw [problem_iff_real_time]
  refine forall_congr' fun _ => exists_congr fun M => ?_
  exact (mass_iff_individual_budgets M.toTheory).symm.trans
    ((Final.unique_mass M.toTheory).symm.trans (massive_iff_halving M.toTheory))

end YMMassGap.ContinuumBridge
