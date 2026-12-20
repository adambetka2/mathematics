module

public import ym_mass_gap.opposite.refinement

/-! Equivalence with physical pressure calibration, up to fixed
multiples of the side. The coupling can depend on both indices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  [ν.IsMulLeftInvariant] {A : Action G} {t : ℕ}

theorem resolve_larger (ht : 2000 ≤ t) (h : loss A ν t ≤ 101/100000) :
    Resolved A ν (4*t) := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  obtain ⟨w,_,_,hw,b,_⟩ := propagate_loss H ht h
  have a := b (4*t) (by omega)
  rw [mul_comm 4 t,pow_mul,hw,mul_comm t 4] at a
  obtain ⟨s,sp,e,lo,_⟩ := comparison H (by omega : 3 ≤ 4*t)
  have lb : 99999/100000 ≤ s := by
    by_contra! h
    linarith only [e,mul_le_mul (add_le_add_right a 1)
      (pow_le_pow_left₀ sp.le h.le 2) (sq_nonneg _) (by norm_num)]
  apply resolved_of_loss (by omega)
  linarith only [lo,pow_le_pow_left₀ (by norm_num) lb 3]

theorem resolve_from_pressure (ht : 2000 ≤ t)
    (h : ThermalBridge.pressure (table A ν) t ≤ 3/2000) : Resolved A ν (4*t) := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  exact resolve_larger ht ((from_pressure H (by omega) h).trans (by norm_num))

/-- Arbitrarily large periods with arbitrarily fine successful cutoffs
inside each selected period. A single diagonal need not have this property. -/
def Recurrent (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p₀, ∃ p ≥ p₀, ∀ n₀, ∃ n ≥ n₀, P p n

/-- D is the mesh denominator. Changing the physical length does not
change the action used at the period and cutoff in question. -/
def AtSize (D : ℕ → ℕ) (A : ℕ → ℕ → Action G) (P : Action G → ℕ → Prop) : Prop :=
  ∃ L : ℕ, 0 < L ∧ 6 ∣ L ∧ Recurrent (fun p n => 2000 ≤ L*D n ∧ P (A p n) (L*D n))

omit [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] in
theorem enlarge {D : ℕ → ℕ} {R : ℕ → ℕ → Action G} {P Q : Action G → ℕ → Prop}
    {k : ℕ} (hk : 0 < k) (h : ∀ a t, 2000 ≤ t → P a t → Q a (k*t))
    (p : AtSize D R P) : AtSize D R Q := by
  obtain ⟨L,lp,ld,r⟩ := p
  refine ⟨k*L,by positivity,dvd_mul_of_dvd_right ld _,?_⟩
  intro p₀
  obtain ⟨i,hi,ri⟩ := r p₀
  refine ⟨i,hi,fun n₀ => ?_⟩
  obtain ⟨n,hn,ht,good⟩ := ri n₀
  simp only [Nat.mul_assoc]
  exact ⟨n,hn,ht.trans (Nat.le_mul_of_pos_left _ hk),h _ _ ht good⟩

theorem physical_iff (D : ℕ → ℕ) (R : ℕ → ℕ → Action G) :
    AtSize D R (fun a t => ThermalBridge.pressure (table a ν) t ≤ 3/2000) ↔
    AtSize D R (fun a t => Resolved a ν t) := by
  constructor
  · exact enlarge (k:=4) (by decide) fun _ _ ht h => resolve_from_pressure ht h
  · apply enlarge (k:=6) (by decide)
    intro a t ht h
    have l := loss_of_resolved (by omega : 0 < t) h
    exact (calibrated ht (l.trans (by norm_num))).1.trans (by norm_num)

end YMMassGap.Opposite
