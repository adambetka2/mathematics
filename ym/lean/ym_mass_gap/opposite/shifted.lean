module

public import ym_mass_gap.opposite.bath_bound
public import ym_mass_gap.shift.run

/-! Transfer an opposite-slice bound to a single shifted seam on the main
torus. No comparison of excited eigenvectors or phase selection is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Filter
open YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.Opposite.Seam
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {n t : ℕ}

theorem finite (ht : 2000 ≤ t) (hn : 3*t ≤ n)
    (test : Moments.Ready (table A ν) t) (h : ℕ) :
    Shift.defect A ν n h ≤ (1/24) * exp (n * (-log 5 / t)) := by
  obtain ⟨H⟩ := exists_tori (ν:=ν) A
  obtain ⟨w,hw,_,eq,r⟩ := Moments.rates ht test H
  have b := (r n hn).2
  have e : -log 5 / (t:ℝ) = log w := by
    have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    rw [div_eq_iff tp.ne',mul_comm,← log_pow,eq,one_div,log_inv]
  rw [e,exp_natCast_mul,exp_log hw]
  refine (Shift.defect_bound A H (by omega : 3 ≤ n) h).trans ?_
  unfold Gromov.Quantum.Thermal.Tori.thermal at b
  linarith only [b]

variable {L : ℕ} {D : ℕ → ℕ} {b : Shift.Run G}

def Calibrated (ν : Measure G) [IsProbabilityMeasure ν] (b : Shift.Run G)
    (L : ℕ) (D : ℕ → ℕ) :=
  ∃ᶠ p in atTop, ∃ᶠ N in atTop, 2000 ≤ L*D N ∧
    3*(L*D N) ≤ b.t p N ∧ 2*(b.t p N:ℝ) = b.R p * D N ∧
    Moments.Ready (table (b.action p N) ν) (L*D N)

theorem pass (hl : 0 < L) (test : Calibrated ν b L D) :
    Shift.Pass b.R (b.cost ν) (log 5/(2*L)) := by
  refine ⟨1/24, test.mono fun p hp => hp.mono fun N hN => ?_⟩
  obtain ⟨ht,hn,he,h⟩ := hN
  have hd : 0 < D N := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at ht; omega)
  have hh := finite ht hn h (b.shift p N)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
  rw [mul_left_comm, ← exp_add, Nat.cast_mul]
  have e : log 5 / (2*(L:ℝ)) * b.R p + (b.t p N:ℝ) *
      (-log 5/((L:ℝ)*D N)) = 0 := by
    field_simp
    linarith only [congrArg (fun x => x * log 5) he]
  rw [e, exp_zero, mul_one]


open Gromov.Quantum.Thermal
/-- The measured side is allowed to be a different presentation of the
model. Only an upper comparison of inverse purities at two lengths enters. -/
theorem inverse_purity (ht : 3 ≤ t) (h : loss A ν t ≤ 101/100000) :
    exp (ThermalBridge.defect (table A ν) t) ≤ 1 + 406/100000 := by
  obtain ⟨H⟩ := exists_tori (ν:=ν) A
  obtain ⟨s,_,eq,_,up⟩ := comparison H ht
  have lb : 99899/100000 ≤ s := by linarith
  have k : exp (seed H.thermal t) ≤ 1+2024/1000000 := by
    unfold ThermalBridge.excess at eq
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lb 2)
      (exp_pos (seed H.thermal t)).le
    linarith only [d,eq]
  refine (exp_monotone (ThermalBridge.partition H ht).2).trans ?_
  rw [two_mul,exp_add,← sq]
  exact (pow_le_pow_left₀ (exp_pos _).le k 2).trans (by norm_num)

theorem compare {Z : RigidityStep.Table} (ht : 3 ≤ t)
    (h : loss A ν t ≤ 101/100000)
    (matchZ : exp (ThermalBridge.defect Z t) ≤
      exp (ThermalBridge.defect (table A ν) t) + 1/12000) :
    Moments.Ready Z t := by
  intro H
  have a : exp (ThermalBridge.defect Z t)-1 ≤ 1/241 := by
    linarith only [matchZ,inverse_purity ht h]
  have z : 0 ≤ ThermalBridge.excess H t :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (H.box.nonneg ht))
  have b := (sub_le_sub (exp_monotone (ThermalBridge.partition H ht).1) le_rfl).trans a
  change ThermalBridge.excess H t ≤ _ at b
  have c := (ThermalBridge.purity H ht).trans (mul_le_mul_of_nonneg_right a
    (by positivity))
  linarith only [c,pow_le_pow_left₀ z b 2]


/-- The measured SU(2) action and the target table can differ by any
term linear in time at the chosen spatial size. -/
def Evidence (ν : Measure G) [IsProbabilityMeasure ν] (b : Shift.Run G)
    (L : ℕ) (D : ℕ → ℕ) :=
  ∃ᶠ p in atTop, ∃ᶠ N in atTop, let t := L*D N
    2000 ≤ t ∧ 3*t ≤ b.t p N ∧ 2*(b.t p N:ℝ) = b.R p * D N ∧
    ∃ β : ℝ, (Mixed.Pass β t ∨ Bath.Pass β t) ∧
      exp (ThermalBridge.defect (table (b.action p N) ν) t) ≤
        exp (ThermalBridge.defect (table (su2 β) su2Haar) t) + 1/12000

theorem of_evidence (hl : 0 < L) (test : Evidence ν b L D) :
    Shift.Pass b.R (b.cost ν) (log 5/(2*L)) := by
  apply pass (D:=D) hl
  refine test.mono fun p hp => hp.mono fun N hN => ?_
  obtain ⟨ht,hn,he,β,h,c⟩ := hN
  exact ⟨ht,hn,he,compare (by omega) (h.elim Mixed.physical_loss Bath.physical_loss) c⟩

open Set
theorem every_phase {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {α : Measure X}
    [α.IsOpenPosMeasure] {ρ : X → Measure ℝ}
    (hl : 0 < L) (test : Evidence ν b L D)
    (family : Shift.Family α ρ) (sample : ∀ k, b.Samples ν k (Shift.mix α ρ)) (a : X) :
    ρ a (Iio (log 5/(2*L))) = 0 := by
  let γ := log 5/(2*(L:ℝ))
  have pos : 0 < γ := div_pos (log_pos (by norm_num)) (by positivity)
  have sub : Iio γ ⊆ ⋃ k : ℕ, Iio (Shift.rate γ k) := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_gt (γ / (γ-x))
    rw [div_lt_iff₀ (sub_pos.mpr (show x < γ from hx))] at hk
    refine mem_iUnion.mpr ⟨k,?_⟩
    unfold Shift.rate
    rw [mem_Iio, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith only [hk, show x < γ from hx]
  exact measure_mono_null sub (measure_iUnion_null fun k =>
    (sample k).exclusion family pos.le (of_evidence hl test) a)

end YMMassGap.Opposite.Seam
