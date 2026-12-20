module

public import ym_mass_gap.opposite.kernel

/-! A calibrated opposite-slice test on the actual gauge torus gives a
pressure test, a bound on all excited eigenratios, and a trace bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal
open YMMassGap.RigidityStep YMMassGap.Bending.ThermalSteps

namespace YMMassGap.Opposite
open Torus
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {t : ℕ}

abbrev side (t : ℕ) := 2 * (3*t)

/-- Squared Hellinger distance to the product of the two marginal laws. -/
def loss (A : Action G) (ν : Measure G) (t : ℕ) :=
  1 - affinity (links ν _) (slab A ν (shift₃ (side t) (side t) (side t)) t)

/-- Identify the Perron factor of the continuous slab with the
normalization of any transfer trace for the same torus table. -/
theorem comparison (H : Tori (table A ν)) (ht : 3 ≤ t) :
    ∃ s : ℝ, 0 < s ∧ (1 + ThermalBridge.excess H t) * s^2 = 1 ∧
      s^3 ≤ 1 - loss A ν t ∧ 1 - loss A ν t ≤ s := by
  let n := 3*t
  have hn : 3 ≤ n := by unfold n; omega
  have h := slab_gluing (ν := ν) A (shift₃ (side t) (side t) (side t))
  obtain ⟨u,l,hl,d⟩ := h.levels
  have eq (j : ℕ) (hj : 3 ≤ j) := table_hs (ν := ν) A n n n (t := j) (by omega)
  have line : Line (table A ν n n n) (H.c n n n) :=
    ⟨fun j hj => (H.box.first n n hn hn).pos n j hn hj,
     fun j k hj hjk => (H.box.first n n hn hn).anti n j k hn hj hjk,
     fun j hj => H.box.square n j hn hj⟩
  have ec := line.unique (h.line hl d eq)
  have pt : 0 < t := by omega
  have a := d t pt
  have low := affinity_lower a
  have up := affinity_upper a
  have hp := (pow_pos a.lp 2).trans_le a.lower
  unfold loss
  rw [sub_sub_cancel]
  refine ⟨_,div_pos a.lp (Real.sqrt_pos.mpr hp),?_,low,up⟩
  unfold ThermalBridge.excess
  rw [add_sub_cancel, seed, Tori.thermal, show 3*t = n from rfl, ec,
    Gluing.scaled hl d pt (eq t ht), div_pow, Real.sq_sqrt hp.le]
  have lp := pow_pos hl t
  field_simp

theorem small_excess (H : Tori (table A ν)) (ht : 3 ≤ t)
    (small : loss A ν t ≤ 101/100000) :
    ThermalBridge.excess H t ≤ 1/480 := by
  obtain ⟨s,_,e,_,up⟩ := comparison H ht
  have lb : 99899/100000 ≤ s := by linarith
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lb 2)
    (show 0 ≤ 1 + ThermalBridge.excess H t by
      unfold ThermalBridge.excess; linarith only [exp_pos (seed H.thermal t)])
  linarith only [a,e]

theorem from_pressure (H : Tori (table A ν)) (ht : 3 ≤ t)
    (small : ThermalBridge.pressure (table A ν) t ≤ 3/2000) :
    loss A ν t ≤ 1/1000 := by
  obtain ⟨s,sp,e,lo,_⟩ := comparison H ht
  have hd := ThermalBridge.test H ht small
  have hb : exp (ThermalBridge.defect (table A ν) t) - 1 ≤ 1/990 := by
    refine sub_le_iff_le_add.mpr ((exp_monotone hd).trans ?_)
    refine (exp_bound' (x := 1/1000) (by norm_num) (by norm_num) (n:=3) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have nn : 0 ≤ ThermalBridge.excess H t :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (H.box.nonneg ht))
  have b := (sub_le_sub (exp_monotone (ThermalBridge.partition H ht).1) (le_refl 1)).trans hb
  have c := (ThermalBridge.purity H ht).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have ub : ThermalBridge.excess H t ≤ 1/1900 := by
    linarith only [c,pow_le_pow_left₀ nn b 2]
  have h : 9997/10000 ≤ s := by
    by_contra! h
    linarith only [e,mul_le_mul (add_le_add_right ub 1)
      (pow_le_pow_left₀ sp.le h.le 2) (sq_nonneg _) (by norm_num)]
  linarith only [lo,pow_le_pow_left₀ (by norm_num) h 3]

theorem propagate_loss (H : Tori (table A ν)) (ht : 2000 ≤ t)
    (small : loss A ν t ≤ 101/100000) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ w^t = 1/5 ∧
    (∀ m : ℕ, t ≤ m → ThermalBridge.excess H m ≤ (1/96)*w^m) ∧
    ∀ n : ℕ, 3*t ≤ n → (∀ i, H.r n n n i ≤ w) ∧
      exp (H.thermal n n n n) - 1 ≤ (1/96)*w^n := by
  let w := exp (log (1/5) / (t:ℝ))
  have hp : 0 < w := exp_pos _
  have hu : w ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos (by norm_num) (by norm_num)) (by positivity))
  have hw : w^t = 1/5 := by
    have ht₀ : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    rw [show w = _ from rfl,←exp_natCast_mul,mul_div_cancel₀ _ ht₀,exp_log (by norm_num)]
  have he : ThermalBridge.excess H t ≤ (1/96)*w^t := by
    rw [hw]
    exact (small_excess H (by omega) small).trans (by norm_num)
  exact ⟨w,hp,hu,hw,fun _ hm => propagate H ht hm hp.le hu he,
    fun _ hn => all_larger H ht hn hp.le hu he⟩

theorem calibrated [T2Space G] (ht : 2000 ≤ t) (small : loss A ν t ≤ 101/100000) :
    ThermalBridge.pressure (table A ν) (6*t) ≤ 1/2000 ∧ Test (table A ν) (6*t) := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  obtain ⟨w,_,_,hw,b,_⟩ := propagate_loss H ht small
  have a := b (2*t) (by omega)
  rw [mul_comm 2 t,pow_mul,hw,mul_comm t 2] at a
  have k : seed H.thermal (2*t) ≤ 1/1900 := by
    unfold ThermalBridge.excess at a
    linarith only [a, add_one_le_exp (seed H.thermal (2*t))]
  have p := ThermalBridge.symmetric_of_seed H (by omega : 3 ≤ 2*t) k
  rw [← mul_assoc,show 3*2 = (6 : ℕ) by decide] at p
  exact ⟨p,ThermalBridge.test H (by omega) (p.trans (by norm_num))⟩

end YMMassGap.Opposite
