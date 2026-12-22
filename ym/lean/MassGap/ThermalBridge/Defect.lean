module

public import MassGap.Bending.ThermalSteps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Filter Topology Gromov.Quantum.Thermal
open YMMassGap.Bending.ThermalSteps
namespace YMMassGap.ThermalBridge

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℝ

def defect (Z : Table) (t : ℕ) :=
  2 * Z (3*t) (3*t) (3*t) t - Z (3*t) (3*t) (3*t) (2*t)

variable {Z : Table} (H : Tori Z) {t : ℕ}

theorem partition (ht : 3 ≤ t) :
    seed H.thermal t ≤ defect Z t ∧ defect Z t ≤ 2 * seed H.thermal t :=
  H.box.partition ht (Z (3*t) (3*t) (3*t)) (H.c (3*t) (3*t) (3*t))
    (fun s _ => by simp [Tori.thermal])

def excess (t : ℕ) := exp (seed H.thermal t) - 1

theorem purity (ht : 3 ≤ t) :
    2 * excess H t ≤ (exp (defect Z t)-1) * (1 + excess H t ^ 2) := by
  let n := 3*t
  have hn : 3 ≤ n := by unfold n; omega
  have es : exp (H.thermal n n n (2*t)) ≤ 1 + excess H t ^ 2 := by
    have := H.box.square n t hn ht
    unfold excess seed
    dsimp only [n] at this ⊢
    linarith only [this]
  have eq : exp (defect Z t) * exp (H.thermal n n n (2*t)) = (1 + excess H t)^2 := by
    rw [← exp_add,excess, show 1+(exp (seed H.thermal t)-1) = exp (seed H.thermal t) by ring,← exp_natCast_mul]
    congr 1
    unfold defect seed Tori.thermal n
    push_cast
    ring
  have hu := mul_le_mul_of_nonneg_left es (exp_pos (defect Z t)).le
  rw [eq] at hu
  linarith only [hu]

theorem threshold (ht : 3 ≤ t) (small : defect Z t ≤ 1/50) :
    excess H t ≤ 1/98 := by
  have hb : exp (defect Z t) - 1 ≤ 203/10000 := by
    refine sub_le_iff_le_add.mpr ((exp_monotone small).trans ?_)
    refine (exp_bound' (x := 1/50) (by norm_num) (by norm_num) (n:=4) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ha : 0 ≤ excess H t :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (H.box.nonneg ht))
  have hs : excess H t ≤ 203/10000 :=
    (sub_le_sub (exp_monotone (partition H ht).1) (le_refl 1)).trans hb
  have hc := (purity H ht).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  linarith only [hc,pow_le_pow_left₀ ha hs 2]

theorem scale (ht : 2000 ≤ t) (small : defect Z t ≤ 1/50) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ w^t = 48/49 ∧
      (∀ m : ℕ, t ≤ m → excess H m ≤ (1/96)*w^m) ∧
      ∀ n : ℕ, 3*t ≤ n → (∀ i, H.r n n n i ≤ w) ∧
        exp (H.thermal n n n n) - 1 ≤ (1/96)*w^n := by
  let w := exp (log (48/49) / (t:ℝ))
  have hp : 0 < w := exp_pos _
  have hu : w ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos (by norm_num) (by norm_num)) (by positivity))
  have hw : w^t = 48/49 := by
    have ht₀ : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    rw [show w = _ from rfl,←exp_natCast_mul,mul_div_cancel₀ _ ht₀,exp_log (by norm_num)]
  have he : excess H t ≤ (1/96)*w^t := by
    rw [hw]
    exact (threshold H (by omega) small).trans (by norm_num)
  exact ⟨w,hp,hu,hw,fun _ hm => propagate H ht hm hp.le hu he,
    fun _ hn => all_larger H ht hn hp.le hu he⟩

theorem rates {n : ℕ} (ht : 2000 ≤ t) (small : defect Z t ≤ 1/50) (hn : 3*t ≤ n) :
    (∀ i, H.r n n n i ^ t ≤ 48/49) ∧
    exp (H.thermal n n n n)-1 ≤ (1/96)*exp (-(log (49/48)) * n / t) := by
  obtain ⟨w,hp,_,hw,_,hs⟩ := scale H ht small
  have hn3 : 3 ≤ n := by omega
  have id : -(log (49/48)) = (t:ℝ)*log w := by
    rw [← log_pow,hw,← log_inv]
    norm_num
  have ht₀ : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  rw [id,show (t:ℝ) * log w * n / t = (n:ℝ)*log w by field_simp,exp_natCast_mul,exp_log hp]
  exact ⟨fun i => (pow_le_pow_left₀ (H.ratios n n n hn3 hn3 hn3 i).1
    ((hs n hn).1 i) t).trans_eq hw,(hs n hn).2⟩

include H in
theorem amplify (ht : 2000 ≤ t) (small : defect Z t ≤ 1/50)
    (k : ℕ) (hk : 0 < k) : defect Z (k*t) ≤ (1/48)*(48/49)^k := by
  obtain ⟨w,_,_,hw,g,_⟩ := scale H ht small
  have hl := Nat.le_mul_of_pos_left t hk
  have hv := g _ hl
  rw [mul_comm k, pow_mul,hw,mul_comm t,excess] at hv
  have h₀ := (partition H (t:=k*t) (by omega)).2
  linarith only [h₀,hv,add_one_le_exp (seed H.thermal (k*t))]

include H in

theorem standard (ht : 2000 ≤ t) (small : defect Z t ≤ 1/50) :
    defect Z (148*t) ≤ 1/1000 :=
  (amplify H ht small 148 (by decide)).trans (by norm_num)

end YMMassGap.ThermalBridge
