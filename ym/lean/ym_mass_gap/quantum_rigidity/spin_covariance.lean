module

public import ym_mass_gap.quantum_rigidity.spin_process
public import ym_mass_gap.quantum_rigidity.spin_unique

/-!
# Two-time correlations under the finite exchange process, shift-bits.md §5

The uniform initial law is stationary. Spatial arguments are integer lifts
extended by floor to match the real-indexed periodic uniqueness lemma.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.SpinCovariance
open SpinRing SpinProcess
variable {N : ℕ} [NeZero N]

def pair (f g : Obs N) (t : ℝ) :=
  (∑ s, f s * flow N t g s) / (Fintype.card (Config N) : ℝ)

def corr (x : ZMod N) (a t : ℝ) := pair (spin x) (spin (x+⌊a⌋)) t

theorem derivative (f g : Obs N) (t : ℝ) :
    HasDerivAt (pair f g) (pair f (generator g) t) t := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun s _ =>
    (hasDerivAt_pi.mp (evolution g t) s).const_mul (f s))).div_const _

theorem equation (x : ZMod N) (a t : ℝ) :
    HasDerivAt (corr x a) (corr x (a+1) t + corr x (a-1) t - 2*corr x a t) t := by
  have hg (y : ZMod N) :
      generator (spin y) = spin (y+1) + spin (y-1) - (2:ℝ) • spin y := by
    ext s
    exact laplacian y s
  unfold corr
  convert derivative (spin x) (spin (x+⌊a⌋)) t using 1
  rw [hg,Int.floor_add_one,Int.floor_sub_one,Int.cast_add,Int.cast_sub,Int.cast_one,
    ← add_assoc,← add_sub_assoc]
  simp only [pair,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← add_div,← mul_div_assoc,← sub_div,Finset.mul_sum]
  simp only [mul_left_comm (2:ℝ)]

theorem period (x : ZMod N) (a t : ℝ) : corr x (a+N) t = corr x a t := by
  simp [corr,Int.floor_add_natCast]

theorem at_zero (x : ZMod N) (i : ℕ) (hi : i < N) :
    corr x i 0 = if i = 0 then 1 else 0 := by
  have c : (Fintype.card (Config N) : ℝ) ≠ 0 := by positivity
  have e : x = x + (i : ZMod N) ↔ i = 0 := by
    rw [eq_comm,add_eq_left,ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => by_contra fun a => (not_le.mpr hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero a) h),
      fun h => h.symm ▸ dvd_zero _⟩
  simp only [corr,Int.floor_natCast,Int.cast_natCast,pair,start,initial,e]
  split
  · exact div_self c
  · exact zero_div _

theorem identify (he : Even N) (x : ZMod N) (i : ℕ) (hi : i < N) (t : ℝ) (ht : 0 ≤ t) :
    corr x i t = SpinHeat.heat N i t :=
  SpinHeat.unique he (NeZero.pos N) (corr x) (period x) (at_zero x)
    (fun j => equation x j) i hi t ht

def readout (N : ℕ) [NeZero N] : Obs N :=
  (1/2 : ℝ) • (spin 0 - spin 1)

theorem readout_formula (t : ℝ) :
    pair (readout N) (readout N) t =
      (corr (0 : ZMod N) 0 t - corr (0 : ZMod N) 1 t -
        corr (1 : ZMod N) (-1) t + corr (1 : ZMod N) 0 t)/4 := by
  simp only [corr,Int.floor_zero,Int.floor_one,show ⌊(-1:ℝ)⌋ = -1 by norm_num,Int.cast_neg,
    Int.cast_zero,Int.cast_one,add_zero,zero_add,add_neg_cancel]
  unfold pair readout
  rw [← sub_div,← sub_div,← add_div,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,div_right_comm]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp only [map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem finite (he : Even N) (hn : 1 < N) (t : ℝ) (ht : 0 ≤ t) :
    pair (readout N) (readout N) t =
      (SpinHeat.heat N 0 t - SpinHeat.heat N 1 t - SpinHeat.heat N (-1) t +
        SpinHeat.heat N 0 t)/4 := by
  have z (x : ZMod N) := identify he x 0 (NeZero.pos N) t ht
  have o := identify he 0 1 hn t ht
  have m := identify he 1 (N-1) (by omega) t ht
  rw [Nat.cast_sub hn.le,Nat.cast_one,sub_eq_neg_add,period,SpinHeat.periodic he (NeZero.pos N)] at m
  simp only [Nat.cast_zero] at z
  simp only [Nat.cast_one] at o
  rw [readout_formula,z,z,o,m]

end YMMassGap.SpinCovariance
