module

public import ym_mass_gap.quantum_rigidity.spin_covariance

/-!
# Independent detector signs, shift-bits.md §5

For each pair of signs the joint probability is the uniform average of
the first conditional probability times the evolved second probability.
The sequence uses even rings of length 2(n+1), avoiding a zero-size ring.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace YMMassGap.SpinCoins
open SpinRing SpinProcess SpinCovariance
variable {N : ℕ} [NeZero N]

def coin (N : ℕ) [NeZero N] (b : Bool) : Obs N :=
  fun s => (1 + (if b then 1 else -1) * readout N s)/2

theorem probabilities (s : Config N) (b : Bool) :
    0 ≤ coin N b s ∧ coin N b s ≤ 1 := by
  cases b <;> cases a : s 0 <;> cases c : s 1 <;> norm_num [coin,readout,spin,a,c]

theorem total (N : ℕ) [NeZero N] : coin N true + coin N false = fun _ => 1 := by
  ext s
  simp [coin]
  ring

theorem mean (N : ℕ) [NeZero N] : coin N true - coin N false = readout N := by
  ext s
  simp [coin]
  ring

theorem fair (N : ℕ) [NeZero N] (b : Bool) :
    ∑ s, coin N b s = (Fintype.card (Config N) : ℝ)/2 := by
  simp only [coin,readout,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← Finset.sum_div,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,centered]
  simp

def joint (N : ℕ) [NeZero N] (t : ℝ) (b c : Bool) :=
  pair (coin N b) (coin N c) t

theorem nonnegative (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (b c : Bool) :
    0 ≤ joint N t b c := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun s _ => mul_nonneg (probabilities s b).1
    (positive ht _ (fun x => (probabilities x c).1) s)

theorem left (N : ℕ) [NeZero N] (t : ℝ) (b : Bool) :
    joint N t b true + joint N t b false = 1/2 := by
  unfold joint pair
  rw [← add_div,← Finset.sum_add_distrib]
  simp_rw [← mul_add,← Pi.add_apply,← map_add,total,mass,mul_one]
  rw [fair]
  field_simp

theorem right (N : ℕ) [NeZero N] (t : ℝ) (b : Bool) :
    joint N t true b + joint N t false b = 1/2 := by
  unfold joint pair
  rw [← add_div,← Finset.sum_add_distrib]
  simp_rw [← add_mul,← Pi.add_apply,total,one_mul]
  rw [stationary,fair]
  field_simp

def correlation (N : ℕ) [NeZero N] (t : ℝ) :=
  joint N t true true - joint N t true false -
    (joint N t false true - joint N t false false)

theorem signs (N : ℕ) [NeZero N] (t : ℝ) :
    correlation N t = pair (readout N) (readout N) t := by
  unfold correlation joint pair
  simp only [← sub_div,← Finset.sum_sub_distrib]
  rw [← mean N]
  simp only [map_sub,Pi.sub_apply,← mul_sub,← sub_mul]

def sequence (t : ℝ) (n : ℕ) := correlation (2*(n+1)) t

theorem limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (sequence t) atTop (𝓝 (SpinControl.rho t)) := by
  apply ((SpinHeat.detector_limit t).comp (tendsto_add_atTop_nat 1)).congr
  intro n
  unfold sequence
  rw [signs,SpinCovariance.finite (even_two_mul _) (by omega) t ht]
  rfl

/-- Take the volume limit before increasing the time separation. -/
def infinite (k : ℕ) := limUnder atTop (sequence k)

theorem identification (k : ℕ) : infinite k = SpinControl.rho k :=
  (limit k (by positivity)).limUnder_eq

open Real

theorem power_law :
    Tendsto (fun k : ℕ => (√(k:ℝ))^3 * infinite k) atTop (𝓝 (1/(16*√π))) := by
  simp_rw [identification]
  exact SpinControl.asymptotic

theorem ratio :
    Tendsto (fun k : ℕ => infinite (k+1) / infinite k) atTop (𝓝 1) := by
  simp_rw [identification,Nat.cast_add,Nat.cast_one]
  exact SpinControl.ratio

theorem squares (k : ℕ) (γ : ℝ) :
    0 ≤ infinite k - 2*exp γ*infinite (k+1) + (exp γ)^2*infinite (k+2) := by
  simp_rw [identification,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact SpinControl.tilted_square k γ

end YMMassGap.SpinCoins
