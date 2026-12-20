module

public import gromov.smoothing

@[expose] public section

/-! A double exponential sequence of smoothing frequencies. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

def decay (i : ℕ) : ℝ := 1 / 2^i
def elapsed (i : ℕ) : ℝ := 2 * (1 - decay i)

lemma decay_pos (i : ℕ) : 0 < decay i := by unfold decay; positivity
lemma decay_le (i : ℕ) : decay i ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num))

lemma elapsed_nonneg (i : ℕ) : 0 ≤ elapsed i :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (decay_le _))
lemma elapsed_lt (i : ℕ) : elapsed i < 2 := by unfold elapsed; linarith [decay_pos i]
@[simp] lemma elapsed_zero : elapsed 0 = 0 := by norm_num [elapsed,decay]
lemma elapsed_next (i : ℕ) : elapsed (i+1) = elapsed i + decay i := by
  unfold elapsed decay
  rw [pow_succ]
  ring

lemma summable_decay : Summable decay := by
  change Summable (fun i : ℕ => (1:ℝ) / 2^i)
  simpa [one_div,inv_pow] using summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)

def power (m : ℕ) := 4*m + 12
def depth (m d : ℕ) := 3 * (1 + m + 2*(d+2))
def start (m : ℕ) := depth m (power m)
def passes (m i : ℕ) := start m + i
def order (m : ℕ) := m + 1 + (m + start m)

structure Clock (m : ℕ) where
  t : ℕ → ℝ
  seed : 16 ≤ t 0
  many : 2^start m ≤ t 0
  pos : ∀ i, 0 < t i
  link : ∀ i, (t (i+1))^2 = (t i)^3

namespace Clock
variable {m : ℕ}

theorem exists_large (m : ℕ) (Q : ℝ) : ∃ c : Clock m, Q ≤ c.t 0 := by
  let T := max Q (max 16 (2^start m))
  let t : ℕ → ℝ := Nat.rec T (fun _ x => Real.sqrt (x^3))
  have hs : 16 ≤ t 0 := (le_max_left _ _).trans (le_max_right _ _)
  have hp (i : ℕ) : 0 < t i := by
    induction i with
    | zero => linarith
    | succ i ih => exact Real.sqrt_pos.mpr (by exact pow_pos ih 3)
  exact ⟨⟨t,hs,(le_max_right _ _).trans (le_max_right _ _),hp,
    fun i => Real.sq_sqrt (pow_nonneg (hp i).le 3)⟩,le_max_left _ _⟩

variable (c : Clock m)

def prev (i : ℕ) : ℝ := if i = 0 then 1 else c.t (i-1)

@[simp] lemma prev_next (i : ℕ) : c.prev (i+1) = c.t i := by simp [prev]

lemma grow (i : ℕ) : 16 ≤ c.t i ∧ 4*c.t i ≤ c.t (i+1) := by
  suffices h : ∀ i, 16 ≤ c.t i → 4*c.t i ≤ c.t (i+1) by
    induction i with
    | zero => exact ⟨c.seed,h _ c.seed⟩
    | succ i ih =>
      have he : 16 ≤ c.t (i+1) := by linarith [ih.1,ih.2]
      exact ⟨he,h _ he⟩
  intro i hi
  have hs : (4*c.t i)^2 ≤ c.t (i+1)^2 := by
    rw [c.link]
    nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (c.t i))]
  nlinarith [c.pos (i+1)]

lemma one (i : ℕ) : 1 ≤ c.t i := by linarith [(c.grow i).1]
lemma up (i : ℕ) : c.t i ≤ c.t (i+1) := by linarith [(c.grow i).2,c.pos i]
lemma seed_le (i : ℕ) : c.t 0 ≤ c.t i := monotone_nat_of_le_succ c.up (Nat.zero_le i)

lemma prev_one (i : ℕ) : 1 ≤ c.prev i := by
  cases i with
  | zero => simp [prev]
  | succ i => rw [prev_next]; exact c.one i

lemma prev_le (i : ℕ) : c.prev i ≤ c.t i := by
  cases i with
  | zero => exact c.one 0
  | succ i => rw [prev_next]; exact c.up i

lemma cube (i : ℕ) : c.prev i ^ 3 ≤ c.t i ^ 2 := by
  cases i with
  | zero =>
    simp only [prev,ite_true,one_pow]
    exact one_le_pow₀ (c.one _)
  | succ i => rw [prev_next,← c.link]

lemma upper (i : ℕ) : c.t (i+1) ≤ c.t i ^ 2 := by
  have hs : c.t (i+1)^2 ≤ (c.t i ^ 2)^2 := by
    rw [c.link,← pow_mul]
    exact pow_le_pow_right₀ (c.one _) (by decide)
  nlinarith [sq_nonneg (c.t i)]

lemma big (i : ℕ) : (4:ℝ)^i * c.t 0 ≤ c.t i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (c.grow i).2

lemma mass (i : ℕ) : (2:ℝ)^passes m i * 2^i ≤ c.t i := by
  rw [passes,pow_add,mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num,mul_comm]
  exact (mul_le_mul_of_nonneg_left c.many (by positivity)).trans (c.big i)

lemma cost (i : ℕ) : (2:ℝ)^passes m i ≤ c.t i :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans (c.mass i)

lemma travel {δ : ℝ} (hd : 0 < δ) (h0 : 2^start m / δ ≤ c.t 0) (i : ℕ) :
    (passes m i : ℝ) / c.t i ≤ δ * decay i := by
  have hh : (passes m i : ℝ) ≤ 2^passes m i := by exact_mod_cast (Nat.lt_two_pow_self (n := passes m i)).le
  rw [decay,← mul_div_assoc,mul_one,div_le_div_iff₀ (c.pos _) (by positivity),mul_comm δ]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [passes,pow_add,mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num,mul_comm]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp h0) (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (c.big i) hd.le)

lemma tail (i : ℕ) : 1 / c.t i ≤ decay i / c.t 0 := by
  rw [decay,div_div]
  exact one_div_le_one_div_of_le (mul_pos (by positivity) (c.pos _))
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) i)
      (c.pos _).le).trans (c.big i))

lemma tends : Tendsto c.t atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4))
  exact fun i => (le_mul_of_one_le_right (by positivity) (c.one 0)).trans (c.big i)

end Clock
end Gromov.Nash
end
