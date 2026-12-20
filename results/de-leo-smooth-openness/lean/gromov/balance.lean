module

public import gromov.frequency

@[expose] public section

/-! The inequalities which absorb the derivative losses. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

namespace Clock

variable {m d : ℕ} (c : Clock m) {C D : ℝ}

lemma gain (hC : 0 ≤ C) (i d : ℕ) :
    2^passes m i * (C * c.prev i ^ (m+depth m d)) / c.t i ^ depth m d ≤
    C / c.t (i+1) ^ (d+2) := by
  let r := 1 + m + 2*(d+2)
  have e : depth m d = 3*r := rfl
  have hp := c.pos i
  have hq := c.pos (i+1)
  have hpr := zero_le_one.trans (c.prev_one i)
  rw [div_le_div_iff₀ (by positivity) (by positivity),e,pow_add,pow_mul (c.prev i)]
  calc
    _ ≤ c.t i * (C * (c.t i^m * (c.t i^2)^r)) * (c.t i^2)^(d+2) := by
      gcongr
      · exact c.cost i
      · exact c.prev_le i
      · exact c.cube i
      · exact c.upper i
    _ = C * c.t i ^ (3*r) := by
      rw [← pow_mul,← pow_mul]
      calc
        _ = C * c.t i ^ (1+m+2*r+2*(d+2)) := by
          simp only [pow_add,pow_one]
          ring
        _ = _ := by rw [show 1+m+2*r+2*(d+2) = 3*r by unfold r; omega]

lemma squared (hd : power m ≤ d) (i : ℕ) (C : ℝ) :
    (C * c.t i^(m+1) / c.t i^d)^2 ≤ C^2 / c.t (i+1)^(d+2) := by
  have hp := c.pos i
  have hq := c.pos (i+1)
  rw [div_pow,mul_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he : (((c.t i^(m+1))^2) * c.t (i+1)^(d+2))^2 ≤ ((c.t i^d)^2)^2 := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      show (d+2)*2 = 2*(d+2) by omega,pow_mul (c.t (i+1)),c.link,
      ← pow_mul,← pow_add]
    apply pow_le_pow_right₀ (c.one i)
    unfold power at hd
    omega
  exact le_of_sq_le_sq he (sq_nonneg _)

lemma low_cost (hC : 0 ≤ C) (hD : 0 ≤ D) (i d : ℕ) {j : ℕ} (hj : j ≤ m) :
    C * c.t i ^ j * 2^passes m i * (D / c.t i ^ d) ≤
    C * D * c.t i ^ (m+1) / c.t i ^ d := by
  rw [← mul_div_assoc,pow_succ]
  calc
    _ ≤ C * c.t i ^ m * c.t i * D / c.t i ^ d := by
      have hp := c.one i
      have h := c.pos i
      gcongr
      exact c.cost i
    _ = _ := by ring

lemma high_cost (hC : 0 ≤ C) (hD : 0 ≤ D) (i j : ℕ) (hd : m+2 ≤ d) :
    C * c.t i ^ j * 2^passes m i * (D / c.t i ^ d) ≤
    C * D * (decay i / c.t 0) * c.t i ^ (j-m) := by
  have hp := c.pos i
  have hq := c.pos 0
  rw [← mul_div_assoc]
  calc
    _ ≤ C * c.t i ^ (m+(j-m)) * c.t i * D / c.t i ^ (m+2) := by
      have he := c.one i
      gcongr
      · omega
      · exact c.cost i
    _ = C * D * (1 / c.t i) * c.t i ^ (j-m) := by rw [pow_add,pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (c.tail i) (by positivity)) (by positivity)

lemma reset (hC : C ≤ c.t 0) (i d : ℕ) :
    C / c.t (i+1) ^ (d+2) ≤ 1 / c.t (i+1) ^ d := by
  have hp := c.pos (i+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_add,mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (hC.trans ((c.seed_le _).trans (le_self_pow₀ (c.one _) (by decide)))) (by positivity)

lemma improve (C : ℝ) (d : ℕ) :
    ∀ᶠ i in atTop, C / c.t (i+1) ^ (d+2) ≤ 1 / c.t (i+1) ^ (d+1) := by
  filter_upwards [c.tends.eventually (eventually_ge_atTop C)] with i hi
  have hp := c.pos (i+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ _ (d+1),mul_comm C]
  exact mul_le_mul_of_nonneg_left (hi.trans (c.up i)) (by positivity)

end Clock
end Gromov.Nash
end
