module

public import Gromov.Quantum.VacuumJet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset Real
namespace Gromov.Quantum.TraceBands

def cgMultiplier (n m r : ℕ) : ℝ :=
  (2 * (r : ℝ) * ((n + m + 1 : ℝ) - r) - (n : ℝ) * m) / 4

theorem cgMultiplier_eq_casimir (n m r : ℕ) :
    let j : ℝ := (n : ℝ) / 2
    let k : ℝ := (m : ℝ) / 2
    let J : ℝ := ((n : ℝ) + (m : ℝ) - 2 * (r : ℝ)) / 2
    cgMultiplier n m r = (j * (j + 1) + k * (k + 1) - J * (J + 1)) / 2 := by
  unfold cgMultiplier
  ring

def cgAverage (n m : ℕ) : ℝ :=
  (∑ r ∈ range (min n m + 1),
    (((n + m + 1 : ℝ) - 2 * (r : ℝ)) * |cgMultiplier n m r|)) /
    (((n : ℝ) + 1) * ((m : ℝ) + 1))

def cgAntideriv (n m r : ℕ) : ℝ :=
  (r : ℝ) * ((n + m + 2 : ℝ) - r) *
    (((r : ℝ) - 1) * ((n + m + 1 : ℝ) - r) - (n : ℝ) * m)

theorem cgAntideriv_diff (n m r : ℕ) :
    cgAntideriv n m (r + 1) - cgAntideriv n m r =
      4 * (((n + m + 1 : ℝ) - 2 * (r : ℝ)) * cgMultiplier n m r) := by
  unfold cgAntideriv cgMultiplier
  push_cast
  ring

theorem cgAntideriv_zero (n m : ℕ) : cgAntideriv n m 0 = 0 := by
  simp [cgAntideriv]

theorem cgAntideriv_top (n m : ℕ) : cgAntideriv n m (n + 1) = 0 := by
  unfold cgAntideriv
  push_cast
  have : ((n : ℝ) + 1 - 1) * ((n : ℝ) + m + 1 - (n + 1)) - n * m = 0 := by ring
  rw [this, mul_zero]

theorem cgAverage_symm (n m : ℕ) : cgAverage n m = cgAverage m n := by
  unfold cgAverage cgMultiplier
  rw [min_comm]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    ring_nf
  · ring

theorem cg_signed_sum_zero (n m : ℕ) :
    ∑ r ∈ range (min n m + 1),
      (((n + m + 1 : ℝ) - 2 * (r : ℝ)) * cgMultiplier n m r) = 0 := by
  suffices h : ∀ a b : ℕ, a ≤ b →
      ∑ r ∈ range (a + 1), (((a + b + 1 : ℝ) - 2 * (r : ℝ)) * cgMultiplier a b r) = 0 by
    rcases le_total n m with hnm | hmn
    · rw [min_eq_left hnm]; exact h n m hnm
    · rw [min_eq_right hmn]
      have h' := h m n hmn
      convert h' using 2 with r _
      unfold cgMultiplier; ring
  intro a b hab
  have h4 : 4 * ∑ r ∈ range (a + 1), (((a + b + 1 : ℝ) - 2 * (r : ℝ)) * cgMultiplier a b r) =
      cgAntideriv a b (a + 1) - cgAntideriv a b 0 := by
    rw [mul_sum]
    have heq : ∑ r ∈ range (a + 1),
        4 * (((a + b + 1 : ℝ) - 2 * (r : ℝ)) * cgMultiplier a b r) =
        ∑ r ∈ range (a + 1), (cgAntideriv a b (r + 1) - cgAntideriv a b r) :=
      sum_congr rfl fun r _ => (cgAntideriv_diff a b r).symm
    rw [heq, sum_range_sub (cgAntideriv a b) (a + 1)]
  rw [cgAntideriv_top a b, cgAntideriv_zero, sub_self] at h4
  linarith

private theorem cgMultiplier_mono {n m r₁ r₂ : ℕ} (hnm : n ≤ m) (hr : r₁ ≤ r₂) (h2 : r₂ ≤ n) :
    cgMultiplier n m r₁ ≤ cgMultiplier n m r₂ := by
  unfold cgMultiplier
  have h1 : (r₁ : ℝ) ≤ r₂ := by exact_mod_cast hr
  have h2' : (r₂ : ℝ) ≤ n := by exact_mod_cast h2
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  nlinarith

theorem cg_abs_sum_eq {n m : ℕ} (hnm : n ≤ m) :
    ∃ r₀ ≤ n + 1,
      ∑ r ∈ range (n + 1), (((n + m + 1 : ℝ) - 2 * (r : ℝ)) * |cgMultiplier n m r|) =
        -cgAntideriv n m r₀ / 2 := by
  let Spos := (range (n + 1)).filter (fun r => 0 ≤ cgMultiplier n m r)
  let r₀ : ℕ := if h : Spos.Nonempty then Spos.min' h else n + 1
  have hr₀_le : r₀ ≤ n + 1 := by
    dsimp only [r₀]
    split_ifs with h
    · exact (mem_range.mp (mem_filter.mp (min'_mem Spos h)).1).le
    · exact le_rfl
  have hneg : ∀ r < r₀, r < n + 1 → cgMultiplier n m r ≤ 0 := by
    intro r hlt hrn
    by_contra! hpos
    have hmem : r ∈ Spos := mem_filter.mpr ⟨mem_range.mpr hrn, hpos.le⟩
    have hne : Spos.Nonempty := ⟨r, hmem⟩
    have hmin : r₀ ≤ r := by
      simp only [r₀, hne, ↓reduceDIte]
      exact min'_le Spos r hmem
    omega
  have hnonneg : ∀ r, r₀ ≤ r → r < n + 1 → 0 ≤ cgMultiplier n m r := by
    intro r hge hrn
    by_cases hne : Spos.Nonempty
    · have hr₀_mem : r₀ ∈ Spos := by
        simp only [r₀, hne, ↓reduceDIte]
        exact min'_mem Spos hne
      have hr₀_nn : 0 ≤ cgMultiplier n m r₀ := (mem_filter.mp hr₀_mem).2
      exact hr₀_nn.trans (cgMultiplier_mono hnm hge (by omega))
    · exfalso
      have : r₀ = n + 1 := by simp only [r₀, hne, ↓reduceDIte]
      omega
  refine ⟨r₀, hr₀_le, ?_⟩
  let g : ℕ → ℝ := fun r => ((n + m + 1 : ℝ) - 2 * (r : ℝ)) * cgMultiplier n m r
  have hsplit_abs :
      ∑ r ∈ range (n + 1), (((n + m + 1 : ℝ) - 2 * (r : ℝ)) * |cgMultiplier n m r|) =
      -(∑ r ∈ range r₀, g r) + ∑ r ∈ Ico r₀ (n + 1), g r := by
    rw [← sum_range_add_sum_Ico _ hr₀_le]
    congr 1
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun r hr => ?_
      have hlt : r < r₀ := mem_range.mp hr
      rw [abs_of_nonpos (hneg r hlt (by omega))]
      dsimp only [g]; ring
    · refine sum_congr rfl fun r hr => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp hr
      rw [abs_of_nonneg (hnonneg r h1 h2)]
  have hsum_all : (∑ r ∈ range r₀, g r) + ∑ r ∈ Ico r₀ (n + 1), g r = 0 := by
    rw [sum_range_add_sum_Ico g hr₀_le]
    simpa only [min_eq_left hnm] using cg_signed_sum_zero n m
  have hpart : 4 * ∑ r ∈ range r₀, g r = cgAntideriv n m r₀ := by
    rw [mul_sum]
    have heq : ∑ r ∈ range r₀, 4 * g r =
        ∑ r ∈ range r₀, (cgAntideriv n m (r + 1) - cgAntideriv n m r) :=
      sum_congr rfl fun r _ => (cgAntideriv_diff n m r).symm
    rw [heq, sum_range_sub (cgAntideriv n m) r₀, cgAntideriv_zero, sub_zero]
  linarith

theorem neg_cgAntideriv_le (n m r : ℕ) :
    -cgAntideriv n m r ≤ (((n : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 / 4 := by
  let S : ℝ := (n : ℝ) + (m : ℝ) + 1
  let P : ℝ := (n : ℝ) * (m : ℝ)
  let u : ℝ := ((r : ℝ) - 1) * (S - (r : ℝ))
  have hfact : -cgAntideriv n m r = (u + S) * (P - u) := by
    unfold cgAntideriv; dsimp only [S, P, u]; ring
  have hPS : P + S = ((n : ℝ) + 1) * ((m : ℝ) + 1) := by dsimp only [S, P]; ring
  rw [hfact, ← hPS]
  nlinarith [sq_nonneg (2 * u - (P - S))]

theorem cgAverage_le_sharp (n m : ℕ) :
    cgAverage n m ≤ ((n : ℝ) + 1) * ((m : ℝ) + 1) / 8 := by
  suffices h : ∀ a b : ℕ, a ≤ b → cgAverage a b ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) / 8 by
    rcases le_total n m with hnm | hmn
    · exact h n m hnm
    · rw [cgAverage_symm, mul_comm ((n : ℝ) + 1)]
      exact h m n hmn
  intro a b hab
  unfold cgAverage
  rw [min_eq_left hab]
  obtain ⟨r₀, _, heq⟩ := cg_abs_sum_eq hab
  rw [heq]
  have hden : 0 < ((a : ℝ) + 1) * ((b : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hden]
  have hq := neg_cgAntideriv_le a b r₀
  linarith

theorem cgAverage_one_one : cgAverage 1 1 = 3 / 8 := by
  unfold cgAverage cgMultiplier
  simp [Finset.sum_range_succ]
  norm_num

theorem cgAverage_le_three_eighths (n m : ℕ) :
    cgAverage n m ≤ 3 / 8 * (n : ℝ) * (m : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · unfold cgAverage cgMultiplier; simp
  rcases eq_or_ne m 0 with rfl | hm
  · unfold cgAverage cgMultiplier; simp
  by_cases h11 : n = 1 ∧ m = 1
  · rcases h11 with ⟨rfl, rfl⟩
    rw [cgAverage_one_one]; norm_num
  · have hnm : ((n : ℝ) + 1) * ((m : ℝ) + 1) ≤ 3 * (n : ℝ) * (m : ℝ) := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hbig : 2 ≤ n ∨ 2 ≤ m := by omega
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rcases hbig with h2 | h2
      · have h2R : (2 : ℝ) ≤ n := by exact_mod_cast h2
        nlinarith
      · have h2R : (2 : ℝ) ≤ m := by exact_mod_cast h2
        nlinarith
    linarith [cgAverage_le_sharp n m]

def majorantU (b : ℝ) : ℝ := 1 - Real.sqrt (1 - 16 * b / 3)

def majorantH (b : ℝ) : ℝ :=
  (majorantU b - 8 * b / 3) + (majorantU b) ^ 2 / (1 / 3 - majorantU b)

theorem majorantH_at_sixteenth :
    majorantU (1 / 16) < 184 / 1000 ∧ majorantH (1 / 16) < 1 / 4 := by
  have h1 : (1 - 16 * (1 / 16 : ℝ) / 3) = 2 / 3 := by norm_num
  have hsq : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  have hs_lo : (81649 / 100000 : ℝ) < Real.sqrt (2 / 3) := by
    rw [← sq_lt_sq₀ (by norm_num) hnn, hsq]; norm_num
  have hU_eq : majorantU (1 / 16) = 1 - Real.sqrt (2 / 3) := by unfold majorantU; rw [h1]
  have hU_lo : 0 < majorantU (1 / 16) := by
    rw [hU_eq]
    have : Real.sqrt (2 / 3) < 1 := by
      rw [← sq_lt_sq₀ hnn (by norm_num), hsq]; norm_num
    linarith
  have hU_hi : majorantU (1 / 16) < 18351 / 100000 := by rw [hU_eq]; linarith
  refine ⟨by linarith, ?_⟩
  unfold majorantH
  have hden : 0 < 1 / 3 - majorantU (1 / 16) := by linarith
  have hfrac : majorantU (1 / 16) ^ 2 / (1 / 3 - majorantU (1 / 16)) < 2248 / 10000 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith

theorem majorant_tail_bound {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hsum : ∀ N : ℕ, ∑ k ∈ range N, c k * (1 / 16 : ℝ) ^ k ≤ 1 / 4)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 16) (N : ℕ) :
    ∑ k ∈ range N, c (k + 6) * b ^ (k + 6) ≤ (2 : ℝ) ^ 22 * b ^ 6 := by
  have hstep : ∑ k ∈ range N, c (k + 6) * b ^ (k + 6) ≤
      (16 * b) ^ 6 * ∑ k ∈ range N, c (k + 6) * (1 / 16 : ℝ) ^ (k + 6) := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hratio : b ^ (k + 6) ≤ (16 * b) ^ 6 * (1 / 16 : ℝ) ^ (k + 6) := by
      have hpow : b ^ k ≤ (1 / 16 : ℝ) ^ k := pow_le_pow_left₀ hb0 hb1 k
      have heq : (16 * b) ^ 6 * (1 / 16 : ℝ) ^ (k + 6) = b ^ 6 * (1 / 16 : ℝ) ^ k := by
        rw [pow_add, mul_pow]; ring
      rw [heq, pow_add, mul_comm (b ^ k)]
      exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hb0 6)
    have := mul_le_mul_of_nonneg_left hratio (hc (k + 6))
    linarith only [this]
  have hsub : ∑ k ∈ range N, c (k + 6) * (1 / 16 : ℝ) ^ (k + 6) ≤ 1 / 4 := by
    have hsplit := sum_range_add (fun j => c j * (1 / 16 : ℝ) ^ j) 6 N
    have hnn : 0 ≤ ∑ j ∈ range 6, c j * (1 / 16 : ℝ) ^ j :=
      sum_nonneg fun j _ => mul_nonneg (hc j) (by positivity)
    have hshift : ∑ k ∈ range N, c (k + 6) * (1 / 16 : ℝ) ^ (k + 6) =
        ∑ k ∈ range N, c (6 + k) * (1 / 16 : ℝ) ^ (6 + k) :=
      sum_congr rfl fun k _ => by rw [Nat.add_comm]
    rw [hshift]
    linarith [hsum (6 + N)]
  have h1 := hstep.trans (mul_le_mul_of_nonneg_left hsub (pow_nonneg (by positivity) 6))
  have h2 : (16 * b) ^ 6 * (1 / 4 : ℝ) = (2 : ℝ) ^ 22 * b ^ 6 := by ring
  linarith

theorem rational_constants :
    (1 / 12 + (1 / 3 - 1 / 5) / 4 : ℝ) = 7 / 60 ∧
    (1 / 12 + 1 / 4 * ((1 / 4) / (3 - 9 / 2) + (3 / 4) / (3 - 13 / 2)) : ℝ) = -1 / 84 ∧
    (-(7 / 60 - 12 / 84) / 3 : ℝ) = 11 / 1260 ∧
    (11 / 1260 + 12 * (1 / 252) : ℝ) = 71 / 1260 ∧
    (2400 + (71 / 420) * (128 / 9)) / (1 / 3 - (128 / 9) / 210 ^ 2) < (7220 : ℝ) := by
  norm_num

end Gromov.Quantum.TraceBands
