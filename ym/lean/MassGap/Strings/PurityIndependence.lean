module

public import Gromov.Quantum.FluxPair
public import MassGap.Strings.Loops
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Real
open Gromov.Quantum

namespace YMMassGap.Strings

def cubeUntwisted (a b c : ℝ) : ℝ := 1 + 3 * a + 3 * b + c

def cubeSingleTwist (a b c : ℝ) : ℝ := 1 + a - b - c

def cubeVortexRatio (a b c : ℝ) : ℝ :=
  (cubeUntwisted a b c - cubeSingleTwist a b c) /
    (cubeUntwisted a b c + cubeSingleTwist a b c)

lemma wilsonVortexRatio_eq_cubeVortexRatio {L : ℕ} [NeZero L] {β Z₀ a b c : ℝ}
    (hZ₀ : 0 < Z₀)
    (hU : wilsonPartition4 L L β = Z₀ * cubeUntwisted a b c)
    (hT : wilsonSingleTwistPartition4 L L β = Z₀ * cubeSingleTwist a b c) :
    (wilsonPartition4 L L β - wilsonSingleTwistPartition4 L L β) /
      (wilsonPartition4 L L β + wilsonSingleTwistPartition4 L L β) =
      cubeVortexRatio a b c := by
  rw [hU, hT, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hZ₀.ne']
  rfl

lemma one_le_cubeUntwisted {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 ≤ cubeUntwisted a b c := by
  unfold cubeUntwisted; linarith

lemma flux_pair_overlap_le_delta {N R : FluxPair.Boxes} {c_fn : ℕ → ℕ → ℕ → ℝ}
    (h : FluxPair.Law N R c_fn) {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : FluxPair.cost N R t ≤ 1 / 1000) :
    R n n n n / N n n n n ^ 2 ≤ Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ))) ∧
      R n n n n ≤ Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ))) := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hN1, hR0⟩ := h.pos n n n n hn3 hn3 hn3 hn3
  have hsym := h.symmetric ht hn hs
  have hR_le : R n n n n ≤ Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ))) := by
    linarith
  have hN2 : (1 : ℝ) ≤ N n n n n ^ 2 := one_le_pow₀ hN1
  have hdiv : R n n n n / N n n n n ^ 2 ≤ R n n n n :=
    div_le_self hR0 hN2
  exact ⟨hdiv.trans hR_le, hR_le⟩

private lemma cubeVortexRatio_le_of_diff_le {a b c B : ℝ} (hB : 0 ≤ B)
    (hu₀ : 0 ≤ cubeSingleTwist a b c) (hq₁ : 1 ≤ cubeUntwisted a b c)
    (hdiff : cubeUntwisted a b c - cubeSingleTwist a b c ≤ B) :
    cubeVortexRatio a b c ≤ B := by
  unfold cubeVortexRatio
  have hden : 1 ≤ cubeUntwisted a b c + cubeSingleTwist a b c := by linarith
  rw [div_le_iff₀ (by linarith : 0 < cubeUntwisted a b c + cubeSingleTwist a b c)]
  nlinarith

private lemma half_le_cubeVortexRatio_of_twist_le {a b c δ : ℝ}
    (ha : 0 ≤ a) (h₂ : 1 - a - b + c ≤ 1 + a - b - c)
    (hq₁ : 1 ≤ cubeUntwisted a b c)
    (hδ : δ ≤ 3 / 32) (hu_le : cubeSingleTwist a b c ≤ (8 / 3) * δ) :
    1 / 2 ≤ cubeVortexRatio a b c := by
  have hu_quarter : cubeSingleTwist a b c ≤ 1 / 4 := by linarith
  have hb : 3 / 4 ≤ b := by
    unfold cubeSingleTwist at hu_quarter
    linarith
  have hden : 0 < cubeUntwisted a b c + cubeSingleTwist a b c := by
    unfold cubeUntwisted cubeSingleTwist
    linarith
  unfold cubeVortexRatio
  rw [le_div_iff₀ hden]
  linarith

theorem flux_pair_branch_dichotomy_of_le_R {N R : FluxPair.Boxes} {c_fn : ℕ → ℕ → ℕ → ℝ}
    (h : FluxPair.Law N R c_fn) {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : FluxPair.cost N R t ≤ 1 / 1000)
    {a b c m : ℝ} (ha : 0 ≤ a) (hm₀ : 0 ≤ m)
    (h₂ : 1 - a - b + c ≤ 1 + a - b - c)
    (h₃ : 1 - 3 * a + 3 * b - c ≤ 1 - a - b + c)
    (hm : 1 + a - b - c ≤ 8 * m)
    (h_ov : 6 * a * m ≤ R n n n n) :
    let δ := Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ)))
    (cubeUntwisted a b c - cubeSingleTwist a b c ≤ (64 / 3) * δ ∧
      a ≤ (8 / 3) * δ ∧ b ≤ (8 / 3) * δ ∧ c ≤ (8 / 3) * δ ∧
      (0 ≤ cubeSingleTwist a b c → 1 ≤ cubeUntwisted a b c →
        cubeVortexRatio a b c ≤ (64 / 3) * δ)) ∨
    (cubeSingleTwist a b c ≤ (8 / 3) * δ ∧
      (1 ≤ cubeUntwisted a b c → δ ≤ 3 / 32 →
        1 / 2 ≤ cubeVortexRatio a b c)) := by
  intro δ
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hR_le : R n n n n ≤ δ := (flux_pair_overlap_le_delta h ht hn hs).2
  rcases FluxPair.phase ha hm₀ h₂ h₃ hm (h_ov.trans hR_le) with ⟨hdiff, ha', hb', hc'⟩ | hu'
  · left
    have hdiff' : cubeUntwisted a b c - cubeSingleTwist a b c ≤ (64 / 3) * δ := by
      unfold cubeUntwisted cubeSingleTwist; linarith
    refine ⟨hdiff', by linarith, by linarith, by linarith, fun hu₀ hq₁ => ?_⟩
    exact cubeVortexRatio_le_of_diff_le (by positivity) hu₀ hq₁ hdiff'
  · right
    have hu'' : cubeSingleTwist a b c ≤ (8 / 3) * δ := by
      unfold cubeSingleTwist; linarith
    exact ⟨hu'', fun hq₁ hδ => half_le_cubeVortexRatio_of_twist_le ha h₂ hq₁ hδ hu''⟩

theorem flux_pair_branch_dichotomy {N R : FluxPair.Boxes} {c_fn : ℕ → ℕ → ℕ → ℝ}
    (h : FluxPair.Law N R c_fn) {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : FluxPair.cost N R t ≤ 1 / 1000)
    {a b c m : ℝ} (ha : 0 ≤ a) (hm₀ : 0 ≤ m)
    (h₂ : 1 - a - b + c ≤ 1 + a - b - c)
    (h₃ : 1 - 3 * a + 3 * b - c ≤ 1 - a - b + c)
    (hm : 1 + a - b - c ≤ 8 * m)
    (h_ov : 6 * a * m ≤ R n n n n / N n n n n ^ 2) :
    let δ := Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ)))
    (cubeUntwisted a b c - cubeSingleTwist a b c ≤ (64 / 3) * δ ∧
      a ≤ (8 / 3) * δ ∧ b ≤ (8 / 3) * δ ∧ c ≤ (8 / 3) * δ ∧
      (0 ≤ cubeSingleTwist a b c → 1 ≤ cubeUntwisted a b c →
        cubeVortexRatio a b c ≤ (64 / 3) * δ)) ∨
    (cubeSingleTwist a b c ≤ (8 / 3) * δ ∧
      (1 ≤ cubeUntwisted a b c → δ ≤ 3 / 32 →
        1 / 2 ≤ cubeVortexRatio a b c)) := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hN1, hR0⟩ := h.pos n n n n hn3 hn3 hn3 hn3
  have hdiv : R n n n n / N n n n n ^ 2 ≤ R n n n n := div_le_self hR0 (one_le_pow₀ hN1)
  exact flux_pair_branch_dichotomy_of_le_R h ht hn hs ha hm₀ h₂ h₃ hm (h_ov.trans hdiv)

theorem flux_pair_magnetic_implies_linear_vortex_decay
    {N R : FluxPair.Boxes} {c_fn : ℕ → ℕ → ℕ → ℝ}
    (h : FluxPair.Law N R c_fn) {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    (hs : FluxPair.cost N R t ≤ 1 / 1000)
    {a b c m : ℝ} (ha : 0 ≤ a) (ha_mag : a ≤ 1 / 2)
    (h₂ : 1 - a - b + c ≤ 1 + a - b - c)
    (h₃ : 1 - 3 * a + 3 * b - c ≤ 1 - a - b + c)
    (hm : 1 + a - b - c ≤ 8 * m)
    (h_ov : 6 * a * m ≤ R n n n n / N n n n n ^ 2)
    (hq₁ : 1 ≤ cubeUntwisted a b c) :
    cubeVortexRatio a b c ≤
      (64 / 3) * Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ))) := by
  set δ := Real.exp (-(Real.log (125 / 98)) * (n : ℝ) / (6 * (t : ℝ)))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hε_le : R n n n n / N n n n n ^ 2 ≤ δ := (flux_pair_overlap_le_delta h ht hn hs).1
  have h_am : 6 * a * m ≤ δ := h_ov.trans hε_le
  have hu_ge : 1 / 2 ≤ cubeSingleTwist a b c := by
    unfold cubeSingleTwist; linarith only [h₂, h₃, ha_mag]
  have hm' : 1 / 2 ≤ 8 * m := by linarith only [h₂, h₃, ha_mag, hm]
  have hl : a * (1 / 2) ≤ a * (8 * m) := mul_le_mul_of_nonneg_left hm' ha
  have hdiff : cubeUntwisted a b c - cubeSingleTwist a b c ≤ (64 / 3) * δ := by
    unfold cubeUntwisted cubeSingleTwist
    linarith only [h₂, h₃, h_am, hl]
  exact cubeVortexRatio_le_of_diff_le (by positivity) (by linarith) hq₁ hdiff

theorem electric_branch_purity_countermodel :
    let N : FluxPair.Boxes := fun _ _ _ _ => 1
    let R : FluxPair.Boxes := fun _ _ _ _ => 0
    let c_fn : ℕ → ℕ → ℕ → ℝ := fun _ _ _ => 0
    FluxPair.Law N R c_fn ∧
      (∀ t : ℕ, 3 ≤ t → FluxPair.cost N R t = 0 ∧ FluxPair.cost N R t ≤ 1 / 1000) ∧
      (∀ n : ℕ,
        (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧
        (1 : ℝ) - 1 - 1 + 1 ≤ 1 + 1 - 1 - 1 ∧
        (1 : ℝ) - 3 * 1 + 3 * 1 - 1 ≤ 1 - 1 - 1 + 1 ∧
        (1 : ℝ) + 1 - 1 - 1 ≤ 8 * 0 ∧
        6 * (1 : ℝ) * 0 ≤ R n n n n / N n n n n ^ 2) ∧
      cubeSingleTwist 1 1 1 = 0 ∧
      cubeUntwisted 1 1 1 = 8 ∧
      cubeVortexRatio 1 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩,
      fun _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩,
      fun _ _ _ _ => by norm_num,
      fun a b d t _ _ _ _ => ?_⟩
    simp [FluxPair.X]
  · intro t _
    unfold FluxPair.cost Thermal.seed
    norm_num
  · intro n
    norm_num
  · unfold cubeSingleTwist; norm_num
  · unfold cubeUntwisted; norm_num
  · unfold cubeVortexRatio cubeUntwisted cubeSingleTwist; norm_num

def r_model : ℝ := 1 / 200

def N_model : FluxPair.Boxes := fun _ _ _ _ => 1

def R_model : FluxPair.Boxes :=
  fun a b d t => (1 + r_model ^ t) ^ (a * b * d) - 1

def c_model (a b d : ℕ) : ℝ :=
  ((b * d : ℕ) * Real.log (1 + r_model ^ a) +
    (a * d : ℕ) * Real.log (1 + r_model ^ b) +
    (a * b : ℕ) * Real.log (1 + r_model ^ d)) / 2

private lemma pow_one_add_sq_sub_one_le {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    (1 + x ^ 2) ^ K - 1 ≤ ((1 + x) ^ K - 1) ^ 2 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    set A : ℝ := (1 + x) ^ K - 1
    set B : ℝ := (1 + x ^ 2) ^ K - 1
    have hA : 0 ≤ A := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have h1 : (1 + x ^ 2) ^ (K + 1) - 1 = B + x ^ 2 + B * x ^ 2 := by
      rw [pow_succ]; dsimp [B]; ring
    have h2 : ((1 + x) ^ (K + 1) - 1) ^ 2 = (A + x + A * x) ^ 2 := by
      rw [pow_succ]; dsimp [A]; ring
    rw [h1, h2]
    nlinarith [sq_nonneg x]

theorem model_fluxPair_law : FluxPair.Law N_model R_model c_model := by
  have hr0 : 0 ≤ r_model := by unfold r_model; norm_num
  have hr1 : r_model ≤ 1 := by unfold r_model; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b d t _ _ _ _
    refine ⟨le_rfl, sub_nonneg.mpr (one_le_pow₀ ?_)⟩
    have : 0 ≤ r_model ^ t := pow_nonneg hr0 t
    linarith
  · intro a b d t s _ _ _ _ hts
    refine ⟨le_rfl, sub_le_sub_right (pow_le_pow_left₀ ?_ ?_ _) 1⟩
    · have : 0 ≤ r_model ^ s := pow_nonneg hr0 s
      linarith
    · exact by linarith [pow_le_pow_of_le_one hr0 hr1 hts]
  · intro n t _ _
    refine ⟨by simp [N_model], ?_⟩
    unfold R_model
    rw [show r_model ^ (2 * t) = (r_model ^ t) ^ 2 by rw [mul_comm, pow_mul]]
    exact pow_one_add_sq_sub_one_le (pow_nonneg hr0 t) (n * n * n)
  · intro a b d t _ _ _ _
    have hZ : ∀ i j k l : ℕ,
        FluxPair.X N_model R_model i j k l + (l : ℝ) * (2 * c_model i j k) =
          (i : ℝ) * (j : ℝ) * (k : ℝ) * Real.log (1 + r_model ^ l) +
          (j : ℝ) * (k : ℝ) * (l : ℝ) * Real.log (1 + r_model ^ i) +
          (i : ℝ) * (k : ℝ) * (l : ℝ) * Real.log (1 + r_model ^ j) +
          (i : ℝ) * (j : ℝ) * (l : ℝ) * Real.log (1 + r_model ^ k) := by
      intro i j k l
      unfold FluxPair.X N_model R_model c_model
      rw [show (1 : ℝ) ^ 2 + ((1 + r_model ^ l) ^ (i * j * k) - 1) =
        (1 + r_model ^ l) ^ (i * j * k) by ring, Real.log_pow]
      push_cast
      ring
    simp only [hZ]
    refine ⟨by ring, by ring, by ring⟩

theorem model_cost_le : FluxPair.cost N_model R_model 3 ≤ 1 / 1000 := by
  unfold FluxPair.cost Thermal.seed N_model R_model r_model
  simp only [Real.log_one, mul_zero, sub_self, one_pow, div_one, zero_add]
  have hx : 1 + ((1 : ℝ) / 200) ^ 3 ≤ Real.exp (((1 : ℝ) / 200) ^ 3) := by
    linarith [Real.add_one_le_exp (((1 : ℝ) / 200) ^ 3)]
  have hpow : (1 + ((1 : ℝ) / 200) ^ 3) ^ (3 * 3 * (3 * 3) * (3 * 3)) ≤
      Real.exp (729 / 8000000) := by
    have h1 := pow_le_pow_left₀ (by positivity) hx (3 * 3 * (3 * 3) * (3 * 3))
    rw [← Real.exp_natCast_mul] at h1
    convert h1 using 2
    norm_num
  have hneg : 1 - (729 : ℝ) / 8000000 ≤ Real.exp (-(729 / 8000000)) := by
    linarith [Real.add_one_le_exp (-(729 / 8000000 : ℝ))]
  have hexp_le : Real.exp (729 / 8000000) ≤ 1 / (1 - (729 : ℝ) / 8000000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 729 / 8000000)]
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (729 / 8000000)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  calc
    (1 + ((1 : ℝ) / 200) ^ 3) ^ (3 * 3 * (3 * 3) * (3 * 3)) - 1
        ≤ Real.exp (729 / 8000000) - 1 := sub_le_sub_right hpow 1
    _ ≤ 1 / (1 - (729 : ℝ) / 8000000) - 1 := sub_le_sub_right hexp_le 1
    _ ≤ 1 / 1000 := by norm_num

def a_el (n : ℕ) : ℝ := 1 - r_model ^ n
def b_el (n : ℕ) : ℝ := 1 - 2 * r_model ^ n
def c_el (n : ℕ) : ℝ := 1 - 3 * r_model ^ n
def m_el (n : ℕ) : ℝ := r_model ^ n

private lemma r_model_pow_pos (n : ℕ) : 0 < r_model ^ n := by
  unfold r_model; positivity

private lemma r_model_pow_le_cube {n : ℕ} (hn : 3 ≤ n) : r_model ^ n ≤ 1 / 8000000 := by
  have hr0 : 0 ≤ r_model := by unfold r_model; norm_num
  have hr1 : r_model ≤ 1 := by unfold r_model; norm_num
  calc
    r_model ^ n ≤ r_model ^ 3 := pow_le_pow_of_le_one hr0 hr1 hn
    _ = 1 / 8000000 := by unfold r_model; norm_num

private lemma mul_r_model_pow_le_R_model {n : ℕ} (hn : 3 ≤ n) :
    (27 : ℝ) * r_model ^ n ≤ R_model n n n n / N_model n n n n ^ 2 := by
  unfold R_model N_model
  simp only [one_pow, div_one]
  have hbern : 1 + ((n * n * n : ℕ) : ℝ) * r_model ^ n ≤
      (1 + r_model ^ n) ^ (n * n * n) :=
    one_add_mul_le_pow (by linarith [r_model_pow_pos n] : (-2 : ℝ) ≤ r_model ^ n) (n * n * n)
  have h27 : (27 : ℝ) ≤ ((n * n * n : ℕ) : ℝ) := by
    have hnat : 27 ≤ n * n * n := by nlinarith
    exact_mod_cast hnat
  have hmul : (27 : ℝ) * r_model ^ n ≤ ((n * n * n : ℕ) : ℝ) * r_model ^ n :=
    mul_le_mul_of_nonneg_right h27 (r_model_pow_pos n).le
  linarith

private lemma tendsto_r_model_pow : Tendsto (fun n : ℕ => r_model ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold r_model; norm_num) (by unfold r_model; norm_num)

theorem strictly_positive_electric_countermodel :
    FluxPair.Law N_model R_model c_model ∧
      FluxPair.cost N_model R_model 3 ≤ 1 / 1000 ∧
      (∀ n : ℕ, 3 ≤ n →
        0 ≤ a_el n ∧ 0 ≤ m_el n ∧
        1 - a_el n - b_el n + c_el n ≤ 1 + a_el n - b_el n - c_el n ∧
        1 - 3 * a_el n + 3 * b_el n - c_el n ≤ 1 - a_el n - b_el n + c_el n ∧
        1 + a_el n - b_el n - c_el n ≤ 8 * m_el n ∧
        6 * a_el n * m_el n ≤ R_model n n n n / N_model n n n n ^ 2 ∧
        0 < cubeSingleTwist (a_el n) (b_el n) (c_el n) ∧
        0 < cubeUntwisted (a_el n) (b_el n) (c_el n)) ∧
      Tendsto (fun n : ℕ =>
        cubeSingleTwist (a_el n) (b_el n) (c_el n) /
          cubeUntwisted (a_el n) (b_el n) (c_el n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ =>
        cubeVortexRatio (a_el n) (b_el n) (c_el n)) atTop (𝓝 1) := by
  refine ⟨model_fluxPair_law, model_cost_le, ?_, ?_, ?_⟩
  · intro n hn
    have hpos := r_model_pow_pos n
    have hle := r_model_pow_le_cube hn
    have hR := mul_r_model_pow_le_R_model hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold a_el; linarith
    · unfold m_el; exact hpos.le
    · unfold a_el b_el c_el; linarith
    · unfold a_el b_el c_el; linarith
    · unfold a_el b_el c_el m_el; linarith
    · have h6 : 6 * a_el n * m_el n ≤ 27 * r_model ^ n := by
        unfold a_el m_el; nlinarith
      exact h6.trans hR
    · unfold cubeSingleTwist a_el b_el c_el; linarith
    · unfold cubeUntwisted a_el b_el c_el; linarith
  · have heq : (fun n : ℕ =>
        cubeSingleTwist (a_el n) (b_el n) (c_el n) /
          cubeUntwisted (a_el n) (b_el n) (c_el n)) =
        fun n : ℕ => (4 * r_model ^ n) / (8 - 12 * r_model ^ n) := by
      funext n
      unfold cubeSingleTwist cubeUntwisted a_el b_el c_el
      ring
    rw [heq]
    have hnum : Tendsto (fun n : ℕ => 4 * r_model ^ n) atTop (𝓝 (4 * 0)) :=
      tendsto_r_model_pow.const_mul 4
    have hden : Tendsto (fun n : ℕ => 8 - 12 * r_model ^ n) atTop (𝓝 (8 - 12 * 0)) :=
      tendsto_const_nhds.sub (tendsto_r_model_pow.const_mul 12)
    have hdiv := hnum.div hden (by norm_num)
    rw [show (4 * 0 : ℝ) / (8 - 12 * 0) = 0 by norm_num] at hdiv
    exact hdiv.congr fun _ => Pi.div_apply _ _ _
  · have heq : (fun n : ℕ => cubeVortexRatio (a_el n) (b_el n) (c_el n)) =
        fun n : ℕ => (8 - 16 * r_model ^ n) / (8 - 8 * r_model ^ n) := by
      funext n
      unfold cubeVortexRatio cubeUntwisted cubeSingleTwist a_el b_el c_el
      ring
    rw [heq]
    have hnum : Tendsto (fun n : ℕ => 8 - 16 * r_model ^ n) atTop (𝓝 (8 - 16 * 0)) :=
      tendsto_const_nhds.sub (tendsto_r_model_pow.const_mul 16)
    have hden : Tendsto (fun n : ℕ => 8 - 8 * r_model ^ n) atTop (𝓝 (8 - 8 * 0)) :=
      tendsto_const_nhds.sub (tendsto_r_model_pow.const_mul 8)
    have hdiv := hnum.div hden (by norm_num)
    rw [show (8 - 16 * 0 : ℝ) / (8 - 8 * 0) = 1 by norm_num] at hdiv
    exact hdiv.congr fun _ => Pi.div_apply _ _ _

private lemma tendsto_area_exponent_zero (R T : ℕ) :
    Tendsto (fun k : ℕ => ((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ => ((4 * k * k : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ => ?_) tendsto_natCast_atTop_atTop
    have hle : k ≤ 4 * k * k := by
      cases k with
      | zero => simp
      | succ n =>
        calc
          n + 1 = 1 * (n + 1) := (one_mul _).symm
          _ ≤ (4 * (n + 1)) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hle
  exact tendsto_const_nhds.div_atTop hden

private lemma tendsto_rpow_area_exponent_one {c₀ : ℝ} (hc₀ : 0 < c₀) (R T : ℕ) :
    Tendsto (fun k : ℕ => c₀ ^ (((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => Real.log c₀ * (((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_area_exponent_zero R T).const_mul (Real.log c₀)
    rwa [mul_zero] at h
  have h2 : Tendsto (fun k : ℕ =>
      Real.exp (Real.log c₀ * (((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ)))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h
    exact h
  refine h2.congr fun k => ?_
  rw [Real.rpow_def_of_pos hc₀]

theorem vortex_area_vs_linear_threshold {v : ℕ → ℝ}
    (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    ((∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧
        ∀ᶠ k : ℕ in atTop, c₀ * Real.exp (-c * (2 * (k : ℝ))) ≤ v k) →
      ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        Tendsto (fun k : ℕ =>
          (v k) ^ (((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ))) atTop (𝓝 1)) ∧
    (∀ σ C₀ : ℝ, 0 < σ → 0 < C₀ →
      (∀ᶠ k : ℕ in atTop, v k ≤ C₀ * Real.exp (-σ * ((4 * k * k : ℕ) : ℝ))) →
      ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        (∀ᶠ k : ℕ in atTop,
          (v k) ^ (((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ)) ≤
            C₀ ^ (((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ)) *
              Real.exp (-σ * (R : ℝ) * (T : ℝ))) ∧
        Filter.limsup (fun k : ℕ =>
          (v k) ^ (((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ))) atTop ≤
            Real.exp (-σ * (R : ℝ) * (T : ℝ))) := by
  constructor
  · rintro ⟨c, c₀, _hc, hc₀, hev⟩ R T _hR _hT
    let α : ℕ → ℝ := fun k => ((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ)
    let lo : ℕ → ℝ := fun k =>
      c₀ ^ (α k) * Real.exp ((-c * (2 * (k : ℝ))) * α k)
    have hlo_lim : Tendsto lo atTop (𝓝 1) := by
      have hexp_arg : Tendsto (fun k : ℕ => (-c * (2 * (k : ℝ))) * α k) atTop (𝓝 0) := by
        have hlin : Tendsto (fun k : ℕ => (-c * ((R * T : ℕ) : ℝ)) / (2 * (k : ℝ))) atTop (𝓝 0) := by
          have h2k : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
          exact tendsto_const_nhds.div_atTop h2k
        refine hlin.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [α]
        push_cast
        field_simp [hk0]
        ring
      have hexp : Tendsto (fun k : ℕ => Real.exp ((-c * (2 * (k : ℝ))) * α k)) atTop (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp hexp_arg
        rw [Real.exp_zero] at h
        exact h
      have hmul := (tendsto_rpow_area_exponent_one hc₀ R T).mul hexp
      rw [mul_one] at hmul
      exact hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hev, eventually_ge_atTop 1] with k hk _hk1
      have hα0 : 0 ≤ α k := by dsimp only [α]; positivity
      have hlb_pos : 0 ≤ c₀ * Real.exp (-c * (2 * (k : ℝ))) := by positivity
      have hpow := Real.rpow_le_rpow hlb_pos hk hα0
      rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
      exact hpow
    · filter_upwards [eventually_ge_atTop 1] with k _hk1
      have hα0 : 0 ≤ α k := by dsimp only [α]; positivity
      exact Real.rpow_le_one (hv0 k) (hv1 k) hα0
  · intro σ C₀ _hσ hC₀ hev R T _hR _hT
    let α : ℕ → ℝ := fun k => ((R * T : ℕ) : ℝ) / ((4 * k * k : ℕ) : ℝ)
    let hi : ℕ → ℝ := fun k => C₀ ^ (α k) * Real.exp (-σ * (R : ℝ) * (T : ℝ))
    have hle : ∀ᶠ k : ℕ in atTop, (v k) ^ (α k) ≤ hi k := by
      filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
      have hα0 : 0 ≤ α k := by dsimp only [α]; positivity
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow := Real.rpow_le_rpow (hv0 k) hk hα0
      rw [Real.mul_rpow hC₀.le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
      have hcancel : (-σ * ((4 * k * k : ℕ) : ℝ)) * α k = -σ * (R : ℝ) * (T : ℝ) := by
        dsimp only [α]
        push_cast
        field_simp [hk0]
      rwa [hcancel] at hpow
    have hhi_lim : Tendsto hi atTop (𝓝 (Real.exp (-σ * (R : ℝ) * (T : ℝ)))) := by
      have h := (tendsto_rpow_area_exponent_one hC₀ R T).mul_const
        (Real.exp (-σ * (R : ℝ) * (T : ℝ)))
      rw [one_mul] at h
      exact h
    refine ⟨hle, ?_⟩
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ => (v k) ^ (α k)) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun k => Real.rpow_nonneg (hv0 k) (α k)
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop hi := hhi_lim.isBoundedUnder_le
    calc
      Filter.limsup (fun k : ℕ => (v k) ^ (α k)) atTop ≤ Filter.limsup hi atTop :=
        Filter.limsup_le_limsup hle hcob hbdd
      _ = Real.exp (-σ * (R : ℝ) * (T : ℝ)) := hhi_lim.limsup_eq

def a_mag (n : ℕ) : ℝ := r_model ^ n
def b_mag (_ : ℕ) : ℝ := 0
def c_mag_wt (_ : ℕ) : ℝ := 0
def m_mag (_ : ℕ) : ℝ := 1

lemma cubeVortexRatio_mag_eq (n : ℕ) :
    cubeVortexRatio (a_mag n) 0 0 = r_model ^ n / (1 + 2 * r_model ^ n) := by
  unfold cubeVortexRatio cubeUntwisted cubeSingleTwist a_mag
  have hden1 : (1 : ℝ) + 2 * r_model ^ n ≠ 0 := by linarith [r_model_pow_pos n]
  have hden2 : (1 + 3 * r_model ^ n + 3 * 0 + 0) + (1 + r_model ^ n - 0 - 0) ≠ 0 := by
    linarith [r_model_pow_pos n]
  rw [div_eq_div_iff hden2 hden1]
  ring

lemma cubeVortexRatio_mag_ge_half {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2) * r_model ^ n ≤ cubeVortexRatio (a_mag n) 0 0 := by
  rw [cubeVortexRatio_mag_eq]
  have hpos := r_model_pow_pos n
  have hr_le : r_model ^ n ≤ 1 / 2 := by
    have hr0 : 0 ≤ r_model := by unfold r_model; norm_num
    have hr1 : r_model ≤ 1 := by unfold r_model; norm_num
    calc
      r_model ^ n ≤ r_model ^ 1 := pow_le_pow_of_le_one hr0 hr1 hn
      _ ≤ 1 / 2 := by unfold r_model; norm_num
  have hden : 0 < 1 + 2 * r_model ^ n := by linarith
  rw [le_div_iff₀ hden]
  nlinarith

theorem magnetic_linear_decay_countermodel :
    FluxPair.Law N_model R_model c_model ∧
      FluxPair.cost N_model R_model 3 ≤ 1 / 1000 ∧
      (∀ n : ℕ, 3 ≤ n →
        a_mag n ≤ 1 / 2 ∧
        0 ≤ a_mag n ∧ 0 ≤ m_mag n ∧
        1 - a_mag n - b_mag n + c_mag_wt n ≤ 1 + a_mag n - b_mag n - c_mag_wt n ∧
        1 - 3 * a_mag n + 3 * b_mag n - c_mag_wt n ≤ 1 - a_mag n - b_mag n + c_mag_wt n ∧
        1 + a_mag n - b_mag n - c_mag_wt n ≤ 8 * m_mag n ∧
        6 * a_mag n * m_mag n ≤ R_model n n n n / N_model n n n n ^ 2 ∧
        0 < cubeSingleTwist (a_mag n) 0 0 ∧
        cubeVortexRatio (a_mag n) 0 0 = r_model ^ n / (1 + 2 * r_model ^ n) ∧
        (1 / 2) * r_model ^ n ≤ cubeVortexRatio (a_mag n) 0 0) ∧
      Tendsto (fun n : ℕ =>
        cubeSingleTwist (a_mag n) 0 0 / cubeUntwisted (a_mag n) 0 0) atTop (𝓝 1) ∧
      (∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
        Tendsto (fun m : ℕ =>
          (cubeVortexRatio (a_mag (2 * m)) 0 0) ^
            (((R * T : ℕ) : ℝ) / ((4 * m * m : ℕ) : ℝ))) atTop (𝓝 1)) ∧
      (¬ ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
        ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
          ∀ᶠ m : ℕ in atTop,
            (cubeVortexRatio (a_mag (2 * m)) 0 0) ^
              (((R * T : ℕ) : ℝ) / ((4 * m * m : ℕ) : ℝ)) ≤
                C * Real.exp (-σ * (R : ℝ) * (T : ℝ))) := by
  have hcollapse : ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
      Tendsto (fun m : ℕ =>
        (cubeVortexRatio (a_mag (2 * m)) 0 0) ^
          (((R * T : ℕ) : ℝ) / ((4 * m * m : ℕ) : ℝ))) atTop (𝓝 1) := by
    intro R T hR hT
    refine (vortex_area_vs_linear_threshold
      (v := fun k : ℕ => cubeVortexRatio (a_mag (2 * k)) 0 0) ?_ ?_).1 ?_ R T hR hT
    · intro k
      rw [cubeVortexRatio_mag_eq]
      have hpos := r_model_pow_pos (2 * k)
      positivity
    · intro k
      rw [cubeVortexRatio_mag_eq]
      have hpos := r_model_pow_pos (2 * k)
      rw [div_le_one (by linarith)]
      linarith
    · refine ⟨Real.log 200, 1 / 2, Real.log_pos (by norm_num), by norm_num, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hexp : Real.exp (-(Real.log 200) * (2 * (k : ℝ))) = r_model ^ (2 * k) := by
        have hr_eq : r_model = Real.exp (-(Real.log 200)) := by
          unfold r_model
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 200), one_div]
        rw [hr_eq, ← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hexp]
      exact cubeVortexRatio_mag_ge_half (by omega)
  refine ⟨model_fluxPair_law, model_cost_le, ?_, ?_, hcollapse, ?_⟩
  · intro n hn
    have hpos := r_model_pow_pos n
    have hle := r_model_pow_le_cube hn
    have hR := mul_r_model_pow_le_R_model hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cubeVortexRatio_mag_eq n,
      cubeVortexRatio_mag_ge_half (by omega)⟩
    · unfold a_mag; linarith
    · unfold a_mag; exact hpos.le
    · unfold m_mag; norm_num
    · unfold a_mag b_mag c_mag_wt; linarith
    · unfold a_mag b_mag c_mag_wt; linarith
    · unfold a_mag b_mag c_mag_wt m_mag; linarith
    · have h6 : 6 * a_mag n * m_mag n ≤ 27 * r_model ^ n := by
        unfold a_mag m_mag; linarith
      exact h6.trans hR
    · unfold cubeSingleTwist a_mag; linarith
  · have heq : (fun n : ℕ =>
        cubeSingleTwist (a_mag n) 0 0 / cubeUntwisted (a_mag n) 0 0) =
        fun n : ℕ => (1 + r_model ^ n) / (1 + 3 * r_model ^ n) := by
      funext n
      unfold cubeSingleTwist cubeUntwisted a_mag
      ring
    rw [heq]
    have hnum : Tendsto (fun n : ℕ => 1 + r_model ^ n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_r_model_pow
    have hden : Tendsto (fun n : ℕ => 1 + 3 * r_model ^ n) atTop (𝓝 (1 + 3 * 0)) :=
      tendsto_const_nhds.add (tendsto_r_model_pow.const_mul 3)
    have hdiv := hnum.div hden (by norm_num)
    rw [show (1 + 0 : ℝ) / (1 + 3 * 0) = 1 by norm_num] at hdiv
    exact hdiv.congr fun _ => Pi.div_apply _ _ _
  · rintro ⟨σ, C, hσ, _hC, hbound⟩
    have hge : ∀ R : ℕ, 1 ≤ R → (1 : ℝ) ≤ C * Real.exp (-σ * (R : ℝ) * (1 : ℕ)) := by
      intro R hR
      exact le_of_tendsto (hcollapse R 1 hR le_rfl) (hbound R 1 hR le_rfl)
    have hzero : Tendsto (fun R : ℕ => C * Real.exp (-σ * (R : ℝ) * (1 : ℕ))) atTop (𝓝 0) := by
      have harg : Tendsto (fun R : ℕ => -σ * (R : ℝ) * (1 : ℕ)) atTop atBot := by
        have h1 : Tendsto (fun R : ℕ => σ * (R : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hσ tendsto_natCast_atTop_atTop
        exact (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun R => by
          simp only [Function.comp_apply]; push_cast; ring
      have hexp := (Real.tendsto_exp_atBot.comp harg).const_mul C
      rw [mul_zero] at hexp
      exact hexp
    have h10 : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto hzero (by filter_upwards [eventually_ge_atTop 1] with R hR; exact hge R hR)
    linarith

end YMMassGap.Strings
end
