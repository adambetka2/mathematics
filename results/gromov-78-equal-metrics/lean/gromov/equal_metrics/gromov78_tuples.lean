module

public import gromov.equal_metrics.gromov78
public import gromov.localized

@[expose] public section

/-!
# Gromov 78 for Arbitrary `m`-Tuples (`m : ℕ`)

Generalizes Gromov 78 from pairs `(f₁, f₂)` to arbitrary finite `m`-tuples `(f₀, …, f_{m-1})`:

1. **`gromov78_dim1_tuples_non_immersion`** (`(n, q) = (1, 1)` without immersion, on BOTH compact
   `S¹` and every compact `K ⊂ ℝ`): via `2^m` disjointly supported smooth normalized step functions
   and the exact hypercube convex-combination identity
   `Δ_b = ∑_{σ ∈ {±1}^m} σ_b · M · ∏_a (M + σ_a Δ_a) / (2 M)`.
2. **`gromov78_tuples_torus`** and **`gromov78_tuples_above_sn`** (`n > 0`, `q > s_n`, arbitrary
   `m`-tuples on BOTH the compact torus `T^n = (ℝ/ℤ)^n` AND every compact `K ⊂ ℝ^n`):
   - Every individual `f a` (`a : Fin m`) is a **smooth immersion** (`Immersion n (f a)`, strictly
     stronger than joint immersion `Immersion n (pairMap f₁ f₂)`).
   - All `m` maps induce the **exact same Euclidean pullback metric** (`∀ a b, EqualMetric (f a) (f b)`).
   - Proved via a `2^n`-color periodic tensor-product partition of unity and a finite `2^n`-round
     backward induction invoking `Gromov.Nash.localized` on the rescaled maps
     `U_{a, N}(y) = ψ(y) + N • f_{a, sm}((2 N²)⁻¹ • y)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Metric MeasureTheory Gromov.Targets Gromov.Nash
  Gromov.Lifting Gromov.Universal Gromov.Lorentz Gromov.Jets

namespace Gromov.EqualMetrics

/-! ### 1. Arbitrary `m`-Tuples at `(n, q) = (1, 1)` on `S¹` and `ℝ` -/

section Dim1Tuples

/-- Sign `Bool → ℝ` mapping `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

/-- Hypercube convex-combination weights `w σ = M * ∏ a, (M + boolSign (σ a) * Δ a) / (2 * M)`. -/
def cubeWeight {m : ℕ} (M : ℝ) (Δ : Fin m → ℝ) (σ : Fin m → Bool) : ℝ :=
  M * ∏ a : Fin m, (M + boolSign (σ a) * Δ a) / (2 * M)

lemma cubeWeight_nonneg {m : ℕ} {M : ℝ} (hM : 0 < M) {Δ : Fin m → ℝ}
    (hΔ : ∀ a, |Δ a| ≤ M) (σ : Fin m → Bool) : 0 ≤ cubeWeight M Δ σ := by
  unfold cubeWeight
  refine mul_nonneg hM.le (Finset.prod_nonneg fun a _ => ?_)
  refine div_nonneg ?_ (by linarith)
  have habs := abs_le.mp (hΔ a)
  cases σ a <;> simp only [boolSign, ↓reduceIte, Bool.false_eq_true] <;> linarith

lemma sum_cubeWeight {m : ℕ} {M : ℝ} (hM : 0 < M) (Δ : Fin m → ℝ) :
    ∑ σ : Fin m → Bool, cubeWeight M Δ σ = M := by
  unfold cubeWeight
  rw [← Finset.mul_sum]
  have hprod : (∑ σ : Fin m → Bool, ∏ a : Fin m, (M + boolSign (σ a) * Δ a) / (2 * M)) =
      ∏ a : Fin m, ∑ b : Bool, (M + boolSign b * Δ a) / (2 * M) :=
    (Fintype.prod_sum fun a b => (M + boolSign b * Δ a) / (2 * M)).symm
  rw [hprod]
  have hone : ∀ a : Fin m, (M + boolSign true * Δ a) / (2 * M) + (M + boolSign false * Δ a) / (2 * M) = 1 := fun a => by
    simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
    field_simp [hM.ne']
    ring
  simp [hone]

lemma sum_boolSign_mul_cubeWeight {m : ℕ} {M : ℝ} (hM : 0 < M) (Δ : Fin m → ℝ) (b₀ : Fin m) :
    ∑ σ : Fin m → Bool, boolSign (σ b₀) * cubeWeight M Δ σ = Δ b₀ := by
  have hterm (σ : Fin m → Bool) :
      boolSign (σ b₀) * cubeWeight M Δ σ =
      M * ∏ a : Fin m, (if a = b₀ then boolSign (σ a) else 1) *
        ((M + boolSign (σ a) * Δ a) / (2 * M)) := by
    unfold cubeWeight
    rw [Finset.prod_mul_distrib]
    have hsel : (∏ a : Fin m, if a = b₀ then boolSign (σ a) else (1 : ℝ)) = boolSign (σ b₀) := by
      simp
    rw [hsel]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hprod : (∑ σ : Fin m → Bool, ∏ a : Fin m,
        (if a = b₀ then boolSign (σ a) else 1) * ((M + boolSign (σ a) * Δ a) / (2 * M))) =
      ∏ a : Fin m, ∑ s : Bool,
        (if a = b₀ then boolSign s else 1) * ((M + boolSign s * Δ a) / (2 * M)) :=
    (Fintype.prod_sum fun a s =>
      (if a = b₀ then boolSign s else 1) * ((M + boolSign s * Δ a) / (2 * M))).symm
  rw [hprod, Finset.prod_eq_single b₀]
  · simp only [↓reduceIte, Fintype.sum_bool, boolSign, Bool.false_eq_true]
    field_simp [hM.ne']
    ring
  · intro a _ hab
    simp only [hab, ↓reduceIte, one_mul, Fintype.sum_bool, boolSign, Bool.false_eq_true]
    field_simp [hM.ne']
    ring
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `K` pairwise disjointly supported smooth normalized step functions on `[0, 1]`. -/
lemma exists_disjoint_steps (K : ℕ) :
    ∃ B : Fin K → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (B i)) ∧
      (∀ i j t, i ≠ j → deriv (B i) t * deriv (B j) t = 0) ∧
      (∀ i, ∀ t ≤ (1 : ℝ) / 8, B i t = 0) ∧
      (∀ i, ∀ t ≥ (7 : ℝ) / 8, B i t = 1) ∧
      (∀ i t, 0 ≤ B i t ∧ B i t ≤ 1) := by
  by_cases hK : K = 0
  · subst hK
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  let c : Fin K → ℝ := fun i => 1 / 8 + (3 / 4) * ((i.val : ℝ) + 1 / 2) / (K : ℝ)
  let rIn : ℝ := 1 / (8 * (K : ℝ))
  let rOut : ℝ := 1 / (4 * (K : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let β : Fin K → ContDiffBump (0 : ℝ) := fun _ => ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let bump : Fin K → ℝ → ℝ := fun i u => β i (u - c i)
  have hbump_cd (i : Fin K) : ContDiff ℝ ∞ (bump i) :=
    (β i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hbump_nn (i : Fin K) (u : ℝ) : 0 ≤ bump i u := (β i).nonneg
  have hc_lo (i : Fin K) : 1 / 8 + rOut ≤ c i := by
    dsimp only [c, rOut]
    have h1 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have h2 : (1 : ℝ) / (4 * (K : ℝ)) ≤ (3 / 4) * ((i.val : ℝ) + 1 / 2) / (K : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hK_pos]
      nlinarith
    linarith
  have hc_hi (i : Fin K) : c i + rOut ≤ 7 / 8 := by
    dsimp only [c, rOut]
    have h1 : (i.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast i.isLt
    have h2 : (3 / 4) * ((i.val : ℝ) + 1 / 2) / (K : ℝ) + 1 / (4 * (K : ℝ)) ≤ 3 / 4 := by
      have h3 : ((3 / 4) * ((i.val : ℝ) + 1 / 2) + 1 / 4) / (K : ℝ) ≤ 3 / 4 := by
        rw [div_le_iff₀ hK_pos]; linarith
      calc (3 / 4) * ((i.val : ℝ) + 1 / 2) / (K : ℝ) + 1 / (4 * (K : ℝ))
          = ((3 / 4) * ((i.val : ℝ) + 1 / 2) + 1 / 4) / (K : ℝ) := by field_simp [hK_pos.ne']
        _ ≤ 3 / 4 := h3
    linarith
  have hbump_zero (i : Fin K) {u : ℝ} (hu : rOut ≤ |u - c i|) : bump i u = 0 := by
    apply (β i).zero_of_le_dist
    simpa [β, Real.dist_eq] using hu
  have hI_pos (i : Fin K) : 0 < ∫ u in (0 : ℝ)..1, bump i u := by
    have hci (a d : ℝ) : IntervalIntegrable (bump i) volume a d :=
      (hbump_cd i).continuous.intervalIntegrable a d
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (c i - rIn)) (hci (c i - rIn) (c i + rIn))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (c i + rIn)) (hci (c i + rIn) 1)
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(c i - rIn), bump i u :=
      intervalIntegral.integral_nonneg (by linarith [hc_lo i]) fun _ _ => hbump_nn i _
    have hnn3 : 0 ≤ ∫ u in (c i + rIn)..1, bump i u :=
      intervalIntegral.integral_nonneg (by linarith [hc_hi i]) fun _ _ => hbump_nn i _
    have hmid : ∫ u in (c i - rIn)..(c i + rIn), bump i u = 2 * rIn := by
      have heq : EqOn (bump i) (fun _ => (1 : ℝ)) (uIcc (c i - rIn) (c i + rIn)) := by
        intro u hu
        rw [uIcc_of_le (by linarith)] at hu
        apply (β i).one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    linarith
  let I : Fin K → ℝ := fun i => ∫ u in (0 : ℝ)..1, bump i u
  let b : Fin K → ℝ → ℝ := fun i u => bump i u / I i
  have hb_cd (i : Fin K) : ContDiff ℝ ∞ (b i) := (hbump_cd i).div_const (I i)
  have hb_nn (i : Fin K) (u : ℝ) : 0 ≤ b i u := div_nonneg (hbump_nn i u) (hI_pos i).le
  have hb_supp (i : Fin K) (u : ℝ) (hu : u ≤ 1 / 8 ∨ 7 / 8 ≤ u) : b i u = 0 := by
    have hz : bump i u = 0 := by
      apply hbump_zero i
      rcases hu with hlo | hhi
      · rw [abs_of_nonpos (by linarith [hc_lo i])]; linarith [hc_lo i]
      · rw [abs_of_nonneg (by linarith [hc_hi i])]; linarith [hc_hi i]
    simp [b, hz]
  have hb_int1 (i : Fin K) : (∫ u in (0 : ℝ)..1, b i u) = 1 := by
    simp only [b, intervalIntegral.integral_div]
    exact div_self (hI_pos i).ne'
  let B : Fin K → ℝ → ℝ := fun i t => ∫ u in (0 : ℝ)..t, b i u
  have hB_lo (i : Fin K) (t : ℝ) (ht : t ≤ 1 / 8) : B i t = 0 := by
    have hzero : EqOn (b i) (fun _ => 0) (uIcc 0 t) := fun u hu => by
      apply hb_supp i u; left
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hu; linarith [hu.2]
      · rw [uIcc_of_ge ht0] at hu; linarith [hu.2]
    change ∫ u in (0 : ℝ)..t, b i u = 0
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hB_hi (i : Fin K) (t : ℝ) (ht : 7 / 8 ≤ t) : B i t = 1 := by
    have hzero : EqOn (b i) (fun _ => 0) (uIcc t 1) := fun u hu => by
      apply hb_supp i u; right
      rcases le_total t 1 with ht1 | h1t
      · rw [uIcc_of_le ht1] at hu; linarith [hu.1]
      · rw [uIcc_of_ge h1t] at hu; linarith [hu.1]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hb_cd i).continuous.intervalIntegrable (μ := volume) 0 t)
      ((hb_cd i).continuous.intervalIntegrable (μ := volume) t 1)
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, add_zero] at hadd
    exact hadd.trans (hb_int1 i)
  refine ⟨B, fun i => (contDiff_intervalIntegral (hb_cd i)).1, ?_, hB_lo, hB_hi, fun i t => ?_⟩
  · intro i j t hij
    rw [(contDiff_intervalIntegral (hb_cd i)).2 t, (contDiff_intervalIntegral (hb_cd j)).2 t]
    have hsep : 2 * rOut ≤ |c i - c j| := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hdiff : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hcij : c i - c j = (3 / 4) * ((i.val : ℝ) - (j.val : ℝ)) / (K : ℝ) := by
        dsimp only [c]; ring
      rw [hcij, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_of_pos hK_pos]
      dsimp only [rOut]
      rw [show 2 * (1 / (4 * (K : ℝ))) = (1 / 2) / (K : ℝ) by field_simp [hK_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
    by_cases hi : rOut ≤ |t - c i|
    · simp [b, hbump_zero i hi]
    · push Not at hi
      have hj : rOut ≤ |t - c j| := by
        have htri : |c i - c j| ≤ |t - c i| + |t - c j| := by
          have : c i - c j = (t - c j) - (t - c i) := by ring
          rw [this]
          linarith [abs_sub (t - c j) (t - c i)]
        linarith
      simp [b, hbump_zero j hj]
  · by_cases h1 : t ≤ 1 / 8
    · rw [hB_lo i t h1]; exact ⟨le_rfl, zero_le_one⟩
    · by_cases h2 : 7 / 8 ≤ t
      · rw [hB_hi i t h2]; exact ⟨zero_le_one, le_rfl⟩
      · push Not at h1 h2
        have hnn_B : 0 ≤ B i t := intervalIntegral.integral_nonneg (by linarith) fun _ _ => hb_nn i _
        have hrem : 0 ≤ ∫ u in t..1, b i u := intervalIntegral.integral_nonneg (by linarith) fun _ _ => hb_nn i _
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hb_cd i).continuous.intervalIntegrable (μ := volume) 0 t)
          ((hb_cd i).continuous.intervalIntegrable (μ := volume) t 1)
        exact ⟨hnn_B, by linarith [hb_int1 i]⟩

/-- Arbitrary `m`-tuple equal-metric `C^0`-density at `(n, q) = (1, 1)` on the circle `S¹`
(`1`-periodic smooth maps with `(f_a')² = (f_b')²` everywhere). -/
theorem gromov78_dim1_tuples_circle (m : ℕ) (f₀ : Fin m → ℝ → ℝ) (ε : ℝ)
    (hcont : ∀ a, Continuous (f₀ a)) (hper : ∀ a, Function.Periodic (f₀ a) 1) (hε : 0 < ε) :
    ∃ f : Fin m → ℝ → ℝ,
      (∀ a, ContDiff ℝ ∞ (f a)) ∧
      (∀ a, Function.Periodic (f a) 1) ∧
      (∀ a b t, (deriv (f a) t) ^ 2 = (deriv (f b) t) ^ 2) ∧
      (∀ a t, |f a t - f₀ a t| < ε) := by
  let e : (Fin m → Bool) ≃ Fin (Fintype.card (Fin m → Bool)) := Fintype.equivFin (Fin m → Bool)
  obtain ⟨B₀, hB₀_cd, hB₀_disj, hB₀_lo, hB₀_hi, hB₀_bnd⟩ :=
    exists_disjoint_steps (Fintype.card (Fin m → Bool))
  let B : (Fin m → Bool) → ℝ → ℝ := fun σ => B₀ (e σ)
  have hB_cd (σ : Fin m → Bool) : ContDiff ℝ ∞ (B σ) := hB₀_cd (e σ)
  have hB_disj (σ τ : Fin m → Bool) (t : ℝ) (h : σ ≠ τ) : deriv (B σ) t * deriv (B τ) t = 0 :=
    hB₀_disj (e σ) (e τ) t (fun heq => h (e.injective heq))
  have hB_lo (σ : Fin m → Bool) (t : ℝ) (ht : t ≤ 1 / 8) : B σ t = 0 := hB₀_lo (e σ) t ht
  have hB_hi (σ : Fin m → Bool) (t : ℝ) (ht : 7 / 8 ≤ t) : B σ t = 1 := hB₀_hi (e σ) t ht
  have hB_bnd (σ : Fin m → Bool) (t : ℝ) : 0 ≤ B σ t ∧ B σ t ≤ 1 := hB₀_bnd (e σ) t
  -- Uniform continuity of all `f₀ a` on `[0, 2]`: pick a common `δ > 0` for `ε / 4`!
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ a : Fin m, ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, |x - y| < δ → |f₀ a x - f₀ a y| < ε / 4 := by
    have h1 (a : Fin m) : ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, |x - y| < δ → |f₀ a x - f₀ a y| < ε / 4 := by
      have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous (hcont a).continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hbd⟩ := huc (ε / 4) (by linarith)
      exact ⟨δ, hδ, fun x hx y hy hd => by simpa [Real.dist_eq] using hbd x hx y hy (by simpa [Real.dist_eq] using hd)⟩
    choose δa hδa_pos hδa using h1
    let δ : ℝ := (Finset.univ : Finset (Fin m)).toList.foldr (fun a acc => min (δa a) acc) 1
    have hδ_pos : 0 < δ := by
      have : ∀ l : List (Fin m), 0 < l.foldr (fun a acc => min (δa a) acc) 1 := fun l => by
        induction l with
        | nil => exact one_pos
        | cons a as ih => exact lt_min (hδa_pos a) ih
      exact this _
    have hδ_le1 : δ ≤ 1 := by
      have : ∀ l : List (Fin m), l.foldr (fun a acc => min (δa a) acc) 1 ≤ 1 := fun l => by
        induction l with
        | nil => exact le_rfl
        | cons a as ih => exact (min_le_right _ _).trans ih
      exact this _
    have hδ_lea : ∀ a : Fin m, δ ≤ δa a := fun a => by
      have : ∀ l : List (Fin m), a ∈ l → l.foldr (fun b acc => min (δa b) acc) 1 ≤ δa a := fun l hl => by
        induction l with
        | nil => cases hl
        | cons b bs ih =>
          rcases List.mem_cons.mp hl with rfl | hm
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hm)
      exact this _ (Finset.mem_toList.mpr (Finset.mem_univ a))
    exact ⟨δ, hδ_pos, hδ_le1, fun a x hx y hy hd => hδa a x hx y hy (lt_of_lt_of_le hd (hδ_lea a))⟩
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_bd⟩ := hδ_ex
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max 1 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hN_pos
  have hh_lt_δ : h < δ := by
    have hgt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right _ _))
    rw [show h = 1 / (N : ℝ) from rfl, div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hh_le1 : h ≤ 1 := hh_lt_δ.le.trans hδ_le1
  have hosc (a : Fin m) (s t : ℝ) (hlo : 0 ≤ t - s) (hhi : t - s ≤ h) : |f₀ a t - f₀ a s| < ε / 4 := by
    let k : ℤ := ⌊s⌋
    let s' : ℝ := s - (k : ℝ)
    let t' : ℝ := t - (k : ℝ)
    have hs'_mem : s' ∈ Icc (0 : ℝ) 2 := ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
    have ht'_mem : t' ∈ Icc (0 : ℝ) 2 := ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
    have hdiff : |t' - s'| < δ := by
      have : t' - s' = t - s := by dsimp [s', t']; ring
      rw [this, abs_of_nonneg hlo]
      exact lt_of_le_of_lt hhi hh_lt_δ
    have hfs : f₀ a s' = f₀ a s := by
      have h1 := (hper a).int_mul (-k) s
      have heq : s + (-k : ℤ) * 1 = s' := by dsimp [s']; push_cast; ring
      rwa [heq] at h1
    have hft : f₀ a t' = f₀ a t := by
      have h1 := (hper a).int_mul (-k) t
      have heq : t + (-k : ℤ) * 1 = t' := by dsimp [t']; push_cast; ring
      rwa [heq] at h1
    rw [← hft, ← hfs]
    exact hδ_bd a t' ht'_mem s' hs'_mem hdiff
  let M : ℝ := ε / 4
  have hM_pos : 0 < M := by positivity
  let Δ : ℤ → Fin m → ℝ := fun k a => f₀ a (((k + 1 : ℤ) : ℝ) * h) - f₀ a ((k : ℝ) * h)
  have hΔ_bd (k : ℤ) (a : Fin m) : |Δ k a| < M := by
    have h1 := hosc a ((k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h) (by push_cast; linarith) (by push_cast; linarith)
    simpa [Δ, M] using h1
  let g : Fin m → ℤ → ℝ → ℝ := fun a k t =>
    f₀ a ((k : ℝ) * h) +
      ∑ σ : Fin m → Bool, boolSign (σ a) * cubeWeight M (Δ k) σ * B σ ((t - (k : ℝ) * h) / h)
  let f : Fin m → ℝ → ℝ := fun a t => g a ⌊t / h⌋ t
  -- Local representation at every `t : ℝ` (same for ALL `a : Fin m` simultaneously!):
  have hloc_rep : ∀ t : ℝ,
      (∀ a, f a =ᶠ[𝓝 t] fun _ => f₀ a ((⌊t / h⌋ : ℝ) * h)) ∨
      (∃ k : ℤ, ∀ a, f a =ᶠ[𝓝 t] g a k) := by
    intro t
    let k : ℤ := ⌊t / h⌋
    have hlo : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
    have hhi : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
    by_cases hgrid : t = (k : ℝ) * h
    · left
      intro a
      have hopen : IsOpen (Ioo ((k : ℝ) * h - h / 8) ((k : ℝ) * h + h / 8)) := isOpen_Ioo
      have htmem : t ∈ Ioo ((k : ℝ) * h - h / 8) ((k : ℝ) * h + h / 8) := by
        rw [hgrid]; exact ⟨by linarith, by linarith⟩
      filter_upwards [hopen.mem_nhds htmem] with s hs
      by_cases hge : (k : ℝ) * h ≤ s
      · have hfl : ⌊s / h⌋ = k := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hh_pos).mpr hge, (div_lt_iff₀ hh_pos).mpr (by linarith [hs.2])⟩
        have hu : (s - (k : ℝ) * h) / h ≤ 1 / 8 := (div_le_iff₀ hh_pos).mpr (by linarith [hs.2])
        simp only [f, g, hfl]
        have hz : ∀ σ : Fin m → Bool, B σ ((s - (k : ℝ) * h) / h) = 0 := fun σ => hB_lo σ _ hu
        simp [hz, k]
      · push Not at hge
        have hfl : ⌊s / h⌋ = k - 1 := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hh_pos).mpr (by push_cast; linarith [hs.1]),
           (div_lt_iff₀ hh_pos).mpr (by push_cast; linarith)⟩
        have hu : (7 : ℝ) / 8 ≤ (s - ((k - 1 : ℤ) : ℝ) * h) / h :=
          (le_div_iff₀ hh_pos).mpr (by push_cast; linarith [hs.1])
        have h1 : ∀ σ : Fin m → Bool, B σ ((s - ((k - 1 : ℤ) : ℝ) * h) / h) = 1 := fun σ => hB_hi σ _ hu
        simp only [f, g, hfl, h1, mul_one]
        rw [sum_boolSign_mul_cubeWeight hM_pos (Δ (k - 1)) a]
        dsimp only [Δ]
        have hkp : ((k - 1 + 1 : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
        rw [hkp]; ring
    · right
      have hgt : (k : ℝ) * h < t := lt_of_le_of_ne hlo (Ne.symm hgrid)
      have hopen : IsOpen (Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h)) := isOpen_Ioo
      have hfl_on : ∀ s ∈ Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h), ⌊s / h⌋ = k := fun s hs =>
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh_pos).mpr hs.1.le, (div_lt_iff₀ hh_pos).mpr hs.2⟩
      refine ⟨k, fun a => ?_⟩
      filter_upwards [hopen.mem_nhds ⟨hgt, hhi⟩] with s hs
      simp [f, hfl_on s hs]
  have hg_cd (a : Fin m) (k : ℤ) : ContDiff ℝ ∞ (g a k) := by
    have haff : ContDiff ℝ ∞ (fun t : ℝ => (t - (k : ℝ) * h) / h) :=
      (contDiff_id.sub contDiff_const).div_const h
    exact contDiff_const.add (ContDiff.sum fun σ _ => contDiff_const.mul ((hB_cd σ).comp haff))
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases hloc_rep t with hconst | ⟨k, hgk⟩
    · exact contDiffAt_const.congr_of_eventuallyEq (hconst a)
    · exact (hg_cd a k).contDiffAt.congr_of_eventuallyEq (hgk a)
  · intro a t
    have hdiv : (t + 1) / h = t / h + (N : ℤ) := by
      simp only [h, Int.cast_natCast]; field_simp [hN_pos.ne']
    have hfl : ⌊(t + 1) / h⌋ = ⌊t / h⌋ + (N : ℤ) := by rw [hdiv, Int.floor_add_intCast]
    have hshift (k : ℤ) : ((k + (N : ℤ) : ℤ) : ℝ) * h = (k : ℝ) * h + 1 := by
      simp only [h, Int.cast_add, Int.cast_natCast]; field_simp [hN_pos.ne']
    have hΔ_per : Δ (⌊t / h⌋ + (N : ℤ)) = Δ ⌊t / h⌋ := by
      funext b
      simp only [Δ]
      have h1 : (⌊t / h⌋ + (N : ℤ) + 1 : ℤ) = (⌊t / h⌋ + 1) + (N : ℤ) := by ring
      rw [h1, hshift, hshift, hper b, hper b]
    have harg : (t + 1 - ((⌊t / h⌋ + (N : ℤ) : ℤ) : ℝ) * h) / h = (t - (⌊t / h⌋ : ℝ) * h) / h := by
      rw [hshift]; ring
    simp only [f, g, hfl, hΔ_per, harg]
    rw [hshift, hper a]
  · intro a b t
    rcases hloc_rep t with hconst | ⟨k, hgk⟩
    · rw [(hconst a).deriv_eq, (hconst b).deriv_eq, deriv_const, deriv_const]
    · rw [(hgk a).deriv_eq, (hgk b).deriv_eq]
      let u : ℝ := (t - (k : ℝ) * h) / h
      have haff_d : HasDerivAt (fun s : ℝ => (s - (k : ℝ) * h) / h) (1 / h) t :=
        ((hasDerivAt_id t).sub_const _).div_const h
      have hdg (c : Fin m) : deriv (g c k) t =
          ∑ σ : Fin m → Bool, boolSign (σ c) * cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h)) := by
        have hhd : HasDerivAt (g c k)
            (0 + ∑ σ : Fin m → Bool, boolSign (σ c) * cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h))) t := by
          refine (hasDerivAt_const t _).add (HasDerivAt.fun_sum fun σ _ => ?_)
          exact (((hB_cd σ).differentiable (by simp) u).hasDerivAt.comp t haff_d).const_mul _
        simpa using hhd.deriv
      have hsq (c : Fin m) : (deriv (g c k) t) ^ 2 =
          ∑ σ : Fin m → Bool, (cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h))) ^ 2 := by
        rw [hdg c, sq, Finset.sum_mul_sum]
        have hinner (σ : Fin m → Bool) :
            (∑ τ : Fin m → Bool,
              (boolSign (σ c) * cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h))) *
              (boolSign (τ c) * cubeWeight M (Δ k) τ * (deriv (B τ) u * (1 / h)))) =
            (cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h))) ^ 2 := by
          rw [Finset.sum_eq_single σ]
          · have h1 := boolSign_sq (σ c)
            calc (boolSign (σ c) * cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h))) *
                  (boolSign (σ c) * cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h)))
                = (boolSign (σ c)) ^ 2 * (cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h))) ^ 2 := by ring
              _ = _ := by rw [h1, one_mul]
          · intro τ _ hne
            have h0 := hB_disj σ τ u hne.symm
            calc (boolSign (σ c) * cubeWeight M (Δ k) σ * (deriv (B σ) u * (1 / h))) *
                  (boolSign (τ c) * cubeWeight M (Δ k) τ * (deriv (B τ) u * (1 / h)))
                = boolSign (σ c) * boolSign (τ c) * cubeWeight M (Δ k) σ * cubeWeight M (Δ k) τ *
                  (1 / h) ^ 2 * (deriv (B σ) u * deriv (B τ) u) := by ring
              _ = 0 := by rw [h0, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        exact Finset.sum_congr rfl fun σ _ => hinner σ
      rw [hsq a, hsq b]
  · intro a t
    let k : ℤ := ⌊t / h⌋
    let u : ℝ := (t - (k : ℝ) * h) / h
    have hlo : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
    have hhi : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
    have hcur : |f₀ a t - f₀ a ((k : ℝ) * h)| < ε / 4 := hosc a ((k : ℝ) * h) t (by linarith) (by linarith)
    have hsum_le : |∑ σ : Fin m → Bool, boolSign (σ a) * cubeWeight M (Δ k) σ * B σ u| ≤ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ σ : Fin m → Bool, |boolSign (σ a) * cubeWeight M (Δ k) σ * B σ u|
          ≤ ∑ σ : Fin m → Bool, cubeWeight M (Δ k) σ := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hw : 0 ≤ cubeWeight M (Δ k) σ := cubeWeight_nonneg hM_pos (fun b => (hΔ_bd k b).le) σ
            have hbs : |boolSign (σ a)| = 1 := by cases σ a <;> norm_num [boolSign]
            have hbu := hB_bnd σ u
            rw [abs_mul, abs_mul, hbs, one_mul, abs_of_nonneg hw, abs_of_nonneg hbu.1]
            exact mul_le_of_le_one_right hw hbu.2
        _ = M := sum_cubeWeight hM_pos (Δ k)
    have hdiff : f a t - f₀ a t =
        (∑ σ : Fin m → Bool, boolSign (σ a) * cubeWeight M (Δ k) σ * B σ u) -
        (f₀ a t - f₀ a ((k : ℝ) * h)) := by
      simp only [f, g, k, u]; ring
    rw [hdiff]
    have htri := abs_sub (∑ σ : Fin m → Bool, boolSign (σ a) * cubeWeight M (Δ k) σ * B σ u)
      (f₀ a t - f₀ a ((k : ℝ) * h))
    dsimp only [M] at hsum_le
    linarith [hsum_le, hcur]

/-- Arbitrary `m`-tuple equal-metric `C^0`-density at `(n, q) = (1, 1)` on BOTH every compact
`K ⊂ ℝ` and the circle `S¹`. -/
theorem gromov78_dim1_tuples_non_immersion (m : ℕ) :
    (∀ (f₀ : Fin m → R 1 → R 1) (K : Set (R 1)) (ε : ℝ),
      (∀ a, Continuous (f₀ a)) → IsCompact K → 0 < ε →
      ∃ f : Fin m → R 1 → R 1,
        (∀ a, SmoothMap 1 (f a)) ∧
        (∀ a b, EqualMetric (n := 1) (f a) (f b)) ∧
        (∀ a, ∀ x ∈ K, ‖f a x - f₀ a x‖ < ε)) ∧
    (∀ (f₀ : Fin m → ℝ → ℝ) (ε : ℝ),
      (∀ a, Continuous (f₀ a)) → (∀ a, Function.Periodic (f₀ a) 1) → 0 < ε →
      ∃ f : Fin m → ℝ → ℝ,
        (∀ a, ContDiff ℝ ∞ (f a)) ∧
        (∀ a, Function.Periodic (f a) 1) ∧
        (∀ a b t, (deriv (f a) t) ^ 2 = (deriv (f b) t) ^ 2) ∧
        (∀ a t, |f a t - f₀ a t| < ε)) := by
  refine ⟨?_, gromov78_dim1_tuples_circle m⟩
  intro f₀ K ε hcont hK hε
  obtain ⟨Rad, hR⟩ := hK.isBounded.subset_closedBall (0 : R 1)
  let M : ℝ := max 1 Rad
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : ∀ x ∈ K, |x 0| ≤ M := fun x hx => by
    have h1 := mem_closedBall_zero_iff.mp (hR hx)
    have h2 : |x 0| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 0
    exact h2.trans (h1.trans (le_max_right _ _))
  let χ : ContDiffBump (0 : ℝ) := ⟨M, 3 * M / 2, hM_pos, by linarith⟩
  let wrap : ℝ → ℝ := fun s => (s - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M
  let hper_fn : Fin m → ℝ → ℝ := fun a s => χ (wrap s) * f₀ a (fun _ => wrap s) 0
  have hcont_per (a : Fin m) : Continuous (hper_fn a) ∧ Function.Periodic (hper_fn a) 1 := by
    have hper : Function.Periodic (hper_fn a) 1 := fun s => by
      have hw : wrap (s + 1) = wrap s := by
        simp only [wrap, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
      simp [hper_fn, hw]
    refine ⟨continuous_iff_continuousAt.mpr fun s => ?_, hper⟩
    by_cases hs : s = (⌊s⌋ : ℝ)
    · have hev : hper_fn a =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : s ∈ Ioo (s - 1 / 8) (s + 1 / 8))] with u hu
        have hχ0 : χ (wrap u) = 0 := by
          apply χ.zero_of_le_dist
          rw [Real.dist_eq, sub_zero]
          dsimp only [χ]
          by_cases hge : s ≤ u
          · have hfl : ⌊u⌋ = ⌊s⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hu.2]⟩
            have hw : wrap u < -(3 * M / 2) := by simp only [wrap, hfl]; nlinarith [hu.2]
            rw [abs_of_nonpos (by linarith)]; linarith
          · push Not at hge
            have hfl : ⌊u⌋ = ⌊s⌋ - 1 := Int.floor_eq_iff.mpr
              ⟨by push_cast; linarith [hu.1], by push_cast; linarith⟩
            have hw : 3 * M / 2 < wrap u := by simp only [wrap, hfl]; push_cast; nlinarith [hu.1]
            rw [abs_of_nonneg (by linarith)]; linarith
        simp [hper_fn, hχ0]
      exact continuousAt_const.congr hev.symm
    · have hgt : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) (Ne.symm hs)
      have hlt : s < (⌊s⌋ : ℝ) + 1 := Int.lt_floor_add_one s
      let g_loc : ℝ → ℝ := fun u =>
        χ ((u - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M) * f₀ a (fun _ => (u - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M) 0
      have hw_c : Continuous (fun u : ℝ => (u - (⌊s⌋ : ℝ)) * (4 * M) - 2 * M) :=
        ((continuous_id.sub continuous_const).mul continuous_const).sub continuous_const
      have hg_cont : Continuous g_loc :=
        (χ.continuous.comp hw_c).mul ((continuous_apply 0).comp ((hcont a).comp (continuous_pi fun _ => hw_c)))
      have hev : hper_fn a =ᶠ[𝓝 s] g_loc := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩] with u hu
        have hfl : ⌊u⌋ = ⌊s⌋ := Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩
        simp only [hper_fn, wrap, g_loc, hfl]
      exact hg_cont.continuousAt.congr hev.symm
  obtain ⟨F, hF_cd, _, hF_eq, hF_close⟩ :=
    gromov78_dim1_tuples_circle m hper_fn ε (fun a => (hcont_per a).1) (fun a => (hcont_per a).2) hε
  let f : Fin m → R 1 → R 1 := fun a x _ => F a ((x 0 + 2 * M) / (4 * M))
  have haff_cd : ContDiff ℝ ∞ (fun x : R 1 => (x 0 + 2 * M) / (4 * M)) :=
    ((coordProj (0 : Fin 1)).contDiff.add contDiff_const).div_const (4 * M)
  have hf_cd (a : Fin m) : ContDiff ℝ ∞ (f a) := contDiff_pi.mpr fun _ => (hF_cd a).comp haff_cd
  refine ⟨f, fun a => smoothMap_rn_iff.mpr (hf_cd a), ?_, ?_⟩
  · intro a b c x _
    rw [chart_rn_eq_refl c]
    change phi (f a) x = phi (f b) x
    funext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    have hfd_val (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) :
        fderiv ℝ (fun y : R 1 => (fun _ : Fin 1 => G ((y 0 + 2 * M) / (4 * M)))) x (basisVector 0) 0 =
          deriv G ((x 0 + 2 * M) / (4 * M)) * (1 / (4 * M)) := by
      let L : R 1 →L[ℝ] ℝ := (1 / (4 * M)) • coordProj (0 : Fin 1)
      have haff_fd : HasFDerivAt (fun y : R 1 => (y 0 + 2 * M) / (4 * M)) L x := by
        have h1 := ((coordProj (0 : Fin 1)).hasFDerivAt (x := x)).add_const (2 * M)
        have h2 := h1.const_mul (1 / (4 * M))
        have hfn : (fun y : R 1 => (1 / (4 * M)) * ((coordProj (0 : Fin 1)) y + 2 * M)) =
            fun y => (y 0 + 2 * M) / (4 * M) := funext fun y => by simp [coordProj]; ring
        rwa [hfn] at h2
      have hG_fd := ((hG.differentiable (by simp) ((x 0 + 2 * M) / (4 * M))).hasDerivAt).hasFDerivAt
      have hpi_fd : HasFDerivAt (fun y : R 1 => (fun _ : Fin 1 => G ((y 0 + 2 * M) / (4 * M))))
          (ContinuousLinearMap.pi fun _ : Fin 1 =>
            (ContinuousLinearMap.toSpanSingleton ℝ (deriv G ((x 0 + 2 * M) / (4 * M)))).comp L) x :=
        hasFDerivAt_pi.mpr fun _ => hG_fd.comp x haff_fd
      rw [hpi_fd.fderiv]; simp [L, coordProj, basisVector]; ring
    change (∑ r : Fin 1, fderiv ℝ (f a) x (basisVector 0) r * fderiv ℝ (f a) x (basisVector 0) r) =
      (∑ r : Fin 1, fderiv ℝ (f b) x (basisVector 0) r * fderiv ℝ (f b) x (basisVector 0) r)
    simp only [Fin.sum_univ_one]
    rw [hfd_val (F a) (hF_cd a), hfd_val (F b) (hF_cd b)]
    have hsq := hF_eq a b ((x 0 + 2 * M) / (4 * M))
    calc (deriv (F a) ((x 0 + 2 * M) / (4 * M)) * (1 / (4 * M))) *
          (deriv (F a) ((x 0 + 2 * M) / (4 * M)) * (1 / (4 * M)))
        = (deriv (F a) ((x 0 + 2 * M) / (4 * M))) ^ 2 * (1 / (4 * M)) ^ 2 := by ring
      _ = (deriv (F b) ((x 0 + 2 * M) / (4 * M))) ^ 2 * (1 / (4 * M)) ^ 2 := by rw [hsq]
      _ = _ := by ring
  · intro a x hx
    have hxM : |x 0| ≤ M := hKM x hx
    let s : ℝ := (x 0 + 2 * M) / (4 * M)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [(abs_le.mp hxM).1]) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith [(abs_le.mp hxM).2])
    have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hs0, by simpa using hs1⟩
    have hws : wrap s = x 0 := by
      simp only [wrap, hfl, Int.cast_zero, sub_zero, s]
      field_simp [hM_pos.ne']; ring
    have hχ1 : χ (wrap s) = 1 := by
      rw [hws]
      exact χ.one_of_mem_closedBall (by simpa [χ, Metric.mem_closedBall, Real.dist_eq] using hxM)
    have hx_eq : (fun _ : Fin 1 => wrap s) = x := funext fun i => by rw [Fin.eq_zero i, hws]
    have hhs : hper_fn a s = f₀ a x 0 := by simp [hper_fn, hχ1, hx_eq]
    have hcl := hF_close a s
    rw [hhs] at hcl
    have hnorm1 (v : R 1) : ‖v‖ = |v 0| :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg (v 0))).mpr fun i => by rw [Fin.eq_zero i]; rfl)
        (by simpa using norm_le_pi_norm v 0)
    rw [hnorm1]; simpa [f, s] using hcl

end Dim1Tuples

/-! ### 2. Periodic `2^n`-Color Partition of Unity and `Gromov.Nash.localized` Multi-Round Solver -/

section PeriodicColorRounds

/-- Periodicity with integer period `P : ℕ` along every coordinate axis. -/
def IsPeriodicN {n : ℕ} {α : Type*} (P : ℕ) (f : R n → α) : Prop :=
  ∀ x (i : Fin n), f (x + (P : ℝ) • basisVector i) = f x

lemma IsPeriodicN.add_int_mul {n : ℕ} {α : Type*} {P : ℕ} {f : R n → α}
    (hf : IsPeriodicN P f) (x : R n) (m : Fin n → ℤ) :
    f (x + fun i => ((m i * (P : ℤ) : ℤ) : ℝ)) = f x := by
  have h1 : ∀ (i : Fin n) (k : ℤ) (y : R n),
      f (y + ((k * (P : ℤ) : ℤ) : ℝ) • basisVector i) = f y := by
    intro i k
    induction k using Int.induction_on with
    | zero => intro y; simp
    | succ r ih =>
      intro y
      have heq : y + ((((r : ℤ) + 1) * (P : ℤ) : ℤ) : ℝ) • basisVector i =
          (y + (((r : ℤ) * (P : ℤ) : ℤ) : ℝ) • basisVector i) + (P : ℝ) • basisVector i := by
        push_cast; rw [add_mul, one_mul, add_smul, add_assoc]
      rw [heq, hf, ih]
    | pred r ih =>
      intro y
      have hstep := (hf (y + (((-(r : ℤ) - 1) * (P : ℤ) : ℤ) : ℝ) • basisVector i) i).symm
      rw [hstep]
      have heq : (y + (((-(r : ℤ) - 1) * (P : ℤ) : ℤ) : ℝ) • basisVector i) + (P : ℝ) • basisVector i =
          y + (((-(r : ℤ)) * (P : ℤ) : ℤ) : ℝ) • basisVector i := by
        push_cast; rw [sub_mul, one_mul, sub_smul, add_assoc, sub_add_cancel]
      rw [heq]; exact ih y
  have hsum : (fun i : Fin n => ((m i * (P : ℤ) : ℤ) : ℝ)) =
      ∑ i : Fin n, ((m i * (P : ℤ) : ℤ) : ℝ) • basisVector i := by
    funext j; simp [basisVector, Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  have hgen : ∀ (s : Finset (Fin n)) (y : R n),
      f (y + ∑ i ∈ s, ((m i * (P : ℤ) : ℤ) : ℝ) • basisVector i) = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | insert a s ha ih =>
      intro y
      rw [Finset.sum_insert ha, ← add_assoc, ih, h1 a (m a)]
  exact hgen Finset.univ x

/-- Compact inner cube `K₀ = [-3/4, 3/4]^n`. -/
def cellK (n : ℕ) : Set (R n) := Set.pi Set.univ fun _ : Fin n => Icc (-(3 / 4) : ℝ) (3 / 4)

/-- Compact outer cube `L₀ = [-7/8, 7/8]^n`. -/
def cellL (n : ℕ) : Set (R n) := Set.pi Set.univ fun _ : Fin n => Icc (-(7 / 8) : ℝ) (7 / 8)

lemma isCompact_cellK (n : ℕ) : IsCompact (cellK n) := isCompact_univ_pi fun _ => isCompact_Icc
lemma isCompact_cellL (n : ℕ) : IsCompact (cellL n) := isCompact_univ_pi fun _ => isCompact_Icc

lemma cellK_subset_interior_cellL (n : ℕ) : cellK n ⊆ interior (cellL n) := by
  let U : Set (R n) := Set.pi Set.univ fun _ : Fin n => Ioo (-(7 / 8) : ℝ) (7 / 8)
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hU_sub : U ⊆ cellL n := fun x hx i hi => ⟨(hx i hi).1.le, (hx i hi).2.le⟩
  intro x hx
  exact interior_maximal hU_sub hU_open (fun i hi => ⟨by linarith [(hx i hi).1], by linarith [(hx i hi).2]⟩)

/-- 1D smooth `2`-periodic bump `φ(s) = β(s - 2 ⌊(s+1)/2⌋)` supported inside `(-3/4, 3/4) + 2ℤ`. -/
def bump2Per : ℝ → ℝ :=
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  fun s => β (s - 2 * (⌊(s + 1) / 2⌋ : ℝ))

lemma bump2Per_periodic (s : ℝ) : bump2Per (s + 2) = bump2Per s := by
  dsimp only [bump2Per]
  have hfl : ⌊(s + 2 + 1) / 2⌋ = ⌊(s + 1) / 2⌋ + 1 := by
    have : (s + 2 + 1) / 2 = (s + 1) / 2 + 1 := by ring
    rw [this, Int.floor_add_one]
  rw [hfl]; push_cast; congr 1; ring

lemma bump2Per_nonneg (s : ℝ) : 0 ≤ bump2Per s := by
  dsimp only [bump2Per]; exact ContDiffBump.nonneg _

lemma bump2Per_zero_of_abs_ge {s : ℝ} (h : 3 / 4 ≤ |s - 2 * (⌊(s + 1) / 2⌋ : ℝ)|) :
    bump2Per s = 0 := by
  dsimp only [bump2Per]
  apply ContDiffBump.zero_of_le_dist
  simpa [Real.dist_eq] using h

lemma bump2Per_pos_of_abs_lt {s : ℝ} (h : |s - 2 * (⌊(s + 1) / 2⌋ : ℝ)| < 3 / 4) :
    0 < bump2Per s := by
  dsimp only [bump2Per]
  apply ContDiffBump.pos_of_mem_ball
  simpa [Metric.mem_ball, Real.dist_eq] using h

lemma bump2Per_contDiff : ContDiff ℝ ∞ bump2Per := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  rw [contDiff_iff_contDiffAt]
  intro s
  let k : ℤ := ⌊(s + 1) / 2⌋
  have hlo : 2 * (k : ℝ) - 1 ≤ s := by linarith [Int.floor_le ((s + 1) / 2)]
  have hhi : s < 2 * (k : ℝ) + 1 := by linarith [Int.lt_floor_add_one ((s + 1) / 2)]
  by_cases hbd : s = 2 * (k : ℝ) - 1
  · -- Near odd integer `s = 2k - 1`, `bump2Per = 0` identically on `(s - 1/8, s + 1/8)`.
    have hev : bump2Per =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : s ∈ Ioo (s - 1 / 8) (s + 1 / 8))] with u hu
      apply bump2Per_zero_of_abs_ge
      by_cases hge : s ≤ u
      · have hfl : ⌊(u + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hbd], by linarith [hu.2, hbd]⟩
        rw [hfl, abs_of_nonpos (by linarith [hu.2, hbd])]; linarith [hu.2, hbd]
      · push Not at hge
        have hfl : ⌊(u + 1) / 2⌋ = k - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hu.1, hbd], by push_cast; linarith [hbd]⟩
        rw [hfl, Int.cast_sub, Int.cast_one, abs_of_nonneg (by linarith [hu.1, hbd])]
        linarith [hu.1, hbd]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hgt : 2 * (k : ℝ) - 1 < s := lt_of_le_of_ne hlo (Ne.symm hbd)
    have hev : bump2Per =ᶠ[𝓝 s] fun u => β (u - 2 * (k : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hhi⟩] with u hu
      have hfl : ⌊(u + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [bump2Per, β, hfl]
    exact (β.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev

lemma bump2Per_denom_pos (s : ℝ) : 0 < bump2Per s + bump2Per (s - 1) := by
  let k : ℤ := ⌊(s + 1) / 2⌋
  have hlo : 2 * (k : ℝ) - 1 ≤ s := by linarith [Int.floor_le ((s + 1) / 2)]
  have hhi : s < 2 * (k : ℝ) + 1 := by linarith [Int.lt_floor_add_one ((s + 1) / 2)]
  by_cases hmid : |s - 2 * (k : ℝ)| < 3 / 4
  · linarith [bump2Per_pos_of_abs_lt hmid, bump2Per_nonneg (s - 1)]
  · push Not at hmid
    have h2 : |s - 1 - 2 * (⌊(s - 1 + 1) / 2⌋ : ℝ)| < 3 / 4 := by
      rcases le_or_gt (2 * (k : ℝ)) s with hge | hlt
      · rw [abs_of_nonneg (by linarith)] at hmid
        have hfl : ⌊(s - 1 + 1) / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        rw [hfl, abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)] at hmid
        have hfl : ⌊(s - 1 + 1) / 2⌋ = k - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [hfl, Int.cast_sub, Int.cast_one, abs_of_nonneg (by linarith)]; linarith
    linarith [bump2Per_nonneg s, bump2Per_pos_of_abs_lt h2]

/-- 1D smooth `2`-periodic 2-color partition of unity `θ false s + θ true s = 1`. -/
def thetaColor (b : Bool) (s : ℝ) : ℝ :=
  if b then bump2Per (s - 1) / (bump2Per s + bump2Per (s - 1))
  else bump2Per s / (bump2Per s + bump2Per (s - 1))

lemma thetaColor_contDiff (b : Bool) : ContDiff ℝ ∞ (thetaColor b) := by
  have hden : ContDiff ℝ ∞ (fun s => bump2Per s + bump2Per (s - 1)) :=
    bump2Per_contDiff.add (bump2Per_contDiff.comp (contDiff_id.sub contDiff_const))
  cases b
  · exact bump2Per_contDiff.div hden fun s => (bump2Per_denom_pos s).ne'
  · exact (bump2Per_contDiff.comp (contDiff_id.sub contDiff_const)).div hden fun s => (bump2Per_denom_pos s).ne'

lemma thetaColor_add (s : ℝ) : thetaColor false s + thetaColor true s = 1 := by
  simp only [thetaColor, Bool.false_eq_true, ↓reduceIte]
  rw [← add_div, div_self (bump2Per_denom_pos s).ne']

lemma thetaColor_true_eq (s : ℝ) : thetaColor true s = thetaColor false (s - 1) := by
  simp only [thetaColor, ↓reduceIte, Bool.false_eq_true]
  have hp : bump2Per (s - 1 - 1) = bump2Per s := by
    have := bump2Per_periodic (s - 2)
    have h1 : s - 2 + 2 = s := by ring
    have h2 : s - 1 - 1 = s - 2 := by ring
    rw [h1, ← h2] at this
    exact this.symm
  rw [hp, add_comm]

lemma thetaColor_periodic (b : Bool) (s : ℝ) : thetaColor b (s + 2) = thetaColor b s := by
  have hp2 : bump2Per (s + 2 - 1) = bump2Per (s - 1) := by
    have : s + 2 - 1 = (s - 1) + 2 := by ring
    rw [this, bump2Per_periodic]
  cases b <;> simp [thetaColor, bump2Per_periodic, hp2]

lemma thetaColor_false_zero {s : ℝ} (h : 3 / 4 ≤ |s - 2 * (⌊(s + 1) / 2⌋ : ℝ)|) :
    thetaColor false s = 0 := by
  simp [thetaColor, bump2Per_zero_of_abs_ge h]

/-- Color shift vector `shiftColor c ∈ {0, 1}^n ⊂ ℤ^n`. -/
def shiftColor {n : ℕ} (c : Fin n → Bool) : R n := fun i => if c i then 1 else 0

/-- `2^n`-color periodic partition of unity `ρ c y = ∏ i, thetaColor (c i) (y i)`. -/
def rhoColor {n : ℕ} (c : Fin n → Bool) (y : R n) : ℝ :=
  ∏ i : Fin n, thetaColor (c i) (y i)

lemma rhoColor_sum {n : ℕ} (y : R n) : ∑ c : Fin n → Bool, rhoColor c y = 1 := by
  unfold rhoColor
  rw [(Fintype.prod_sum fun i b => thetaColor b (y i)).symm]
  have h1 (i : Fin n) : thetaColor true (y i) + thetaColor false (y i) = 1 := by
    rw [add_comm]; exact thetaColor_add (y i)
  simp [h1]

lemma rhoColor_eq_shift {n : ℕ} (c : Fin n → Bool) (y : R n) :
    rhoColor c (y + shiftColor c) = rhoColor (fun _ => false) y := by
  unfold rhoColor
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hci : c i
  · simp [shiftColor, hci]
  · simp [shiftColor, hci, thetaColor_true_eq]

lemma rhoColor_periodic2 {n : ℕ} (c : Fin n → Bool) (y : R n) (m : Fin n → ℤ) :
    rhoColor c (y + fun i => (2 * (m i : ℝ))) = rhoColor c y := by
  unfold rhoColor
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : ∀ (k : ℤ) (s : ℝ), thetaColor (c i) (s + 2 * (k : ℝ)) = thetaColor (c i) s := fun k => by
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ r ih =>
      intro s
      have heq : s + 2 * (((r : ℤ) + 1 : ℤ) : ℝ) = (s + 2 * ((r : ℤ) : ℝ)) + 2 := by push_cast; ring
      rw [heq, thetaColor_periodic]; exact ih s
    | pred r ih =>
      intro s
      have hstep := (thetaColor_periodic (c i) (s + 2 * ((-(r : ℤ) - 1 : ℤ) : ℝ))).symm
      rw [hstep]
      have heq : s + 2 * ((-(r : ℤ) - 1 : ℤ) : ℝ) + 2 = s + 2 * ((-(r : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [heq]; exact ih s
  exact h1 (m i) (y i)

/-- Single-cell cutoff `ρ₀ : R n → ℝ` agreeing with `rhoColor (fun _ => false)` on `(-1, 1)^n`
and vanishing outside `cellK n = [-3/4, 3/4]^n`. -/
def rhoCell (n : ℕ) (y : R n) : ℝ :=
  if ∀ i : Fin n, y i ∈ Ioo (-1 : ℝ) 1 then rhoColor (fun _ => false) y else 0

lemma rhoCell_off (n : ℕ) : Off (cellK n) (rhoCell n) := by
  intro y hy
  unfold rhoCell
  split_ifs with hoo
  · unfold cellK at hy
    rw [Set.mem_pi] at hy
    push Not at hy
    obtain ⟨i, _, hi⟩ := hy
    have hfl : ⌊(y i + 1) / 2⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by linarith [(hoo i).1], by linarith [(hoo i).2]⟩
    have habs : 3 / 4 ≤ |y i - 2 * (⌊(y i + 1) / 2⌋ : ℝ)| := by
      rw [hfl, Int.cast_zero, mul_zero, sub_zero]
      rw [Set.mem_Icc] at hi; push Not at hi
      by_cases hlt : y i < -(3 / 4)
      · rw [abs_of_nonpos (by linarith)]; linarith
      · push Not at hlt
        have hgt := hi hlt
        rw [abs_of_nonneg (by linarith)]; linarith
    unfold rhoColor
    exact Finset.prod_eq_zero (Finset.mem_univ i) (thetaColor_false_zero habs)
  · rfl

lemma rhoCell_contDiff (n : ℕ) : ContDiff ℝ ∞ (rhoCell n) := by
  have hρ_cd : ContDiff ℝ ∞ (rhoColor (n := n) (fun _ => false)) := by
    unfold rhoColor
    have hprod : ∀ (s : Finset (Fin n)), ContDiff ℝ ∞ (fun y : R n => ∏ i ∈ s, thetaColor false (y i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert a s ha ih =>
        have heq : (fun y : R n => ∏ i ∈ insert a s, thetaColor false (y i)) =
            fun y => thetaColor false (y a) * ∏ i ∈ s, thetaColor false (y i) := by
          funext y; exact Finset.prod_insert ha
        rw [heq]
        exact ((thetaColor_contDiff false).comp (contDiff_apply ℝ _ a)).mul ih
    exact hprod Finset.univ
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hoo : ∀ i : Fin n, y i ∈ Ioo (-1 : ℝ) 1
  · have hev : rhoCell n =ᶠ[𝓝 y] rhoColor (fun _ => false) := by
      have hopen : IsOpen (Set.pi Set.univ fun _ : Fin n => Ioo (-1 : ℝ) 1) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      filter_upwards [hopen.mem_nhds (fun i _ => hoo i)] with w hw
      simp [rhoCell, fun i => hw i trivial]
    exact hρ_cd.contDiffAt.congr_of_eventuallyEq hev
  · have hnotK : y ∉ cellK n := by
      intro hK
      apply hoo
      intro i
      have hi := hK i trivial
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hopen : IsOpen (cellK n)ᶜ := (isCompact_cellK n).isClosed.isOpen_compl
    have hev : rhoCell n =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hnotK] with w hw
      exact rhoCell_off n w hw
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Helper: `Control` bound for scalar multiplication `f • g` via `Growth.bilin` at `t = 1`. -/
lemma control_smul {n k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → ℝ} {g : R n → F} {x : R n} {B C : ℝ}
    (hf : Reg f x) (hg : Reg g x) (hB : Control k f x B) (hC : Control k g x C) :
    Control k (fun y => f y • g y) x (‖ContinuousLinearMap.lsmul ℝ ℝ (E := F)‖ * 2 ^ k * B * C) := by
  have h := (hB.growth (j := 0) le_rfl).bilin (hC.growth (j := 0) le_rfl) le_rfl hf hg
    (ContinuousLinearMap.lsmul ℝ ℝ (E := F))
  simpa using h.low

/-- Uniform `Control` amplification constant for multiplying by `rhoCell n`. -/
lemma rhoCell_mul_bound (n L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {e : R n → Mat n} {δ : ℝ},
      ContDiff ℝ ∞ e → Small L e δ →
      Small L (fun w => rhoCell n w • e w) (C * δ) := by
  have hK : IsCompact (cellK n) := isCompact_cellK n
  obtain ⟨B, hB1, hB⟩ := compact_control hK (fun y _ => (rhoCell_contDiff n).contDiffAt) L
  have hsmall_rho : Small L (rhoCell n) B := by
    intro y
    by_cases hy : y ∈ cellK n
    · exact hB y hy
    · have hopen : IsOpen (cellK n)ᶜ := hK.isClosed.isOpen_compl
      have hev : rhoCell n =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hy] with w hw
        exact rhoCell_off n w hw
      intro i hi
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero]
      simp [show 0 ≤ B by linarith]
  let C : ℝ := max 1 (‖ContinuousLinearMap.lsmul ℝ ℝ (E := Mat n)‖ * 2 ^ L * B)
  refine ⟨C, le_max_left _ _, fun {e} {δ} he hδ y => ?_⟩
  have hδ0 : 0 ≤ δ := (hδ y).nonneg
  have hctrl := control_smul (Reg.of_global (rhoCell_contDiff n)) (Reg.of_global he)
    (hsmall_rho y) (hδ y)
  exact hctrl.mono le_rfl (by
    calc ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Mat n)‖ * 2 ^ L * B * δ
        ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0)

/-- `LocalCloseToPsi ψ m η X`: on every integer-shifted cell `z + cellL n`, `X` agrees with `ψ`
up to a target constant `c : R q` within `η` in `C^m`. -/
def LocalCloseToPsi {n q : ℕ} (ψ : R n → R q) (m : ℕ) (η : ℝ) (X : R n → R q) : Prop :=
  ∀ z : Fin n → ℤ, ∃ c : R q, ∀ y ∈ cellL n,
    Control m (fun w => X (w + fun i => (z i : ℝ)) - c - ψ w) y η

lemma LocalCloseToPsi.mono {n q m₁ m₂ : ℕ} {ψ X : R n → R q} {η₁ η₂ : ℝ}
    (h : LocalCloseToPsi ψ m₂ η₁ X) (hm : m₁ ≤ m₂) (hη : η₁ ≤ η₂) :
    LocalCloseToPsi ψ m₁ η₂ X := fun z => by
  obtain ⟨c, hc⟩ := h z
  exact ⟨c, fun y hy => (hc y hy).mono hm hη⟩

lemma LocalCloseToPsi.add_small {n q m : ℕ} {ψ X u : R n → R q} {η r : ℝ}
    (hX_cd : ContDiff ℝ ∞ X) (hψ_cd : ContDiff ℝ ∞ ψ) (hu_cd : ContDiff ℝ ∞ u)
    (hX : LocalCloseToPsi ψ m η X) (hu : Small m u r) :
    LocalCloseToPsi ψ m (η + r) (X + u) := fun z => by
  obtain ⟨c, hc⟩ := hX z
  refine ⟨c, fun y hy => ?_⟩
  let shift : R n := fun i => (z i : ℝ)
  have heq : (fun w => (X + u) (w + shift) - c - ψ w) =
      (fun w => X (w + shift) - c - ψ w) + (fun w => u (w + shift)) := by
    funext w; simp [Pi.add_apply]; abel
  rw [heq]
  have h1 : ContDiffAt ℝ ∞ (fun w => X (w + shift) - c - ψ w) y :=
    ((hX_cd.comp (contDiff_id.add contDiff_const)).sub contDiff_const).sub hψ_cd |>.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w => u (w + shift)) y :=
    (hu_cd.comp (contDiff_id.add contDiff_const)).contDiffAt
  have hu_sh : Control m (fun w => u (w + shift)) y r := by
    intro i hi
    rw [iteratedFDeriv_comp_add_right i shift y]
    exact hu (y + shift) i hi
  exact (hc y hy).add hu_sh h1 h2

/-- Helper: `phi (fun w => f (w + s) - c)` equals `fun w => phi f (w + s)`. -/
lemma phi_comp_add_sub_const {n q : ℕ} {f : R n → R q} (hf : ContDiff ℝ ∞ f)
    (s : R n) (c : R q) (y : R n) :
    phi (fun w => f (w + s) - c) y = phi f (y + s) := by
  have hfd : fderiv ℝ (fun w => f (w + s) - c) y = fderiv ℝ f (y + s) := by
    have h1 : HasFDerivAt (fun w => f (w + s)) (fderiv ℝ f (y + s)) y := by
      have ha : HasFDerivAt (fun w => w + s) (ContinuousLinearMap.id ℝ (R n)) y :=
        (hasFDerivAt_id y).add_const s
      simpa using ((hf.differentiable (by simp) (y + s)).hasFDerivAt).comp y ha
    exact (h1.sub_const c).fderiv
  simp [phi, pair, hfd]

/-- Single-color periodic step via `Gromov.Nash.localized`: adds a `(2 * M)`-periodic smooth
correction `u` with `Small m u r` solving `phi (X + u) y = phi X y + rhoColor c y • e y`! -/
lemma periodic_one_color {n q k m : ℕ} (S : Machine n q k) (hm : k + 1 ≤ m)
    {ψ : R n → R q} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_dom : ∀ y, jet k ψ y ∈ S.domain)
    (c : Fin n → Bool) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : ℕ), 0 < M → ∀ (X : R n → R q) (e : R n → Mat n),
        ContDiff ℝ ∞ X → IsPeriodicN (2 * M) X →
        LocalCloseToPsi ψ (loss m) δ X →
        ContDiff ℝ ∞ e → IsPeriodicN (2 * M) e →
        (∀ y i j, e y i j = e y j i) → Small (loss m) e δ →
        ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ IsPeriodicN (2 * M) u ∧ Small m u r ∧
          ∀ y, phi (X + u) y = phi X y + rhoColor c y • e y := by
  obtain ⟨ε_loc, hε_loc, hloc⟩ :=
    Gromov.Nash.localized S hm (isCompact_cellK n) (isCompact_cellL n)
      (cellK_subset_interior_cellL n) (fun y _ => Reg.of_global hψ_cd) (fun y _ => hψ_dom y) hr
  obtain ⟨C_ρ, hC_ρ1, hC_ρ⟩ := rhoCell_mul_bound n (loss m)
  let δ : ℝ := ε_loc / C_ρ
  have hδ_pos : 0 < δ := div_pos hε_loc (by linarith)
  have hδ_le : δ ≤ ε_loc := div_le_self hε_loc.le hC_ρ1
  refine ⟨δ, hδ_pos, fun M hM X e hX_cd hX_per hX_close he_cd he_per he_sym he_small => ?_⟩
  -- For each reduced cell index `idx : Fin n → Fin M`, invoke `hloc` once!
  have hcell_solve : ∀ idx : Fin n → Fin M,
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ Off (cellL n) u ∧ Small m u r ∧
        let s : R n := (fun i => (2 * (idx i).val : ℝ)) + shiftColor c
        ∀ w, phi (fun y => X (y + s) + u y) w = phi X (w + s) + rhoCell n w • e (w + s) := by
    intro idx
    let z : Fin n → ℤ := fun i => 2 * ((idx i).val : ℤ) + if c i then 1 else 0
    let s : R n := (fun i => (2 * (idx i).val : ℝ)) + shiftColor c
    have hzs : (fun i : Fin n => (z i : ℝ)) = s := by
      funext i; dsimp only [z, s]; simp only [Pi.add_apply]; cases hci : c i <;> simp [shiftColor, hci]
    obtain ⟨C₀, hC₀⟩ := hX_close z
    let X_loc : R n → R q := fun w => X (w + s) - C₀
    let e_loc : R n → Mat n := fun w => rhoCell n w • e (w + s)
    have hX_loc_cd : ContDiff ℝ ∞ X_loc := (hX_cd.comp (contDiff_id.add contDiff_const)).sub contDiff_const
    have hX_loc_ctrl : ∀ y ∈ cellL n, Control (loss m) (X_loc - ψ) y ε_loc := fun y hy => by
      have h1 := (hC₀ y hy).mono le_rfl hδ_le
      have heq : (fun w => X (w + fun i => (z i : ℝ)) - C₀ - ψ w) = X_loc - ψ := by
        funext w; simp [X_loc, hzs]
      rwa [heq] at h1
    have he_sh_cd : ContDiff ℝ ∞ (fun w => e (w + s)) := he_cd.comp (contDiff_id.add contDiff_const)
    have he_sh_small : Small (loss m) (fun w => e (w + s)) δ := fun y i hi => by
      rw [iteratedFDeriv_comp_add_right i s y]; exact he_small (y + s) i hi
    have he_loc_cd : ContDiff ℝ ∞ e_loc := (rhoCell_contDiff n).smul he_sh_cd
    have he_loc_sym : ∀ w i j, e_loc w i j = e_loc w j i := fun w i j => by
      simp only [e_loc, Pi.smul_apply, smul_eq_mul, he_sym (w + s) i j]
    have he_loc_off : Off (cellK n) e_loc := fun w hw => by
      simp [e_loc, rhoCell_off n w hw]
    have he_loc_small : Small (loss m) e_loc ε_loc := by
      have h1 := hC_ρ he_sh_cd he_sh_small
      have hmul : C_ρ * δ = ε_loc := mul_div_cancel₀ ε_loc (by linarith)
      rwa [hmul] at h1
    obtain ⟨u, hu_cd, hu_off, hu_small, hphi⟩ :=
      hloc (fun _ _ => Reg.of_global hX_loc_cd) hX_loc_ctrl he_loc_cd he_loc_sym he_loc_off he_loc_small
    refine ⟨u, hu_cd, hu_off, hu_small, fun w => ?_⟩
    have h1 : phi (X_loc + u) w = phi X_loc w + e_loc w := congrFun hphi w
    have hlhs : phi (X_loc + u) w = phi (fun y => X (y + s) + u y) w := by
      have hfd : fderiv ℝ (X_loc + u) w = fderiv ℝ (fun y => X (y + s) + u y) w := by
        have heq : X_loc + u = (fun y => X (y + s) + u y) - (fun _ => C₀) := by
          funext y; simp [X_loc]; abel
        rw [heq]
        exact ((((hX_cd.comp (contDiff_id.add contDiff_const)).add hu_cd).differentiable (by simp) w).hasFDerivAt.sub_const C₀).fderiv
      simp [phi, pair, hfd]
    have hrhs : phi X_loc w = phi X (w + s) := phi_comp_add_sub_const hX_cd s C₀ w
    rw [hlhs, hrhs] at h1
    exact h1
  choose uCell huCell_cd huCell_off huCell_small huCell_phi using hcell_solve
  -- Tile `uCell` periodically with period `2 * M`!
  let cellIdx : R n → Fin n → ℤ := fun y i => ⌊(y i - shiftColor c i + 1) / 2⌋
  let modIdx : R n → Fin n → Fin M := fun y i =>
    ⟨((cellIdx y i) % (M : ℤ)).toNat, by
      have hM_z : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
      have hnn : 0 ≤ (cellIdx y i) % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
      have hlt : (cellIdx y i) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_z
      omega⟩
  let cellShift : R n → R n := fun y i => 2 * (cellIdx y i : ℝ) + shiftColor c i
  let u : R n → R q := fun y => uCell (modIdx y) (y - cellShift y)
  -- Local representation: at every `y`, EITHER `u = 0` on a neighborhood OR `u = fun w => uCell idx (w - s₀)` on a neighborhood!
  have hloc_u : ∀ y : R n,
      ((u =ᶠ[𝓝 y] fun _ => 0) ∧ rhoColor c y = 0) ∨
      (∃ (idx : Fin n → Fin M) (k : Fin n → ℤ),
        let s₀ : R n := (fun i => 2 * (k i : ℝ)) + shiftColor c
        (∀ i, k i % (M : ℤ) = ((idx i).val : ℤ)) ∧
        (∀ i, y i - s₀ i ∈ Ioo (-1 : ℝ) 1) ∧
        (u =ᶠ[𝓝 y] fun w => uCell idx (w - s₀))) := by
    intro y
    let k : Fin n → ℤ := cellIdx y
    let s₀ : R n := (fun i => 2 * (k i : ℝ)) + shiftColor c
    have hlo (i : Fin n) : -1 ≤ y i - s₀ i := by
      dsimp only [s₀, k, cellIdx]; simp only [Pi.add_apply]; linarith [Int.floor_le ((y i - shiftColor c i + 1) / 2)]
    have hhi (i : Fin n) : y i - s₀ i < 1 := by
      dsimp only [s₀, k, cellIdx]; simp only [Pi.add_apply]; linarith [Int.lt_floor_add_one ((y i - shiftColor c i + 1) / 2)]
    by_cases hbd : ∃ i : Fin n, y i - s₀ i = -1
    · left
      rcases hbd with ⟨i₀, hi₀⟩
      constructor
      · have hopen : IsOpen {w : R n | w i₀ ∈ Ioo (y i₀ - 1 / 16) (y i₀ + 1 / 16)} :=
          isOpen_Ioo.preimage (continuous_apply i₀)
        filter_upwards [hopen.mem_nhds (⟨by linarith, by linarith⟩ : y i₀ ∈ Ioo (y i₀ - 1 / 16) (y i₀ + 1 / 16))] with w hw
        apply huCell_off (modIdx w)
        intro hL
        have hLi := hL i₀ trivial
        have h1 : |w i₀ - cellShift w i₀| ≤ 7 / 8 := abs_le.mpr hLi
        by_cases hge : y i₀ ≤ w i₀
        · have hfl : cellIdx w i₀ = k i₀ := Int.floor_eq_iff.mpr
            ⟨by dsimp [s₀] at hi₀; linarith, by dsimp [s₀] at hi₀; linarith [hw.2]⟩
          have hval : w i₀ - cellShift w i₀ < -(7 / 8) := by
            simp only [cellShift, hfl]; dsimp [s₀] at hi₀; linarith [hw.2]
          linarith [(abs_le.mp h1).1]
        · push Not at hge
          have hfl : cellIdx w i₀ = k i₀ - 1 := Int.floor_eq_iff.mpr
            ⟨by dsimp [s₀] at hi₀; push_cast; linarith [hw.1], by dsimp [s₀] at hi₀; push_cast; linarith⟩
          have hval : 7 / 8 < w i₀ - cellShift w i₀ := by
            simp only [cellShift, hfl, Int.cast_sub, Int.cast_one]; dsimp [s₀] at hi₀; linarith [hw.1]
          linarith [(abs_le.mp h1).2]
      · -- `rhoColor c y = 0` because `y i₀ - shiftColor c i₀ = 2*(k i₀) - 1` (odd integer)!
        have hsh : rhoColor c y = rhoColor (fun _ => false) (y - shiftColor c) := by
          have := (rhoColor_eq_shift c (y - shiftColor c)).symm
          rw [sub_add_cancel] at this
          exact this.symm
        rw [hsh]
        unfold rhoColor
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) (thetaColor_false_zero ?_)
        have hfl : ⌊(y i₀ - shiftColor c i₀ + 1) / 2⌋ = k i₀ := rfl
        rw [Pi.sub_apply, hfl]
        have heq : y i₀ - shiftColor c i₀ - 2 * (k i₀ : ℝ) = -1 := by dsimp [s₀] at hi₀; linarith
        rw [heq]; norm_num
    · right
      push Not at hbd
      have hoo (i : Fin n) : y i - s₀ i ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (hlo i) (Ne.symm (hbd i)), hhi i⟩
      refine ⟨modIdx y, k, fun i => ?_, hoo, ?_⟩
      · have hM_z : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
        have hnn : 0 ≤ k i % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
        simpa [modIdx, k] using (Int.toNat_of_nonneg hnn).symm
      · let U : Set (R n) := Set.pi Set.univ fun i : Fin n => Ioo (s₀ i - 1) (s₀ i + 1)
        have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
        have hyU : y ∈ U := fun i _ => ⟨by linarith [(hoo i).1], by linarith [(hoo i).2]⟩
        filter_upwards [hU_open.mem_nhds hyU] with w hw
        have hk_eq : cellIdx w = k := funext fun i => Int.floor_eq_iff.mpr
          ⟨by have h1 := (hw i trivial).1; simp only [s₀, Pi.add_apply] at h1; linarith,
           by have h2 := (hw i trivial).2; simp only [s₀, Pi.add_apply] at h2; linarith⟩
        have hmod_eq : modIdx w = modIdx y := funext fun i => Fin.ext (by simp [modIdx, hk_eq, k])
        have hsh_eq : cellShift w = s₀ := funext fun i => by simp [cellShift, hk_eq, s₀]
        simp only [u, hmod_eq, hsh_eq]; rfl
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · -- `ContDiff ℝ ∞ u`
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases hloc_u y with ⟨hu0, _⟩ | ⟨idx, k, _, _, hu_eq⟩
    · exact contDiffAt_const.congr_of_eventuallyEq hu0
    · exact ((huCell_cd idx).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hu_eq
  · -- `IsPeriodicN (2 * M) u`
    intro y j
    have hidx : cellIdx (y + ((2 * M : ℕ) : ℝ) • basisVector j) =
        fun i => cellIdx y i + if i = j then (M : ℤ) else 0 := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [cellIdx, Pi.add_apply, Pi.smul_apply, basisVector, Pi.single_eq_same,
          smul_eq_mul, mul_one, ↓reduceIte]
        have heq : (y i + ((2 * M : ℕ) : ℝ) - shiftColor c i + 1) / 2 =
            (y i - shiftColor c i + 1) / 2 + (M : ℤ) := by push_cast; ring
        rw [heq, Int.floor_add_intCast]
      · simp [cellIdx, basisVector, hij]
    have hmod : modIdx (y + ((2 * M : ℕ) : ℝ) • basisVector j) = modIdx y := by
      funext i
      apply Fin.ext
      dsimp only [modIdx]
      rw [hidx]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    have hdiff : (y + ((2 * M : ℕ) : ℝ) • basisVector j) -
        cellShift (y + ((2 * M : ℕ) : ℝ) • basisVector j) = y - cellShift y := by
      funext i
      dsimp only [cellShift]
      rw [hidx]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, basisVector, Pi.single_eq_same,
          smul_eq_mul, mul_one, ↓reduceIte, Int.cast_add, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
        ring
      · simp [basisVector, hij]
    simp only [u, hmod, hdiff]
  · -- `Small m u r`
    intro y i hi
    rcases hloc_u y with ⟨hu0, _⟩ | ⟨idx, k, _, _, hu_eq⟩
    · rw [(hu0.iteratedFDeriv ℝ i).eq_of_nhds]
      change ‖iteratedFDeriv ℝ i (0 : R n → R q) y‖ ≤ r
      rw [iteratedFDeriv_zero]
      simp [hr.le]
    · rw [(hu_eq.iteratedFDeriv ℝ i).eq_of_nhds]
      let s₀ : R n := (fun j => 2 * (k j : ℝ)) + shiftColor c
      have hsub : (fun w => uCell idx (w - s₀)) = fun w => uCell idx (w + (-s₀)) := by
        funext w; simp [sub_eq_add_neg]
      rw [hsub, iteratedFDeriv_comp_add_right i (-s₀) y]
      exact huCell_small idx (y + (-s₀)) i hi
  · -- `phi (X + u) y = phi X y + rhoColor c y • e y`
    intro y
    rcases hloc_u y with ⟨hu0, hρ0⟩ | ⟨idx, k, hmod_k, hoo, hu_eq⟩
    · have hsum_eq : X + u =ᶠ[𝓝 y] X := hu0.mono fun w hw => by simp [hw]
      simp only [phi, pair, hsum_eq.fderiv_eq, hρ0, zero_smul, add_zero]
    · let s₀ : R n := (fun i => 2 * (k i : ℝ)) + shiftColor c
      let s_idx : R n := (fun i => (2 * (idx i).val : ℝ)) + shiftColor c
      -- `s₀ - s_idx` is a `(2 * M)`-integer multiple, so `X (w + s₀) = X (w + s_idx)` and `e (w + s₀) = e (w + s_idx)`!
      let qk : Fin n → ℤ := fun i => k i / (M : ℤ)
      have hdiff_s : s₀ = s_idx + fun i => ((qk i * ((2 * M : ℕ) : ℤ) : ℤ) : ℝ) := by
        funext i
        dsimp only [s₀, s_idx, qk]
        have hdiv := Int.mul_ediv_add_emod (k i) (M : ℤ)
        rw [hmod_k i] at hdiv
        have hdivR : (M : ℤ) * (k i / (M : ℤ)) + ((idx i).val : ℤ) = k i := by linarith
        have hcast : (k i : ℝ) = (M : ℝ) * ((k i / (M : ℤ) : ℤ) : ℝ) + ((idx i).val : ℝ) := by
          simpa using congrArg (Int.cast (R := ℝ)) hdivR.symm
        simp only [Pi.add_apply]
        push_cast
        linarith
      have hX_sh (w : R n) : X (w + s₀) = X (w + s_idx) := by
        rw [hdiff_s, ← add_assoc]
        exact hX_per.add_int_mul (w + s_idx) qk
      have he_sh (w : R n) : e (w + s₀) = e (w + s_idx) := by
        rw [hdiff_s, ← add_assoc]
        exact he_per.add_int_mul (w + s_idx) qk
      have hsum_eq : X + u =ᶠ[𝓝 y] fun w => X w + uCell idx (w - s₀) :=
        hu_eq.mono fun w hw => by simp only [Pi.add_apply, hw]; rfl
      have hfd_shift : fderiv ℝ (X + u) y = fderiv ℝ (fun z => X (z + s_idx) + uCell idx z) (y - s₀) := by
        rw [hsum_eq.fderiv_eq]
        have hcomp_eq : (fun w => X w + uCell idx (w - s₀)) =
            (fun z => X (z + s_idx) + uCell idx z) ∘ (fun w => w + (-s₀)) := by
          funext w
          simp only [Function.comp_apply, ← sub_eq_add_neg, ← hX_sh (w - s₀), sub_add_cancel]
        rw [hcomp_eq]
        have hcd_in : ContDiff ℝ ∞ (fun z => X (z + s_idx) + uCell idx z) :=
          (hX_cd.comp (contDiff_id.add contDiff_const)).add (huCell_cd idx)
        have ha : HasFDerivAt (fun w : R n => w + (-s₀)) (ContinuousLinearMap.id ℝ (R n)) y :=
          (hasFDerivAt_id y).add_const (-s₀)
        have hcomp := ((hcd_in.differentiable (by simp) (y + (-s₀))).hasFDerivAt).comp y ha
        simpa [sub_eq_add_neg] using hcomp.fderiv
      have hphi_eq : phi (X + u) y = phi (fun z => X (z + s_idx) + uCell idx z) (y - s₀) := by
        simp [phi, pair, hfd_shift]
      have hphiX_sh : phi X (y - s₀ + s_idx) = phi X y := by
        have hfdX : fderiv ℝ X (y - s₀ + s_idx) = fderiv ℝ X y := by
          have h1 : (fun w => X (w + s_idx)) = (fun w => X (w + s₀)) := funext fun w => (hX_sh w).symm
          have hfd_l : fderiv ℝ (fun w => X (w + s_idx)) (y - s₀) = fderiv ℝ X (y - s₀ + s_idx) := by
            have ha : HasFDerivAt (fun w : R n => w + s_idx) (ContinuousLinearMap.id ℝ (R n)) (y - s₀) :=
              (hasFDerivAt_id _).add_const s_idx
            have hcomp := ((hX_cd.differentiable (by simp) (y - s₀ + s_idx)).hasFDerivAt).comp (y - s₀) ha
            exact hcomp.fderiv
          have hfd_r : fderiv ℝ (fun w => X (w + s₀)) (y - s₀) = fderiv ℝ X y := by
            have ha : HasFDerivAt (fun w : R n => w + s₀) (ContinuousLinearMap.id ℝ (R n)) (y - s₀) :=
              (hasFDerivAt_id _).add_const s₀
            have hcomp := ((hX_cd.differentiable (by simp) (y - s₀ + s₀)).hasFDerivAt).comp (y - s₀) ha
            change fderiv ℝ (X ∘ fun w => w + s₀) (y - s₀) = fderiv ℝ X y
            rw [hcomp.fderiv, ContinuousLinearMap.comp_id, sub_add_cancel]
          rw [← hfd_l, h1, hfd_r]
        simp [phi, pair, hfdX]
      rw [hphi_eq, huCell_phi idx (y - s₀)]
      change phi X (y - s₀ + s_idx) + rhoCell n (y - s₀) • e (y - s₀ + s_idx) = _
      rw [hphiX_sh, ← he_sh (y - s₀), sub_add_cancel]
      have hρ_eq : rhoCell n (y - s₀) = rhoColor c y := by
        have h_in : ∀ i : Fin n, (y - s₀) i ∈ Ioo (-1 : ℝ) 1 := hoo
        have h1 : rhoCell n (y - s₀) = rhoColor (fun _ => false) (y - s₀) := by
          simp only [rhoCell, h_in, implies_true, ↓reduceIte]
        rw [h1, ← rhoColor_eq_shift c (y - s₀)]
        have h2 : (y - s₀) + shiftColor c + (fun i => 2 * (k i : ℝ)) = y := by
          funext i; simp [s₀]; ring
        have h3 := rhoColor_periodic2 c ((y - s₀) + shiftColor c) k
        rw [h2] at h3
        exact h3.symm
      rw [hρ_eq]

/-- Finite `2^n`-round backward induction over any duplicate-free list `cs` of colors:
finds a SINGLE order `L_ord` and threshold `δ > 0` independent of `M`, `X`, and `e`! -/
lemma periodic_color_rounds {n q k : ℕ} (S : Machine n q k)
    {ψ : R n → R q} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_dom : ∀ y, jet k ψ y ∈ S.domain)
    (cs : List (Fin n → Bool)) (hnd : cs.Nodup) :
    ∀ (m : ℕ), k + 1 ≤ m → ∀ (r : ℝ), 0 < r →
    ∃ (L_ord : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (M : ℕ), 0 < M → ∀ (X : R n → R q) (e : R n → Mat n),
        ContDiff ℝ ∞ X → IsPeriodicN (2 * M) X →
        LocalCloseToPsi ψ L_ord δ X →
        ContDiff ℝ ∞ e → IsPeriodicN (2 * M) e →
        (∀ y i j, e y i j = e y j i) → Small L_ord e δ →
        ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ IsPeriodicN (2 * M) u ∧ Small m u r ∧
          ∀ y, phi (X + u) y = phi X y + (∑ c ∈ cs.toFinset, rhoColor c y) • e y := by
  induction cs with
  | nil =>
    intro m _ r hr
    refine ⟨m, 1, one_pos, fun M _ X e _ _ _ _ _ _ _ => ⟨0, contDiff_const, fun _ _ => rfl, ?_, ?_⟩⟩
    · intro y i _; rw [iteratedFDeriv_zero]; simp [hr.le]
    · intro y; simp
  | cons c₀ cs ih =>
    intro m hm r hr
    obtain ⟨hc₀_not, hnd_cs⟩ := List.nodup_cons.mp hnd
    -- Last color `c₀` uses budget `r / 2` at order `m`:
    obtain ⟨δ₁, hδ₁, hstep₁⟩ := periodic_one_color S hm hψ_cd hψ_dom c₀ (half_pos hr)
    -- Earlier colors `cs` run at order `max m (loss m)` with budget `min (r / 2) (δ₁ / 2)`:
    let m' : ℕ := max m (loss m)
    have hm' : k + 1 ≤ m' := hm.trans (le_max_left _ _)
    let r' : ℝ := min (r / 2) (δ₁ / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (half_pos hδ₁)
    obtain ⟨L₀, δ₀, hδ₀, hprev⟩ := ih hnd_cs m' hm' r' hr'
    let L_ord : ℕ := max L₀ (loss m)
    let δ : ℝ := min δ₀ (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
    refine ⟨L_ord, δ, hδ_pos, fun M hM X e hX_cd hX_per hX_cl he_cd he_per he_sym he_sm => ?_⟩
    obtain ⟨u₁, hu₁_cd, hu₁_per, hu₁_sm, hu₁_phi⟩ :=
      hprev M hM X e hX_cd hX_per
        (hX_cl.mono (le_max_left _ _) (min_le_left _ _))
        he_cd he_per he_sym (he_sm.mono (le_max_left _ _) (min_le_left _ _))
    have hXu₁_cl : LocalCloseToPsi ψ (loss m) δ₁ (X + u₁) := by
      have h1 := hX_cl.mono (le_max_right _ _) (min_le_right _ _)
      have h2 := hu₁_sm.mono (le_max_right _ _) (min_le_right _ _)
      have h3 := h1.add_small hX_cd hψ_cd hu₁_cd h2
      have hsum : δ₁ / 2 + δ₁ / 2 = δ₁ := by ring
      rwa [hsum] at h3
    have hXu₁_per : IsPeriodicN (2 * M) (X + u₁) := fun y i => by
      simp only [Pi.add_apply, hX_per y i, hu₁_per y i]
    obtain ⟨u₂, hu₂_cd, hu₂_per, hu₂_sm, hu₂_phi⟩ :=
      hstep₁ M hM (X + u₁) e (hX_cd.add hu₁_cd) hXu₁_per hXu₁_cl
        he_cd he_per he_sym (he_sm.mono (le_max_right _ _) ((min_le_right _ _).trans (by linarith)))
    refine ⟨u₁ + u₂, hu₁_cd.add hu₂_cd, fun y i => by simp only [Pi.add_apply, hu₁_per y i, hu₂_per y i], ?_, ?_⟩
    · intro y
      have h1 := (hu₁_sm y).mono (le_max_left _ _) (min_le_left _ _)
      have h2 := hu₂_sm y
      have hadd := h1.add h2 hu₁_cd.contDiffAt hu₂_cd.contDiffAt
      exact hadd.mono le_rfl (by linarith)
    · intro y
      have hassoc : X + (u₁ + u₂) = (X + u₁) + u₂ := by abel
      rw [hassoc, hu₂_phi y, hu₁_phi y]
      have hfin : (c₀ :: cs).toFinset = insert c₀ cs.toFinset := List.toFinset_cons
      have hnot : c₀ ∉ cs.toFinset := by simpa [List.mem_toFinset] using hc₀_not
      rw [hfin, Finset.sum_insert hnot, add_smul, add_assoc]
      congr 1; exact add_comm _ _

/-- Full periodic nonlinear solver for `2 * M`-periodic perturbations of `ψ` on all of `ℝ^n`! -/
lemma periodic_full_solver {n q k : ℕ} (S : Machine n q k)
    {ψ : R n → R q} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_dom : ∀ y, jet k ψ y ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ (L_ord : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (M : ℕ), 0 < M → ∀ (X : R n → R q) (e : R n → Mat n),
        ContDiff ℝ ∞ X → IsPeriodicN (2 * M) X →
        LocalCloseToPsi ψ L_ord δ X →
        ContDiff ℝ ∞ e → IsPeriodicN (2 * M) e →
        (∀ y i j, e y i j = e y j i) → Small L_ord e δ →
        ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ IsPeriodicN (2 * M) u ∧ Small (k + 1) u r ∧
          ∀ y, phi (X + u) y = phi X y + e y := by
  let cs : List (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).toList
  have hnd : cs.Nodup := Finset.nodup_toList _
  obtain ⟨L_ord, δ, hδ, hsolve⟩ := periodic_color_rounds S hψ_cd hψ_dom cs hnd (k + 1) le_rfl r hr
  refine ⟨L_ord, δ, hδ, fun M hM X e hX_cd hX_per hX_cl he_cd he_per he_sym he_sm => ?_⟩
  obtain ⟨u, hu_cd, hu_per, hu_sm, hu_phi⟩ :=
    hsolve M hM X e hX_cd hX_per hX_cl he_cd he_per he_sym he_sm
  refine ⟨u, hu_cd, hu_per, hu_sm, fun y => ?_⟩
  have htoF : cs.toFinset = Finset.univ := Finset.toList_toFinset _
  rw [hu_phi y, htoF, rhoColor_sum y, one_smul]

end PeriodicColorRounds

/-! ### 3. Gromov 78 for Arbitrary `m`-Tuples of Individual Immersions (`q > s_n`) -/

section TuplesAboveSn

/-- Helper: uniform `C^L` bound on a finite tuple of smooth `ℤ^n`-periodic maps. -/
lemma periodic_tuple_control_bound {n q m : ℕ} (L : ℕ) (f : Fin m → R n → R q)
    (hcd : ∀ a, ContDiff ℝ ∞ (f a)) (hper : ∀ a, IsPeriodicZ (f a)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : Fin m, Small L (f a) B := by
  have h1 (a : Fin m) : ∃ Ba : ℝ, 1 ≤ Ba ∧ Small L (f a) Ba := by
    have h2 (i : Fin (L + 1)) : ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ x, ‖iteratedFDeriv ℝ i.val (f a) x‖ ≤ Bi :=
      (hper a).iteratedFDeriv_bounded (hcd a) i.val
    choose Bi hBi_nn hBi using h2
    let Ba : ℝ := 1 + ∑ i : Fin (L + 1), Bi i
    have hBa_ge : 1 ≤ Ba := by
      have hnn : 0 ≤ ∑ i : Fin (L + 1), Bi i := Finset.sum_nonneg fun i _ => hBi_nn i
      dsimp only [Ba]; linarith
    refine ⟨Ba, hBa_ge, fun x j hj => ?_⟩
    have hle : Bi ⟨j, Nat.lt_succ_of_le hj⟩ ≤ ∑ i : Fin (L + 1), Bi i :=
      Finset.single_le_sum (fun i _ => hBi_nn i) (Finset.mem_univ _)
    exact (hBi ⟨j, Nat.lt_succ_of_le hj⟩ x).trans (by dsimp only [Ba]; linarith)
  choose Ba hBa1 hBa using h1
  let B : ℝ := 1 + ∑ a : Fin m, Ba a
  have hB_ge : 1 ≤ B := by
    have hnn : 0 ≤ ∑ a : Fin m, Ba a := Finset.sum_nonneg fun a _ => zero_le_one.trans (hBa1 a)
    dsimp only [B]; linarith
  refine ⟨B, hB_ge, fun a => ?_⟩
  have hle : Ba a ≤ B := by
    have hs : Ba a ≤ ∑ b : Fin m, Ba b :=
      Finset.single_le_sum (fun b _ => zero_le_one.trans (hBa1 b)) (Finset.mem_univ a)
    linarith
  exact (hBa a).mono le_rfl hle

/-- **Gromov 78 for arbitrary `m`-tuples of INDIVIDUAL immersions on `T^n`** (`n > 0`, `q > s_n`):
given ANY `m` continuous `ℤ^n`-periodic maps `f₀ : Fin m → R n → R q` and `ε > 0`, there exist
`m` smooth `ℤ^n`-periodic **individual immersions** `f : Fin m → R n → R q` inducing the
EXACT SAME Euclidean pullback metric everywhere and satisfying `‖f a x - f₀ a x‖ < ε` everywhere! -/
theorem gromov78_tuples_torus {n q : ℕ} (hn : 0 < n) (hq : slots n < q) (m : ℕ)
    (f₀ : Fin m → R n → R q) (ε : ℝ)
    (hcont : ∀ a, Continuous (f₀ a)) (hper : ∀ a, IsPeriodicZ (f₀ a)) (hε : 0 < ε) :
    ∃ f : Fin m → R n → R q,
      (∀ a, SmoothMap n (f a)) ∧
      (∀ a, IsPeriodicZ (f a)) ∧
      (∀ a, Immersion n (f a)) ∧
      (∀ a b, EqualMetric (n := n) (f a) (f b)) ∧
      (∀ a x, ‖f a x - f₀ a x‖ < ε) := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let a₀ : Fin m := ⟨0, hm_pos⟩
  -- Step 1: Smooth `ℤ^n`-periodic fitting map `ψ` and its `Machine n q k := fromPlan hA`.
  obtain ⟨b, A, ψ, c₀, hb_coeff, hA, hψ_cd, hψ_per, hψ_fits, hc₀_pos, hc₀_le⟩ :=
    exists_periodic_fitting_map hn hq
  let k : ℕ := Expr.budget A b
  let S : Machine n q k := fromPlan hA
  have hψ_dom (y : R n) : jet k ψ y ∈ S.domain := hψ_fits y trivial
  -- Find an open jet margin `η_dom > 0` around `jet k ψ '' cellL n` inside `S.domain`.
  obtain ⟨P_reg, η_dom, hη_dom_pos, hη_dom⟩ :=
    compact_region S (isCompact_cellL n) (fun y _ => Reg.of_global hψ_cd) (fun y _ => hψ_dom y)
  -- Step 2: Mollify each `f₀ a` within `ε / 4`.
  have hmoll (a : Fin m) : ∃ g : R n → R q, ContDiff ℝ ∞ g ∧ IsPeriodicZ g ∧ ∀ x, ‖g x - f₀ a x‖ < ε / 4 :=
    periodic_mollify (hcont a) (hper a) (by linarith)
  choose f_sm hf_sm_cd hf_sm_per hf_sm_close using hmoll
  -- Step 3: Run `periodic_full_solver` with budget `r := min (1 / 2) (η_dom / 2)`.
  let r_sol : ℝ := min (1 / 2) (η_dom / 2)
  have hr_sol_pos : 0 < r_sol := lt_min (by norm_num) (half_pos hη_dom_pos)
  obtain ⟨L_ord, δ_raw, hδ_raw_pos, hsolver⟩ := periodic_full_solver S hψ_cd hψ_dom hr_sol_pos
  let L_use : ℕ := max L_ord (k + 1)
  let δ : ℝ := min δ_raw (η_dom / 2)
  have hδ_pos : 0 < δ := lt_min hδ_raw_pos (half_pos hη_dom_pos)
  -- Step 4: Uniform `C^{L_use + 1}` bounds on `ψ` and all `f_sm a`.
  obtain ⟨B_ψ, hB_ψ1, hB_ψ⟩ :=
    periodic_tuple_control_bound (m := 1) (L_use + 1) (fun _ => ψ) (fun _ => hψ_cd) (fun _ => hψ_per)
  have hψ_sm : Small (L_use + 1) ψ B_ψ := hB_ψ 0
  obtain ⟨B_f, hB_f1, hB_f⟩ := periodic_tuple_control_bound (L_use + 1) f_sm hf_sm_cd hf_sm_per
  -- Choose `N : ℕ` large enough that `U_{a, N} = ψ + N • f_sm a ((2 N²)⁻¹ • ·)` meets ALL thresholds!
  let C_loc : ℝ := 2 * B_f
  let C_e : ℝ := 6 * ‖gram n q‖ * 2 ^ L_use * (B_ψ + B_f) * B_f
  have hC_e_nn : 0 ≤ C_e := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (max (C_loc / δ) (C_e / δ)) (max (4 * B_ψ / ε) (4 * r_sol / ε)))
  let N : ℕ := max 1 N₀
  have hN_ge1 : 1 ≤ N := le_max_left 1 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_gt : max (max (C_loc / δ) (C_e / δ)) (max (4 * B_ψ / ε) (4 * r_sol / ε)) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right 1 N₀))
  let M : ℕ := N ^ 2
  have hM_pos : 0 < M := pow_pos (by omega) 2
  let Λ : ℝ := ((2 * M : ℕ) : ℝ)
  have hΛ_eq : Λ = 2 * (N : ℝ) ^ 2 := by dsimp [Λ, M]; push_cast; ring
  have hΛ_pos : 0 < Λ := by rw [hΛ_eq]; positivity
  have hΛ_ge1 : 1 ≤ Λ := by rw [hΛ_eq]; nlinarith
  have hN_inv_Λ : (N : ℝ) * Λ⁻¹ = (2 * (N : ℝ))⁻¹ := by
    rw [hΛ_eq]; field_simp [hN_pos.ne']
  -- Define rescaled base maps `V a y := N • f_sm a (Λ⁻¹ • y)` and `U a := ψ + V a`.
  let V : Fin m → R n → R q := fun a y => (N : ℝ) • f_sm a (Λ⁻¹ • y)
  let U : Fin m → R n → R q := fun a => ψ + V a
  have hV_cd (a : Fin m) : ContDiff ℝ ∞ (V a) :=
    ((hf_sm_cd a).comp (contDiff_id.const_smul Λ⁻¹)).const_smul (N : ℝ)
  have hU_cd (a : Fin m) : ContDiff ℝ ∞ (U a) := hψ_cd.add (hV_cd a)
  have hψ_perΛ : IsPeriodicN (2 * M) ψ := fun y i => by
    have := hψ_per.add_int_single i (2 * M : ℤ) y
    simpa using this
  have hV_perΛ (a : Fin m) : IsPeriodicN (2 * M) (V a) := fun y i => by
    dsimp only [V]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hΛ_pos.ne', one_smul, hf_sm_per a _ i]
  have hU_perΛ (a : Fin m) : IsPeriodicN (2 * M) (U a) := fun y i => by
    simp only [U, Pi.add_apply, hψ_perΛ y i, hV_perΛ a y i]
  -- Key estimate 1: for EVERY `a` and `i` with `1 ≤ i ≤ L_use + 1`, `‖iteratedFDeriv ℝ i (V a) y‖ ≤ B_f / (2 * N)`!
  have hV_deriv (a : Fin m) (y : R n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ L_use + 1) :
      ‖iteratedFDeriv ℝ i (V a) y‖ ≤ B_f / (2 * (N : ℝ)) := by
    have hsm : iteratedFDeriv ℝ i (V a) y =
        (N : ℝ) • iteratedFDeriv ℝ i (fun w : R n => f_sm a (Λ⁻¹ • w)) y :=
      iteratedFDeriv_const_smul_apply (a := (N : ℝ))
        (((hf_sm_cd a).comp (contDiff_id.const_smul Λ⁻¹)).contDiffAt.of_le (by simp))
    rw [hsm, norm_smul, Real.norm_of_nonneg hN_pos.le]
    have hcomp := norm_iteratedFDeriv_comp_smul_le (hf_sm_cd a) Λ⁻¹ i y
    rw [abs_of_nonneg (inv_nonneg.mpr hΛ_pos.le)] at hcomp
    have hpow : (Λ⁻¹) ^ i ≤ Λ⁻¹ := by
      have hle1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ_ge1
      have hnn : 0 ≤ Λ⁻¹ := inv_nonneg.mpr hΛ_pos.le
      calc (Λ⁻¹) ^ i ≤ (Λ⁻¹) ^ 1 := pow_le_pow_of_le_one hnn hle1 hi1
        _ = Λ⁻¹ := pow_one _
    have hbf : ‖iteratedFDeriv ℝ i (f_sm a) (Λ⁻¹ • y)‖ ≤ B_f := hB_f a (Λ⁻¹ • y) i hi2
    calc (N : ℝ) * ‖iteratedFDeriv ℝ i (fun w => f_sm a (Λ⁻¹ • w)) y‖
        ≤ (N : ℝ) * (B_f * Λ⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
          exact hcomp.trans (mul_le_mul hbf hpow (pow_nonneg (inv_nonneg.mpr hΛ_pos.le) i) (by linarith))
      _ = B_f * ((N : ℝ) * Λ⁻¹) := by ring
      _ = B_f / (2 * (N : ℝ)) := by rw [hN_inv_Λ, div_eq_mul_inv]
  -- Key estimate 2: `LocalCloseToPsi ψ L_use δ (U a)` for EVERY `a`!
  have hU_close (a : Fin m) : LocalCloseToPsi ψ L_use δ (U a) := by
    intro z
    let s : R n := fun i => (z i : ℝ)
    refine ⟨V a s, fun y hy i hi => ?_⟩
    have heq : (fun w => U a (w + s) - V a s - ψ w) = fun w => V a (w + s) - V a s := by
      funext w
      have hψ_sh : ψ (w + s) = ψ w := hψ_per.add_int w z
      simp only [U, Pi.add_apply, hψ_sh]; abel
    rw [heq]
    have hC_loc_lt : C_loc / (N : ℝ) < δ := by
      have hlt : C_loc / δ < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt
      rw [div_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ hδ_pos).mp hlt
      linarith
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [norm_iteratedFDeriv_zero]
      -- Mean value bound on convex `closedBall 0 1` containing `cellL n` and `0`!
      have hy_ball : y ∈ closedBall (0 : R n) 1 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have hj := hy j trivial
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have hlip : ∀ w ∈ closedBall (0 : R n) 1, ‖fderiv ℝ (fun u => V a (u + s)) w‖ ≤ B_f / (2 * (N : ℝ)) := by
        intro w _
        have hfd : fderiv ℝ (fun u => V a (u + s)) w = fderiv ℝ (V a) (w + s) := by
          have ha : HasFDerivAt (fun u : R n => u + s) (ContinuousLinearMap.id ℝ (R n)) w :=
            (hasFDerivAt_id w).add_const s
          have hcomp := (((hV_cd a).differentiable (by simp) (w + s)).hasFDerivAt).comp w ha
          change fderiv ℝ (V a ∘ fun u => u + s) w = fderiv ℝ (V a) (w + s)
          rw [hcomp.fderiv, ContinuousLinearMap.comp_id]
        rw [hfd, ← norm_iteratedFDeriv_one]
        exact hV_deriv a (w + s) 1 le_rfl (by omega)
      have hmv := (convex_closedBall (0 : R n) 1).norm_image_sub_le_of_norm_fderiv_le
        (f := fun u => V a (u + s)) (C := B_f / (2 * (N : ℝ)))
        (fun w _ => ((hV_cd a).comp (contDiff_id.add contDiff_const)).differentiable (by simp) w)
        hlip (mem_closedBall_self zero_le_one) hy_ball
      have hsub : ‖V a (y + s) - V a s‖ ≤ B_f / (2 * (N : ℝ)) * ‖y - 0‖ := by simpa using hmv
      have hy_le1 : ‖y - 0‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hy_ball
      calc ‖V a (y + s) - V a s‖
          ≤ B_f / (2 * (N : ℝ)) * 1 := hsub.trans (mul_le_mul_of_nonneg_left hy_le1 (by positivity))
        _ = B_f / (2 * (N : ℝ)) := mul_one _
        _ ≤ C_loc / (N : ℝ) := by
            dsimp [C_loc]; rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
        _ ≤ δ := hC_loc_lt.le
    · -- `1 ≤ i ≤ L_use`: constant `V a s` has zero derivative!
      have hconst : iteratedFDeriv ℝ i (fun _ : R n => V a s) y = 0 :=
        congrFun (iteratedFDeriv_const_of_ne hi_pos.ne' (V a s)) y
      have hVs_cd : ContDiff ℝ ∞ (fun w : R n => V a (w + s)) :=
        (hV_cd a).comp (contDiff_id.add contDiff_const)
      have hsub : iteratedFDeriv ℝ i (fun w => V a (w + s) - V a s) y =
          iteratedFDeriv ℝ i (fun w => V a (w + s)) y := by
        change iteratedFDeriv ℝ i ((fun w => V a (w + s)) - fun _ => V a s) y = _
        rw [iteratedFDeriv_sub_apply
          (hVs_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (contDiffAt_const.of_le (WithTop.coe_le_coe.mpr le_top)), hconst, sub_zero]
      rw [hsub, iteratedFDeriv_comp_add_right i s y]
      refine (hV_deriv a (y + s) i hi_pos (by omega)).trans ?_
      calc B_f / (2 * (N : ℝ)) ≤ C_loc / (N : ℝ) := by
            dsimp [C_loc]; rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
        _ ≤ δ := hC_loc_lt.le
  -- Key estimate 3: `Small L_use (phi (U a) - phi ψ) (C_e / (2 * N))` for EVERY `a`!
  have hphi_diff (a : Fin m) : Small L_use (phi (U a) - phi ψ) (C_e / (2 * (N : ℝ))) := by
    intro y
    let W : R n → R q := fun w => V a w - V a y
    have hW_cd : ContDiff ℝ ∞ W := (hV_cd a).sub contDiff_const
    have hW_ctrl : Control (L_use + 1) W y (B_f / (2 * (N : ℝ))) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [norm_iteratedFDeriv_zero]; simp [W]; positivity
      · have hconst : iteratedFDeriv ℝ i (fun _ : R n => V a y) y = 0 :=
          congrFun (iteratedFDeriv_const_of_ne hi_pos.ne' (V a y)) y
        have hsub : iteratedFDeriv ℝ i W y = iteratedFDeriv ℝ i (V a) y := by
          change iteratedFDeriv ℝ i (V a - fun _ => V a y) y = _
          rw [iteratedFDeriv_sub_apply
            ((hV_cd a).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
            (contDiffAt_const.of_le (WithTop.coe_le_coe.mpr le_top)), hconst, sub_zero]
        rw [hsub]; exact hV_deriv a y i hi_pos hi
    have hfd_W (w : R n) : fderiv ℝ W w = fderiv ℝ (V a) w :=
      (((hV_cd a).differentiable (by simp) w).hasFDerivAt.sub_const (V a y)).fderiv
    have hident : phi (U a) - phi ψ = pair ψ W + pair W ψ + pair W W := by
      funext w i j
      have hfd_U : fderiv ℝ (U a) w = fderiv ℝ ψ w + fderiv ℝ W w := by
        rw [hfd_W]; exact fderiv_add (hψ_cd.differentiable (by simp) w) ((hV_cd a).differentiable (by simp) w)
      have hfd_val (l : Fin n) (r : Fin q) : fderiv ℝ (U a) w (basisVector l) r =
          fderiv ℝ ψ w (basisVector l) r + fderiv ℝ W w (basisVector l) r := by
        rw [hfd_U]; rfl
      simp only [Pi.sub_apply, Pi.add_apply, phi, pair_eq, hfd_val]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hident]
    have h1 := bound_pair (Reg.of_global hψ_cd) (Reg.of_global hW_cd) (hψ_sm y) hW_ctrl
    have h2 := bound_pair (Reg.of_global hW_cd) (Reg.of_global hψ_cd) hW_ctrl (hψ_sm y)
    have h3 := bound_pair (Reg.of_global hW_cd) (Reg.of_global hW_cd) hW_ctrl hW_ctrl
    have hreg1 := reg_pair (Reg.of_global hψ_cd) (Reg.of_global hW_cd) (x := y)
    have hreg2 := reg_pair (Reg.of_global hW_cd) (Reg.of_global hψ_cd) (x := y)
    have hreg3 := reg_pair (Reg.of_global hW_cd) (Reg.of_global hW_cd) (x := y)
    have htot := (h1.add h2 hreg1.atPt hreg2.atPt).add h3 (hreg1.add hreg2).atPt hreg3.atPt
    refine htot.mono le_rfl ?_
    have hbf_le : B_f / (2 * (N : ℝ)) ≤ B_f :=
      div_le_self (by linarith) (by linarith)
    have h2N_pos : 0 < 2 * (N : ℝ) := by positivity
    have hsq : B_f / (2 * (N : ℝ)) * (B_f / (2 * (N : ℝ))) ≤ B_f * (B_f / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hbf_le (by positivity)
    have hC0 : 0 ≤ ‖gram n q‖ * 2 ^ L_use := by positivity
    calc ‖gram n q‖ * 2 ^ L_use * B_ψ * (B_f / (2 * (N : ℝ))) +
          ‖gram n q‖ * 2 ^ L_use * (B_f / (2 * (N : ℝ))) * B_ψ +
          ‖gram n q‖ * 2 ^ L_use * (B_f / (2 * (N : ℝ))) * (B_f / (2 * (N : ℝ)))
        = ‖gram n q‖ * 2 ^ L_use * (2 * B_ψ * (B_f / (2 * (N : ℝ))) +
            (B_f / (2 * (N : ℝ))) * (B_f / (2 * (N : ℝ)))) := by ring
      _ ≤ ‖gram n q‖ * 2 ^ L_use * (2 * B_ψ * (B_f / (2 * (N : ℝ))) +
            B_f * (B_f / (2 * (N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0; linarith
      _ ≤ ‖gram n q‖ * 2 ^ L_use * (6 * (B_ψ + B_f) * (B_f / (2 * (N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          have hx_nn : 0 ≤ B_f / (2 * (N : ℝ)) := by positivity
          nlinarith [hB_ψ1, hB_f1, hx_nn]
      _ = C_e / (2 * (N : ℝ)) := by dsimp [C_e]; ring
  -- Step 5: For EACH `a : Fin m`, solve `phi (U a + u a) = phi (U a₀)` using `hsolver`!
  have hsolve_a (a : Fin m) :
      ∃ u : R n → R q, ContDiff ℝ ∞ u ∧ IsPeriodicN (2 * M) u ∧ Small (k + 1) u r_sol ∧
        ∀ y, phi (U a + u) y = phi (U a₀) y := by
    let e_a : R n → Mat n := phi (U a₀) - phi (U a)
    have he_a_cd : ContDiff ℝ ∞ e_a :=
      (contDiff_iff_contDiffAt.mpr fun y => (reg_phi (Reg.of_global (hU_cd a₀)) (x := y)).atPt).sub
        (contDiff_iff_contDiffAt.mpr fun y => (reg_phi (Reg.of_global (hU_cd a)) (x := y)).atPt)
    have he_a_per : IsPeriodicN (2 * M) e_a := fun y i => by
      have hfd_p (c : Fin m) : fderiv ℝ (U c) (y + Λ • basisVector i) = fderiv ℝ (U c) y := by
        have hfn : U c = fun w => U c (w + Λ • basisVector i) := funext fun w => (hU_perΛ c w i).symm
        conv_rhs => rw [hfn]
        have ha : HasFDerivAt (fun w : R n => w + Λ • basisVector i) (ContinuousLinearMap.id ℝ (R n)) y :=
          (hasFDerivAt_id y).add_const _
        have hcomp := (((hU_cd c).differentiable (by simp) (y + Λ • basisVector i)).hasFDerivAt).comp y ha
        exact hcomp.fderiv.symm
      simp only [e_a, Pi.sub_apply, phi, pair, show ((2 * M : ℕ) : ℝ) = Λ from rfl, hfd_p]
    have he_a_sym (y : R n) (i j : Fin n) : e_a y i j = e_a y j i := by
      simp only [e_a, Pi.sub_apply, phi_symm]
    have he_a_sm : Small L_ord e_a δ_raw := by
      have hC_e_lt : C_e / (N : ℝ) < δ := by
        have hlt : C_e / δ < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt
        rw [div_lt_iff₀ hN_pos]
        have := (div_lt_iff₀ hδ_pos).mp hlt
        linarith
      intro y
      have heq : e_a = (phi (U a₀) - phi ψ) - (phi (U a) - phi ψ) := by
        funext w; simp only [e_a, Pi.sub_apply]; abel
      rw [heq]
      have h1 := hphi_diff a₀ y
      have h2 := hphi_diff a y
      have hr1 := (reg_phi (Reg.of_global (hU_cd a₀)) (x := y)).sub (reg_phi (Reg.of_global hψ_cd) (x := y))
      have hr2 := (reg_phi (Reg.of_global (hU_cd a)) (x := y)).sub (reg_phi (Reg.of_global hψ_cd) (x := y))
      have hsub := h1.sub h2 hr1.atPt hr2.atPt
      exact hsub.mono (le_max_left _ _) (by
        have hadd : C_e / (2 * (N : ℝ)) + C_e / (2 * (N : ℝ)) = C_e / (N : ℝ) := by ring
        linarith [min_le_left δ_raw (η_dom / 2)])
    obtain ⟨u, hu_cd, hu_per, hu_sm, hu_phi⟩ :=
      hsolver M hM_pos (U a) e_a (hU_cd a) (hU_perΛ a)
        ((hU_close a).mono (le_max_left _ _) (min_le_left _ _))
        he_a_cd he_a_per he_a_sym he_a_sm
    refine ⟨u, hu_cd, hu_per, hu_sm, fun y => ?_⟩
    rw [hu_phi y]; simp [e_a]
  choose u_sol hu_cd hu_per hu_sm hu_phi using hsolve_a
  -- Step 6: Rescale back `f a x := N⁻¹ • (U a (Λ • x) + u_sol a (Λ • x))`!
  let f : Fin m → R n → R q := fun a x => (N : ℝ)⁻¹ • ((U a + u_sol a) (Λ • x))
  have hUu_cd (a : Fin m) : ContDiff ℝ ∞ (U a + u_sol a) := (hU_cd a).add (hu_cd a)
  have hf_cd (a : Fin m) : ContDiff ℝ ∞ (f a) :=
    ((hUu_cd a).comp (contDiff_id.const_smul Λ)).const_smul (N : ℝ)⁻¹
  have hf_per (a : Fin m) : IsPeriodicZ (f a) := fun x i => by
    dsimp only [f]
    rw [smul_add, Pi.add_apply, Pi.add_apply,
      show Λ = ((2 * M : ℕ) : ℝ) from rfl, hU_perΛ a _ i, hu_per a _ i]
  refine ⟨f, fun a => smoothMap_rn_iff.mpr (hf_cd a), hf_per, ?_, ?_, ?_⟩
  · -- Individual immersion: `Immersion n (f a)` for EVERY `a : Fin m`!
    intro a
    refine ⟨smoothMap_rn_iff.mpr (hf_cd a), fun c x _ => ?_⟩
    rw [chart_rn_eq_refl c]
    change Function.Injective (fderiv ℝ (f a) x)
    -- At `y := Λ • x`, `U a + u_sol a` lies in `S.domain` (up to target constant), so `fits_immersion` applies!
    let y : R n := Λ • x
    let z : Fin n → ℤ := fun i => ⌊y i + 1 / 2⌋
    let s : R n := fun i => (z i : ℝ)
    let w₀ : R n := y - s
    have hw₀_L : w₀ ∈ cellL n := fun i _ => by
      have hlo : -(1 / 2 : ℝ) ≤ y i - (z i : ℝ) := by dsimp [z]; linarith [Int.floor_le (y i + 1 / 2)]
      have hhi : y i - (z i : ℝ) < 1 / 2 := by dsimp [z]; linarith [Int.lt_floor_add_one (y i + 1 / 2)]
      dsimp only [w₀, s, Pi.sub_apply]
      exact ⟨by linarith, by linarith⟩
    have hcl_tot := ((hU_close a).mono (le_max_right _ _) le_rfl).add_small
      (hU_cd a) hψ_cd (hu_cd a) (hu_sm a)
    obtain ⟨C₀, hC₀⟩ := hcl_tot z
    let G_loc : R n → R q := fun w => (U a + u_sol a) (w + s) - C₀
    have hG_cd : ContDiff ℝ ∞ G_loc :=
      ((hUu_cd a).comp (contDiff_id.add contDiff_const)).sub contDiff_const
    have hG_jet : dist (jet k G_loc w₀) (jet k ψ w₀) ≤ η_dom := by
      rw [dist_eq_norm, ← jet_sub hG_cd.contDiffAt hψ_cd.contDiffAt k]
      have hctrl := (hC₀ w₀ hw₀_L).mono (by omega : k ≤ k + 1)
        (by linarith [min_le_right δ_raw (η_dom / 2), min_le_right (1 / 2 : ℝ) (η_dom / 2)] : δ + r_sol ≤ η_dom)
      exact control_iff.mp hctrl
    have hG_dom : jet k G_loc w₀ ∈ S.domain := P_reg.inside (hη_dom w₀ hw₀_L _ hG_jet)
    -- `S.domain` is open, so `Fits O G_loc b k` on an open neighborhood `O` of `w₀`, hence `fits_immersion` applies!
    have hev_dom : ∀ᶠ w in 𝓝 w₀, (w, jet k G_loc w) ∈ domain b k :=
      (jet_smooth hG_cd.contDiffAt k).continuousAt (S.isOpen.mem_nhds hG_dom)
    obtain ⟨O, hO_sub, hO_open, hw₀_O⟩ := _root_.mem_nhds_iff.mp hev_dom
    have hG_inj : Function.Injective (fderiv ℝ G_loc w₀) :=
      fits_immersion hA hO_open (fun z => hG_cd.contDiffAt) (fun z hz => hO_sub hz) w₀ hw₀_O
    have hfd_G : fderiv ℝ G_loc w₀ = fderiv ℝ (U a + u_sol a) y := by
      have ha : HasFDerivAt (fun w : R n => w + s) (ContinuousLinearMap.id ℝ (R n)) w₀ :=
        (hasFDerivAt_id w₀).add_const s
      have h1 : HasFDerivAt (fun w => (U a + u_sol a) (w + s) - C₀)
          ((fderiv ℝ (U a + u_sol a) (w₀ + s)).comp (ContinuousLinearMap.id ℝ (R n))) w₀ :=
        ((((hUu_cd a).differentiable (by simp) (w₀ + s)).hasFDerivAt).comp w₀ ha).sub_const C₀
      have hws : w₀ + s = y := sub_add_cancel y s
      change fderiv ℝ (fun w => (U a + u_sol a) (w + s) - C₀) w₀ = fderiv ℝ (U a + u_sol a) y
      rw [h1.fderiv, ContinuousLinearMap.comp_id, hws]
    have hU_inj : Function.Injective (fderiv ℝ (U a + u_sol a) y) := hfd_G ▸ hG_inj
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hfd_f : fderiv ℝ (f a) x v = ((N : ℝ)⁻¹ * Λ) • fderiv ℝ (U a + u_sol a) y v := by
      have hsm : fderiv ℝ (f a) x = (N : ℝ)⁻¹ • fderiv ℝ (fun w => (U a + u_sol a) (Λ • w)) x :=
        (((hUu_cd a).comp (contDiff_id.const_smul Λ)).differentiable (by simp) x).hasFDerivAt.const_smul (N : ℝ)⁻¹ |>.fderiv
      rw [hsm]
      change (N : ℝ)⁻¹ • fderiv ℝ (fun w => (U a + u_sol a) (Λ • w)) x v = _
      rw [fderiv_comp_smul (hUu_cd a) Λ x v, smul_smul]
    rw [hfd_f] at hv
    have hc_ne : (N : ℝ)⁻¹ * Λ ≠ 0 := mul_ne_zero (inv_ne_zero hN_pos.ne') hΛ_pos.ne'
    exact (injective_iff_map_eq_zero _).mp hU_inj v ((smul_eq_zero.mp hv).resolve_left hc_ne)
  · -- Exact equal metric `EqualMetric (f a) (f b)` for ALL `a, b : Fin m`!
    intro a b c x _
    rw [chart_rn_eq_refl c]
    change phi (f a) x = phi (f b) x
    have hscale (d : Fin m) :
        phi (f d) x = ((N : ℝ)⁻¹ * Λ) ^ 2 • phi (U d + u_sol d) (Λ • x) := by
      have hfd (v : R n) : fderiv ℝ (f d) x v = ((N : ℝ)⁻¹ * Λ) • fderiv ℝ (U d + u_sol d) (Λ • x) v := by
        have hsm : fderiv ℝ (f d) x = (N : ℝ)⁻¹ • fderiv ℝ (fun w => (U d + u_sol d) (Λ • w)) x :=
          (((hUu_cd d).comp (contDiff_id.const_smul Λ)).differentiable (by simp) x).hasFDerivAt.const_smul (N : ℝ)⁻¹ |>.fderiv
        rw [hsm]
        change (N : ℝ)⁻¹ • fderiv ℝ (fun w => (U d + u_sol d) (Λ • w)) x v = _
        rw [fderiv_comp_smul (hUu_cd d) Λ x v, smul_smul]
      funext i j
      simp only [phi, pair_eq, Pi.smul_apply, smul_eq_mul, hfd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hscale a, hscale b, hu_phi a (Λ • x), hu_phi b (Λ • x)]
  · -- Global `C^0`-closeness `‖f a x - f₀ a x‖ < ε` for ALL `a, x`!
    intro a x
    have hdecomp : f a x - f₀ a x =
        (f_sm a x - f₀ a x) + (N : ℝ)⁻¹ • ψ (Λ • x) + (N : ℝ)⁻¹ • u_sol a (Λ • x) := by
      funext r
      simp only [f, U, V, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        smul_smul, inv_mul_cancel₀ hΛ_pos.ne', one_smul]
      field_simp [hN_pos.ne']
      ring
    have h1 : ‖f_sm a x - f₀ a x‖ < ε / 4 := hf_sm_close a x
    have h2 : ‖(N : ℝ)⁻¹ • ψ (Λ • x)‖ < ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hψ_val : ‖ψ (Λ • x)‖ ≤ B_ψ := (hψ_sm (Λ • x)).val
      have hN_ψ : 4 * B_ψ / ε < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
      have hlt : (N : ℝ)⁻¹ * B_ψ < ε / 4 := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hN_pos]
        have := (div_lt_iff₀ hε).mp hN_ψ; linarith
      exact (mul_le_mul_of_nonneg_left hψ_val (inv_nonneg.mpr hN_pos.le)).trans_lt hlt
    have h3 : ‖(N : ℝ)⁻¹ • u_sol a (Λ • x)‖ < ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hu_val : ‖u_sol a (Λ • x)‖ ≤ r_sol := (hu_sm a (Λ • x)).val
      have hN_u : 4 * r_sol / ε < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt
      have hlt : (N : ℝ)⁻¹ * r_sol < ε / 4 := by
        rw [← div_eq_inv_mul, div_lt_iff₀ hN_pos]
        have := (div_lt_iff₀ hε).mp hN_u; linarith
      exact (mul_le_mul_of_nonneg_left hu_val (inv_nonneg.mpr hN_pos.le)).trans_lt hlt
    rw [hdecomp]
    linarith [norm_add_le ((f_sm a x - f₀ a x) + (N : ℝ)⁻¹ • ψ (Λ • x)) ((N : ℝ)⁻¹ • u_sol a (Λ • x)),
      norm_add_le (f_sm a x - f₀ a x) ((N : ℝ)⁻¹ • ψ (Λ • x))]

/-- **Gromov 78 for arbitrary `m`-tuples of INDIVIDUAL immersions on BOTH compact `K ⊂ ℝ^n`
and the compact torus `T^n`** for ALL `n > 0` and ALL `q > s_n`! -/
theorem gromov78_tuples_above_sn {n q : ℕ} (hn : 0 < n) (hq : slots n < q) (m : ℕ) :
    (∀ (f₀ : Fin m → R n → R q) (K : Set (R n)) (ε : ℝ),
      (∀ a, Continuous (f₀ a)) → IsCompact K → 0 < ε →
      ∃ f : Fin m → R n → R q,
        (∀ a, SmoothMap n (f a)) ∧
        (∀ a, Immersion n (f a)) ∧
        (∀ a b, EqualMetric (n := n) (f a) (f b)) ∧
        (∀ a, ∀ x ∈ K, ‖f a x - f₀ a x‖ < ε)) ∧
    (∀ (f₀ : Fin m → R n → R q) (ε : ℝ),
      (∀ a, Continuous (f₀ a)) → (∀ a, IsPeriodicZ (f₀ a)) → 0 < ε →
      ∃ f : Fin m → R n → R q,
        (∀ a, SmoothMap n (f a)) ∧
        (∀ a, IsPeriodicZ (f a)) ∧
        (∀ a, Immersion n (f a)) ∧
        (∀ a b, EqualMetric (n := n) (f a) (f b)) ∧
        (∀ a x, ‖f a x - f₀ a x‖ < ε)) := by
  refine ⟨?_, fun f₀ ε hcont hper hε => gromov78_tuples_torus hn hq m f₀ ε hcont hper hε⟩
  intro f₀ K ε hcont hK hε
  obtain ⟨Rad, hR⟩ := hK.isBounded.subset_closedBall (0 : R n)
  let M : ℝ := max 1 Rad
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx =>
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_right _ _)
  let χ : ContDiffBump (0 : R n) := ⟨M, 3 * M / 2, hM_pos, by linarith⟩
  let wrap : R n → R n := fun s i => (s i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M
  let hper_fn : Fin m → R n → R q := fun a s => χ (wrap s) • f₀ a (wrap s)
  have hcont_per (a : Fin m) : Continuous (hper_fn a) ∧ IsPeriodicZ (hper_fn a) := by
    have hper : IsPeriodicZ (hper_fn a) := fun s i => by
      have hw : wrap (s + basisVector i) = wrap s := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [wrap, Pi.add_apply, basisVector, Pi.single_eq_same,
            Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
        · simp [wrap, basisVector, Pi.single_eq_of_ne hj]
      simp [hper_fn, hw]
    refine ⟨continuous_iff_continuousAt.mpr fun s => ?_, hper⟩
    by_cases hint : ∃ i : Fin n, s i = (⌊s i⌋ : ℝ)
    · rcases hint with ⟨i, hi⟩
      have hev : hper_fn a =ᶠ[𝓝 s] fun _ => 0 := by
        have hopen : IsOpen {u : R n | u i ∈ Ioo (s i - 1 / 8) (s i + 1 / 8)} :=
          isOpen_Ioo.preimage (continuous_apply i)
        filter_upwards [hopen.mem_nhds (⟨by linarith, by linarith⟩ : s i ∈ Ioo (s i - 1 / 8) (s i + 1 / 8))] with u hu
        have hχ0 : χ (wrap u) = 0 := by
          apply χ.zero_of_le_dist
          rw [dist_zero_right]
          dsimp only [χ]
          have hcoord : |wrap u i| ≤ ‖wrap u‖ := by simpa using norm_le_pi_norm (wrap u) i
          refine le_trans ?_ hcoord
          by_cases hge : s i ≤ u i
          · have hfl : ⌊u i⌋ = ⌊s i⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hu.2]⟩
            have hw : wrap u i < -(3 * M / 2) := by simp only [wrap, hfl]; nlinarith [hu.2]
            rw [abs_of_nonpos (by linarith)]; linarith
          · push Not at hge
            have hfl : ⌊u i⌋ = ⌊s i⌋ - 1 := Int.floor_eq_iff.mpr
              ⟨by push_cast; linarith [hu.1], by push_cast; linarith⟩
            have hw : 3 * M / 2 < wrap u i := by simp only [wrap, hfl]; push_cast; nlinarith [hu.1]
            rw [abs_of_nonneg (by linarith)]; linarith
        simp [hper_fn, hχ0]
      exact continuousAt_const.congr hev.symm
    · push Not at hint
      let g_loc : R n → R q := fun u =>
        χ (fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M) •
          f₀ a (fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M)
      have hw_c : Continuous (fun u : R n => fun i : Fin n => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M) :=
        continuous_pi fun i => (((continuous_apply i).sub continuous_const).mul continuous_const).sub continuous_const
      have hg_cont : Continuous g_loc := (χ.continuous.comp hw_c).smul ((hcont a).comp hw_c)
      have hopen : IsOpen (Set.pi Set.univ fun i : Fin n => Ioo ((⌊s i⌋ : ℝ)) ((⌊s i⌋ : ℝ) + 1)) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have hs_in : s ∈ Set.pi Set.univ fun i : Fin n => Ioo ((⌊s i⌋ : ℝ)) ((⌊s i⌋ : ℝ) + 1) :=
        fun i _ => ⟨lt_of_le_of_ne (Int.floor_le (s i)) (Ne.symm (hint i)), Int.lt_floor_add_one (s i)⟩
      have hev : hper_fn a =ᶠ[𝓝 s] g_loc := by
        filter_upwards [hopen.mem_nhds hs_in] with u hu
        have hfl : ∀ i : Fin n, ⌊u i⌋ = ⌊s i⌋ := fun i =>
          Int.floor_eq_iff.mpr ⟨(hu i trivial).1.le, (hu i trivial).2⟩
        have hweq : wrap u = fun i => (u i - (⌊s i⌋ : ℝ)) * (4 * M) - 2 * M :=
          funext fun i => by simp only [wrap, hfl i]
        simp [hper_fn, g_loc, hweq]
      exact hg_cont.continuousAt.congr hev.symm
  obtain ⟨F, hF_sm, _, hF_imm, hF_eq, hF_close⟩ :=
    gromov78_tuples_torus hn hq m hper_fn ε (fun a => (hcont_per a).1) (fun a => (hcont_per a).2) hε
  have hF_cd (a : Fin m) : ContDiff ℝ ∞ (F a) := smoothMap_rn_iff.mp (hF_sm a)
  let aff : R n → R n := fun x i => (x i + 2 * M) / (4 * M)
  have haff_cd : ContDiff ℝ ∞ aff :=
    contDiff_pi.mpr fun i => ((coordProj i).contDiff.add contDiff_const).div_const (4 * M)
  let f : Fin m → R n → R q := fun a x => F a (aff x)
  have hf_cd (a : Fin m) : ContDiff ℝ ∞ (f a) := (hF_cd a).comp haff_cd
  have haff_fd (x : R n) : HasFDerivAt aff (scaleCLM n (1 / (4 * M))) x := by
    have hpi : HasFDerivAt aff (ContinuousLinearMap.pi fun i : Fin n => (1 / (4 * M)) • coordProj i) x := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      have h1 := ((coordProj i).hasFDerivAt (x := x)).add_const (2 * M)
      have h2 := h1.const_mul (1 / (4 * M))
      have hfn : (fun y : R n => (1 / (4 * M)) * ((coordProj i) y + 2 * M)) = fun y => aff y i :=
        funext fun y => by simp [aff, coordProj]; ring
      rwa [hfn] at h2
    have hL : (ContinuousLinearMap.pi fun i : Fin n => (1 / (4 * M)) • coordProj i) =
        scaleCLM n (1 / (4 * M)) := by ext v i; simp [scaleCLM, coordProj]
    rwa [hL] at hpi
  have hcomp_fd (a : Fin m) (x v : R n) :
      fderiv ℝ (f a) x v = (1 / (4 * M)) • fderiv ℝ (F a) (aff x) v := by
    have hcomp := (((hF_cd a).differentiable (by simp) (aff x)).hasFDerivAt).comp x (haff_fd x)
    change fderiv ℝ (F a ∘ aff) x v = _
    rw [hcomp.fderiv]; simp [scaleCLM]
  refine ⟨f, fun a => smoothMap_rn_iff.mpr (hf_cd a), ?_, ?_, ?_⟩
  · intro a
    refine ⟨smoothMap_rn_iff.mpr (hf_cd a), fun c x _ => ?_⟩
    rw [chart_rn_eq_refl c]
    change Function.Injective (fderiv ℝ (f a) x)
    have hinjF : Function.Injective (fderiv ℝ (F a) (aff x)) := by
      have h := (hF_imm a).2 (reflChart n) (aff x) trivial
      simpa [localMap, reflChart] using h
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    rw [hcomp_fd a x v] at hv
    have hv' : fderiv ℝ (F a) (aff x) v = 0 :=
      (smul_eq_zero.mp hv).resolve_left (one_div_ne_zero (by linarith))
    exact (injective_iff_map_eq_zero _).mp hinjF v hv'
  · intro a b c x _
    rw [chart_rn_eq_refl c]
    change phi (f a) x = phi (f b) x
    have hFeq_x : phi (F a) (aff x) = phi (F b) (aff x) := hF_eq a b (reflChart n) (x := aff x) trivial
    funext i j
    change (∑ r : Fin q, fderiv ℝ (f a) x (basisVector i) r * fderiv ℝ (f a) x (basisVector j) r) =
      (∑ r : Fin q, fderiv ℝ (f b) x (basisVector i) r * fderiv ℝ (f b) x (basisVector j) r)
    simp only [hcomp_fd, Pi.smul_apply, smul_eq_mul]
    have hpull (d : Fin m) :
        ∑ r : Fin q, ((1 / (4 * M)) * fderiv ℝ (F d) (aff x) (basisVector i) r) *
          ((1 / (4 * M)) * fderiv ℝ (F d) (aff x) (basisVector j) r) =
        (1 / (4 * M)) ^ 2 * phi (F d) (aff x) i j := by
      change _ = (1 / (4 * M)) ^ 2 * ∑ r : Fin q, fderiv ℝ (F d) (aff x) (basisVector i) r *
        fderiv ℝ (F d) (aff x) (basisVector j) r
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull a, hpull b, hFeq_x]
  · intro a x hx
    have hxM : ‖x‖ ≤ M := hKM x hx
    have hfl (i : Fin n) : ⌊aff x i⌋ = 0 := by
      have hxi : |x i| ≤ M := (by simpa using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hxM
      have h0 : 0 ≤ aff x i := div_nonneg (by linarith [(abs_le.mp hxi).1]) (by linarith)
      have h1 : aff x i < 1 := (div_lt_one (by linarith)).mpr (by linarith [(abs_le.mp hxi).2])
      exact Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    have hwx : wrap (aff x) = x := funext fun i => by
      simp only [wrap, hfl i, Int.cast_zero, sub_zero, aff]; field_simp [hM_pos.ne']; ring
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by simpa [χ, mem_closedBall_zero_iff] using hxM)
    have hhs : hper_fn a (aff x) = f₀ a x := by simp [hper_fn, hwx, hχ1]
    have hcl := hF_close a (aff x)
    rwa [hhs] at hcl

end TuplesAboveSn

end Gromov.EqualMetrics
end
