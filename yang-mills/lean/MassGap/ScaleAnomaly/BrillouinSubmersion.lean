module

public import MassGap.ScaleAnomaly.SubmersionDualThomson
public import MassGap.ScaleAnomaly.TwoLoopGreenKubo
public import MassGap.Verified.UVBlockingBalaban
public import MassGap.Verified.GreenKuboPeierls

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear YMMassGap.FrontierVerified

namespace YMMassGap.ScaleAnomaly

section ContinuousBZGhostGap

def submersionBlochDirichletEnergy (k : Fin 4 → ℝ) (φ : Cell4 → ℂ) : ℝ :=
  ∑ s : Cell4, ∑ μ : Fin 4, ‖fbGrad k φ s μ‖ ^ 2

def cellHamming (s : Cell4) : ℕ :=
  (if s 0 then 1 else 0) + (if s 1 then 1 else 0) +
  (if s 2 then 1 else 0) + (if s 3 then 1 else 0)

def cellPerronWeight (s : Cell4) : ℝ :=
  match cellHamming s with
  | 0 => 0
  | 1 => 10000
  | 2 => 12616
  | 3 => 13874
  | _ => 14663

private lemma norm_phP_eq_one (k : Fin 4 → ℝ) (μ : Fin 4) : ‖phP k μ‖ = 1 := by
  unfold phP
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private def flipBit4Equiv (μ : Fin 4) : Cell4 ≃ Cell4 where
  toFun s := flipBit4 s μ
  invFun s := flipBit4 s μ
  left_inv s := by
    funext ν
    by_cases h : ν = μ
    · subst h; simp [flipBit4]
    · simp [flipBit4, h]
  right_inv s := by
    funext ν
    by_cases h : ν = μ
    · subst h; simp [flipBit4]
    · simp [flipBit4, h]

private lemma sum_flipBit4_cell (μ : Fin 4) {M : Type*} [AddCommMonoid M] (f : Cell4 → M) :
    ∑ s : Cell4, f (flipBit4 s μ) = ∑ s : Cell4, f s :=
  Fintype.sum_equiv (flipBit4Equiv μ) (fun s => f (flipBit4 s μ)) f fun _ => rfl

private lemma flipBit4_invol_cell (s : Cell4) (μ : Fin 4) : flipBit4 (flipBit4 s μ) μ = s :=
  (flipBit4Equiv μ).left_inv s

private lemma flipBit4_ne_self_cell (s : Cell4) (μ : Fin 4) : flipBit4 s μ ≠ s := by
  intro h
  have hμ := congr_fun h μ
  simp only [flipBit4, Function.update_self] at hμ
  cases hs : s μ <;> simp [hs] at hμ

private lemma cellPerronWeight_origin : cellPerronWeight cellOrigin = 0 := by
  unfold cellPerronWeight cellHamming cellOrigin
  simp

private lemma cellPerronWeight_pos {s : Cell4} (hs : s ≠ cellOrigin) : 0 < cellPerronWeight s := by
  unfold cellPerronWeight cellHamming
  have hne : ¬ (s 0 = false ∧ s 1 = false ∧ s 2 = false ∧ s 3 = false) := by
    intro ⟨h0, h1, h2, h3⟩
    apply hs
    funext μ
    fin_cases μ <;> simp [cellOrigin, h0, h1, h2, h3]
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> cases h3 : s 3
  · exact absurd ⟨h0, h1, h2, h3⟩ hne
  all_goals norm_num

private lemma cellPerronWeight_barta_ratio (s : Cell4) (hs : s ≠ cellOrigin) :
    (43 / 100 : ℝ) * cellPerronWeight s ≤
      ∑ μ : Fin 4, 2 * (cellPerronWeight s - cellPerronWeight (flipBit4 s μ)) := by
  have hne : ¬ (s 0 = false ∧ s 1 = false ∧ s 2 = false ∧ s 3 = false) := by
    intro ⟨h0, h1, h2, h3⟩
    apply hs
    funext μ
    fin_cases μ <;> simp [cellOrigin, h0, h1, h2, h3]
  rw [Fin.sum_univ_four]
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> cases h3 : s 3
  · exact absurd ⟨h0, h1, h2, h3⟩ hne
  all_goals
    simp only [cellPerronWeight, cellHamming, flipBit4, Function.update_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, h0, h1, h2, h3, Bool.not_false, Bool.not_true]
    norm_num

theorem submersion_bloch_diamagnetic_lower (k : Fin 4 → ℝ) (φ : Cell4 → ℂ) :
    ∑ s : Cell4, ∑ μ : Fin 4, (‖φ s‖ - ‖φ (flipBit4 s μ)‖) ^ 2 ≤
      submersionBlochDirichletEnergy k φ := by
  unfold submersionBlochDirichletEnergy
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun μ _ => ?_
  unfold fbGrad
  have htri : |‖φ s‖ - ‖phP k μ * φ (flipBit4 s μ)‖| ≤ ‖φ s - phP k μ * φ (flipBit4 s μ)‖ :=
    abs_norm_sub_norm_le _ _
  rw [norm_mul, norm_phP_eq_one, one_mul] at htri
  have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
  rwa [sq_abs] at hsq

theorem submersion_bloch_dirichlet_gap_all_k (k : Fin 4 → ℝ) (φ : Cell4 → ℂ)
    (hpin : φ cellOrigin = 0) :
    (43 / 100 : ℝ) * ∑ s : Cell4, ‖φ s‖ ^ 2 ≤ submersionBlochDirichletEnergy k φ ∧
    submersionBlochDirichletEnergy k φ ≤ 16 * ∑ s : Cell4, ‖φ s‖ ^ 2 := by
  let r : Cell4 → ℝ := fun s => ‖φ s‖
  have hr0 : r cellOrigin = 0 := by simp [r, hpin]
  let w : Cell4 → ℝ := cellPerronWeight

  have hedge : ∀ (s : Cell4) (μ : Fin 4),
      (if s = cellOrigin then 0 else ((w s - w (flipBit4 s μ)) / w s) * r s ^ 2) +
      (if flipBit4 s μ = cellOrigin then 0
        else ((w (flipBit4 s μ) - w s) / w (flipBit4 s μ)) * r (flipBit4 s μ) ^ 2) ≤
      (r s - r (flipBit4 s μ)) ^ 2 := by
    intro s μ
    set t := flipBit4 s μ
    by_cases hs : s = cellOrigin
    · have ht : t ≠ cellOrigin := by rw [← hs]; exact flipBit4_ne_self_cell s μ
      have hw0 : w s = 0 := by rw [hs]; exact cellPerronWeight_origin
      have hwt : 0 < w t := cellPerronWeight_pos ht
      have hrs : r s = 0 := by rw [hs]; exact hr0
      simp only [hs, ht, ↓reduceIte, zero_add]
      rw [show w cellOrigin = 0 from cellPerronWeight_origin, show r cellOrigin = 0 from hr0]
      rw [sub_zero, zero_sub, neg_sq, div_self hwt.ne', one_mul]
    · by_cases ht : t = cellOrigin
      · have hws : 0 < w s := cellPerronWeight_pos hs
        simp only [hs, ht, ↓reduceIte, add_zero]
        rw [show w cellOrigin = 0 from cellPerronWeight_origin, show r cellOrigin = 0 from hr0]
        rw [sub_zero, sub_zero, div_self hws.ne', one_mul]
      · have hws : 0 < w s := cellPerronWeight_pos hs
        have hwt : 0 < w t := cellPerronWeight_pos ht
        simp only [hs, ht, ↓reduceIte]
        have hid : (r s - r t) ^ 2 -
            (((w s - w t) / w s) * r s ^ 2 + ((w t - w s) / w t) * r t ^ 2) =
            (w t * r s - w s * r t) ^ 2 / (w s * w t) := by
          field_simp [hws.ne', hwt.ne']; ring
        have hnn : 0 ≤ (w t * r s - w s * r t) ^ 2 / (w s * w t) :=
          div_nonneg (sq_nonneg _) (mul_pos hws hwt).le
        linarith
  have hlower_zero : (43 / 100 : ℝ) * ∑ s : Cell4, r s ^ 2 ≤
      ∑ s : Cell4, ∑ μ : Fin 4, (r s - r (flipBit4 s μ)) ^ 2 := by
    have hsum1 :
        (∑ s : Cell4, ∑ μ : Fin 4,
          ((if s = cellOrigin then 0 else ((w s - w (flipBit4 s μ)) / w s) * r s ^ 2) +
           (if flipBit4 s μ = cellOrigin then 0
             else ((w (flipBit4 s μ) - w s) / w (flipBit4 s μ)) * r (flipBit4 s μ) ^ 2))) ≤
        ∑ s : Cell4, ∑ μ : Fin 4, (r s - r (flipBit4 s μ)) ^ 2 :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun μ _ => hedge s μ
    have hreidx :
        (∑ s : Cell4, ∑ μ : Fin 4,
          if flipBit4 s μ = cellOrigin then 0
          else ((w (flipBit4 s μ) - w s) / w (flipBit4 s μ)) * r (flipBit4 s μ) ^ 2) =
        ∑ s : Cell4, ∑ μ : Fin 4,
          if s = cellOrigin then 0 else ((w s - w (flipBit4 s μ)) / w s) * r s ^ 2 := by
      rw [Finset.sum_comm]
      trans (∑ μ : Fin 4, ∑ s : Cell4,
          if s = cellOrigin then 0 else ((w s - w (flipBit4 s μ)) / w s) * r s ^ 2)
      · refine Finset.sum_congr rfl fun μ _ => ?_
        have h := sum_flipBit4_cell μ (fun s =>
          if s = cellOrigin then 0 else ((w s - w (flipBit4 s μ)) / w s) * r s ^ 2)
        simpa [flipBit4_invol_cell] using h
      · exact Finset.sum_comm
    have hcomb :
        (∑ s : Cell4, ∑ μ : Fin 4,
          ((if s = cellOrigin then 0 else ((w s - w (flipBit4 s μ)) / w s) * r s ^ 2) +
           (if flipBit4 s μ = cellOrigin then 0
             else ((w (flipBit4 s μ) - w s) / w (flipBit4 s μ)) * r (flipBit4 s μ) ^ 2))) =
        ∑ s : Cell4,
          if s = cellOrigin then 0
          else ((∑ μ : Fin 4, 2 * (w s - w (flipBit4 s μ))) / w s) * r s ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [hreidx]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s = cellOrigin
      · simp [hs]
      · simp only [hs, ↓reduceIte]
        rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => by ring
    have hpoint : ∀ s : Cell4,
        (43 / 100 : ℝ) * r s ^ 2 ≤
        if s = cellOrigin then 0
        else ((∑ μ : Fin 4, 2 * (w s - w (flipBit4 s μ))) / w s) * r s ^ 2 := by
      intro s
      by_cases hs : s = cellOrigin
      · subst hs; simp [hr0]
      · simp only [hs, ↓reduceIte]
        have hws : 0 < w s := cellPerronWeight_pos hs
        have hrat : (43 / 100 : ℝ) ≤ (∑ μ : Fin 4, 2 * (w s - w (flipBit4 s μ))) / w s := by
          rw [le_div_iff₀ hws]
          exact cellPerronWeight_barta_ratio s hs
        exact mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
    calc (43 / 100 : ℝ) * ∑ s : Cell4, r s ^ 2
        = ∑ s : Cell4, (43 / 100 : ℝ) * r s ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ s : Cell4,
            if s = cellOrigin then 0
            else ((∑ μ : Fin 4, 2 * (w s - w (flipBit4 s μ))) / w s) * r s ^ 2 :=
          Finset.sum_le_sum fun s _ => hpoint s
      _ ≤ ∑ s : Cell4, ∑ μ : Fin 4, (r s - r (flipBit4 s μ)) ^ 2 := by
          rw [← hcomb]; exact hsum1
  have hupper : submersionBlochDirichletEnergy k φ ≤ 16 * ∑ s : Cell4, r s ^ 2 := by
    unfold submersionBlochDirichletEnergy
    have hpt : ∀ (s : Cell4) (μ : Fin 4),
        ‖fbGrad k φ s μ‖ ^ 2 ≤ 2 * r s ^ 2 + 2 * r (flipBit4 s μ) ^ 2 := by
      intro s μ
      unfold fbGrad
      have htri : ‖φ s - phP k μ * φ (flipBit4 s μ)‖ ≤ r s + r (flipBit4 s μ) := by
        calc ‖φ s - phP k μ * φ (flipBit4 s μ)‖
            ≤ ‖φ s‖ + ‖phP k μ * φ (flipBit4 s μ)‖ := norm_sub_le _ _
          _ = r s + r (flipBit4 s μ) := by rw [norm_mul, norm_phP_eq_one, one_mul]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have ham : (r s + r (flipBit4 s μ)) ^ 2 ≤ 2 * r s ^ 2 + 2 * r (flipBit4 s μ) ^ 2 := by
        nlinarith [sq_nonneg (r s - r (flipBit4 s μ))]
      exact hsq.trans ham
    have hsum_le :
        (∑ s : Cell4, ∑ μ : Fin 4, ‖fbGrad k φ s μ‖ ^ 2) ≤
        ∑ s : Cell4, ∑ μ : Fin 4, (2 * r s ^ 2 + 2 * r (flipBit4 s μ) ^ 2) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun μ _ => hpt s μ
    have heval :
        (∑ s : Cell4, ∑ μ : Fin 4, (2 * r s ^ 2 + 2 * r (flipBit4 s μ) ^ 2)) =
        16 * ∑ s : Cell4, r s ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have h1 : (∑ s : Cell4, ∑ _μ : Fin 4, 2 * r s ^ 2) = 8 * ∑ s : Cell4, r s ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      have h2 : (∑ s : Cell4, ∑ μ : Fin 4, 2 * r (flipBit4 s μ) ^ 2) = 8 * ∑ s : Cell4, r s ^ 2 := by
        rw [Finset.sum_comm]
        have hμ : ∀ μ : Fin 4, (∑ s : Cell4, 2 * r (flipBit4 s μ) ^ 2) = 2 * ∑ s : Cell4, r s ^ 2 :=
          fun μ => by rw [sum_flipBit4_cell μ (fun s => 2 * r s ^ 2), ← Finset.mul_sum]
        simp_rw [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [h1, h2]; ring
    exact hsum_le.trans_eq heval
  exact ⟨hlower_zero.trans (submersion_bloch_diamagnetic_lower k φ), hupper⟩

end ContinuousBZGhostGap

section SharpDualThomsonCollapse

lemma sqrt_four_sub_sharp_amgm {t₁ t₂ : ℝ} (ht₁ : t₁ < 4) (_h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ 4) :
    0 < 16 - 2 * (t₁ + t₂) ∧
    (t₂ - t₁) ^ 2 ≤ (16 - 2 * (t₁ + t₂)) * (Real.sqrt (4 - t₁) - Real.sqrt (4 - t₂)) ^ 2 := by
  set A := Real.sqrt (4 - t₁)
  set D := Real.sqrt (4 - t₂)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hAD_pos : 0 < A + D := by linarith
  have hAsq : A ^ 2 = 4 - t₁ := Real.sq_sqrt (by linarith)
  have hDsq : D ^ 2 = 4 - t₂ := Real.sq_sqrt (by linarith)
  have hdiff : (A + D) * (A - D) = t₂ - t₁ := by nlinarith
  have ham : (A + D) ^ 2 ≤ 16 - 2 * (t₁ + t₂) := by
    nlinarith [sq_nonneg (A - D)]
  have hpos : 0 < 16 - 2 * (t₁ + t₂) := lt_of_lt_of_le (sq_pos_of_pos hAD_pos) ham
  refine ⟨hpos, ?_⟩
  have hsq_eq : (t₂ - t₁) ^ 2 = (A + D) ^ 2 * (A - D) ^ 2 := by
    rw [← hdiff]; ring
  rw [hsq_eq]
  exact mul_le_mul_of_nonneg_right ham (sq_nonneg _)

theorem dual_thomson_neumann_flow_telescoping
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A D : H →ₗ[ℝ] H) (f : ℕ → H) (g : H) (K : ℕ)
    (h0 : A (f 0) = g)
    (hrec : ∀ k < K, A (f (k + 1)) = -D (f k))
    {β : ℝ} (hβ : β ≠ 0) :
    let f_tot : H := ∑ k ∈ Finset.range (K + 1), (β ^ k)⁻¹ • f k
    β • A f_tot + D f_tot = β • g + (β ^ K)⁻¹ • D (f K) := by
  intro f_tot
  have hA : β • A f_tot = ∑ k ∈ Finset.range (K + 1), (β * (β ^ k)⁻¹) • A (f k) := by
    dsimp only [f_tot]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_smul]
  have hD : D f_tot = ∑ k ∈ Finset.range (K + 1), (β ^ k)⁻¹ • D (f k) := by
    dsimp only [f_tot]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul]
  rw [hA, hD]
  rw [Finset.sum_range_succ' (fun k => (β * (β ^ k)⁻¹) • A (f k)) K]
  rw [Finset.sum_range_succ (fun k => (β ^ k)⁻¹ • D (f k)) K]
  have hzero : (β * (β ^ 0)⁻¹) • A (f 0) = β • g := by
    simp [h0]
  have hcancel : (∑ k ∈ Finset.range K, (β * (β ^ (k + 1))⁻¹) • A (f (k + 1))) +
      (∑ k ∈ Finset.range K, (β ^ k)⁻¹ • D (f k)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hpow : β * (β ^ (k + 1))⁻¹ = (β ^ k)⁻¹ := by
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
    rw [hpow, hrec k hk_lt, smul_neg, neg_add_cancel]
  rw [hzero]
  have hre : ((∑ k ∈ Finset.range K, (β * (β ^ (k + 1))⁻¹) • A (f (k + 1))) + β • g) +
      ((∑ k ∈ Finset.range K, (β ^ k)⁻¹ • D (f k)) + (β ^ K)⁻¹ • D (f K)) =
      ((∑ k ∈ Finset.range K, (β * (β ^ (k + 1))⁻¹) • A (f (k + 1))) +
        (∑ k ∈ Finset.range K, (β ^ k)⁻¹ • D (f k))) + (β • g + (β ^ K)⁻¹ • D (f K)) := by
    abel
  rw [hre, hcancel, zero_add]

end SharpDualThomsonCollapse

section SharpContinuumAndUVRG

private lemma sum_inv_sq_linear_le_gen {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (K : ℕ) :
    ∑ j ∈ Finset.range K, 1 / (A + δ * (j : ℝ)) ^ 2 ≤ 1 / A ^ 2 + 1 / (δ * A) := by
  cases K with
  | zero => simp; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have htele : ∀ j : ℕ, 1 / (A + δ * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
        (1 / δ) * (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) := fun j => by
      have ha : 0 < A + δ * (j : ℝ) := by positivity
      have hb : 0 < A + δ * ((j + 1 : ℕ) : ℝ) := by positivity
      have hdiff : (A + δ * ((j + 1 : ℕ) : ℝ)) - (A + δ * (j : ℝ)) = δ := by push_cast; ring
      have hrhs : (1 / δ) * (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) =
          1 / ((A + δ * (j : ℝ)) * (A + δ * ((j + 1 : ℕ) : ℝ))) := by
        field_simp [hδ.ne', ha.ne', hb.ne']; linarith
      rw [hrhs]
      exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
    have hsum : ∑ j ∈ Finset.range m, 1 / (A + δ * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (δ * A) := by
      calc ∑ j ∈ Finset.range m, 1 / (A + δ * ((j + 1 : ℕ) : ℝ)) ^ 2
          ≤ ∑ j ∈ Finset.range m,
              (1 / δ) * (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun j _ => htele j
        _ = (1 / δ) * ∑ j ∈ Finset.range m,
              (1 / (A + δ * (j : ℝ)) - 1 / (A + δ * ((j + 1 : ℕ) : ℝ))) := (Finset.mul_sum ..).symm
        _ = (1 / δ) * (1 / (A + δ * (0 : ℝ)) - 1 / (A + δ * (m : ℝ))) := by
            congr 1
            have h := Finset.sum_range_sub' (fun j => 1 / (A + δ * (j : ℝ))) m
            simpa using h
        _ ≤ (1 / δ) * (1 / A) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp only [mul_zero, add_zero, sub_le_self_iff]
            positivity
        _ = 1 / (δ * A) := by ring
    linarith

private lemma neg_log_one_sub_bounds_gen {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  have hlo : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos h1mx]
  have hhi : -(x + 2 * x ^ 2) ≤ Real.log (1 - x) := by
    rw [Real.le_log_iff_exp_le h1mx]
    have hexp_lo : 1 + x + 2 * x ^ 2 ≤ Real.exp (x + 2 * x ^ 2) := by
      linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
    have hprod : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith
    have hinv : Real.exp (-(x + 2 * x ^ 2)) * (1 + x + 2 * x ^ 2) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hexp_lo (Real.exp_pos (-(x + 2 * x ^ 2))).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    nlinarith [Real.exp_pos (-(x + 2 * x ^ 2))]
  exact ⟨by linarith, by linarith⟩

end SharpContinuumAndUVRG

section CertifiedConcreteCollapse

lemma su2_cAF_enclosure :
    (103 / 100 : ℝ) < 44 * Real.log 2 / (3 * Real.pi ^ 2) ∧
    44 * Real.log 2 / (3 * Real.pi ^ 2) < 10302 / 10000 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hlog_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log 2 < 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hpi2_lo : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

lemma su2_two_loop_4D2_enclosure :
    (16 / 100 : ℝ) <
      4 * (2 * (4 : ℝ) ^ 2 * afBeta1 YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) ∧
    4 * (2 * (4 : ℝ) ^ 2 * afBeta1 YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) <
      164 / 1000 := by
  have heq : 2 * (4 : ℝ) ^ 2 * afBeta1 YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2 =
      su2B1Step := by
    unfold afBeta1 su2B1Step
    have hca : YMMassGap.ContinuumTarget.Assembly.su2Gauge.ca = 2 := rfl
    rw [hca]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  rw [heq]
  rcases su2_2loop_step_constants with ⟨_, _, _, hb1_lo, hb1_hi⟩
  constructor <;> linarith

end CertifiedConcreteCollapse

end YMMassGap.ScaleAnomaly
