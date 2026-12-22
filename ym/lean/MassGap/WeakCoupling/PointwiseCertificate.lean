module

public import MassGap.WeakCoupling.LargeCoupling

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma exists_indexed_partition (V : Config4 L T → Set (Config4 L T)) (hV : ∀ U, IsOpen (V U))
    (mem : ∀ U, U ∈ V U) :
    ∃ (n : ℕ) (p : Fin n → Config4 L T) (χ : Fin n → Config4 L T → ℝ)
      (Dχ : Fin n → Direction L T → Config4 L T → ℝ),
      (∀ a i, HasLinkLeftDeriv i.1 i.2 (χ a) (Dχ a i)) ∧ (∀ U, ∑ a, χ a U ^ 2 = 1) ∧
        ∀ a U, U ∉ V (p a) → χ a U = 0 := by
  obtain ⟨t, χ, Dχ, hχ, one, out⟩ := exists_square_partition V hV mem
  refine ⟨Fintype.card t, fun a => ((Fintype.equivFin t).symm a).1,
    fun a => χ ((Fintype.equivFin t).symm a), fun a => Dχ ((Fintype.equivFin t).symm a),
    fun a i => hχ _ i, fun U => ?_, fun a U h => out _ U h⟩
  rw [← one U]
  exact Equiv.sum_comp (Fintype.equivFin t).symm fun a => χ a U ^ 2

theorem pointwise_certificate (A : SmoothAction L T) (N : Finset (Direction L T))
    {H : Direction L T → Direction L T → Config4 L T → ℝ} (cH : ∀ j k, Continuous (H j k))
    {w : Direction L T → ℝ} (hw : ∀ j, 0 ≤ w j)
    (support : ∀ j k U, w j = 0 ∨ w k = 0 → H j k U = 0) {δ c₀ M : ℝ} (hδ : 0 < δ) (hc : 0 < c₀)
    (lower : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      -M * ∑ j, w j * v j ^ 2 ≤ ∑ j, ∑ k, H j k U * v j * v k)
    (rest : ∀ U : Config4 L T, (∀ i ∈ N, A.D1 i U = 0) →
      ∃ P : Direction L T → Direction L T → ℝ, (∀ i ∈ N, ∀ k ∈ N, P i k = P k i) ∧
        (∀ i ∈ N, ∀ k ∈ N, ∑ l ∈ N, P i l * P l k = P i k) ∧
        ∀ v : Direction L T → ℝ, c₀ * ∑ j, w j * v j ^ 2 ≤ ∑ j, ∑ k, H j k U * v j * v k +
          δ * (∑ j, w j * v j ^ 2) * -∑ i ∈ N, ∑ k ∈ N, P i k * A.D2 i k U) :
    ∃ b₀ : ℝ, ∀ b, b₀ ≤ b → ∃ (n : ℕ) (χ : Fin n → Config4 L T → ℝ)
      (Dχ Y DY : Fin n → Direction L T → Config4 L T → ℝ),
      (∀ a i, HasLinkLeftDeriv i.1 i.2 (χ a) (Dχ a i)) ∧
      (∀ a i, HasLinkLeftDeriv i.1 i.2 (Y a i) (DY a i)) ∧
      (∀ U, ∑ a, χ a U ^ 2 = 1) ∧
      ∀ (U : Config4 L T) (v : Direction L T → ℝ), b * c₀ / 2 * ∑ j, w j * v j ^ 2 ≤
        δ * (∑ j, w j * v j ^ 2) * patchedGain (A.scale b) N χ Dχ Y DY U +
          ∑ j, ∑ k, b * H j k U * v j * v k := by
  choose P V b₁ hV mem near using exists_local_bound A N cH hw support hδ hc lower rest
  obtain ⟨n, p, χ, Dχ, hχ, one, out⟩ := exists_indexed_partition V hV mem
  have cE : Continuous fun U => ∑ i ∈ N, ∑ a, Dχ a i U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => (hχ a i).2.1.pow 2
  obtain ⟨C, hC⟩ : ∃ C, ∀ U, ∑ i ∈ N, ∑ a, Dχ a i U ^ 2 ≤ C := by
    obtain ⟨W, _, top⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Config4 L T))
      cE.continuousOn
    exact ⟨_, fun U => top (Set.mem_univ U)⟩
  refine ⟨max (4 * (δ * C) / c₀) (∑ a, |b₁ (p a)|), fun b hb => ⟨n, χ, Dχ,
    fun a i => steer (A.scale b) N (P (p a)) i,
    fun a i U => -∑ k ∈ N, P (p a) i k * (A.scale b).D2 i k U, hχ,
    fun a i => steer_deriv (A.scale b) N (P (p a)) i i, one, fun U v => ?_⟩⟩
  have large : 4 * (δ * C) ≤ b * c₀ := (div_le_iff₀ hc).mp ((le_max_left _ _).trans hb)
  have each : ∀ a, b₁ (p a) ≤ b := fun a =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun a => |b₁ (p a)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans ((le_max_right _ _).trans hb))
  have shape : patchedGain (A.scale b) N χ Dχ (fun a i => steer (A.scale b) N (P (p a)) i)
      (fun a i U => -∑ k ∈ N, P (p a) i k * (A.scale b).D2 i k U) U = ∑ a, χ a U ^ 2 *
      (b ^ 2 * forceGain A N (P (p a)) U + b * bendGain A N (P (p a)) U) -
        ∑ i ∈ N, ∑ a, Dχ a i U ^ 2 := by
    unfold patchedGain
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, scaled_gain]
  have form : ∑ j, ∑ k, b * H j k U * v j * v k = b * ∑ j, ∑ k, H j k U * v j * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hW : 0 ≤ ∑ j, w j * v j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have piece : ∀ a, χ a U ^ 2 * (3 / 4 * (b * c₀) * ∑ j, w j * v j ^ 2) ≤
      χ a U ^ 2 * (δ * (∑ j, w j * v j ^ 2) *
        (b ^ 2 * forceGain A N (P (p a)) U + b * bendGain A N (P (p a)) U) +
          b * ∑ j, ∑ k, H j k U * v j * v k) := by
    intro a
    by_cases h : U ∈ V (p a)
    · exact mul_le_mul_of_nonneg_left (near (p a) b (each a) U h v) (sq_nonneg _)
    · rw [out a U h]; simp
  have total := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) => piece a
  rw [← Finset.sum_mul, one U, one_mul] at total
  simp_rw [mul_add (χ _ U ^ 2) (δ * _ * _) _] at total
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, one U, one_mul] at total
  have factor : ∑ a, χ a U ^ 2 * (δ * (∑ j, w j * v j ^ 2) *
      (b ^ 2 * forceGain A N (P (p a)) U + b * bendGain A N (P (p a)) U)) =
      δ * (∑ j, w j * v j ^ 2) * ∑ a, χ a U ^ 2 *
        (b ^ 2 * forceGain A N (P (p a)) U + b * bendGain A N (P (p a)) U) :=
    Eq.trans (Finset.sum_congr rfl fun a _ => by ring) (Finset.mul_sum _ _ _).symm
  rw [factor] at total
  have cost := mul_le_mul_of_nonneg_left (hC U) (mul_nonneg hδ.le hW)
  have room := mul_le_mul_of_nonneg_right large hW
  rw [shape, form, mul_sub]
  linarith

lemma continuous_patchedGain (B : SmoothAction L T) {ι : Type*} [Fintype ι]
    (N : Finset (Direction L T)) {χ : ι → Config4 L T → ℝ}
    {Dχ Y DY : ι → Direction L T → Config4 L T → ℝ}
    (hχ : ∀ a i, HasLinkLeftDeriv i.1 i.2 (χ a) (Dχ a i))
    (hY : ∀ a i, HasLinkLeftDeriv i.1 i.2 (Y a i) (DY a i)) :
    Continuous (patchedGain B N χ Dχ Y DY) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    (((hχ a i).1.pow 2).mul (((hY a i).2.1.sub ((B.h1 i).2.1.mul (hY a i).1)).sub
      ((hY a i).1.pow 2))).sub ((hχ a i).2.1.pow 2)

theorem box_of_certificate (B : SmoothAction L T) {ι : Type*} [Fintype ι]
    (N : Finset (Direction L T)) {G : Direction L T → Direction L T → Config4 L T → ℝ}
    (cG : ∀ j k, Continuous (G j k)) {w : Direction L T → ℝ} (hw : ∀ j, 0 ≤ w j) {δ κ : ℝ}
    (hδ : 0 ≤ δ) {χ : ι → Config4 L T → ℝ} {Dχ Y DY : ι → Direction L T → Config4 L T → ℝ}
    (hχ : ∀ a i, HasLinkLeftDeriv i.1 i.2 (χ a) (Dχ a i))
    (hY : ∀ a i, HasLinkLeftDeriv i.1 i.2 (Y a i) (DY a i)) (one : ∀ U, ∑ a, χ a U ^ 2 = 1)
    (point : ∀ (U : Config4 L T) (v : Direction L T → ℝ), κ * ∑ j, w j * v j ^ 2 ≤
      δ * (∑ j, w j * v j ^ 2) * patchedGain B N χ Dχ Y DY U + ∑ j, ∑ k, G j k U * v j * v k)
    (f : Direction L T → Config4 L T → ℝ) (Df : Direction L T → Direction L T → Config4 L T → ℝ)
    (hf : ∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) :
    κ * ∫ U, (∑ j, w j * f j U ^ 2) * Real.exp (-B.S U) ∂configHaar4 L T ≤
      ∫ U, (δ * ∑ j, w j * ∑ i ∈ N, Df i j U ^ 2 + ∑ j, ∑ k, G j k U * f j U * f k U) *
        Real.exp (-B.S U) ∂configHaar4 L T := by
  have cgain := continuous_patchedGain B N hχ hY
  have cw : Continuous fun U => Real.exp (-B.S U) :=
    Real.continuous_exp.comp (B.h1 (default, 0)).1.neg
  have cf : ∀ j, Continuous (f j) := fun j => (hf (default, 0) j).1
  have cD : ∀ i j, Continuous (Df i j) := fun i j => (hf i j).2.1
  have escape : ∀ j, δ * w j * ∫ U, patchedGain B N χ Dχ Y DY U * f j U ^ 2 *
      Real.exp (-B.S U) ∂configHaar4 L T ≤ δ * w j * ∫ U, (∑ i ∈ N, Df i j U ^ 2) *
        Real.exp (-B.S U) ∂configHaar4 L T := fun j =>
    mul_le_mul_of_nonneg_left (patched_escape B N hχ one hY fun i => hf i j)
      (mul_nonneg hδ (hw j))
  have total := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Direction L T))) => escape j
  simp_rw [← integral_const_mul] at total
  have c1 : ∀ j, Continuous fun U => δ * w j * (patchedGain B N χ Dχ Y DY U * f j U ^ 2 *
      Real.exp (-B.S U)) := fun j => continuous_const.mul ((cgain.mul ((cf j).pow 2)).mul cw)
  have c2 : ∀ j, Continuous fun U => δ * w j * ((∑ i ∈ N, Df i j U ^ 2) *
      Real.exp (-B.S U)) := fun j =>
    continuous_const.mul ((continuous_finsetSum _ fun i _ => (cD i j).pow 2).mul cw)
  have c3 : Continuous fun U => (∑ j, ∑ k, G j k U * f j U * f k U) * Real.exp (-B.S U) :=
    (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      ((cG j k).mul (cf j)).mul (cf k)).mul cw
  have c4 : Continuous fun U => κ * ((∑ j, w j * f j U ^ 2) * Real.exp (-B.S U)) :=
    continuous_const.mul ((continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((cf j).pow 2)).mul cw)
  rw [← integral_sum_continuous _ c1, ← integral_sum_continuous _ c2] at total
  have s1 : Continuous fun U => ∑ j, δ * w j * (patchedGain B N χ Dχ Y DY U * f j U ^ 2 *
    Real.exp (-B.S U)) := continuous_finsetSum _ fun j _ => c1 j
  have s2 : Continuous fun U => ∑ j, δ * w j * ((∑ i ∈ N, Df i j U ^ 2) *
    Real.exp (-B.S U)) := continuous_finsetSum _ fun j _ => c2 j
  have right : ∫ U, (δ * ∑ j, w j * ∑ i ∈ N, Df i j U ^ 2 +
      ∑ j, ∑ k, G j k U * f j U * f k U) * Real.exp (-B.S U) ∂configHaar4 L T =
      ∫ U, ∑ j, δ * w j * ((∑ i ∈ N, Df i j U ^ 2) * Real.exp (-B.S U)) ∂configHaar4 L T +
      ∫ U, (∑ j, ∑ k, G j k U * f j U * f k U) * Real.exp (-B.S U) ∂configHaar4 L T := by
    rw [← integral_add (integrable_of_continuous s2) (integrable_of_continuous c3)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have left : ∫ U, κ * ((∑ j, w j * f j U ^ 2) * Real.exp (-B.S U)) ∂configHaar4 L T ≤
      ∫ U, ∑ j, δ * w j * (patchedGain B N χ Dχ Y DY U * f j U ^ 2 * Real.exp (-B.S U))
        ∂configHaar4 L T +
      ∫ U, (∑ j, ∑ k, G j k U * f j U * f k U) * Real.exp (-B.S U) ∂configHaar4 L T := by
    rw [← integral_add (integrable_of_continuous s1) (integrable_of_continuous c3)]
    refine integral_mono (integrable_of_continuous c4) (integrable_of_continuous (s1.add c3))
      fun U => ?_
    have p := mul_le_mul_of_nonneg_right (point U fun j => f j U) (Real.exp_pos (-B.S U)).le
    have e1 : ∑ j, δ * w j * (patchedGain B N χ Dχ Y DY U * f j U ^ 2 * Real.exp (-B.S U)) =
        δ * (∑ j, w j * f j U ^ 2) * patchedGain B N χ Dχ Y DY U * Real.exp (-B.S U) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    dsimp only at p ⊢
    rw [e1]
    linarith
  rw [← integral_const_mul, right]
  linarith

end YMMassGap.WeakCoupling
