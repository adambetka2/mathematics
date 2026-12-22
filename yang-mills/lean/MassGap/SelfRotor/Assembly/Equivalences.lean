module

public import MassGap.SelfRotor.Combine
public import MassGap.SelfRotor.Diagonal
public import MassGap.AxisContinuum
public import MassGap.Thermal.Periods
public import MassGap.ThermalBridge.Trajectory
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory Finset
open YMMassGap.ContinuumTarget YMMassGap.SelfRotor
open scoped BigOperators RealInnerProductSpace

namespace YMMassGap.SelfRotor.Assembly

theorem matches_iff_tendsto {K : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Matches K c ↔ Tendsto K atTop (𝓝 c) := by
  constructor
  · exact cumulant_limit
  · intro hlim
    let P₀ : ℝ := Real.sqrt c + 1
    have hP₀_pos : 0 < P₀ := by positivity
    have hP₀_sq : 0 < P₀ ^ 2 := sq_pos_of_pos hP₀_pos
    let R : ℕ → ℝ := fun n =>
      if |c - K n| = 0 then (n : ℝ)
      else min (n : ℝ) (max 0 (-Real.log (|c - K n| / P₀ ^ 2)))
    have hdiff0 : Tendsto (fun n => |c - K n|) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := c)).sub hlim
      rw [sub_self] at h1
      simpa using h1.abs
    have hR_lim : Tendsto R atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      have heps : 0 < P₀ ^ 2 * Real.exp (-max M 0) := by positivity
      have hev := hdiff0.eventually (gt_mem_nhds heps)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max M 0)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hnM : max M 0 ≤ (n : ℝ) := hN₂.trans (by exact_mod_cast hn2)
      dsimp only [R]
      split_ifs with hz
      · exact (le_max_left M 0).trans hnM
      · have hpos : 0 < |c - K n| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
        have hlt : |c - K n| < P₀ ^ 2 * Real.exp (-max M 0) := hN₁ n hn1
        have hdiv : |c - K n| / P₀ ^ 2 < Real.exp (-max M 0) := (div_lt_iff₀ hP₀_sq).mpr (by linarith)
        have hlog := Real.log_lt_log (div_pos hpos hP₀_sq) hdiv
        rw [Real.log_exp] at hlog
        have hge : max M 0 ≤ -Real.log (|c - K n| / P₀ ^ 2) := by linarith
        exact (le_max_left M 0).trans (le_min hnM (hge.trans (le_max_right _ _)))
    refine ⟨⟨fun _ => c, R, fun _ => P₀, P₀ ^ 2, 0, tendsto_const_nhds, hR_lim, ?_⟩⟩
    filter_upwards [hdiff0.eventually (gt_mem_nhds hP₀_sq)] with n hn
    have hR_nn : 0 ≤ R n := by
      dsimp only [R]
      split_ifs
      · positivity
      · exact le_min (Nat.cast_nonneg n) (le_max_left _ _)
    have ha_le : |c - K n| ≤ P₀ ^ 2 * Real.exp (-R n) := by
      dsimp only [R]
      split_ifs with hz
      · rw [hz]; positivity
      · have hpos : 0 < |c - K n| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
        have hdiv_lt : |c - K n| / P₀ ^ 2 < 1 := (div_lt_one hP₀_sq).mpr hn
        have hneg_log : 0 ≤ -Real.log (|c - K n| / P₀ ^ 2) :=
          neg_nonneg.mpr (Real.log_nonpos (div_pos hpos hP₀_sq).le hdiv_lt.le)
        have hmin_le : min (n : ℝ) (max 0 (-Real.log (|c - K n| / P₀ ^ 2))) ≤
            -Real.log (|c - K n| / P₀ ^ 2) :=
          (min_le_right _ _).trans (max_le hneg_log le_rfl)
        have hexp := Real.exp_le_exp.mpr (neg_le_neg hmin_le)
        rw [neg_neg, Real.exp_log (div_pos hpos hP₀_sq)] at hexp
        exact (div_le_iff₀ hP₀_sq).mp hexp |>.trans_eq (mul_comm _ _)
    refine ⟨⟨hR_nn, Real.sqrt c, Real.sqrt c, c - K n, 0, ?_, ?_, ?_, ?_, ha_le, ?_⟩, ?_⟩
    · exact (Real.sq_sqrt hc).symm
    · rw [abs_of_nonneg (Real.sqrt_nonneg c)]; dsimp [P₀]; linarith
    · simp only [sub_self, abs_zero]; positivity
    · rw [Real.sq_sqrt hc]; ring
    · simp only [abs_zero]; positivity
    · simp

theorem seen_iff_tendsto {a : ℕ → ℝ} {x : ℝ} :
    Seen a x ↔ Tendsto a atTop (𝓝 x) := by
  constructor
  · exact odd_limit
  · intro hlim
    let R : ℕ → ℝ := fun n =>
      if |x - a n| = 0 then (n : ℝ)
      else min (n : ℝ) (-Real.log |x - a n|)
    have hdiff0 : Tendsto (fun n => |x - a n|) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := x)).sub hlim
      rw [sub_self] at h1
      simpa using h1.abs
    have hR_lim : Tendsto R atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdiff0.eventually (gt_mem_nhds (Real.exp_pos (-M))))
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge M
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hnM : M ≤ (n : ℝ) := hN₂.trans (by exact_mod_cast hn2)
      dsimp only [R]
      split_ifs with hz
      · exact hnM
      · have hpos : 0 < |x - a n| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
        have hlog := Real.log_lt_log hpos (hN₁ n hn1)
        rw [Real.log_exp] at hlog
        exact le_min hnM (by linarith)
    refine ⟨⟨fun _ => x, R, 1, 0, tendsto_const_nhds, hR_lim, ?_⟩⟩
    filter_upwards [hdiff0.eventually (gt_mem_nhds zero_lt_one)] with n _
    simp only [pow_zero, mul_one, one_mul]
    dsimp only [R]
    split_ifs with hz
    · rw [hz]; exact (Real.exp_pos _).le
    · have hpos : 0 < |x - a n| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
      have hexp := Real.exp_le_exp.mpr (neg_le_neg (min_le_right (n : ℝ) (-Real.log |x - a n|)))
      rwa [neg_neg, Real.exp_log hpos] at hexp

theorem odd_test_iff_opNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} {d : ℝ} (hd : 0 ≤ d) :
    (∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, Seen a ⟪y, A x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d) ↔ ‖A‖ ≤ d := by
  constructor
  · exact odd_bound hd
  · intro hA x y hx hy
    refine ⟨fun _ => ⟪y, A x⟫, seen_iff_tendsto.mpr tendsto_const_nhds,
      Eventually.frequently (Eventually.of_forall fun _ => ?_)⟩
    calc
      |⟪y, A x⟫| ≤ ‖y‖ * ‖A x‖ := abs_real_inner_le_norm y (A x)
      _ ≤ ‖y‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg y)
      _ = ‖A‖ := by rw [hx, hy]; ring
      _ ≤ d := hA

theorem drops_exact_iff_sparse {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Sector H) (x : H) (Δ : ℝ) :
    Drops (fun t _ => diag S x t) Δ ↔ S.Sparse x Δ := by
  constructor
  · exact drop_support S x (fun t _ => (matches_iff_tendsto (S.nonneg x (le_of_lt ‹0 < t›))).mpr
      tendsto_const_nhds)
  · intro hsp
    have hsupp := S.support_of_sparse hsp
    refine ⟨1, zero_lt_one, Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine Eventually.frequently (Eventually.of_forall fun _ => ?_)
    have h1 : diag S x (t + 1) ≤ Real.exp (-Δ * 1) * diag S x t := by
      rw [diag, diag, S.laplace x (by linarith), S.laplace x ht.le, ← integral_const_mul]
      refine integral_mono_ae (S.integrable x (by linarith)) ((S.integrable x ht.le).const_mul _) ?_
      filter_upwards [hsupp] with p hp
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    exact h1

theorem drops_of_sparse_lt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Sector H) {x : H} (hx : x ≠ 0) {K : ℝ → ℕ → ℝ} {Δ Δ' : ℝ}
    (hm : ∀ t > 0, Matches (K t) (diag S x t))
    (hsp : S.Sparse x Δ) (hΔ' : Δ' < Δ) :
    Drops K Δ' := by
  have hsupp := S.support_of_sparse hsp
  refine ⟨1, zero_lt_one, Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hpos : 0 < diag S x t := S.positive hx ht.le
  have hstep : diag S x (t + 1) ≤ Real.exp (-Δ) * diag S x t := by
    rw [diag, diag, S.laplace x (by linarith), S.laplace x ht.le, ← integral_const_mul]
    refine integral_mono_ae (S.integrable x (by linarith)) ((S.integrable x ht.le).const_mul _) ?_
    filter_upwards [hsupp] with p hp
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hstrict : diag S x (t + 1) < Real.exp (-Δ' * 1) * diag S x t := by
    have hexp : Real.exp (-Δ) < Real.exp (-Δ' * 1) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact hstep.trans_lt (mul_lt_mul_of_pos_right hexp hpos)
  have hlim1 := cumulant_limit (hm (t + 1) (by linarith))
  have hlim2 := (cumulant_limit (hm t ht)).const_mul (Real.exp (-Δ' * 1))
  have hdiff := hlim2.sub hlim1
  refine Eventually.frequently ?_
  filter_upwards [hdiff.eventually_const_lt (sub_pos.mpr hstrict)] with n hn
  linarith

def adjointShift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y z : H) : H :=
  y - (1 / 8 : ℝ) • z

def adjointPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y z v w : H) : ℝ :=
  ⟪adjointShift y z, adjointShift v w⟫ - ⟪z, w⟫ / 64

theorem adjoint_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y z v w : H) :
    adjointPair y z v w = ⟪y, v⟫ - (⟪y, w⟫ + ⟪z, v⟫) / 8 := by
  simp only [adjointPair, adjointShift, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem adjoint_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y z v w : H) (mag : ℝ) (ward : ⟪y, w⟫ + ⟪z, v⟫ = 8 * mag) :
    ⟪y, v⟫ - mag = adjointPair y z v w := by
  rw [adjoint_expand, ward]; ring

theorem adjoint_pair_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y u z v r w : H} {M δ : ℝ}
    (h : Leg y u z M δ) (k : Leg v r w M δ) (hδ : δ ≤ 1) :
    |adjointPair y z v w - adjointPair u z r w| ≤ (13 / 4 : ℝ) * M ^ 2 * δ := by
  have hm : 0 ≤ M := (norm_nonneg y).trans h.size
  have ht : 0 ≤ δ * M := (norm_nonneg _).trans h.tail
  have hsy : ‖adjointShift y z‖ ≤ (9 / 8 : ℝ) * M := by
    have hle := norm_sub_le y ((1 / 8 : ℝ) • z)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hle
    unfold adjointShift
    linarith [h.size, h.field]
  have hsv : ‖adjointShift v w‖ ≤ (9 / 8 : ℝ) * M := by
    have hle := norm_sub_le v ((1 / 8 : ℝ) • w)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hle
    unfold adjointShift
    linarith [k.size, k.field]
  have htail_y : ‖adjointShift y z - adjointShift u z‖ ≤ δ * M := by
    rw [adjointShift, adjointShift, sub_sub_sub_cancel_right]
    exact h.tail
  have htail_v : ‖adjointShift v w - adjointShift r w‖ ≤ δ * M := by
    rw [adjointShift, adjointShift, sub_sub_sub_cancel_right]
    exact k.tail
  have hsu : ‖adjointShift u z‖ ≤ (17 / 8 : ℝ) * M := by
    have hle := norm_sub_norm_le (adjointShift u z) (adjointShift y z)
    rw [norm_sub_rev] at hle
    linarith [htail_y, hsy, mul_le_mul_of_nonneg_right hδ hm]
  have h1 := (abs_real_inner_le_norm (adjointShift y z - adjointShift u z)
      (adjointShift v w)).trans
    (mul_le_mul htail_y hsv (norm_nonneg _) ht)
  have h2 := (abs_real_inner_le_norm (adjointShift u z)
      (adjointShift v w - adjointShift r w)).trans
    (mul_le_mul hsu htail_v (norm_nonneg _) (by positivity))
  rw [show adjointPair y z v w - adjointPair u z r w =
      ⟪adjointShift y z - adjointShift u z, adjointShift v w⟫ +
        ⟪adjointShift u z, adjointShift v w - adjointShift r w⟫ by
      rw [adjointPair, adjointPair, inner_sub_left, inner_sub_right]; ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

abbrev H2 : Type := lp (fun _ : ℕ => ℂ) 2

def e2 (k : ℕ) : H2 := lp.single (2 : ENNReal) k (1 : ℂ)

lemma e2_apply (k j : ℕ) : (e2 k : ℕ → ℂ) j = if j = k then 1 else 0 := by
  simp [e2, lp.single_apply, Pi.single_apply]

lemma norm_e2 (k : ℕ) : ‖e2 k‖ = 1 := by
  simp [e2, lp.norm_single]

lemma inner_e2_left (k : ℕ) (x : H2) : inner ℂ (e2 k) x = x k := by
  rw [lp.inner_eq_tsum]
  have h : (fun j : ℕ => inner ℂ ((e2 k : ℕ → ℂ) j) (x j)) =
      fun j => if j = k then x k else 0 := by
    ext j
    rw [e2_apply]
    split_ifs with hj
    · subst hj; simp
    · simp
  rw [h, tsum_ite_eq]

lemma l2_norm_sq_eq_tsum (x : H2) : ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) x
  simpa [ENNReal.toReal_ofNat] using h

lemma l2_summable_norm_sq (x : H2) : Summable (fun k : ℕ => ‖x k‖ ^ 2) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at h
  simpa [ENNReal.toReal_ofNat] using h

private lemma summable_inv_succ_sq : Summable (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) := by
  have h := (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective
  refine h.congr fun k => ?_
  simp only [Function.comp_def, Nat.cast_succ, div_pow, one_pow]

theorem exists_baire_locallyTotal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : Gauge} {S : Sector H} (F : Fields g S) :
    ∃ A : H2 →L[ℂ] H, LocallyTotal A ∧
      ∀ k : ℕ, ∃ (c : ℝ) (w : H), 0 < c ∧ w ∈ states F.Φ F.vacuum ∧ A (e2 k) = (c : ℂ) • w := by
  have : TopologicalSpace.SeparableSpace H := F.separable
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hne : (states F.Φ F.vacuum).Nonempty := ⟨S.Ω, 0, Fin.elim0, Fin.elim0, rfl⟩
  have : Nonempty (states F.Φ F.vacuum) := hne.to_subtype
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq (states F.Φ F.vacuum)
  let c : ℕ → ℝ := fun k => 1 / (((k : ℝ) + 1) * (‖(seq k : H)‖ + 1))
  let u : ℕ → H := fun k => (c k : ℂ) • (seq k : H)
  have hc_pos : ∀ k, 0 < c k := fun k => by dsimp [c]; positivity
  have hu_norm : ∀ k, ‖u k‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    dsimp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le]
    dsimp only [c]
    have hden : 0 < ‖(seq k : H)‖ + 1 := by positivity
    have h1 : ‖(seq k : H)‖ ≤ ‖(seq k : H)‖ + 1 := by linarith
    calc
      1 / (((k : ℝ) + 1) * (‖(seq k : H)‖ + 1)) * ‖(seq k : H)‖
          = (1 / ((k : ℝ) + 1)) * (‖(seq k : H)‖ / (‖(seq k : H)‖ + 1)) := by field_simp
      _ ≤ (1 / ((k : ℝ) + 1)) * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one hden).mpr h1) (by positivity)
      _ = 1 / ((k : ℝ) + 1) := mul_one _
  have hu_sq_sum : Summable (fun k : ℕ => ‖u k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => pow_le_pow_left₀ (norm_nonneg _) (hu_norm k) 2) summable_inv_succ_sq
  let C : ℝ := Real.sqrt (∑' k : ℕ, ‖u k‖ ^ 2)
  have hterm_sum : ∀ x : H2, Summable (fun k : ℕ => ‖x k • u k‖) := by
    intro x
    have h1 : Summable (fun k : ℕ => (‖x k‖ ^ 2 + ‖u k‖ ^ 2) / 2) :=
      ((l2_summable_norm_sq x).add hu_sq_sum).div_const 2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h1
    rw [norm_smul]
    nlinarith [sq_nonneg (‖x k‖ - ‖u k‖)]
  have hbound : ∀ x : H2, ‖∑' k : ℕ, x k • u k‖ ≤ C * ‖x‖ := by
    intro x
    have h1 : ‖∑' k : ℕ, x k • u k‖ ≤ ∑' k : ℕ, ‖x k • u k‖ :=
      norm_tsum_le_tsum_norm (hterm_sum x)
    have h2 : ∑' k : ℕ, ‖x k • u k‖ ≤ C * ‖x‖ := by
      have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, ‖x k • u k‖ ≤ C * ‖x‖ := by
        intro s
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖u k‖) (fun k => ‖x k‖)
        have hsu : ∑ k ∈ s, ‖u k‖ ^ 2 ≤ ∑' k : ℕ, ‖u k‖ ^ 2 :=
          hu_sq_sum.sum_le_tsum s (fun _ _ => sq_nonneg _)
        have hsx : ∑ k ∈ s, ‖x k‖ ^ 2 ≤ ∑' k : ℕ, ‖x k‖ ^ 2 :=
          (l2_summable_norm_sq x).sum_le_tsum s (fun _ _ => sq_nonneg _)
        rw [← l2_norm_sq_eq_tsum x] at hsx
        have hprod : (∑ k ∈ s, ‖u k‖ * ‖x k‖) ^ 2 ≤ (C * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
          exact hcs.trans (mul_le_mul hsu hsx (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (tsum_nonneg fun _ => sq_nonneg _))
        have hsq := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp hprod
        refine le_trans (le_of_eq ?_) hsq
        refine Finset.sum_congr rfl fun k _ => by rw [norm_smul, mul_comm]
      exact (hterm_sum x).tsum_le_of_sum_le hfin
    exact h1.trans h2
  let fLin : H2 →ₗ[ℂ] H :=
    { toFun := fun x => ∑' k : ℕ, x k • u k
      map_add' := fun x y => by
        have hx := (hterm_sum x).of_norm
        have hy := (hterm_sum y).of_norm
        simpa [add_smul] using hx.tsum_add hy
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        exact ((hterm_sum x).of_norm).tsum_const_smul a }
  let A : H2 →L[ℂ] H := fLin.mkContinuous C hbound
  have hAe : ∀ k : ℕ, A (e2 k) = u k := by
    intro k
    change ∑' j : ℕ, (e2 k : ℕ → ℂ) j • u j = u k
    have h : (fun j : ℕ => (e2 k : ℕ → ℂ) j • u j) = fun j => if j = k then u k else 0 := by
      ext j
      rw [e2_apply]
      split_ifs with hj
      · subst hj; simp
      · simp
    rw [h, tsum_ite_eq]
  have hdense : DenseRange A := by
    have hseq_mem : ∀ k : ℕ, (seq k : H) ∈ Set.range A := by
      intro k
      refine ⟨((c k : ℂ)⁻¹) • e2 k, ?_⟩
      rw [map_smul, hAe k]
      change ((c k : ℂ)⁻¹) • ((c k : ℂ) • (seq k : H)) = (seq k : H)
      rw [smul_smul]
      have hne0 : (c k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_pos k).ne'
      simp [inv_mul_cancel₀ hne0]
    have hstates_sub : states F.Φ F.vacuum ⊆ closure (Set.range A) := by
      intro w hw
      have hcl : (⟨w, hw⟩ : states F.Φ F.vacuum) ∈ closure (Set.range seq) :=
        hseq_dense ⟨w, hw⟩
      rw [Metric.mem_closure_iff] at hcl ⊢
      intro ε hε
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcl ε hε
      exact ⟨(seq k : H), hseq_mem k, hk⟩
    have hspan_sub : (Submodule.span ℂ (states F.Φ F.vacuum) : Set H) ⊆ closure (Set.range A) := by
      have hcl_sub : (Submodule.span ℂ (states F.Φ F.vacuum) : Set H) ⊆
          (Submodule.topologicalClosure (LinearMap.range A.toLinearMap) : Set H) := by
        rw [SetLike.coe_subset_coe, Submodule.span_le]
        exact hstates_sub
      exact hcl_sub
    intro x
    have hx := F.cyclic x
    exact closure_minimal hspan_sub isClosed_closure hx
  refine ⟨A, locallyTotal_of_dense hdense, fun k => ⟨c k, (seq k : H), hc_pos k, (seq k).2, hAe k⟩⟩

def gap0E (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1 / (k : ℝ)

lemma gap0E_nonneg (k : ℕ) : 0 ≤ gap0E k := by
  unfold gap0E; split_ifs <;> positivity

lemma gap0E_zero : gap0E 0 = 0 := by simp [gap0E]

lemma gap0E_succ (k : ℕ) : gap0E (k + 1) = 1 / ((k : ℝ) + 1) := by
  simp [gap0E]

def gap0Mom (k : ℕ) : X :=
  fun i => if i = 0 then gap0E k else 0

lemma gap0Mom_forward (k : ℕ) : Forward (gap0Mom k) := by
  refine ⟨by simp [gap0Mom, gap0E_nonneg], ?_⟩
  simp [mink, gap0Mom, sign]
  exact mul_self_nonneg _

lemma mink_gap0Mom (k : ℕ) (a : X) : mink (gap0Mom k) a = gap0E k * a 0 := by
  simp [mink, gap0Mom, sign]

lemma continuous_mink (a : X) : Continuous (fun p : X => mink p a) := by
  unfold mink
  fun_prop

lemma ae_smul_dirac_iff {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {c : ENNReal} {a : α} {p : α → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂(c • Measure.dirac a), p x) ↔ c = 0 ∨ p a := by
  rw [ae_iff, smul_apply, smul_eq_mul]
  have hc : {x | ¬ p x} = {x | p x}ᶜ := rfl
  rw [hc, Measure.dirac_apply' _ hp.compl]
  by_cases hpa : p a
  · simp [hpa]
  · simp [hpa]

def l2Mul (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) : H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun k => c k * x k, by
          rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
          simp only [ENNReal.toReal_ofNat, Real.rpow_two]
          refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
            (l2_summable_norm_sq x)
          rw [norm_mul, mul_pow]
          have h1 : ‖c k‖ ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hc k) 2; simpa using this
          nlinarith [sq_nonneg ‖x k‖]⟩
      map_add' := fun x y => by ext k; simp [mul_add]
      map_smul' := fun a x => by ext k; simp [mul_left_comm] }
    1
    (fun x => by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [l2_norm_sq_eq_tsum, l2_norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k => ?_) (l2_summable_norm_sq _) (l2_summable_norm_sq x)
      change ‖c k * x k‖ ^ 2 ≤ ‖x k‖ ^ 2
      rw [norm_mul, mul_pow]
      have h1 : ‖c k‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hc k) 2; simpa using this
      nlinarith [sq_nonneg ‖x k‖])

lemma l2Mul_apply (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (x : H2) (k : ℕ) :
    (l2Mul c hc x : ℕ → ℂ) k = c k * x k := rfl

lemma l2Mul_norm_sub_sq (c d : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (hd : ∀ k, ‖d k‖ ≤ 1)
    (x : H2) :
    ‖l2Mul c hc x - l2Mul d hd x‖ ^ 2 = ∑' k : ℕ, ‖c k - d k‖ ^ 2 * ‖x k‖ ^ 2 := by
  rw [l2_norm_sq_eq_tsum]
  congr 1; ext k
  change ‖c k * x k - d k * x k‖ ^ 2 = _
  rw [← sub_mul, norm_mul, mul_pow]

def l2Unit (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ = 1) : H2 ≃ₗᵢ[ℂ] H2 where
  toLinearEquiv :=
    { toFun := l2Mul c (fun k => (hc k).le)
      invFun := l2Mul (fun k => starRingEnd ℂ (c k)) (fun k => by rw [Complex.norm_conj, hc k])
      map_add' := (l2Mul c _).map_add
      map_smul' := (l2Mul c _).map_smul
      left_inv := fun x => by
        ext k
        change starRingEnd ℂ (c k) * (c k * x k) = x k
        rw [← mul_assoc, Complex.conj_mul', hc k]
        simp
      right_inv := fun x => by
        ext k
        change c k * (starRingEnd ℂ (c k) * x k) = x k
        rw [← mul_assoc, Complex.mul_conj', hc k]
        simp }
  norm_map' := fun x => by
    change ‖l2Mul c (fun k => (hc k).le) x‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [l2_norm_sq_eq_tsum, l2_norm_sq_eq_tsum]
    congr 1; ext k
    change ‖c k * x k‖ ^ 2 = ‖x k‖ ^ 2
    rw [norm_mul, hc k, one_mul]

lemma l2Unit_apply (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ = 1) (x : H2) (k : ℕ) :
    (l2Unit c hc x : ℕ → ℂ) k = c k * x k := rfl

lemma l2Unit_norm_sub_sq (c d : ℕ → ℂ) (hc : ∀ k, ‖c k‖ = 1) (hd : ∀ k, ‖d k‖ = 1) (x : H2) :
    ‖l2Unit c hc x - l2Unit d hd x‖ ^ 2 = ∑' k : ℕ, ‖c k - d k‖ ^ 2 * ‖x k‖ ^ 2 :=
  l2Mul_norm_sub_sq c d (fun k => (hc k).le) (fun k => (hd k).le) x

def gap0Law (x : H2) : Measure X :=
  Measure.sum (fun k : ℕ => ENNReal.ofReal (‖x k‖ ^ 2) • Measure.dirac (gap0Mom k))

def gap0Sector : Sector H2 where
  Ω := e2 0
  unit := norm_e2 0
  U := fun a => l2Unit (fun k => Complex.exp (Complex.I * (gap0E k * a 0 : ℂ))) (fun k => by
    simpa [mul_comm, Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (gap0E k * a 0))
  u_zero := fun x => by ext k; rw [l2Unit_apply]; simp
  u_add := fun a b x => by
    ext k
    rw [l2Unit_apply, l2Unit_apply, l2Unit_apply,
      ← mul_assoc (Complex.exp _) (Complex.exp _) (x k), ← Complex.exp_add]
    congr 2; simp [Pi.add_apply]; ring
  u_cont := fun x => by
    rw [continuous_iff_continuousAt]
    intro a₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hdom : Summable (fun k : ℕ => 4 * ‖x k‖ ^ 2) := (l2_summable_norm_sq x).mul_left 4
    have hpt : ∀ k : ℕ, Tendsto (fun a : X =>
        ‖Complex.exp (Complex.I * (gap0E k * a 0 : ℂ)) -
          Complex.exp (Complex.I * (gap0E k * a₀ 0 : ℂ))‖ ^ 2 * ‖x k‖ ^ 2)
        (𝓝 a₀) (𝓝 0) := by
      intro k
      have hc : Continuous (fun a : X =>
          ‖Complex.exp (Complex.I * (gap0E k * a 0 : ℂ)) -
            Complex.exp (Complex.I * (gap0E k * a₀ 0 : ℂ))‖ ^ 2 * ‖x k‖ ^ 2) := by
        fun_prop
      simpa using (hc.continuousAt (x := a₀)).tendsto
    have htsum : Tendsto (fun a : X =>
        ∑' k : ℕ, ‖Complex.exp (Complex.I * (gap0E k * a 0 : ℂ)) -
          Complex.exp (Complex.I * (gap0E k * a₀ 0 : ℂ))‖ ^ 2 * ‖x k‖ ^ 2)
        (𝓝 a₀) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hdom hpt (Eventually.of_forall fun a k => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖Complex.exp (Complex.I * (gap0E k * a 0 : ℂ))‖ = 1 := by
        simpa [mul_comm, Complex.ofReal_mul] using
          Complex.norm_exp_ofReal_mul_I (gap0E k * a 0)
      have h2 : ‖Complex.exp (Complex.I * (gap0E k * a₀ 0 : ℂ))‖ = 1 := by
        simpa [mul_comm, Complex.ofReal_mul] using
          Complex.norm_exp_ofReal_mul_I (gap0E k * a₀ 0)
      have hle : ‖Complex.exp (Complex.I * (gap0E k * a 0 : ℂ)) -
          Complex.exp (Complex.I * (gap0E k * a₀ 0 : ℂ))‖ ≤ 2 := by
        linarith [norm_sub_le (Complex.exp (Complex.I * (gap0E k * a 0 : ℂ)))
          (Complex.exp (Complex.I * (gap0E k * a₀ 0 : ℂ)))]
      have hsq : ‖Complex.exp (Complex.I * (gap0E k * a 0 : ℂ)) -
          Complex.exp (Complex.I * (gap0E k * a₀ 0 : ℂ))‖ ^ 2 ≤ 4 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hle 2
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        linarith
      nlinarith [sq_nonneg ‖x k‖]
    rw [tsum_zero] at htsum
    filter_upwards [htsum.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with a ha
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, l2Unit_norm_sub_sq]
    exact ha
  u_vac := fun a => by
    ext k
    rw [l2Unit_apply, e2_apply]
    split_ifs with hk
    · subst hk; simp [gap0E_zero]
    · simp
  law := gap0Law
  finite := fun x => by
    constructor
    rw [gap0Law, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (l2_summable_norm_sq x)]
    exact ENNReal.ofReal_lt_top
  cone := fun x => by
    rw [gap0Law, Measure.ae_sum_iff]
    intro k
    have hm : MeasurableSet {p : X | Forward p} := by
      have h1 : MeasurableSet {p : X | 0 ≤ p 0} :=
        measurableSet_le measurable_const (measurable_pi_apply 0)
      have h2 : MeasurableSet {p : X | 0 ≤ mink p p} := by
        have hc : Continuous (fun p : X => mink p p) := by
          unfold mink; fun_prop
        exact measurableSet_le measurable_const hc.measurable
      exact h1.inter h2
    exact (ae_smul_dirac_iff hm).mpr (Or.inr (gap0Mom_forward k))
  atom := fun x => by
    rw [inner_e2_left, Measure.real, gap0Law,
      Measure.sum_apply _ (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    have hterm : ∀ k : ℕ,
        (ENNReal.ofReal (‖x k‖ ^ 2) • Measure.dirac (gap0Mom k)) {p : X | p 0 = 0} =
        if k = 0 then ENNReal.ofReal (‖x 0‖ ^ 2) else 0 := by
      intro k
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
      by_cases hk : k = 0
      · subst hk; simp [gap0Mom, gap0E_zero]
      · have hne : gap0Mom k 0 ≠ 0 := by simp [gap0Mom, gap0E, hk]
        simp [hk, hne]
    simp_rw [hterm, tsum_ite_eq, ENNReal.toReal_ofReal (sq_nonneg _)]
  fourier := fun x a => by
    have : IsFiniteMeasure (gap0Law x) := by
      constructor
      rw [gap0Law, Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (l2_summable_norm_sq x)]
      exact ENNReal.ofReal_lt_top
    have hcont : Continuous (fun p : X => Complex.exp (Complex.I * (mink p a : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mink a)))
    have hint : Integrable (fun p : X => Complex.exp (Complex.I * (mink p a : ℂ))) (gap0Law x) := by
      refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      simp
    rw [gap0Law, integral_sum_measure hint, lp.inner_eq_tsum]
    congr 1; ext k
    rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
      integral_dirac' _ _ hcont.stronglyMeasurable]
    rw [l2Unit_apply, RCLike.inner_apply, mink_gap0Mom, Complex.real_smul, Complex.ofReal_mul]
    have hmul : (Complex.exp (Complex.I * ((gap0E k : ℂ) * (a 0 : ℂ))) * x k) *
        starRingEnd ℂ (x k) =
        (x k * starRingEnd ℂ (x k)) * Complex.exp (Complex.I * ((gap0E k : ℂ) * (a 0 : ℂ))) := by
      ring
    rw [hmul, Complex.mul_conj']
    simp
  T := fun t => l2Mul (fun k => (Real.exp (-gap0E k * max t 0) : ℂ)) (fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have h1 := gap0E_nonneg k
    have h2 : 0 ≤ max t 0 := le_max_right _ _
    nlinarith)
  t_zero := by
    ext x k
    change (Real.exp (-gap0E k * max (0 : ℝ) 0) : ℂ) * x k = x k
    simp
  t_add := fun {s t} hs ht => by
    ext x k
    change (Real.exp (-gap0E k * max (s + t) 0) : ℂ) * x k =
      (Real.exp (-gap0E k * max s 0) : ℂ) * ((Real.exp (-gap0E k * max t 0) : ℂ) * x k)
    rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  t_cont := fun x => by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hdom : Summable (fun k : ℕ => 4 * ‖x k‖ ^ 2) := (l2_summable_norm_sq x).mul_left 4
    have hpt : ∀ k : ℕ, Tendsto (fun t : ℝ =>
        ‖(Real.exp (-gap0E k * max t 0) : ℂ) - (Real.exp (-gap0E k * max t₀ 0) : ℂ)‖ ^ 2 *
          ‖x k‖ ^ 2)
        (𝓝[Ici 0] t₀) (𝓝 0) := by
      intro k
      have hc : Continuous (fun t : ℝ =>
          ‖(Real.exp (-gap0E k * max t 0) : ℂ) - (Real.exp (-gap0E k * max t₀ 0) : ℂ)‖ ^ 2 *
            ‖x k‖ ^ 2) := by
        fun_prop
      simpa using (hc.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
    have htsum : Tendsto (fun t : ℝ =>
        ∑' k : ℕ, ‖(Real.exp (-gap0E k * max t 0) : ℂ) - (Real.exp (-gap0E k * max t₀ 0) : ℂ)‖ ^ 2 *
          ‖x k‖ ^ 2)
        (𝓝[Ici 0] t₀) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hdom hpt (Eventually.of_forall fun t k => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(Real.exp (-gap0E k * max t 0) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have := gap0E_nonneg k; have := le_max_right t 0; nlinarith
      have h2 : ‖(Real.exp (-gap0E k * max t₀ 0) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have := gap0E_nonneg k; have := le_max_right t₀ 0; nlinarith
      have hle : ‖(Real.exp (-gap0E k * max t 0) : ℂ) - (Real.exp (-gap0E k * max t₀ 0) : ℂ)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith)
      have hsq : ‖(Real.exp (-gap0E k * max t 0) : ℂ) -
          (Real.exp (-gap0E k * max t₀ 0) : ℂ)‖ ^ 2 ≤ 4 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hle 2
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        linarith
      nlinarith [sq_nonneg ‖x k‖]
    rw [tsum_zero] at htsum
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htsum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, l2Mul_norm_sub_sq]
    have hlt := hball ht hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hlt
    exact hlt
  t_vac := fun {t} _ => by
    ext k
    change (Real.exp (-gap0E k * max t 0) : ℂ) * (e2 0 : ℕ → ℂ) k = (e2 0 : ℕ → ℂ) k
    rw [e2_apply]
    split_ifs with hk
    · subst hk; simp [gap0E_zero]
    · simp
  t_symm := fun {t} _ x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext k
    rw [l2Mul_apply, l2Mul_apply, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  laplace := fun x {t} ht => by
    have : IsFiniteMeasure (gap0Law x) := by
      constructor
      rw [gap0Law, Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (l2_summable_norm_sq x)]
      exact ENNReal.ofReal_lt_top
    have hint : Integrable (fun p : X => Real.exp (-p 0 * t)) (gap0Law x) := by
      refine (integrable_const (1 : ℝ)).mono'
        (by fun_prop : Continuous (fun p : X => Real.exp (-p 0 * t))).aestronglyMeasurable ?_
      have hcone : ∀ᵐ p ∂gap0Law x, 0 ≤ p 0 := by
        rw [gap0Law, Measure.ae_sum_iff]
        intro k
        exact (ae_smul_dirac_iff (measurableSet_le measurable_const (measurable_pi_apply 0))).mpr
          (Or.inr (gap0Mom_forward k).1)
      filter_upwards [hcone] with p hp
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ht
    rw [gap0Law, integral_sum_measure hint, lp.inner_eq_tsum]
    have hsum_c : Summable (fun k : ℕ =>
        inner ℂ (x k) ((Real.exp (-gap0E k * max t 0) : ℂ) * x k)) := by
      have h1 : Summable (fun k : ℕ => ‖x k‖ ^ 2) := l2_summable_norm_sq x
      refine Summable.of_norm_bounded h1 (fun k => ?_)
      rw [RCLike.inner_apply, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-gap0E k * max t 0) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := gap0E_nonneg k; have := le_max_right t 0; nlinarith
      nlinarith [sq_nonneg ‖x k‖]
    change (∑' k : ℕ, inner ℂ (x k) ((Real.exp (-gap0E k * max t 0) : ℂ) * x k)).re = _
    rw [Complex.re_tsum hsum_c]
    congr 1; ext k
    rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
      integral_dirac' _ _ (by fun_prop : Continuous (fun p : X => Real.exp (-p 0 * t))).stronglyMeasurable]
    rw [RCLike.inner_apply, max_eq_left ht]
    have hmom : gap0Mom k 0 = gap0E k := by simp [gap0Mom]
    rw [hmom]
    have hmul : ((Real.exp (-gap0E k * t) : ℂ) * x k) * starRingEnd ℂ (x k) =
        ((‖x k‖ ^ 2 * Real.exp (-gap0E k * t) : ℝ) : ℂ) := by
      have hsq : x k * starRingEnd ℂ (x k) = ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; simp
      rw [Complex.ofReal_mul, ← hsq]; ring
    rw [hmul, Complex.ofReal_re]
    simp [smul_eq_mul]

lemma gap0Sector_diag (x : H2) {t : ℝ} (ht : 0 ≤ t) :
    diag gap0Sector x t = ∑' k : ℕ, ‖x k‖ ^ 2 * Real.exp (-gap0E k * t) := by
  rw [diag, gap0Sector.laplace x ht]
  have := gap0Sector.finite x
  rw [show gap0Sector.law x = gap0Law x from rfl, gap0Law,
    integral_sum_measure (gap0Sector.integrable x ht)]
  congr 1; ext k
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    integral_dirac' _ _ (by fun_prop : Continuous (fun p : X => Real.exp (-p 0 * t))).stronglyMeasurable]
  simp [gap0Mom]

lemma gap0Sector_center_apply (x : H2) (k : ℕ) :
    (gap0Sector.center x : ℕ → ℂ) k = if k = 0 then 0 else x k := by
  change x k - inner ℂ (e2 0) x * (e2 0 : ℕ → ℂ) k = _
  rw [inner_e2_left, e2_apply]
  split_ifs with hk
  · subst hk; simp
  · simp

theorem gap0Sector_not_hasGap : ∀ Δ : ℝ, ¬ gap0Sector.HasGap Δ := by
  intro Δ ⟨hΔ, hsupp⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hΔ
  have horth : inner ℂ gap0Sector.Ω (e2 (k + 1)) = 0 := by
    change inner ℂ (e2 0) (e2 (k + 1)) = 0
    rw [inner_e2_left, e2_apply]; simp
  have hae := hsupp (e2 (k + 1)) horth
  change ∀ᵐ p ∂gap0Law (e2 (k + 1)), Δ ≤ p 0 at hae
  rw [gap0Law, Measure.ae_sum_iff] at hae
  have hk1 := hae (k + 1)
  rw [ae_smul_dirac_iff (measurableSet_le measurable_const (measurable_pi_apply 0))] at hk1
  rcases hk1 with hzero | hdir
  · have h1 : ‖(e2 (k + 1) : ℕ → ℂ) (k + 1)‖ = 1 := by simp [e2_apply]
    simp [h1] at hzero
  · simp only [gap0Mom, ↓reduceIte, gap0E_succ] at hdir
    linarith

private lemma l2_dense_span_e2 : Dense (Submodule.span ℂ (Set.range e2) : Set H2) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hsum := (l2_summable_norm_sq x).hasSum
  rw [HasSum] at hsum
  have hlt : ∑' k : ℕ, ‖x k‖ ^ 2 - ε ^ 2 < ∑' k : ℕ, ‖x k‖ ^ 2 := by
    linarith [sq_pos_of_pos hε]
  obtain ⟨s, hs⟩ := (hsum.eventually (lt_mem_nhds hlt)).exists
  let y : H2 := ∑ k ∈ s, x k • e2 k
  have hy_mem : y ∈ (Submodule.span ℂ (Set.range e2) : Set H2) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hy_apply : ∀ k : ℕ, (y : ℕ → ℂ) k = if k ∈ s then x k else 0 := by
    intro k
    dsimp [y]
    have hsum_apply : ∀ s' : Finset ℕ, ((∑ j ∈ s', x j • e2 j : H2) : ℕ → ℂ) k =
        ∑ j ∈ s', x j * (e2 j : ℕ → ℂ) k := by
      intro s'
      classical
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change x a * (e2 a : ℕ → ℂ) k + ((∑ j ∈ t, x j • e2 j : H2) : ℕ → ℂ) k = _
        rw [ih]
    rw [hsum_apply s]
    simp_rw [e2_apply]
    by_cases hk : k ∈ s
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hnk; exact absurd hk hnk
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : k ≠ b := fun heq => hk (heq ▸ hb)
      simp [hne]
  have hnorm_sq : ‖y - x‖ ^ 2 < ε ^ 2 := by
    rw [l2_norm_sq_eq_tsum]
    have hsplit : (∑' k : ℕ, ‖(y - x : H2) k‖ ^ 2) + ∑ k ∈ s, ‖x k‖ ^ 2 =
        ∑' k : ℕ, ‖x k‖ ^ 2 := by
      have hterm : ∀ k : ℕ, ‖(y - x : H2) k‖ ^ 2 = if k ∈ s then 0 else ‖x k‖ ^ 2 := by
        intro k
        change ‖(y : ℕ → ℂ) k - x k‖ ^ 2 = _
        rw [hy_apply k]
        split_ifs <;> simp
      simp_rw [hterm]
      have hsum_ite : (∑' k : ℕ, if k ∈ s then (0 : ℝ) else ‖x k‖ ^ 2) +
          (∑' k : ℕ, if k ∈ s then ‖x k‖ ^ 2 else 0) = ∑' k : ℕ, ‖x k‖ ^ 2 := by
        rw [← Summable.tsum_add]
        · congr 1; ext k; split_ifs <;> ring
        · exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
            (fun k => by split_ifs <;> simp) (l2_summable_norm_sq x)
        · exact summable_of_ne_finset_zero (s := s) fun k hk => ite_eq_right hk
      have hfin_eq : (∑' k : ℕ, if k ∈ s then ‖x k‖ ^ 2 else 0) = ∑ k ∈ s, ‖x k‖ ^ 2 := by
        rw [tsum_eq_sum (s := s) (fun k hk => ite_eq_right hk)]
        exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
      rw [hfin_eq] at hsum_ite
      exact hsum_ite
    linarith
  refine ⟨y, ?_, hy_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hnorm_sq

theorem gap0Sector_dense_meagre_sparse :
    ∃ U : Set H2, Dense U ∧
      (∀ u ∈ U, ∃ Δ : ℝ, 0 < Δ ∧ gap0Sector.Sparse (gap0Sector.center u) Δ) ∧
      ∀ Δ : ℝ, ¬ gap0Sector.HasGap Δ := by
  refine ⟨(Submodule.span ℂ (Set.range e2) : Set H2), l2_dense_span_e2, ?_, gap0Sector_not_hasGap⟩
  intro u hu
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hu
  obtain ⟨c, rfl⟩ := hu
  let N : ℕ := c.support.sup id + 1
  have hΔ : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  refine ⟨1 / (N : ℝ), hΔ, ‖gap0Sector.center (c.sum fun k a => a • e2 k)‖ ^ 2, fun R => ?_⟩
  refine ⟨max 0 R, le_max_right _ _, ?_⟩
  refine gap0Sector.decay_of_support ?_ (le_max_left _ _)
  change ∀ᵐ p ∂gap0Law (gap0Sector.center (c.sum fun k a => a • e2 k)), 1 / (N : ℝ) ≤ p 0
  rw [gap0Law, Measure.ae_sum_iff]
  intro k
  rw [ae_smul_dirac_iff (measurableSet_le measurable_const (measurable_pi_apply 0))]
  by_cases hzero : k = 0 ∨ N < k
  · left
    have hxk : (gap0Sector.center (c.sum fun j a => a • e2 j) : ℕ → ℂ) k = 0 := by
      rw [gap0Sector_center_apply]
      rcases hzero with rfl | hkN
      · simp
      · rw [ite_eq_right (by omega)]
        change ((∑ j ∈ c.support, c j • e2 j : H2) : ℕ → ℂ) k = 0
        have hsum_apply : ((∑ j ∈ c.support, c j • e2 j : H2) : ℕ → ℂ) k =
            ∑ j ∈ c.support, c j * (e2 j : ℕ → ℂ) k := by
          classical
          induction c.support using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change c a * (e2 a : ℕ → ℂ) k + ((∑ j ∈ t, c j • e2 j : H2) : ℕ → ℂ) k = _
            rw [ih]
        rw [hsum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjle : j ≤ c.support.sup id := Finset.le_sup (f := id) hj
        have hne : k ≠ j := by omega
        simp [e2_apply, hne]
    simp [hxk]
  · right
    push Not at hzero
    obtain ⟨hk0, hkN⟩ := hzero
    simp only [gap0Mom, ↓reduceIte, gap0E, hk0]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
      (by exact_mod_cast hkN)

theorem gap0Sector_not_locallyTotal_counterexample :
    ∃ (A : H2 → H2), Continuous A ∧ ¬ IsMeagre (Set.univ : Set H2) ∧
      (∀ u : H2, gap0Sector.Sparse (gap0Sector.center (A u)) 1) ∧
      ∀ Δ : ℝ, ¬ gap0Sector.HasGap Δ := by
  let A : H2 →L[ℂ] H2 := (innerSL ℂ (e2 1)).smulRight (e2 1)
  refine ⟨A, A.continuous, not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty, ?_,
    gap0Sector_not_hasGap⟩
  intro u
  refine ⟨‖gap0Sector.center (A u)‖ ^ 2, fun R => ⟨max 0 R, le_max_right _ _,
    gap0Sector.decay_of_support ?_ (le_max_left _ _)⟩⟩
  change ∀ᵐ p ∂gap0Law (gap0Sector.center (A u)), (1 : ℝ) ≤ p 0
  rw [gap0Law, Measure.ae_sum_iff]
  intro k
  rw [ae_smul_dirac_iff (measurableSet_le measurable_const (measurable_pi_apply 0))]
  by_cases hk : k = 1
  · right
    subst hk
    simp [gap0Mom, gap0E]
  · left
    have h0 : (gap0Sector.center (A u) : ℕ → ℂ) k = 0 := by
      rw [gap0Sector_center_apply]
      split_ifs with h0k
      · rfl
      · change (inner ℂ (e2 1) u) * (e2 1 : ℕ → ℂ) k = 0
        rw [e2_apply, ite_eq_right hk, mul_zero]
    simp [h0]

private lemma periods_num_bound {k : ℕ} (hk2 : 2 ≤ k) :
    Real.exp (-gap0E k * 1) + (k : ℝ) ^ 2 * Real.exp (-1) -
      (Real.exp (-gap0E k * (1 + 1)) + (k : ℝ) ^ 2 * Real.exp (-(1 + 1))) ≤
      Real.exp (-(1 / 2 : ℝ) * 1) *
        (Real.exp (-gap0E k * 0) + (k : ℝ) ^ 2 * Real.exp (-0) -
          (Real.exp (-gap0E k * 1) + (k : ℝ) ^ 2 * Real.exp (-1))) := by
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hEk : gap0E k = 1 / (k : ℝ) := by simp [gap0E, show k ≠ 0 by omega]
  rw [hEk]
  have he1_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_lt : Real.exp 1 < 1089 / 400 := by
    have h := Real.exp_one_lt_d9
    norm_num at *
    linarith
  have hem1_le : Real.exp (-1 : ℝ) ≤ 100 / 271 := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 271 / 100) he1_gt.le
    norm_num at hinv; exact hinv
  have he12_le : Real.exp (1 / 2 : ℝ) ≤ 33 / 20 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp ?_
    rw [← Real.exp_natCast_mul]
    norm_num
    exact he1_lt.le
  have hem12_ge : (20 / 33 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (Real.exp_pos _) he12_le
    norm_num at hinv; exact hinv
  have h1m_ek : 1 - Real.exp (-(1 / (k : ℝ))) ≤ 1 / (k : ℝ) := by
    linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
  have hek_le1 : Real.exp (-(1 / (k : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hek2 : Real.exp (-(1 / (k : ℝ)) * (1 + 1)) =
      Real.exp (-(1 / (k : ℝ))) * Real.exp (-(1 / (k : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(1 + 1 : ℝ)) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hloss1_le : Real.exp (-(1 / (k : ℝ))) - Real.exp (-(1 / (k : ℝ)) * (1 + 1)) ≤ 1 / 2 := by
    rw [hek2]
    have h1 : Real.exp (-(1 / (k : ℝ))) * (1 - Real.exp (-(1 / (k : ℝ)))) ≤ 1 / (k : ℝ) := by
      nlinarith [Real.exp_pos (-(1 / (k : ℝ))), h1m_ek, hek_le1]
    have h2 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_ge
    linarith
  have hloss0_nn : 0 ≤ 1 - Real.exp (-(1 / (k : ℝ))) := by linarith [hek_le1]
  have h1me1 : (171 / 271 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
  have hk2_ge : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hmul_e1 : (20 / 33 - 100 / 271 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1) := by linarith
  simp only [neg_zero, mul_zero, Real.exp_zero, mul_one]
  rw [he2]
  have hprod1 : (4 * (171 / 271) : ℝ) ≤ (k : ℝ) ^ 2 * (1 - Real.exp (-1)) :=
    mul_le_mul hk2_ge h1me1 (by norm_num) (by positivity)
  have hprod2 : (4 * (171 / 271) * (20 / 33 - 100 / 271) : ℝ) ≤
      (k : ℝ) ^ 2 * (1 - Real.exp (-1)) * (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1)) :=
    mul_le_mul hprod1 hmul_e1 (by norm_num) (by positivity)
  have hmain : (1 / 2 : ℝ) ≤
      (k : ℝ) ^ 2 * (1 - Real.exp (-1)) * (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1)) := by
    linarith
  nlinarith [hloss1_le, hloss0_nn, hmain, Real.exp_pos (-(1 / 2 : ℝ))]

theorem gap0Sector_dense_span_periods_counterexample :
    ∃ P : Set H2, Dense (Submodule.span ℂ P : Set H2) ∧
      (∀ y ∈ P, Periods.loss gap0Sector y 1 (0 + 1) ≤
        Real.exp (-(1 / 2 : ℝ) * 1) * Periods.loss gap0Sector y 1 0) ∧
      ∀ Δ : ℝ, ¬ gap0Sector.HasGap Δ := by
  let P : Set H2 :=
    {e2 0} ∪ {y | ∃ k : ℕ, 2 ≤ k ∧ (y = e2 k + (k : ℂ) • e2 1 ∨ y = e2 k - (k : ℂ) • e2 1)}
  have hspan : Dense (Submodule.span ℂ P : Set H2) := by
    refine Dense.mono ?_ l2_dense_span_e2
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0; exact Submodule.subset_span (Or.inl rfl)
    · by_cases hk1 : k = 1
      · subst hk1
        have hp : e2 2 + (2 : ℂ) • e2 1 ∈ Submodule.span ℂ P :=
          Submodule.subset_span (Or.inr ⟨2, le_rfl, Or.inl rfl⟩)
        have hm : e2 2 - (2 : ℂ) • e2 1 ∈ Submodule.span ℂ P :=
          Submodule.subset_span (Or.inr ⟨2, le_rfl, Or.inr rfl⟩)
        have hsmul := Submodule.smul_mem _ ((4 : ℂ)⁻¹) (Submodule.sub_mem _ hp hm)
        have heq : (4 : ℂ)⁻¹ • ((e2 2 + (2 : ℂ) • e2 1) - (e2 2 - (2 : ℂ) • e2 1)) = e2 1 := by
          ext j
          change (4 : ℂ)⁻¹ * (((e2 2 : ℕ → ℂ) j + 2 * (e2 1 : ℕ → ℂ) j) -
            ((e2 2 : ℕ → ℂ) j - 2 * (e2 1 : ℕ → ℂ) j)) = (e2 1 : ℕ → ℂ) j
          ring
        rwa [heq] at hsmul
      · have hk2 : 2 ≤ k := by omega
        have hp : e2 k + (k : ℂ) • e2 1 ∈ Submodule.span ℂ P :=
          Submodule.subset_span (Or.inr ⟨k, hk2, Or.inl rfl⟩)
        have hm : e2 k - (k : ℂ) • e2 1 ∈ Submodule.span ℂ P :=
          Submodule.subset_span (Or.inr ⟨k, hk2, Or.inr rfl⟩)
        have hsmul := Submodule.smul_mem _ ((2 : ℂ)⁻¹) (Submodule.add_mem _ hp hm)
        have heq : (2 : ℂ)⁻¹ • ((e2 k + (k : ℂ) • e2 1) + (e2 k - (k : ℂ) • e2 1)) = e2 k := by
          ext j
          change (2 : ℂ)⁻¹ * (((e2 k : ℕ → ℂ) j + (k : ℂ) * (e2 1 : ℕ → ℂ) j) +
            ((e2 k : ℕ → ℂ) j - (k : ℂ) * (e2 1 : ℕ → ℂ) j)) = (e2 k : ℕ → ℂ) j
          ring
        rwa [heq] at hsmul
  refine ⟨P, hspan, ?_, gap0Sector_not_hasGap⟩
  intro y hy
  rcases hy with rfl | ⟨k, hk2, rfl | rfl⟩
  · have hd : ∀ t : ℝ, 0 ≤ t → diag gap0Sector (e2 0) t = 1 := by
      intro t ht
      rw [gap0Sector_diag (e2 0) ht]
      have hterm : (fun j : ℕ => ‖(e2 0 : ℕ → ℂ) j‖ ^ 2 * Real.exp (-gap0E j * t)) =
          fun j => if j = 0 then 1 else 0 := by
        ext j; rw [e2_apply]; split_ifs with hj
        · subst hj; simp [gap0E_zero]
        · simp
      rw [hterm, tsum_ite_eq]
    rw [Periods.loss, Periods.loss, zero_add, hd 0 le_rfl, hd 1 zero_le_one,
      hd (1 + 1) (by norm_num)]
    simp
  · have hd : ∀ t : ℝ, 0 ≤ t →
        diag gap0Sector (e2 k + (k : ℂ) • e2 1) t =
          Real.exp (-gap0E k * t) + (k : ℝ) ^ 2 * Real.exp (-t) := by
      intro t ht
      rw [gap0Sector_diag _ ht]
      have hterm : (fun j : ℕ => ‖(e2 k + (k : ℂ) • e2 1 : H2) j‖ ^ 2 * Real.exp (-gap0E j * t)) =
          fun j => (if j = k then Real.exp (-gap0E k * t) else 0) +
            (if j = 1 then (k : ℝ) ^ 2 * Real.exp (-t) else 0) := by
        ext j
        change ‖(e2 k : ℕ → ℂ) j + (k : ℂ) * (e2 1 : ℕ → ℂ) j‖ ^ 2 * Real.exp (-gap0E j * t) = _
        rw [e2_apply, e2_apply]
        have hk1 : k ≠ 1 := by omega
        by_cases hjk : j = k
        · subst hjk; simp [hk1]
        · by_cases hj1 : j = 1
          · subst hj1; simp [Ne.symm hk1, gap0E]
          · simp [hjk, hj1]
      rw [hterm, Summable.tsum_add
          (summable_of_ne_finset_zero (s := {k}) fun j hj => by simp [show j ≠ k by simpa using hj])
          (summable_of_ne_finset_zero (s := {1}) fun j hj => by simp [show j ≠ 1 by simpa using hj]),
        tsum_ite_eq, tsum_ite_eq]
    rw [Periods.loss, Periods.loss, zero_add, hd 0 le_rfl, hd 1 zero_le_one,
      hd (1 + 1) (by norm_num)]
    exact periods_num_bound hk2
  · have hd : ∀ t : ℝ, 0 ≤ t →
        diag gap0Sector (e2 k - (k : ℂ) • e2 1) t =
          Real.exp (-gap0E k * t) + (k : ℝ) ^ 2 * Real.exp (-t) := by
      intro t ht
      rw [gap0Sector_diag _ ht]
      have hterm : (fun j : ℕ => ‖(e2 k - (k : ℂ) • e2 1 : H2) j‖ ^ 2 * Real.exp (-gap0E j * t)) =
          fun j => (if j = k then Real.exp (-gap0E k * t) else 0) +
            (if j = 1 then (k : ℝ) ^ 2 * Real.exp (-t) else 0) := by
        ext j
        change ‖(e2 k : ℕ → ℂ) j - (k : ℂ) * (e2 1 : ℕ → ℂ) j‖ ^ 2 * Real.exp (-gap0E j * t) = _
        rw [e2_apply, e2_apply]
        have hk1 : k ≠ 1 := by omega
        by_cases hjk : j = k
        · subst hjk; simp [hk1]
        · by_cases hj1 : j = 1
          · subst hj1; simp [Ne.symm hk1, gap0E]
          · simp [hjk, hj1]
      rw [hterm, Summable.tsum_add
          (summable_of_ne_finset_zero (s := {k}) fun j hj => by simp [show j ≠ k by simpa using hj])
          (summable_of_ne_finset_zero (s := {1}) fun j hj => by simp [show j ≠ 1 by simpa using hj]),
        tsum_ite_eq, tsum_ite_eq]
    rw [Periods.loss, Periods.loss, zero_add, hd 0 le_rfl, hd 1 zero_le_one,
      hd (1 + 1) (by norm_num)]
    exact periods_num_bound hk2

theorem cutoffMean_diagonal_counterexample :
    ∃ f : ℕ → ℕ × ℕ → ℝ,
      (∀ n k : ℕ, ∑ j ∈ Finset.range n, f j (k, k) = 0) ∧
      ¬ Axis.CutoffMean f := by
  let f : ℕ → ℕ × ℕ → ℝ := fun _ q => if q.2 ≤ q.1 then 0 else 1
  refine ⟨f, fun n k => by simp [f], fun hm => ?_⟩
  obtain ⟨n, hn, hr⟩ := frequently_atTop.mp hm 1
  obtain ⟨r, _, hm'⟩ := frequently_atTop.mp hr 0
  obtain ⟨m, hmr, hle⟩ := frequently_atTop.mp hm' (r + 1)
  have hgt : ¬ m ≤ r := by omega
  have hsum : ∑ j ∈ Finset.range n, f j (r, m) = (n : ℝ) := by
    simp [f, hgt]
  rw [hsum] at hle
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

def zeroTori : Gromov.Quantum.Thermal.Tori (fun _ _ _ _ => (0 : ℝ)) where
  c := fun _ _ _ => 0
  r := fun _ _ _ _ => 0
  ratios := fun _ _ _ _ _ _ _ => ⟨le_rfl, zero_le_one⟩
  trace := fun _ _ _ t _ _ _ ht => by
    have ht0 : t ≠ 0 := by omega
    simp [zero_pow ht0, hasSum_zero]
  axes := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem trivial_calibrated_zero :
    ∃ (D : ℕ → ℕ) (Z : ThermalBridge.Run) (k A : ℕ) (β : ℕ → ℕ → ℝ) (Φ v : ℝ → ℝ) (B C : ℝ),
      ThermalBridge.Wilson.Calibrated D Z k A β Φ v B C ∧
        (∀ p N, β p N = 0) ∧ (∀ p N a b c d, Z p N a b c d = 0) := by
  obtain ⟨A, hA3, hAexp, hAlog⟩ := ThermalBridge.Wilson.scale_constant 0 0
  refine ⟨fun _ => 1, fun _ _ _ _ _ _ => 0, 1, A, fun _ _ => 0, fun _ => 0, fun _ => 0, 0, 0,
    ⟨hA3, hAexp, hAlog, le_rfl, fun x => hasDerivAt_const x (0 : ℝ), ?_⟩,
    fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  refine Eventually.of_forall fun _ => Eventually.frequently (Eventually.of_forall fun _ => ?_)
  refine ⟨Nat.one_pos, le_rfl, ⟨zeroTori⟩, ⟨Nat.one_pos, 0, fun t _ => ?_⟩,
    monotoneOn_const, by simp, fun x hx => False.elim (by linarith [hx.1, hx.2])⟩
  simp only [ThermalBridge.cube, zero_mul, add_zero, one_mul, ThermalBridge.Wilson.free]
  split_ifs with hne
  · simp [YMMassGap.wilsonPartition4, YMMassGap.wilsonWeight4, YMMassGap.wilsonAction4]
  · rfl

end YMMassGap.SelfRotor.Assembly
