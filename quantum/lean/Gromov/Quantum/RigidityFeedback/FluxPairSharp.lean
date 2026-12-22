module

public import Gromov.Quantum.FluxPair
public import Gromov.Quantum.ThermalSharp
public import MassGap.Final
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Real Filter Topology Set Finset
open Gromov.Quantum.Thermal Gromov.Quantum.FluxPair Gromov.Quantum.FluxPair.Binary

namespace Gromov.Quantum.RigidityFeedback.FluxPairSharp

theorem hasSum_pow_log_convex {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    {t p u : ℕ} (ht : 0 < t) (htp : t ≤ p) (hpu : p ≤ u)
    {Ft Fp Fu : ℝ} (hFt : 0 ≤ Ft) (hFu : 0 ≤ Fu)
    (hst : HasSum (fun i => r i ^ t) Ft)
    (hsp : HasSum (fun i => r i ^ p) Fp)
    (hsu : HasSum (fun i => r i ^ u) Fu) :
    let w₁ : ℝ := ((u : ℝ) - p) / ((u : ℝ) - t)
    let w₂ : ℝ := ((p : ℝ) - t) / ((u : ℝ) - t)
    t < u → Fp ≤ Ft ^ w₁ * Fu ^ w₂ := by
  intro w₁ w₂ htu
  have hut : 0 < (u : ℝ) - t := sub_pos.mpr (by exact_mod_cast htu)
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hpu)) hut.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast htp)) hut.le
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp; ring
  rcases hFt.eq_or_lt with rfl | hFt_pos
  · have hzero : ∀ i, r i ^ p = 0 := by
      intro i
      have hi : r i ^ t ≤ 0 := le_hasSum hst i (fun j _ => pow_nonneg (hr j) t)
      have hrt0 : r i ^ t = 0 := le_antisymm hi (pow_nonneg (hr i) t)
      have hri0 : r i = 0 := eq_zero_of_pow_eq_zero hrt0
      rw [hri0, zero_pow (by omega)]
    have hFp0 : Fp = 0 := hsp.unique (by simp [hzero, hasSum_zero])
    rw [hFp0]
    exact mul_nonneg (rpow_nonneg le_rfl _) (rpow_nonneg hFu _)
  rcases hFu.eq_or_lt with rfl | hFu_pos
  · have hzero : ∀ i, r i ^ p = 0 := by
      intro i
      have hi : r i ^ u ≤ 0 := le_hasSum hsu i (fun j _ => pow_nonneg (hr j) u)
      have hru0 : r i ^ u = 0 := le_antisymm hi (pow_nonneg (hr i) u)
      have hri0 : r i = 0 := eq_zero_of_pow_eq_zero hru0
      rw [hri0, zero_pow (by omega)]
    have hFp0 : Fp = 0 := hsp.unique (by simp [hzero, hasSum_zero])
    rw [hFp0]
    exact mul_nonneg (rpow_nonneg hFt_pos.le _) (rpow_nonneg le_rfl _)
  have hC : 0 < Ft ^ w₁ * Fu ^ w₂ :=
    mul_pos (rpow_pos_of_pos hFt_pos w₁) (rpow_pos_of_pos hFu_pos w₂)
  have hpoint (x : ℝ) (hx : 0 ≤ x) :
      x ^ p / (Ft ^ w₁ * Fu ^ w₂) ≤ w₁ * (x ^ t / Ft) + w₂ * (x ^ u / Fu) := by
    have hmean := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (div_nonneg (pow_nonneg hx t) hFt_pos.le) (div_nonneg (pow_nonneg hx u) hFu_pos.le) hw
    have hlhs : (x ^ t / Ft) ^ w₁ * (x ^ u / Fu) ^ w₂ = x ^ p / (Ft ^ w₁ * Fu ^ w₂) := by
      rw [div_rpow (pow_nonneg hx t) hFt_pos.le, div_rpow (pow_nonneg hx u) hFu_pos.le,
        div_mul_div_comm]
      congr 1
      rcases hx.eq_or_lt with rfl | hxpos
      · have hp0 : p ≠ 0 := by omega
        have ht0 : t ≠ 0 := by omega
        have hu0 : u ≠ 0 := by omega
        rw [zero_pow hp0, zero_pow ht0, zero_pow hu0]
        rcases hw₁.eq_or_lt with h1 | h1
        · have h2 : w₂ = 1 := by linarith
          rw [← h1, h2, rpow_zero, rpow_one, one_mul]
        · rw [zero_rpow h1.ne', zero_mul]
      · rw [← rpow_natCast x t, ← rpow_natCast x u, ← rpow_natCast x p,
          ← rpow_mul hxpos.le, ← rpow_mul hxpos.le, ← rpow_add hxpos]
        congr 1
        dsimp only [w₁, w₂]
        field_simp
        ring
    linarith only [hmean, hlhs]
  have hsum_le : Fp / (Ft ^ w₁ * Fu ^ w₂) ≤ w₁ * (Ft / Ft) + w₂ * (Fu / Fu) :=
    hasSum_le (fun i => hpoint (r i) (hr i))
      (hsp.div_const (Ft ^ w₁ * Fu ^ w₂))
      (((hst.div_const Ft).mul_left w₁).add ((hsu.div_const Fu).mul_left w₂))
  rw [div_self hFt_pos.ne', div_self hFu_pos.ne', mul_one, mul_one, hw] at hsum_le
  exact (div_le_one hC).mp hsum_le

theorem log_convex_add {w₁ w₂ ft fp fu gt gp gu : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hft : 0 ≤ ft) (hfu : 0 ≤ fu) (hgt : 0 ≤ gt) (hgu : 0 ≤ gu)
    (hf : fp ≤ ft ^ w₁ * fu ^ w₂) (hg : gp ≤ gt ^ w₁ * gu ^ w₂) :
    fp + gp ≤ (ft + gt) ^ w₁ * (fu + gu) ^ w₂ := by
  rcases (add_nonneg hft hgt).eq_or_lt with hst0 | hst_pos
  · have hft0 : ft = 0 := by linarith
    have hgt0 : gt = 0 := by linarith
    subst hft0 hgt0
    rcases hw₁.eq_or_lt with rfl | hw1_pos
    · have hw2 : w₂ = 1 := by linarith
      subst hw2
      simp only [rpow_zero, rpow_one, one_mul, add_zero] at hf hg ⊢
      linarith
    · rw [zero_rpow hw1_pos.ne', zero_mul] at hf hg
      rw [add_zero, zero_rpow hw1_pos.ne', zero_mul]
      linarith
  rcases (add_nonneg hfu hgu).eq_or_lt with hsu0 | hsu_pos
  · have hfu0 : fu = 0 := by linarith
    have hgu0 : gu = 0 := by linarith
    subst hfu0 hgu0
    rcases hw₂.eq_or_lt with rfl | hw2_pos
    · have hw1 : w₁ = 1 := by linarith
      subst hw1
      simp only [rpow_zero, rpow_one, mul_one, add_zero] at hf hg ⊢
      linarith
    · rw [zero_rpow hw2_pos.ne', mul_zero] at hf hg
      rw [add_zero, zero_rpow hw2_pos.ne', mul_zero]
      linarith
  have hC : 0 < (ft + gt) ^ w₁ * (fu + gu) ^ w₂ :=
    mul_pos (rpow_pos_of_pos hst_pos w₁) (rpow_pos_of_pos hsu_pos w₂)
  have h1 : ft ^ w₁ * fu ^ w₂ / ((ft + gt) ^ w₁ * (fu + gu) ^ w₂) ≤
      w₁ * (ft / (ft + gt)) + w₂ * (fu / (fu + gu)) := by
    have hm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (div_nonneg hft hst_pos.le) (div_nonneg hfu hsu_pos.le) hw
    rw [div_rpow hft hst_pos.le, div_rpow hfu hsu_pos.le, div_mul_div_comm] at hm
    exact hm
  have h2 : gt ^ w₁ * gu ^ w₂ / ((ft + gt) ^ w₁ * (fu + gu) ^ w₂) ≤
      w₁ * (gt / (ft + gt)) + w₂ * (gu / (fu + gu)) := by
    have hm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (div_nonneg hgt hst_pos.le) (div_nonneg hgu hsu_pos.le) hw
    rw [div_rpow hgt hst_pos.le, div_rpow hgu hsu_pos.le, div_mul_div_comm] at hm
    exact hm
  have htot : (fp + gp) / ((ft + gt) ^ w₁ * (fu + gu) ^ w₂) ≤ 1 := by
    have hdiv := div_le_div_of_nonneg_right (add_le_add hf hg) hC.le
    rw [add_div, add_div] at hdiv
    have hsum : w₁ * (ft / (ft + gt)) + w₂ * (fu / (fu + gu)) +
        (w₁ * (gt / (ft + gt)) + w₂ * (gu / (fu + gu))) = 1 := by
      have hst_ne : ft + gt ≠ 0 := hst_pos.ne'
      have hsu_ne : fu + gu ≠ 0 := hsu_pos.ne'
      calc _ = w₁ * ((ft + gt) / (ft + gt)) + w₂ * ((fu + gu) / (fu + gu)) := by ring
        _ = w₁ + w₂ := by rw [div_self hst_ne, div_self hsu_ne, mul_one, mul_one]
        _ = 1 := hw
    rw [add_div]
    linarith only [hdiv, h1, h2, hsum]
  exact (div_le_one hC).mp htot

theorem log_convex_mul {w₁ w₂ ft fp fu gt gp gu : ℝ}
    (hft : 0 ≤ ft) (hfu : 0 ≤ fu)
    (hgt : 0 ≤ gt) (hgp : 0 ≤ gp) (hgu : 0 ≤ gu)
    (hf : fp ≤ ft ^ w₁ * fu ^ w₂) (hg : gp ≤ gt ^ w₁ * gu ^ w₂) :
    fp * gp ≤ (ft * gt) ^ w₁ * (fu * gu) ^ w₂ := by
  have h1 := mul_le_mul hf hg hgp (mul_nonneg (rpow_nonneg hft _) (rpow_nonneg hfu _))
  rw [mul_rpow hft hgt, mul_rpow hfu hgu]
  calc fp * gp ≤ (ft ^ w₁ * fu ^ w₂) * (gt ^ w₁ * gu ^ w₂) := h1
    _ = (ft ^ w₁ * gt ^ w₁) * (fu ^ w₂ * gu ^ w₂) := by ring

theorem log_convex_finset_sum {ι : Type*} (s : Finset ι) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (ft fp fu : ι → ℝ)
    (hft : ∀ i ∈ s, 0 ≤ ft i) (hfu : ∀ i ∈ s, 0 ≤ fu i)
    (hf : ∀ i ∈ s, fp i ≤ ft i ^ w₁ * fu i ^ w₂) :
    (∑ i ∈ s, fp i) ≤ (∑ i ∈ s, ft i) ^ w₁ * (∑ i ∈ s, fu i) ^ w₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mul_nonneg (rpow_nonneg le_rfl _) (rpow_nonneg le_rfl _)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact log_convex_add hw₁ hw₂ hw
      (hft a (Finset.mem_insert_self a s))
      (hfu a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi => hft i (Finset.mem_insert_of_mem hi))
      (Finset.sum_nonneg fun i hi => hfu i (Finset.mem_insert_of_mem hi))
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hft i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfu i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

structure ConvexLaw (N R : Boxes) (c : ℕ → ℕ → ℕ → ℝ) : Prop extends FluxPair.Law N R c where
  convex : ∀ (a b d t p u : ℕ), 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → t ≤ p → p ≤ u →
    ((u : ℝ) - t) * X N R a b d p ≤
      ((u : ℝ) - p) * X N R a b d t + ((p : ℝ) - t) * X N R a b d u

theorem ConvexLaw.of_spectral_traces {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ}
    (h : FluxPair.Law N R c)
    {ι : Type*} [Fintype ι]
    (rN : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hrN : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ i, 0 ≤ rN a b d i)
    (hN_sum : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      HasSum (fun i => rN a b d i ^ t) (N a b d t - 1))
    (Z₁ Z₂ : ℕ → ℕ → ℕ → ι → ℕ → ℝ)
    (r₁ r₂ : ℕ → ℕ → ℕ → ι → ℕ → ℝ)
    (hr₁ : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ α i, 0 ≤ r₁ a b d α i)
    (hr₂ : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ α i, 0 ≤ r₂ a b d α i)
    (hZ₁ : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → ∀ α,
      HasSum (fun i => r₁ a b d α i ^ t) (Z₁ a b d α t))
    (hZ₂ : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → ∀ α,
      HasSum (fun i => r₂ a b d α i ^ t) (Z₂ a b d α t))
    (hR_eq : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      R a b d t = ∑ α : ι, Z₁ a b d α t * Z₂ a b d α t) :
    ConvexLaw N R c where
  toLaw := h
  convex a b d t p u ha hb hd ht htp hpu := by
    rcases eq_or_lt_of_le (htp.trans hpu) with heq | htu
    · have hp1 : p = t := by omega
      have hu1 : u = t := by omega
      subst hp1 hu1
      simp
    have hut : 0 < (u : ℝ) - t := sub_pos.mpr (by exact_mod_cast htu)
    let w₁ : ℝ := ((u : ℝ) - p) / ((u : ℝ) - t)
    let w₂ : ℝ := ((p : ℝ) - t) / ((u : ℝ) - t)
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hpu)) hut.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast htp)) hut.le
    have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp; ring
    have hp3 : 3 ≤ p := ht.trans htp
    have hu3 : 3 ≤ u := hp3.trans hpu
    have hNt : 1 ≤ N a b d t := (h.pos a b d t ha hb hd ht).1
    have hNp : 1 ≤ N a b d p := (h.pos a b d p ha hb hd hp3).1
    have hNu : 1 ≤ N a b d u := (h.pos a b d u ha hb hd hu3).1
    have hN_sub : N a b d p - 1 ≤ (N a b d t - 1) ^ w₁ * (N a b d u - 1) ^ w₂ :=
      hasSum_pow_log_convex (hrN a b d ha hb hd) (by omega) htp hpu
        (sub_nonneg.mpr hNt) (sub_nonneg.mpr hNu)
        (hN_sum a b d t ha hb hd ht) (hN_sum a b d p ha hb hd hp3)
        (hN_sum a b d u ha hb hd hu3) htu
    have hN_lc : N a b d p ≤ N a b d t ^ w₁ * N a b d u ^ w₂ := by
      have h1 : (1 : ℝ) ≤ (1 : ℝ) ^ w₁ * (1 : ℝ) ^ w₂ := by simp
      have hadd := log_convex_add hw₁ hw₂ hw zero_le_one zero_le_one
        (sub_nonneg.mpr hNt) (sub_nonneg.mpr hNu) h1 hN_sub
      simpa only [add_sub_cancel] using hadd
    have hNsq_lc : N a b d p ^ 2 ≤ (N a b d t ^ 2) ^ w₁ * (N a b d u ^ 2) ^ w₂ := by
      simpa only [sq] using log_convex_mul (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) hN_lc hN_lc
    have hR_lc : R a b d p ≤ R a b d t ^ w₁ * R a b d u ^ w₂ := by
      rw [hR_eq a b d p ha hb hd hp3, hR_eq a b d t ha hb hd ht, hR_eq a b d u ha hb hd hu3]
      refine log_convex_finset_sum Finset.univ hw₁ hw₂ hw _ _ _ ?_ ?_ ?_
      · intro α _
        exact mul_nonneg
          (hasSum_le (fun i => pow_nonneg (hr₁ a b d ha hb hd α i) t) hasSum_zero (hZ₁ a b d t ha hb hd ht α))
          (hasSum_le (fun i => pow_nonneg (hr₂ a b d ha hb hd α i) t) hasSum_zero (hZ₂ a b d t ha hb hd ht α))
      · intro α _
        exact mul_nonneg
          (hasSum_le (fun i => pow_nonneg (hr₁ a b d ha hb hd α i) u) hasSum_zero (hZ₁ a b d u ha hb hd hu3 α))
          (hasSum_le (fun i => pow_nonneg (hr₂ a b d ha hb hd α i) u) hasSum_zero (hZ₂ a b d u ha hb hd hu3 α))
      · intro α _
        have h1t := hasSum_le (fun i => pow_nonneg (hr₁ a b d ha hb hd α i) t)
          hasSum_zero (hZ₁ a b d t ha hb hd ht α)
        have h1u := hasSum_le (fun i => pow_nonneg (hr₁ a b d ha hb hd α i) u)
          hasSum_zero (hZ₁ a b d u ha hb hd hu3 α)
        have h2t := hasSum_le (fun i => pow_nonneg (hr₂ a b d ha hb hd α i) t)
          hasSum_zero (hZ₂ a b d t ha hb hd ht α)
        have h2p := hasSum_le (fun i => pow_nonneg (hr₂ a b d ha hb hd α i) p)
          hasSum_zero (hZ₂ a b d p ha hb hd hp3 α)
        have h2u := hasSum_le (fun i => pow_nonneg (hr₂ a b d ha hb hd α i) u)
          hasSum_zero (hZ₂ a b d u ha hb hd hu3 α)
        exact log_convex_mul h1t h1u h2t h2p h2u
          (hasSum_pow_log_convex (hr₁ a b d ha hb hd α) (by omega) htp hpu h1t h1u
            (hZ₁ a b d t ha hb hd ht α) (hZ₁ a b d p ha hb hd hp3 α)
            (hZ₁ a b d u ha hb hd hu3 α) htu)
          (hasSum_pow_log_convex (hr₂ a b d ha hb hd α) (by omega) htp hpu h2t h2u
            (hZ₂ a b d t ha hb hd ht α) (hZ₂ a b d p ha hb hd hp3 α)
            (hZ₂ a b d u ha hb hd hu3 α) htu)
    have htot := log_convex_add hw₁ hw₂ hw (sq_nonneg _) (sq_nonneg _)
      (h.pos a b d t ha hb hd ht).2 (h.pos a b d u ha hb hd hu3).2 hNsq_lc hR_lc
    have hExp_p := h.exp_X ha hb hd hp3
    have hExp_t := h.exp_X ha hb hd ht
    have hExp_u := h.exp_X ha hb hd hu3
    rw [← hExp_p, ← hExp_t, ← hExp_u] at htot
    have hpow : exp (X N R a b d t) ^ w₁ * exp (X N R a b d u) ^ w₂ =
        exp (w₁ * X N R a b d t + w₂ * X N R a b d u) := by
      rw [← exp_mul, ← exp_mul, ← exp_add]; congr 1; ring
    rw [hpow, exp_le_exp] at htot
    have hmul := mul_le_mul_of_nonneg_left htot hut.le
    have hrhs : ((u : ℝ) - t) * (w₁ * X N R a b d t + w₂ * X N R a b d u) =
        ((u : ℝ) - p) * X N R a b d t + ((p : ℝ) - t) * X N R a b d u := by
      dsimp only [w₁, w₂]; field_simp
    linarith only [hmul, hrhs]

namespace ConvexLaw
variable {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : ConvexLaw N R c)
include h

theorem convexBox : Thermal.ConvexBox (X N R) := by
  have hb := h.toLaw.box
  exact
    ⟨fun b d hb' hd' => ⟨hb.first b d hb' hd', fun a t p u ha ht htp hpu =>
        h.convex a b d t p u ha hb' hd' ht htp hpu⟩,
     fun a d ha' hd' => ⟨hb.second a d ha' hd', fun b t p u hb' ht htp hpu =>
        h.convex a b d t p u ha' hb' hd' ht htp hpu⟩,
     fun a b ha' hb' => ⟨hb.third a b ha' hb', fun d t p u hd' ht htp hpu =>
        h.convex a b d t p u ha' hb' hd' ht htp hpu⟩,
     hb.square⟩

theorem symmetric_sharp {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 1000) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (125 / 32)) * n / (6 * t)) := by
  have hn3 : 3 ≤ n := by omega
  have hu := h.convexBox.symmetric_of (s₀ := 1 / 1000) (K := 16) (q := 32 / 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht ((h.toLaw.seed_le ht).trans hs) hn
  rw [show (32 / 125 : ℝ)⁻¹ = 125 / 32 by norm_num, h.toLaw.exp_X hn3 hn3 hn3 hn3] at hu
  linarith only [hu, sq_nonneg (N n n n n - 1)]

theorem physical_sharp {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 1000)
    {a τ E : ℝ} (ha : 0 < a) (htime : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E) ^ s ≤ N n n n s - 1 + R n n n s) :
    log (125 / 32) / τ ≤ E := by
  have hn3 : 3 ≤ n := by omega
  simpa only [show (32 / 125 : ℝ)⁻¹ = 125 / 32 by norm_num] using
    h.convexBox.physical_of (s₀ := 1 / 1000) (K := 16) (q := 32 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ht ((h.toLaw.seed_le ht).trans hs) hn ha htime hE fun s hs' => by
        rw [h.toLaw.exp_X hn3 hn3 hn3 hs']
        have hp := (h.pos n n n s hn3 hn3 hn3 hs').1
        linarith only [htrace s hs', hp, sq_nonneg (N n n n s - 1)]

theorem samples_sharp {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 1000) :
    ∃ s : ℕ, 3 ≤ s ∧ 3 * s ≤ n ∧ n < 6 * s ∧
      N n n n s ^ 2 + R n n n s - 1 ≤ exp (-(log (125 / 32)) * n / (6 * t)) := by
  have hx := (h.toLaw.seed_le ht).trans hs
  obtain ⟨j, h₁, h₂, hj⟩ := h.convexBox.thermal_tail_of (s₀ := 1 / 1000) (K := 16)
    (by norm_num) (by norm_num) (by norm_num) ht hx hn
  have hl : 3 ≤ 2 ^ j * t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn3 : 3 ≤ n := by omega
  rw [h.toLaw.exp_X hn3 hn3 hn3 hl] at hj
  refine ⟨2 ^ j * t, hl, h₁, h₂, hj.trans ?_⟩
  have hh : (16 : ℝ) ^ 2 * seed (X N R) t ≤ exp (-log (125 / 32)) := by
    rw [exp_neg, exp_log (by norm_num)]
    linarith only [hx]
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (h.convexBox.nonneg ht)) hh _).trans ?_
  rw [← exp_natCast_mul, exp_le_exp, le_div_iff₀ (show 0 < 6 * (t : ℝ) by
    have : 0 < t := by omega
    positivity)]
  have he : (n : ℝ) ≤ 6 * ((↑(2 ^ j : ℕ) : ℝ) * t) := by exact_mod_cast h₂.le
  linarith only [mul_le_mul_of_nonneg_left he (log_nonneg (by norm_num : (1 : ℝ) ≤ 125 / 32))]

theorem rectangle_sharp {t a b d s : ℕ} (ht : 3 ≤ t) (hs : cost N R t ≤ 1 / 1000)
    (ha : 3 * t ≤ a) (hb : 3 * t ≤ b) (hd : 3 * t ≤ d)
    (ha' : a ≤ 6 * t) (hb' : b ≤ 6 * t) (hd' : d ≤ 6 * t) (hu : t ≤ s) :
    N a b d s ≤ 127 / 126 := by
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hd3 : 3 ≤ d := by omega
  have ht3 : 3 ≤ 3 * t := by omega
  have hu3 := ht.trans hu
  have h₁ := (h.convexBox.first b d hb3 hd3).window_factor ht ha ha'
  have h₂ := (h.convexBox.second (3 * t) d ht3 hd3).window_factor ht hb hb'
  have h₃ := (h.convexBox.third (3 * t) (3 * t) ht3 ht3).window_factor ht hd hd'
  have hv := (h.toLaw.seed_le ht).trans hs
  unfold seed at hv
  have hl : X N R a b d s ≤ 1 / 64 := by
    linarith only [h₁, h₂, h₃, hv, h.toLaw.anti_X ha3 hb3 hd3 ht hu]
  have he := add_one_le_exp (-(X N R a b d s))
  rw [exp_neg] at he
  have hz := mul_le_mul_of_nonneg_right he (exp_pos (X N R a b d s)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at hz
  have he' : exp (X N R a b d s) ≤ 64 / 63 := by
    linarith only [hz, mul_le_mul_of_nonneg_right hl (exp_pos (X N R a b d s)).le]
  rw [h.toLaw.exp_X ha3 hb3 hd3 hu3] at he'
  linarith only [he', (h.pos _ _ _ _ ha3 hb3 hd3 hu3).2, sq_nonneg (N a b d s - 1)]

theorem wide_300 {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 1 / 300) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (300 / 289)) * n / (6 * t)) := by
  have hn3 : 3 ≤ n := by omega
  have hu := h.convexBox.symmetric_of (s₀ := 1 / 300) (K := 17) (q := 289 / 300)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht ((h.toLaw.seed_le ht).trans hs) hn
  rw [show (289 / 300 : ℝ)⁻¹ = 300 / 289 by norm_num, h.toLaw.exp_X hn3 hn3 hn3 hn3] at hu
  linarith only [hu, sq_nonneg (N n n n n - 1)]

theorem ultra_wide_36 {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hs : cost N R t ≤ 9 / 2500) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (62500 / 62001)) * n / (6 * t)) := by
  have hn3 : 3 ≤ n := by omega
  have hu := h.convexBox.symmetric_of (s₀ := 9 / 2500) (K := 83 / 5) (q := 62001 / 62500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht ((h.toLaw.seed_le ht).trans hs) hn
  rw [show (62001 / 62500 : ℝ)⁻¹ = 62500 / 62001 by norm_num, h.toLaw.exp_X hn3 hn3 hn3 hn3] at hu
  linarith only [hu, sq_nonneg (N n n n n - 1)]

end ConvexLaw

theorem convex_boost_factor :
    (67 / 12 : ℝ) < log (125 / 32) / log (125 / 98) := by
  have hlog_pos : 0 < log (125 / 98) := log_pos (by norm_num)
  rw [lt_div_iff₀ hlog_pos]
  have hpow : (125 / 98 : ℝ) ^ (67 : ℕ) < (125 / 32 : ℝ) ^ (12 : ℕ) := by norm_num
  have hlog := log_lt_log (by positivity) hpow
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  linarith

def zeroBits : Bits := (false, false, false)

def unitBit (i : Fin 3) : Bits :=
  match i with
  | ⟨0, _⟩ => (true, false, false)
  | ⟨1, _⟩ => (false, true, false)
  | ⟨2, _⟩ => (false, false, true)

def bitDot (x y : Bits) : Bool :=
  xor (xor (x.1 && y.1) (x.2.1 && y.2.1)) (x.2.2 && y.2.2)

theorem bitDot_comm (x y : Bits) : bitDot x y = bitDot y x := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl

theorem eight_mul_w_eq (x y : Bits) :
    8 * Binary.w x y = if bitDot x y then -1 else 1 := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3 <;>
    simp [Binary.w, Binary.sign, bitDot] <;> norm_num

theorem w_orth (a b : Bits) :
    ∑ k : Bits, (8 * Binary.w k a) * Binary.w k b = if a = b then 1 else 0 := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [Binary.w, Binary.sign] <;> norm_num

theorem fourier_inv (Z : Twist → ℝ) (m k : Bits) :
    ∑ e : Bits, (8 * Binary.w k e) * sector Binary.w Z m e = Z (m, k) := by
  simp only [sector, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ l : Bits,
      ∑ e : Bits, 8 * Binary.w k e * (Binary.w l e * Z (m, l)) =
        (if k = l then 1 else 0) * Z (m, l) := by
    intro l
    have hcomm : ∀ e : Bits, 8 * Binary.w k e * (Binary.w l e * Z (m, l)) =
        ((8 * Binary.w e k) * Binary.w e l) * Z (m, l) := by
      intro e
      have hk : Binary.w k e = Binary.w e k := by simp [Binary.w, Binary.flip]
      have hl : Binary.w l e = Binary.w e l := by simp [Binary.w, Binary.flip]
      rw [hk, hl]; ring
    simp_rw [hcomm, ← Finset.sum_mul, w_orth]
  simp_rw [hterm]
  simp

def edgeVal (B : Twist) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 2, 3 | 3, 2 => B.1.1
  | 3, 1 | 1, 3 => B.1.2.1
  | 1, 2 | 2, 1 => B.1.2.2
  | 0, 1 | 1, 0 => B.2.1
  | 0, 2 | 2, 0 => B.2.2.1
  | 0, 3 | 3, 0 => B.2.2.2
  | _, _ => false

theorem edgeVal_symm (B : Twist) (i j : Fin 4) : edgeVal B i j = edgeVal B j i := by
  fin_cases i <;> fin_cases j <;> rfl

def s4Act (σ : Equiv.Perm (Fin 4)) (B : Twist) : Twist :=
  ((edgeVal B (σ 2) (σ 3), edgeVal B (σ 3) (σ 1), edgeVal B (σ 1) (σ 2)),
   (edgeVal B (σ 0) (σ 1), edgeVal B (σ 0) (σ 2), edgeVal B (σ 0) (σ 3)))

theorem s4Act_one (B : Twist) : s4Act 1 B = B := by
  rcases B with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
  rfl

theorem edgeVal_self (B : Twist) (i : Fin 4) : edgeVal B i i = false := by
  fin_cases i <;> rfl

theorem edgeVal_s4Act (σ : Equiv.Perm (Fin 4)) (B : Twist) (i j : Fin 4) :
    edgeVal (s4Act σ B) i j = edgeVal B (σ i) (σ j) := by
  fin_cases i <;> fin_cases j
  · exact (edgeVal_self B (σ 0)).symm
  · rfl
  · rfl
  · rfl
  · exact edgeVal_symm B (σ 0) (σ 1)
  · exact (edgeVal_self B (σ 1)).symm
  · rfl
  · exact edgeVal_symm B (σ 3) (σ 1)
  · exact edgeVal_symm B (σ 0) (σ 2)
  · exact edgeVal_symm B (σ 1) (σ 2)
  · exact (edgeVal_self B (σ 2)).symm
  · rfl
  · exact edgeVal_symm B (σ 0) (σ 3)
  · rfl
  · exact edgeVal_symm B (σ 2) (σ 3)
  · exact (edgeVal_self B (σ 3)).symm

theorem s4Act_mul (σ τ : Equiv.Perm (Fin 4)) (B : Twist) :
    s4Act (σ * τ) B = s4Act τ (s4Act σ B) := by
  change ((edgeVal B ((σ * τ) 2) ((σ * τ) 3), edgeVal B ((σ * τ) 3) ((σ * τ) 1),
           edgeVal B ((σ * τ) 1) ((σ * τ) 2)),
          edgeVal B ((σ * τ) 0) ((σ * τ) 1), edgeVal B ((σ * τ) 0) ((σ * τ) 2),
          edgeVal B ((σ * τ) 0) ((σ * τ) 3)) =
         ((edgeVal (s4Act σ B) (τ 2) (τ 3), edgeVal (s4Act σ B) (τ 3) (τ 1),
           edgeVal (s4Act σ B) (τ 1) (τ 2)),
          edgeVal (s4Act σ B) (τ 0) (τ 1), edgeVal (s4Act σ B) (τ 0) (τ 2),
          edgeVal (s4Act σ B) (τ 0) (τ 3))
  simp only [edgeVal_s4Act, Equiv.Perm.mul_apply]

theorem s4Act_swap01 (B : Twist) : s4Act (Equiv.swap (0 : Fin 4) 1) B = Binary.swap B := by
  rcases B with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
  rfl

def s4Equiv (σ : Equiv.Perm (Fin 4)) : Twist ≃ Twist where
  toFun := s4Act σ
  invFun := s4Act σ⁻¹
  left_inv B := by rw [← s4Act_mul, mul_inv_cancel, s4Act_one]
  right_inv B := by rw [← s4Act_mul, inv_mul_cancel, s4Act_one]

theorem coupling_s4Act_swap (i j : Fin 4) (B C : Twist) :
    coupling Binary.w (s4Act (Equiv.swap i j) B) (s4Act (Equiv.swap i j) C) =
      coupling Binary.w B C := by
  have swap01 : coupling Binary.w (s4Act (Equiv.swap (0 : Fin 4) 1) B)
      (s4Act (Equiv.swap (0 : Fin 4) 1) C) = coupling Binary.w B C := by
    rcases B with ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩⟩
    rcases C with ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩⟩
    change coupling Binary.w ((b1, b6, b5), (b4, b3, b2)) ((c1, c6, c5), (c4, c3, c2)) =
      coupling Binary.w ((b1, b2, b3), (b4, b5, b6)) ((c1, c2, c3), (c4, c5, c6))
    simp only [coupling, Binary.w]
    rw [Binary.flip b3 c6, Binary.flip b2 c5, Binary.flip c3 b6, Binary.flip c2 b5]
    ring
  have swap02 : coupling Binary.w (s4Act (Equiv.swap (0 : Fin 4) 2) B)
      (s4Act (Equiv.swap (0 : Fin 4) 2) C) = coupling Binary.w B C := by
    rcases B with ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩⟩
    rcases C with ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩⟩
    change coupling Binary.w ((b6, b2, b4), (b3, b5, b1)) ((c6, c2, c4), (c3, c5, c1)) =
      coupling Binary.w ((b1, b2, b3), (b4, b5, b6)) ((c1, c2, c3), (c4, c5, c6))
    simp only [coupling, Binary.w]
    rw [Binary.flip b3 c6, Binary.flip b1 c4, Binary.flip c3 b6, Binary.flip c1 b4]
    ring
  have swap03 : coupling Binary.w (s4Act (Equiv.swap (0 : Fin 4) 3) B)
      (s4Act (Equiv.swap (0 : Fin 4) 3) C) = coupling Binary.w B C := by
    rcases B with ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩⟩
    rcases C with ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩⟩
    change coupling Binary.w ((b5, b4, b3), (b2, b1, b6)) ((c5, c4, c3), (c2, c1, c6)) =
      coupling Binary.w ((b1, b2, b3), (b4, b5, b6)) ((c1, c2, c3), (c4, c5, c6))
    simp only [coupling, Binary.w]
    rw [Binary.flip b2 c5, Binary.flip b1 c4, Binary.flip c2 b5, Binary.flip c1 b4]
    ring
  have swap12 : coupling Binary.w (s4Act (Equiv.swap (1 : Fin 4) 2) B)
      (s4Act (Equiv.swap (1 : Fin 4) 2) C) = coupling Binary.w B C := by
    rcases B with ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩⟩
    rcases C with ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩⟩
    change coupling Binary.w ((b2, b1, b3), (b5, b4, b6)) ((c2, c1, c3), (c5, c4, c6)) =
      coupling Binary.w ((b1, b2, b3), (b4, b5, b6)) ((c1, c2, c3), (c4, c5, c6))
    simp only [coupling, Binary.w]; ring
  have swap13 : coupling Binary.w (s4Act (Equiv.swap (1 : Fin 4) 3) B)
      (s4Act (Equiv.swap (1 : Fin 4) 3) C) = coupling Binary.w B C := by
    rcases B with ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩⟩
    rcases C with ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩⟩
    change coupling Binary.w ((b3, b2, b1), (b6, b5, b4)) ((c3, c2, c1), (c6, c5, c4)) =
      coupling Binary.w ((b1, b2, b3), (b4, b5, b6)) ((c1, c2, c3), (c4, c5, c6))
    simp only [coupling, Binary.w]; ring
  have swap23 : coupling Binary.w (s4Act (Equiv.swap (2 : Fin 4) 3) B)
      (s4Act (Equiv.swap (2 : Fin 4) 3) C) = coupling Binary.w B C := by
    rcases B with ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩⟩
    rcases C with ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩⟩
    change coupling Binary.w ((b1, b3, b2), (b4, b6, b5)) ((c1, c3, c2), (c4, c6, c5)) =
      coupling Binary.w ((b1, b2, b3), (b4, b5, b6)) ((c1, c2, c3), (c4, c5, c6))
    simp only [coupling, Binary.w]; ring
  have hrefl : coupling Binary.w (s4Act (Equiv.refl (Fin 4)) B) (s4Act (Equiv.refl (Fin 4)) C) =
      coupling Binary.w B C := by
    exact congrArg₂ (coupling Binary.w) (s4Act_one B) (s4Act_one C)
  fin_cases i <;> fin_cases j
  · exact hrefl
  · exact swap01
  · exact swap02
  · exact swap03
  · rw [Equiv.swap_comm]; exact swap01
  · exact hrefl
  · exact swap12
  · exact swap13
  · rw [Equiv.swap_comm]; exact swap02
  · rw [Equiv.swap_comm]; exact swap12
  · exact hrefl
  · exact swap23
  · rw [Equiv.swap_comm]; exact swap03
  · rw [Equiv.swap_comm]; exact swap13
  · rw [Equiv.swap_comm]; exact swap23
  · exact hrefl

theorem coupling_s4Act (σ : Equiv.Perm (Fin 4)) (B C : Twist) :
    coupling Binary.w (s4Act σ B) (s4Act σ C) = coupling Binary.w B C := by
  revert B C
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro B C; rw [s4Act_one, s4Act_one]
  | swap_mul f x y _ ih =>
    intro B C
    rw [s4Act_mul, s4Act_mul, ih, coupling_s4Act_swap]

theorem paired_s4_invariance (σ : Equiv.Perm (Fin 4)) (Z Z' : Twist → ℝ)
    (hz : ∀ B, Z' (s4Act σ B) = Z B) :
    paired Binary.w Z' = paired Binary.w Z :=
  exchange Binary.w Z Z' (s4Equiv σ) (coupling_s4Act σ) hz

theorem bitDot_s4Act_swap (x y : Fin 4) (T : Twist) :
    bitDot (s4Act (Equiv.swap x y) T).1 (s4Act (Equiv.swap x y) T).2 = bitDot T.1 T.2 := by
  rcases T with ⟨⟨a, b, c⟩, ⟨d, e, g⟩⟩
  fin_cases x <;> fin_cases y <;>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> rfl

theorem bitDot_s4Act (σ : Equiv.Perm (Fin 4)) (T : Twist) :
    bitDot (s4Act σ T).1 (s4Act σ T).2 = bitDot T.1 T.2 := by
  revert T
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro T; rw [s4Act_one]
  | swap_mul f x y _ ih =>
    intro T
    rw [s4Act_mul, ih, bitDot_s4Act_swap]

def swap12Bits (x : Bits) : Bits := (x.2.1, x.1, x.2.2)
def swap13Bits (x : Bits) : Bits := (x.2.2, x.2.1, x.1)

def swap12Equiv : Bits ≃ Bits := ⟨swap12Bits, swap12Bits, fun _ => rfl, fun _ => rfl⟩
def swap13Equiv : Bits ≃ Bits := ⟨swap13Bits, swap13Bits, fun _ => rfl, fun _ => rfl⟩

theorem s4Act_swap12_eq (m k : Bits) :
    s4Act (Equiv.swap (1 : Fin 4) 2) (m, k) = (swap12Bits m, swap12Bits k) := by
  rcases m with ⟨m1, m2, m3⟩; rcases k with ⟨k1, k2, k3⟩; rfl

theorem s4Act_swap13_eq (m k : Bits) :
    s4Act (Equiv.swap (1 : Fin 4) 3) (m, k) = (swap13Bits m, swap13Bits k) := by
  rcases m with ⟨m1, m2, m3⟩; rcases k with ⟨k1, k2, k3⟩; rfl

theorem w_swap12 (k e : Bits) : Binary.w (swap12Bits k) (swap12Bits e) = Binary.w k e := by
  rcases k with ⟨k1, k2, k3⟩; rcases e with ⟨e1, e2, e3⟩
  simp only [Binary.w, swap12Bits]; ring

theorem w_swap13 (k e : Bits) : Binary.w (swap13Bits k) (swap13Bits e) = Binary.w k e := by
  rcases k with ⟨k1, k2, k3⟩; rcases e with ⟨e1, e2, e3⟩
  simp only [Binary.w, swap13Bits]; ring

structure SymTwistArray (Z : Twist → ℝ) : Prop where
  posA : ∀ m e, 0 ≤ sector Binary.w Z m e
  posB : ∀ m k, 0 ≤ Z (m, k)
  posN : 0 < sector Binary.w Z zeroBits zeroBits
  s4 : ∀ σ : Equiv.Perm (Fin 4), ∀ T, Z (s4Act σ T) = Z T

namespace SymTwistArray
variable {Z : Twist → ℝ}

def N (_h : SymTwistArray Z) : ℝ := sector Binary.w Z zeroBits zeroBits

def A (h : SymTwistArray Z) (m e : Bits) : ℝ := sector Binary.w Z m e / h.N

def B (h : SymTwistArray Z) (m k : Bits) : ℝ := Z (m, k) / h.N

def eps (h : SymTwistArray Z) : ℝ := paired Binary.w Z / h.N ^ 2 - 1

def q (h : SymTwistArray Z) : ℝ := h.B zeroBits zeroBits
def a (h : SymTwistArray Z) : ℝ := h.A zeroBits (unitBit 0)
def b (h : SymTwistArray Z) : ℝ := h.A zeroBits (true, true, false)
def c (h : SymTwistArray Z) : ℝ := h.A zeroBits (true, true, true)
def u (h : SymTwistArray Z) : ℝ := h.B zeroBits (unitBit 0)
def v (h : SymTwistArray Z) : ℝ := h.B zeroBits (true, true, false)
def wv (h : SymTwistArray Z) : ℝ := h.B zeroBits (true, true, true)
def hh (h : SymTwistArray Z) : ℝ := h.A (unitBit 0) (unitBit 0)
def D (h : SymTwistArray Z) (m k : Bits) : ℝ := h.q - h.B m k

variable (h : SymTwistArray Z)
include h

theorem A_nonneg (m e : Bits) : 0 ≤ h.A m e := div_nonneg (h.posA m e) h.posN.le
theorem B_nonneg (m k : Bits) : 0 ≤ h.B m k := div_nonneg (h.posB m k) h.posN.le
theorem A_zero_zero : h.A zeroBits zeroBits = 1 := div_self h.posN.ne'

theorem B_s4 (σ : Equiv.Perm (Fin 4)) (T : Twist) :
    h.B (s4Act σ T).1 (s4Act σ T).2 = h.B T.1 T.2 := by
  unfold B; rw [Prod.mk.eta, h.s4 σ T]

theorem B_s4_eq (σ : Equiv.Perm (Fin 4)) {m k m' k' : Bits}
    (hT : s4Act σ (m, k) = (m', k')) : h.B m' k' = h.B m k := by
  have h1 := h.B_s4 σ (m, k)
  rw [hT] at h1
  exact h1

theorem B_eq_sum_A (m k : Bits) :
    h.B m k = ∑ e : Bits, (8 * Binary.w k e) * h.A m e := by
  unfold B A
  rw [← fourier_inv Z m k, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem A_eq_avg_B (m e : Bits) :
    h.A m e = (1 / 8 : ℝ) * ∑ k : Bits, (8 * Binary.w k e) * h.B m k := by
  unfold A B sector
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem A_swap12 (m e : Bits) : h.A (swap12Bits m) (swap12Bits e) = h.A m e := by
  rw [h.A_eq_avg_B, h.A_eq_avg_B, ← Equiv.sum_comp swap12Equiv]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change 8 * Binary.w (swap12Bits k) (swap12Bits e) * h.B (swap12Bits m) (swap12Bits k) = _
  rw [w_swap12]
  have hs := h.B_s4 (Equiv.swap (1 : Fin 4) 2) (m, k)
  rw [s4Act_swap12_eq] at hs
  rw [hs]

theorem A_swap13 (m e : Bits) : h.A (swap13Bits m) (swap13Bits e) = h.A m e := by
  rw [h.A_eq_avg_B, h.A_eq_avg_B, ← Equiv.sum_comp swap13Equiv]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change 8 * Binary.w (swap13Bits k) (swap13Bits e) * h.B (swap13Bits m) (swap13Bits k) = _
  rw [w_swap13]
  have hs := h.B_s4 (Equiv.swap (1 : Fin 4) 3) (m, k)
  rw [s4Act_swap13_eq] at hs
  rw [hs]

theorem B_le_B_zero (m k : Bits) : h.B m k ≤ h.B m zeroBits := by
  rw [h.B_eq_sum_A m k, h.B_eq_sum_A m zeroBits]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 : 8 * Binary.w k e ≤ 1 := by
    rw [eight_mul_w_eq]; split_ifs <;> norm_num
  have h0 : 8 * Binary.w zeroBits e = 1 := by
    rw [eight_mul_w_eq]; rcases e with ⟨e1, e2, e3⟩; simp [zeroBits, bitDot]
  rw [h0, one_mul]
  exact mul_le_of_le_one_left (h.A_nonneg m e) h1

theorem A_le_A_zero (m e : Bits) : h.A m e ≤ h.A m zeroBits := by
  rw [h.A_eq_avg_B m e, h.A_eq_avg_B m zeroBits]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
  have h1 : 8 * Binary.w k e ≤ 1 := by
    rw [eight_mul_w_eq]; split_ifs <;> norm_num
  have h0 : 8 * Binary.w k zeroBits = 1 := by
    rw [eight_mul_w_eq]; rcases k with ⟨k1, k2, k3⟩; simp [zeroBits, bitDot]
  rw [h0, one_mul]
  exact mul_le_of_le_one_left (h.B_nonneg m k) h1

theorem B_zero_le_eight_A (m : Bits) : h.B m zeroBits ≤ 8 * h.A m zeroBits := by
  rw [h.B_eq_sum_A m zeroBits]
  have hsum : ∑ e : Bits, (8 * Binary.w zeroBits e) * h.A m e = ∑ e : Bits, h.A m e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have h0 : 8 * Binary.w zeroBits e = 1 := by
      rw [eight_mul_w_eq]; rcases e with ⟨e1, e2, e3⟩; simp [zeroBits, bitDot]
    rw [h0, one_mul]
  rw [hsum]
  calc ∑ e : Bits, h.A m e ≤ ∑ _e : Bits, h.A m zeroBits :=
        Finset.sum_le_sum fun e _ => h.A_le_A_zero m e
    _ = 8 * h.A m zeroBits := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        norm_num

theorem eps_eq_sum :
    h.eps = (∑ m : Bits, ∑ e : Bits, h.A m e * h.A e m) - 1 := by
  unfold eps A paired
  simp only [Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => by ring

theorem eps_nonneg : 0 ≤ h.eps := by
  rw [h.eps_eq_sum, sub_nonneg]
  have hmem : (zeroBits, zeroBits) ∈ (Finset.univ : Finset (Bits × Bits)) := Finset.mem_univ _
  have hle := Finset.single_le_sum (f := fun p : Bits × Bits => h.A p.1 p.2 * h.A p.2 p.1)
    (fun p _ => mul_nonneg (h.A_nonneg p.1 p.2) (h.A_nonneg p.2 p.1)) hmem
  rw [h.A_zero_zero, mul_one, Fintype.sum_prod_type] at hle
  exact hle

theorem B_zero_symm :
    h.B zeroBits (false, true, false) = h.u ∧
    h.B zeroBits (false, false, true) = h.u ∧
    h.B zeroBits (true, false, true) = h.v ∧
    h.B zeroBits (false, true, true) = h.v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.B_s4_eq (Equiv.swap (1 : Fin 4) 2) (m := zeroBits) (k := unitBit 0) rfl
  · exact h.B_s4_eq (Equiv.swap (1 : Fin 4) 3) (m := zeroBits) (k := unitBit 0) rfl
  · exact h.B_s4_eq (Equiv.swap (2 : Fin 4) 3) (m := zeroBits) (k := (true, true, false)) rfl
  · exact h.B_s4_eq (Equiv.swap (1 : Fin 4) 3) (m := zeroBits) (k := (true, true, false)) rfl

theorem A_zero_symm :
    h.A zeroBits (false, true, false) = h.a ∧
    h.A zeroBits (false, false, true) = h.a ∧
    h.A zeroBits (true, false, true) = h.b ∧
    h.A zeroBits (false, true, true) = h.b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [a, unitBit, zeroBits, swap12Bits] using h.A_swap12 zeroBits (true, false, false)
  · simpa [a, unitBit, zeroBits, swap13Bits] using h.A_swap13 zeroBits (true, false, false)
  · have h1 := h.A_swap13 zeroBits (true, true, false)
    have h2 := h.A_swap12 zeroBits (false, true, true)
    simpa [b, zeroBits, swap12Bits, swap13Bits] using h2.trans h1
  · simpa [b, zeroBits, swap13Bits] using h.A_swap13 zeroBits (true, true, false)

theorem single_edge_row_symm :
    h.A (false, true, false) zeroBits = h.A (unitBit 0) zeroBits ∧
    h.A (false, false, true) zeroBits = h.A (unitBit 0) zeroBits ∧
    h.A (false, true, false) (false, true, false) = h.hh ∧
    h.A (false, false, true) (false, false, true) = h.hh := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [unitBit, zeroBits, swap12Bits] using h.A_swap12 (true, false, false) zeroBits
  · simpa [unitBit, zeroBits, swap13Bits] using h.A_swap13 (true, false, false) zeroBits
  · simpa [hh, unitBit, swap12Bits] using h.A_swap12 (true, false, false) (true, false, false)
  · simpa [hh, unitBit, swap13Bits] using h.A_swap13 (true, false, false) (true, false, false)

theorem row_zero_formulas :
    h.q = 1 + 3 * h.a + 3 * h.b + h.c ∧
    h.u = 1 + h.a - h.b - h.c ∧
    h.v = 1 - h.a - h.b + h.c ∧
    h.wv = 1 - 3 * h.a + 3 * h.b - h.c := by
  have ⟨ha1, ha2, hb1, hb2⟩ := h.A_zero_symm
  have h0 := h.A_zero_zero
  dsimp only [a, b, c, zeroBits, unitBit] at h0 ha1 ha2 hb1 hb2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold q a b c
    rw [h.B_eq_sum_A zeroBits zeroBits]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Binary.w, Binary.sign, zeroBits, unitBit]
    norm_num; linarith
  · unfold u a b c
    rw [h.B_eq_sum_A zeroBits (unitBit 0)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Binary.w, Binary.sign, zeroBits, unitBit]
    norm_num; linarith
  · unfold v a b c
    rw [h.B_eq_sum_A zeroBits (true, true, false)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Binary.w, Binary.sign, zeroBits, unitBit]
    norm_num; linarith
  · unfold wv a b c
    rw [h.B_eq_sum_A zeroBits (true, true, true)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Binary.w, Binary.sign, zeroBits, unitBit]
    norm_num; linarith

theorem graph_identities :
    h.B (true, false, false) zeroBits = h.u ∧
    h.B (false, true, false) zeroBits = h.u ∧
    h.B (false, false, true) zeroBits = h.u ∧
    h.B (true, true, false) zeroBits = h.v ∧
    h.B (true, false, true) zeroBits = h.v ∧
    h.B (false, true, true) zeroBits = h.v ∧
    h.v ≤ h.u ∧ h.wv ≤ h.v ∧
    h.c ≤ h.a ∧ 2 * h.b ≤ h.a + h.c ∧ h.b ≤ h.a ∧ h.a ≤ 1 ∧ 1 ≤ h.q ∧ h.q ≤ 8 := by
  have h100 : h.B (true, false, false) zeroBits = h.u :=
    h.B_s4_eq (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) (m := zeroBits) (k := unitBit 0) rfl
  have h010 : h.B (false, true, false) zeroBits = h.u :=
    (h.B_s4_eq (Equiv.swap (1 : Fin 4) 2) (m := (true, false, false)) (k := zeroBits) rfl).trans h100
  have h001 : h.B (false, false, true) zeroBits = h.u :=
    (h.B_s4_eq (Equiv.swap (1 : Fin 4) 3) (m := (true, false, false)) (k := zeroBits) rfl).trans h100
  have h011 : h.B (false, true, true) zeroBits = h.v :=
    (h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := zeroBits) (k := (false, true, true)) rfl).trans
      h.B_zero_symm.2.2.2
  have h101 : h.B (true, false, true) zeroBits = h.v :=
    (h.B_s4_eq (Equiv.swap (1 : Fin 4) 2) (m := (false, true, true)) (k := zeroBits) rfl).trans h011
  have h110 : h.B (true, true, false) zeroBits = h.v :=
    (h.B_s4_eq (Equiv.swap (1 : Fin 4) 3) (m := (false, true, true)) (k := zeroBits) rfl).trans h011
  have hvu : h.v ≤ h.u := by
    have heq : h.B (false, false, true) (true, false, false) = h.v :=
      h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := zeroBits) (k := (true, true, false)) rfl
    rw [← heq, ← h001]
    exact h.B_le_B_zero _ _
  have hwv : h.wv ≤ h.v := by
    have heq : h.B (false, true, true) (true, false, false) = h.wv :=
      h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := zeroBits) (k := (true, true, true)) rfl
    rw [← heq, ← h011]
    exact h.B_le_B_zero _ _
  have ⟨hq, hu, hv, hw⟩ := h.row_zero_formulas
  have ha1 : h.a ≤ 1 := by
    have := h.A_le_A_zero zeroBits (unitBit 0)
    rw [h.A_zero_zero] at this
    exact this
  have hca : h.c ≤ h.a := by linarith
  have h2b : 2 * h.b ≤ h.a + h.c := by linarith
  have hba : h.b ≤ h.a := by linarith
  have ha0 : 0 ≤ h.a := h.A_nonneg _ _
  have hb0 : 0 ≤ h.b := h.A_nonneg _ _
  have hc0 : 0 ≤ h.c := h.A_nonneg _ _
  exact ⟨h100, h010, h001, h110, h101, h011, hvu, hwv, hca, h2b, hba, ha1,
    by linarith, by linarith⟩

theorem eps_lower_bounds :
    6 * h.a * h.A (unitBit 0) zeroBits ≤ h.eps ∧ 3 * h.hh ^ 2 ≤ h.eps := by
  have hnn : ∀ p : Bits × Bits, 0 ≤ h.A p.1 p.2 * h.A p.2 p.1 :=
    fun p => mul_nonneg (h.A_nonneg p.1 p.2) (h.A_nonneg p.2 p.1)
  have heps : h.eps = ∑ p ∈ (Finset.univ : Finset (Bits × Bits)).erase (zeroBits, zeroBits),
      h.A p.1 p.2 * h.A p.2 p.1 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Bits × Bits))
      (fun p => h.A p.1 p.2 * h.A p.2 p.1) (Finset.mem_univ (zeroBits, zeroBits))
    rw [h.A_zero_zero, mul_one, Fintype.sum_prod_type] at hsplit
    rw [h.eps_eq_sum]
    linarith
  have ⟨ha1, ha2, _, _⟩ := h.A_zero_symm
  have ⟨hm1, hm2, hd1, hd2⟩ := h.single_edge_row_symm
  dsimp only [a, zeroBits, unitBit] at ha1 ha2 hm1 hm2
  constructor
  · let S : Finset (Bits × Bits) :=
      {(zeroBits, (true, false, false)), ((true, false, false), zeroBits),
       (zeroBits, (false, true, false)), ((false, true, false), zeroBits),
       (zeroBits, (false, false, true)), ((false, false, true), zeroBits)}
    have hsub : S ⊆ (Finset.univ : Finset (Bits × Bits)).erase (zeroBits, zeroBits) := by
      decide
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
    rw [← heps] at hle
    have hS : ∑ p ∈ S, h.A p.1 p.2 * h.A p.2 p.1 = 6 * h.a * h.A (unitBit 0) zeroBits := by
      simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, zeroBits, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
        or_self, not_false_eq_true]
      unfold a unitBit zeroBits
      rw [ha1, ha2, hm1, hm2]
      ring
    linarith
  · let T : Finset (Bits × Bits) :=
      {((true, false, false), (true, false, false)),
       ((false, true, false), (false, true, false)),
       ((false, false, true), (false, false, true))}
    have hsub : T ⊆ (Finset.univ : Finset (Bits × Bits)).erase (zeroBits, zeroBits) := by
      decide
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
    rw [← heps] at hle
    have hT : ∑ p ∈ T, h.A p.1 p.2 * h.A p.2 p.1 = 3 * h.hh ^ 2 := by
      simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
        or_self, not_false_eq_true]
      rw [hd1, hd2]
      unfold hh unitBit
      ring
    linarith

theorem phase_dichotomy :
    (h.q - h.u ≤ 64 * h.eps / 3 ∧ h.a ≤ 8 * h.eps / 3 ∧
      h.b ≤ 8 * h.eps / 3 ∧ h.c ≤ 8 * h.eps / 3) ∨
    (h.u ≤ 8 * h.eps / 3) := by
  have ⟨hq, hu, hv, hw⟩ := h.row_zero_formulas
  have ⟨h100, _, _, _, _, _, hvu, hwv, _, _, _, _, _, _⟩ := h.graph_identities
  have hm : 1 + h.a - h.b - h.c ≤ 8 * h.A (unitBit 0) zeroBits := by
    rw [← hu, ← h100]
    exact h.B_zero_le_eight_A (unitBit 0)
  have hph := FluxPair.phase (a := h.a) (b := h.b) (c := h.c)
    (m := h.A (unitBit 0) zeroBits) (ε := h.eps)
    (h.A_nonneg _ _) (h.A_nonneg _ _)
    (by linarith) (by linarith) hm h.eps_lower_bounds.1
  rw [← hq, ← hu] at hph
  exact hph

theorem electric_branch (ha : 1 / 2 ≤ h.a) :
    h.u ≤ 8 * h.eps / 3 ∧
    (∀ m k : Bits, (m, k) ≠ (zeroBits, zeroBits) → h.B m k ≤ 8 * h.eps / 3) ∧
    (∀ m e : Bits, m ≠ zeroBits → h.A m e ≤ 8 * h.eps / 3) ∧
    (∀ e : Bits, 1 - h.A zeroBits e ≤ 8 * h.eps / 3) := by
  have ⟨hq, hu_eq, hv_eq, hw_eq⟩ := h.row_zero_formulas
  have ⟨h100, h010, h001, h110, h101, h011, hvu, hwv, _, _, _, _, _, _⟩ := h.graph_identities
  have hm : h.u ≤ 8 * h.A (unitBit 0) zeroBits := by
    rw [← h100]; exact h.B_zero_le_eight_A (unitBit 0)
  have hu_le : h.u ≤ 8 * h.eps / 3 := by
    have h6 := h.eps_lower_bounds.1
    have h1 := mul_le_mul_of_nonneg_right ha (h.A_nonneg (unitBit 0) zeroBits)
    linarith
  have htri : h.B (true, true, true) zeroBits ≤ h.u := by
    have heq : h.B (true, false, false) (false, true, true) = h.B (true, true, true) zeroBits :=
      h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := (true, true, true)) (k := zeroBits) rfl
    rw [← heq, ← h100]
    exact h.B_le_B_zero _ _
  have hB_le_u : ∀ m k : Bits, (m, k) ≠ (zeroBits, zeroBits) → h.B m k ≤ h.u := by
    intro m k hne
    rcases m with ⟨m1, m2, m3⟩
    cases m1 <;> cases m2 <;> cases m3
    · rcases k with ⟨k1, k2, k3⟩
      cases k1 <;> cases k2 <;> cases k3
      · exfalso; exact hne rfl
      · exact h.B_zero_symm.2.1.le
      · exact h.B_zero_symm.1.le
      · exact h.B_zero_symm.2.2.2.le.trans hvu
      · exact le_rfl
      · exact h.B_zero_symm.2.2.1.le.trans hvu
      · exact hvu
      · exact hwv.trans hvu
    · exact (h.B_le_B_zero _ _).trans h001.le
    · exact (h.B_le_B_zero _ _).trans h010.le
    · exact (h.B_le_B_zero _ _).trans (h011.le.trans hvu)
    · exact (h.B_le_B_zero _ _).trans h100.le
    · exact (h.B_le_B_zero _ _).trans (h101.le.trans hvu)
    · exact (h.B_le_B_zero _ _).trans (h110.le.trans hvu)
    · exact (h.B_le_B_zero _ _).trans htri
  have hA_m : ∀ m e : Bits, m ≠ zeroBits → h.A m e ≤ 8 * h.eps / 3 := by
    intro m e hm0
    have hle1 : h.A m e ≤ h.B m zeroBits := by
      rw [h.B_eq_sum_A m zeroBits]
      have hterm : h.A m e = (8 * Binary.w zeroBits e) * h.A m e := by
        rw [eight_mul_w_eq]; rcases e with ⟨e1, e2, e3⟩; simp [zeroBits, bitDot]
      rw [hterm]
      refine Finset.single_le_sum (f := fun e' => (8 * Binary.w zeroBits e') * h.A m e')
        (fun e' _ => ?_) (Finset.mem_univ e)
      rw [eight_mul_w_eq]; rcases e' with ⟨e1, e2, e3⟩; simp [zeroBits, bitDot, h.A_nonneg]
    exact (hle1.trans (hB_le_u m zeroBits (fun h0 => hm0 (congrArg Prod.fst h0)))).trans hu_le
  have hA_zero : ∀ e : Bits, 1 - h.A zeroBits e ≤ 8 * h.eps / 3 := by
    intro e
    have hdiff : 1 - h.A zeroBits e =
        (1 / 8 : ℝ) * ∑ k : Bits, (if bitDot k e then 2 * h.B zeroBits k else 0) := by
      conv_lhs =>
        rw [← h.A_zero_zero, h.A_eq_avg_B zeroBits zeroBits, h.A_eq_avg_B zeroBits e,
          ← mul_sub, ← Finset.sum_sub_distrib]
      apply congrArg ((1 / 8 : ℝ) * ·)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eight_mul_w_eq, eight_mul_w_eq]
      have hz : bitDot k zeroBits = false := by
        rcases k with ⟨k1, k2, k3⟩; simp [zeroBits, bitDot]
      rw [hz]
      cases bitDot k e
      · simp
      · simp; ring
    rw [hdiff]
    have hsum_le : ∑ k : Bits, (if bitDot k e then 2 * h.B zeroBits k else 0) ≤
        ∑ k : Bits, (if bitDot k e then 2 * h.u else 0) := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hdot
      · have hk0 : k ≠ zeroBits := by
          intro hk; subst hk; rcases e with ⟨e1, e2, e3⟩; simp [zeroBits, bitDot] at hdot
        have hBk := hB_le_u zeroBits k (fun hpair => hk0 (congrArg Prod.snd hpair))
        linarith
      · exact le_rfl
    have hcount : ∑ k : Bits, (if bitDot k e then 2 * h.u else 0) ≤ 8 * h.u := by
      have hu0 : 0 ≤ h.u := h.B_nonneg _ _
      rcases e with ⟨e1, e2, e3⟩
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitDot]
      cases e1 <;> cases e2 <;> cases e3 <;> simp <;> linarith
    linarith [hsum_le.trans hcount, hu_le]
  exact ⟨hu_le, fun m k hne => (hB_le_u m k hne).trans hu_le, hA_m, hA_zero⟩

theorem D_sub_D_zero (m k : Bits) :
    h.D m k - h.D m zeroBits = 2 * ∑ e : Bits, if bitDot e k then h.A m e else 0 := by
  unfold D
  rw [show h.q - h.B m k - (h.q - h.B m zeroBits) = h.B m zeroBits - h.B m k by ring,
    h.B_eq_sum_A m zeroBits, h.B_eq_sum_A m k, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eight_mul_w_eq, eight_mul_w_eq, bitDot_comm k e]
  have hz : bitDot zeroBits e = false := by rcases e with ⟨e1, e2, e3⟩; simp [zeroBits, bitDot]
  rw [hz]
  cases bitDot e k
  · simp
  · simp; ring

theorem D_union_bound (m k : Bits) :
    h.D m k ≤ h.D m (unitBit 0) + h.D m (unitBit 1) + h.D m (unitBit 2) - 2 * h.D m zeroBits := by
  have hk := h.D_sub_D_zero m k
  have h0 := h.D_sub_D_zero m (unitBit 0)
  have h1 := h.D_sub_D_zero m (unitBit 1)
  have h2 := h.D_sub_D_zero m (unitBit 2)
  have hsum : (∑ e : Bits, if bitDot e k then h.A m e else 0) ≤
      (∑ e : Bits, if bitDot e (unitBit 0) then h.A m e else 0) +
      (∑ e : Bits, if bitDot e (unitBit 1) then h.A m e else 0) +
      (∑ e : Bits, if bitDot e (unitBit 2) then h.A m e else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have hnn := h.A_nonneg m e
    rcases e with ⟨e1, e2, e3⟩
    rcases k with ⟨k1, k2, k3⟩
    cases e1 <;> cases e2 <;> cases e3 <;> cases k1 <;> cases k2 <;> cases k3 <;>
      simp [bitDot, unitBit] <;> linarith
  linarith

theorem D_single_edge (m : Bits)
    (hm : m = (true, false, false) ∨ m = (false, true, false) ∨ m = (false, false, true))
    (k : Bits) :
    h.D m k ≤ 6 * h.a + 4 * h.b - 2 * h.c + 2 * h.hh := by
  have ⟨hq, hu, hv, _⟩ := h.row_zero_formulas
  have ⟨h100, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h.graph_identities
  have base : ∀ k' : Bits, h.D (true, false, false) k' ≤ 6 * h.a + 4 * h.b - 2 * h.c + 2 * h.hh := by
    intro k'
    have hB010 : h.B (true, false, false) (false, true, false) = h.v :=
      (h.B_s4_eq (Equiv.swap (0 : Fin 4) 2) (m := zeroBits) (k := (false, true, true)) rfl).trans
        h.B_zero_symm.2.2.2
    have hB001 : h.B (true, false, false) (false, false, true) = h.v :=
      (h.B_s4_eq (Equiv.swap (0 : Fin 4) 3) (m := zeroBits) (k := (false, true, true)) rfl).trans
        h.B_zero_symm.2.2.2
    have hs1 := h.D_sub_D_zero (true, false, false) (false, true, false)
    have hs2 := h.D_sub_D_zero (true, false, false) (false, false, true)
    have hD0 : h.D (true, false, false) zeroBits = h.q - h.u := by unfold D; rw [h100]
    have hD1 : h.D (true, false, false) (false, true, false) = h.q - h.v := by unfold D; rw [hB010]
    have hD2 : h.D (true, false, false) (false, false, true) = h.q - h.v := by unfold D; rw [hB001]
    have hsum_k := h.D_sub_D_zero (true, false, false) k'
    have hpoint : (∑ e : Bits, if bitDot e k' then h.A (true, false, false) e else 0) ≤
        h.hh +
        (∑ e : Bits, if bitDot e (false, true, false) then h.A (true, false, false) e else 0) +
        (∑ e : Bits, if bitDot e (false, false, true) then h.A (true, false, false) e else 0) := by
      have hhh : h.hh = ∑ e : Bits, if e = (true, false, false) then h.A (true, false, false) e else 0 := by
        simp [hh, unitBit]
      rw [hhh, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hnn := h.A_nonneg (true, false, false) e
      rcases e with ⟨e1, e2, e3⟩
      rcases k' with ⟨k1, k2, k3⟩
      cases e1 <;> cases e2 <;> cases e3 <;> cases k1 <;> cases k2 <;> cases k3 <;>
        simp [bitDot] <;> linarith
    linarith [hq, hu, hv, hs1, hs2, hD0, hD1, hD2, hsum_k, hpoint]
  rcases hm with rfl | rfl | rfl
  · exact base k
  · have hsw := h.B_s4 (Equiv.swap (1 : Fin 4) 2) ((false, true, false), k)
    rw [s4Act_swap12_eq] at hsw
    have hD : h.D (false, true, false) k = h.D (true, false, false) (swap12Bits k) := by
      change h.q - h.B (false, true, false) k = h.q - h.B (true, false, false) (swap12Bits k)
      change h.B (true, false, false) (swap12Bits k) = h.B (false, true, false) k at hsw
      rw [hsw]
    rw [hD]; exact base (swap12Bits k)
  · have hsw := h.B_s4 (Equiv.swap (1 : Fin 4) 3) ((false, false, true), k)
    rw [s4Act_swap13_eq] at hsw
    have hD : h.D (false, false, true) k = h.D (true, false, false) (swap13Bits k) := by
      change h.q - h.B (false, false, true) k = h.q - h.B (true, false, false) (swap13Bits k)
      change h.B (true, false, false) (swap13Bits k) = h.B (false, false, true) k at hsw
      rw [hsw]
    rw [hD]; exact base (swap13Bits k)

theorem magnetic_branch (ha : h.a ≤ 1 / 2) :
    h.a ≤ 8 * h.eps / 3 ∧
    (∀ m k : Bits, 0 ≤ h.D m k ∧ h.D m k ≤ 18 * h.a + 6 * h.hh) ∧
    (∀ m k : Bits, 0 ≤ 1 - h.B m k / h.q ∧ 1 - h.B m k / h.q ≤ 48 * h.eps + 2 * Real.sqrt (3 * h.eps)) ∧
    (∀ m : Bits, |h.A m zeroBits - 1| ≤ 18 * h.a + 6 * h.hh) ∧
    (∀ m e : Bits, e ≠ zeroBits → h.A m e ≤ 9 * h.a + 3 * h.hh) := by
  have ⟨hq, hu, hv, hw⟩ := h.row_zero_formulas
  have ⟨h100, h010, h001, h110, h101, h011, hvu, hwv, hca, h2b, hba, _, hq1, _⟩ :=
    h.graph_identities
  have ha0 : 0 ≤ h.a := h.A_nonneg _ _
  have hb0 : 0 ≤ h.b := h.A_nonneg _ _
  have hc0 : 0 ≤ h.c := h.A_nonneg _ _
  have hhh0 : 0 ≤ h.hh := h.A_nonneg _ _
  have hm : 1 + h.a - h.b - h.c ≤ 8 * h.A (unitBit 0) zeroBits := by
    rw [← hu, ← h100]; exact h.B_zero_le_eight_A (unitBit 0)
  have hm' : 1 / 2 ≤ 8 * h.A (unitBit 0) zeroBits := by linarith
  have ha_le : h.a ≤ 8 * h.eps / 3 := by
    have h1 := mul_le_mul_of_nonneg_left hm' ha0
    linarith [h.eps_lower_bounds.1]

  have hD_011 : ∀ k : Bits, h.D (false, true, true) k ≤ 10 * h.a + 4 * h.hh := by
    intro k
    have hD0 : h.D (false, true, true) zeroBits = h.q - h.v := by unfold D; rw [h011]
    have hD1 : h.D (false, true, true) (unitBit 0) = h.q - h.wv := by
      have heq : h.B (false, true, true) (true, false, false) = h.wv :=
        h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := zeroBits) (k := (true, true, true)) rfl
      unfold D unitBit; rw [heq]
    have hD2 : h.D (false, true, true) (unitBit 1) ≤ 6 * h.a + 4 * h.b - 2 * h.c + 2 * h.hh := by
      have heq : h.B (false, true, true) (false, true, false) =
          h.B (false, true, false) (true, true, false) :=
        h.B_s4_eq (Equiv.swap (0 : Fin 4) 2) (m := (false, true, false)) (k := (true, true, false)) rfl
      change h.q - h.B (false, true, true) (false, true, false) ≤ _
      rw [heq]
      exact h.D_single_edge (false, true, false) (Or.inr (Or.inl rfl)) (true, true, false)
    have hD3 : h.D (false, true, true) (unitBit 2) ≤ 6 * h.a + 4 * h.b - 2 * h.c + 2 * h.hh := by
      have heq : h.B (false, true, true) (false, false, true) =
          h.B (false, false, true) (true, false, true) :=
        h.B_s4_eq (Equiv.swap (0 : Fin 4) 3) (m := (false, false, true)) (k := (true, false, true)) rfl
      change h.q - h.B (false, true, true) (false, false, true) ≤ _
      rw [heq]
      exact h.D_single_edge (false, false, true) (Or.inr (Or.inr rfl)) (true, false, true)
    have hun := h.D_union_bound (false, true, true) k
    linarith

  have hD_111 : ∀ k : Bits, h.D (true, true, true) k ≤ 18 * h.a + 6 * h.hh := by
    intro k
    have hD0_ge : h.q - h.u ≤ h.D (true, true, true) zeroBits := by
      have heq : h.B (true, true, true) zeroBits = h.B (true, false, false) (false, true, true) :=
        h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := (true, false, false)) (k := (false, true, true)) rfl
      unfold D; rw [heq, ← h100]
      linarith [h.B_le_B_zero (true, false, false) (false, true, true)]
    have hD1 : h.D (true, true, true) (unitBit 0) ≤ 6 * h.a + 4 * h.b - 2 * h.c + 2 * h.hh := by
      have heq : h.B (true, true, true) (true, false, false) =
          h.B (true, false, false) (true, true, true) :=
        h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := (true, false, false)) (k := (true, true, true)) rfl
      change h.q - h.B (true, true, true) (true, false, false) ≤ _
      rw [heq]
      exact h.D_single_edge (true, false, false) (Or.inl rfl) (true, true, true)
    have hD2 : h.D (true, true, true) (unitBit 1) ≤ 6 * h.a + 4 * h.b - 2 * h.c + 2 * h.hh := by
      have heq : h.B (true, true, true) (false, true, false) =
          h.B (false, true, false) (true, true, true) :=
        h.B_s4_eq (Equiv.swap (0 : Fin 4) 2) (m := (false, true, false)) (k := (true, true, true)) rfl
      change h.q - h.B (true, true, true) (false, true, false) ≤ _
      rw [heq]
      exact h.D_single_edge (false, true, false) (Or.inr (Or.inl rfl)) (true, true, true)
    have hD3 : h.D (true, true, true) (unitBit 2) ≤ 6 * h.a + 4 * h.b - 2 * h.c + 2 * h.hh := by
      have heq : h.B (true, true, true) (false, false, true) =
          h.B (false, false, true) (true, true, true) :=
        h.B_s4_eq (Equiv.swap (0 : Fin 4) 3) (m := (false, false, true)) (k := (true, true, true)) rfl
      change h.q - h.B (true, true, true) (false, false, true) ≤ _
      rw [heq]
      exact h.D_single_edge (false, false, true) (Or.inr (Or.inr rfl)) (true, true, true)
    have hun := h.D_union_bound (true, true, true) k
    linarith
  have hD_nonneg : ∀ m k : Bits, 0 ≤ h.D m k := by
    intro m k
    have h1 : h.D m zeroBits ≤ h.D m k := by
      have hsub := h.D_sub_D_zero m k
      have hnn : 0 ≤ ∑ e : Bits, if bitDot e k then h.A m e else 0 :=
        Finset.sum_nonneg fun e _ => by split_ifs; exact h.A_nonneg m e; exact le_rfl
      linarith
    have h0 : 0 ≤ h.D m zeroBits := by
      unfold D
      rcases m with ⟨m1, m2, m3⟩
      cases m1 <;> cases m2 <;> cases m3
      · change 0 ≤ h.q - h.q; linarith
      · rw [h001]; linarith
      · rw [h010]; linarith
      · rw [h011]; linarith
      · rw [h100]; linarith
      · rw [h101]; linarith
      · rw [h110]; linarith
      · have heq : h.B (true, true, true) zeroBits = h.B (true, false, false) (false, true, true) :=
          h.B_s4_eq (Equiv.swap (0 : Fin 4) 1) (m := (true, false, false)) (k := (false, true, true)) rfl
        rw [heq]
        have hle := (h.B_le_B_zero (true, false, false) (false, true, true)).trans h100.le
        linarith
    linarith
  have hD_le : ∀ m k : Bits, h.D m k ≤ 18 * h.a + 6 * h.hh := by
    intro m k
    rcases m with ⟨m1, m2, m3⟩
    cases m1 <;> cases m2 <;> cases m3
    · unfold D
      rcases k with ⟨k1, k2, k3⟩
      cases k1 <;> cases k2 <;> cases k3
      · change h.q - h.q ≤ _; linarith
      · change h.q - h.B zeroBits (false, false, true) ≤ _; rw [h.B_zero_symm.2.1]; linarith
      · change h.q - h.B zeroBits (false, true, false) ≤ _; rw [h.B_zero_symm.1]; linarith
      · change h.q - h.B zeroBits (false, true, true) ≤ _; rw [h.B_zero_symm.2.2.2]; linarith
      · change h.q - h.u ≤ _; linarith
      · change h.q - h.B zeroBits (true, false, true) ≤ _; rw [h.B_zero_symm.2.2.1]; linarith
      · change h.q - h.v ≤ _; linarith
      · change h.q - h.wv ≤ _; linarith
    · linarith [h.D_single_edge (false, false, true) (Or.inr (Or.inr rfl)) k]
    · linarith [h.D_single_edge (false, true, false) (Or.inr (Or.inl rfl)) k]
    · linarith [hD_011 k]
    · linarith [h.D_single_edge (true, false, false) (Or.inl rfl) k]
    · have hsw := h.B_s4 (Equiv.swap (1 : Fin 4) 2) ((true, false, true), k)
      rw [s4Act_swap12_eq] at hsw
      have hDeq : h.D (true, false, true) k = h.D (false, true, true) (swap12Bits k) := by
        change h.q - h.B (true, false, true) k = h.q - h.B (false, true, true) (swap12Bits k)
        change h.B (false, true, true) (swap12Bits k) = h.B (true, false, true) k at hsw
        rw [hsw]
      rw [hDeq]; linarith [hD_011 (swap12Bits k)]
    · have hsw := h.B_s4 (Equiv.swap (1 : Fin 4) 3) ((true, true, false), k)
      rw [s4Act_swap13_eq] at hsw
      have hDeq : h.D (true, true, false) k = h.D (false, true, true) (swap13Bits k) := by
        change h.q - h.B (true, true, false) k = h.q - h.B (false, true, true) (swap13Bits k)
        change h.B (false, true, true) (swap13Bits k) = h.B (true, true, false) k at hsw
        rw [hsw]
      rw [hDeq]; linarith [hD_011 (swap13Bits k)]
    · exact hD_111 k
  have h6h : 6 * h.hh ≤ 2 * Real.sqrt (3 * h.eps) := by
    have hsq : (6 * h.hh) ^ 2 ≤ (2 * Real.sqrt (3 * h.eps)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [h.eps_nonneg])]
      linarith [h.eps_lower_bounds.2]
    exact (sq_le_sq₀ (by linarith) (by positivity)).mp hsq
  have hB_ratio : ∀ m k : Bits,
      0 ≤ 1 - h.B m k / h.q ∧ 1 - h.B m k / h.q ≤ 48 * h.eps + 2 * Real.sqrt (3 * h.eps) := by
    intro m k
    have hq_pos : 0 < h.q := by linarith
    have heq : 1 - h.B m k / h.q = h.D m k / h.q := by
      unfold D; field_simp [hq_pos.ne']
    rw [heq]
    refine ⟨div_nonneg (hD_nonneg m k) hq_pos.le, ?_⟩
    have hdiv : h.D m k / h.q ≤ h.D m k := div_le_self (hD_nonneg m k) hq1
    linarith [hdiv, hD_le m k, ha_le, h6h]
  have hA0 : ∀ m : Bits, |h.A m zeroBits - 1| ≤ 18 * h.a + 6 * h.hh := by
    intro m
    have havg : h.A m zeroBits = h.q - (1 / 8 : ℝ) * ∑ k : Bits, h.D m k := by
      rw [h.A_eq_avg_B m zeroBits]
      have hsum : ∑ k : Bits, (8 * Binary.w k zeroBits) * h.B m k = ∑ k : Bits, (h.q - h.D m k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [eight_mul_w_eq]
        have hz : bitDot k zeroBits = false := by rcases k with ⟨k1, k2, k3⟩; simp [zeroBits, bitDot]
        rw [hz]; unfold D; simp
      rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      norm_num; ring
    have hsum_nn : 0 ≤ ∑ k : Bits, h.D m k := Finset.sum_nonneg fun k _ => hD_nonneg m k
    have hsum_le : ∑ k : Bits, h.D m k ≤ 8 * (18 * h.a + 6 * h.hh) := by
      calc ∑ k : Bits, h.D m k ≤ ∑ _k : Bits, (18 * h.a + 6 * h.hh) :=
            Finset.sum_le_sum fun k _ => hD_le m k
        _ = 8 * (18 * h.a + 6 * h.hh) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; norm_num
    rw [abs_le]
    constructor <;> linarith
  have hAe : ∀ m e : Bits, e ≠ zeroBits → h.A m e ≤ 9 * h.a + 3 * h.hh := by
    intro m e he0
    have hex : ∃ k : Bits, bitDot e k = true := by
      rcases e with ⟨e1, e2, e3⟩
      cases e1
      · cases e2
        · cases e3
          · exfalso; exact he0 rfl
          · exact ⟨unitBit 2, rfl⟩
        · exact ⟨unitBit 1, by cases e3 <;> rfl⟩
      · exact ⟨unitBit 0, by cases e2 <;> cases e3 <;> rfl⟩
    obtain ⟨k, hk⟩ := hex
    have hsub := h.D_sub_D_zero m k
    have hsingle : h.A m e ≤ ∑ e' : Bits, if bitDot e' k then h.A m e' else 0 := by
      have hterm : h.A m e = if bitDot e k then h.A m e else 0 := by rw [hk]; rfl
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun e' : Bits => if bitDot e' k then h.A m e' else 0)
        (fun e' _ => by split_ifs; exact h.A_nonneg m e'; exact le_rfl)
        (Finset.mem_univ e)
    linarith [hD_nonneg m zeroBits, hD_le m k, hsub, hsingle]
  exact ⟨ha_le, fun m k => ⟨hD_nonneg m k, hD_le m k⟩, hB_ratio, hA0, hAe⟩

end SymTwistArray

def sharpSqrtWitness (δ : ℝ) (T : Twist) : ℝ :=
  1 - δ * if bitDot T.1 T.2 then 1 else 0

theorem sharpSqrtWitness_sector (δ : ℝ) (m e : Bits) :
    sector Binary.w (sharpSqrtWitness δ) m e =
      if m = zeroBits then (if e = zeroBits then 1 else 0)
      else if e = zeroBits then 1 - δ / 2
      else if e = m then δ / 2
      else 0 := by
  unfold sector sharpSqrtWitness
  rcases m with ⟨m1, m2, m3⟩
  rcases e with ⟨e1, e2, e3⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases m1 <;> cases m2 <;> cases m3 <;> cases e1 <;> cases e2 <;> cases e3 <;>
    simp [Binary.w, Binary.sign, bitDot, zeroBits] <;> ring

theorem sharpSqrtWitness_spec {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ h : SymTwistArray (sharpSqrtWitness δ),
      h.eps = 7 * δ ^ 2 / 4 ∧
      h.q = 1 ∧
      1 - h.B (unitBit 0) (unitBit 0) / h.q = δ := by
  have hS : SymTwistArray (sharpSqrtWitness δ) :=
    { posA := fun m e => by
        rw [sharpSqrtWitness_sector]; split_ifs <;> linarith
      posB := fun m k => by
        unfold sharpSqrtWitness; split_ifs <;> linarith
      posN := by
        rw [sharpSqrtWitness_sector]; simp
      s4 := fun σ T => by
        unfold sharpSqrtWitness; rw [bitDot_s4Act] }
  have hN : hS.N = 1 := by unfold SymTwistArray.N; rw [sharpSqrtWitness_sector]; simp
  refine ⟨hS, ?_, ?_, ?_⟩
  · have hA : ∀ m e, hS.A m e = sector Binary.w (sharpSqrtWitness δ) m e := by
      intro m e; unfold SymTwistArray.A; rw [hN, div_one]
    rw [hS.eps_eq_sum]
    simp_rw [hA, sharpSqrtWitness_sector]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, zeroBits]
    norm_num; ring
  · unfold SymTwistArray.q SymTwistArray.B
    rw [hN, div_one]; simp [sharpSqrtWitness, zeroBits, bitDot]
  · unfold SymTwistArray.q SymTwistArray.B
    rw [hN, div_one, div_one]; simp [sharpSqrtWitness, zeroBits, unitBit, bitDot]

def sharpLinearWitness (p : ℝ) (T : Twist) : ℝ :=
  if T = (zeroBits, zeroBits) then 1 + 7 * (1 - p) else p

theorem sharpLinearWitness_sector (p : ℝ) (m e : Bits) :
    sector Binary.w (sharpLinearWitness p) m e =
      (if m = zeroBits then 1 - p else 0) + (if e = zeroBits then p else 0) := by
  unfold sector sharpLinearWitness
  rcases m with ⟨m1, m2, m3⟩
  rcases e with ⟨e1, e2, e3⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases m1 <;> cases m2 <;> cases m3 <;> cases e1 <;> cases e2 <;> cases e3 <;>
    simp [Binary.w, Binary.sign, zeroBits] <;> ring

theorem sharpLinearWitness_spec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ h : SymTwistArray (sharpLinearWitness p),
      h.eps = 14 * p * (1 - p) ∧
      h.a = 1 - p ∧
      ∀ m k, (m, k) ≠ (zeroBits, zeroBits) → h.B m k = p := by
  have hzero_act : ∀ σ : Equiv.Perm (Fin 4), s4Act σ (zeroBits, zeroBits) = (zeroBits, zeroBits) := by
    intro σ
    have h0 : ∀ i j : Fin 4, edgeVal (zeroBits, zeroBits) i j = false :=
      fun i j => by fin_cases i <;> fin_cases j <;> rfl
    unfold s4Act; simp only [h0]; rfl
  have hS : SymTwistArray (sharpLinearWitness p) :=
    { posA := fun m e => by
        rw [sharpLinearWitness_sector]; split_ifs <;> linarith
      posB := fun m k => by
        unfold sharpLinearWitness; split_ifs <;> linarith
      posN := by
        rw [sharpLinearWitness_sector]; simp
      s4 := fun σ T => by
        unfold sharpLinearWitness
        have hiff : s4Act σ T = (zeroBits, zeroBits) ↔ T = (zeroBits, zeroBits) := by
          constructor
          · intro h1
            have := congrArg (s4Act σ⁻¹) h1
            rw [← s4Act_mul, mul_inv_cancel, s4Act_one, hzero_act] at this
            exact this
          · intro h1; rw [h1, hzero_act]
        simp [hiff] }
  have hN : hS.N = 1 := by unfold SymTwistArray.N; rw [sharpLinearWitness_sector]; simp
  refine ⟨hS, ?_, ?_, ?_⟩
  · have hA : ∀ m e, hS.A m e = sector Binary.w (sharpLinearWitness p) m e := by
      intro m e; unfold SymTwistArray.A; rw [hN, div_one]
    rw [hS.eps_eq_sum]
    simp_rw [hA, sharpLinearWitness_sector]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, zeroBits]
    norm_num; ring
  · unfold SymTwistArray.a SymTwistArray.A
    rw [hN, div_one, sharpLinearWitness_sector]; simp [unitBit, zeroBits]
  · intro m k hne
    unfold SymTwistArray.B
    rw [hN, div_one]
    unfold sharpLinearWitness
    simp [hne]

theorem eight_sector_assembly_sharp
    {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hcost : cost N R t ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (htime : t * a ≤ τ)
    (hL_large : 2 * log 24 ≤ log (125 / 32) * n / (12 * t))

    (F : ℕ → Bits → Bits → ℝ)
    (hF_nn : ∀ l m e, 3 ≤ l → 0 ≤ F l m e)
    (hF_anti : ∀ l₁ l₂ m e, 3 ≤ l₁ → l₁ ≤ l₂ → F l₂ m e ≤ F l₁ m e)
    (hF_N : ∀ l, 3 ≤ l → F l zeroBits zeroBits = N n n n l)
    (hF_R : ∀ l, 3 ≤ l → (∑ m : Bits, ∑ e : Bits, F l m e * F l e m) - F l zeroBits zeroBits ^ 2 = R n n n l)

    (hZ_sym : SymTwistArray (fun T => ∑ e : Bits, (8 * Binary.w T.2 e) * F n T.1 e))
    (hZ_pos_s : ∀ l m k, 3 ≤ l → 0 ≤ ∑ e : Bits, (8 * Binary.w k e) * F l m e)
    (hZ_dom_s : ∀ l m, 3 ≤ l → ∑ e : Bits, F l m e ≤ ∑ e : Bits, F l zeroBits e)

    (rTop : Bits → Bits → ℝ)
    (hrTop : ∀ m e, 0 ≤ rTop m e ∧ rTop m e ≤ 1)
    (hTop_mag : ∀ s m, 3 ≤ s → s ≤ n → F n m zeroBits ≤ (rTop m zeroBits) ^ (n - s) * (∑ e : Bits, F s m e))
    (hTop_elec : ∀ s e, 3 ≤ s → s ≤ n → F n zeroBits e ≤ (rTop zeroBits e) ^ (n - s) * F s zeroBits e) :
    let L : ℝ := log (125 / 32) * n / (12 * t)
    let η : ℝ := exp (-L)
    ∃ s : ℕ, 3 ≤ s ∧ 3 * s ≤ n ∧ n < 6 * s ∧
      ((∀ m : Bits,
          1 - (rTop m zeroBits) ^ n ≤ 32 * η ∧
          (∑ e : Bits, F s m e) - (rTop m zeroBits) ^ s ≤ 24 * η ∧
          (∀ E' : ℝ, exp (-a * E') ^ s ≤ (∑ e : Bits, F s m e) - (rTop m zeroBits) ^ s →
            log (125 / 32) / (8 * τ) ≤ E')) ∨
       (∀ e : Bits,
          1 - (rTop zeroBits e) ^ n ≤ 32 * η ∧
          F s zeroBits e - (rTop zeroBits e) ^ s ≤ 24 * η ∧
          (∀ m : Bits, m ≠ zeroBits → ∀ e' : Bits, F s m e' ≤ 24 * η) ∧
          (∀ E' : ℝ, exp (-a * E') ^ s ≤ 24 * η →
            log (125 / 32) / (8 * τ) ≤ E'))) := by
  dsimp only
  set L : ℝ := log (125 / 32) * n / (12 * t)
  set η : ℝ := exp (-L)
  set δ : ℝ := exp (-(log (125 / 32)) * n / (6 * t))
  have hδ_eq : δ = η ^ 2 := by
    dsimp only [δ, η, L]
    rw [sq, ← exp_add]
    congr 1; ring
  have hη_pos : 0 < η := exp_pos _
  have hη_le : η ≤ 1 / 576 := by
    dsimp only [η]
    have h1 : -L ≤ -(2 * log 24) := by linarith
    have h2 : exp (-(2 * log 24)) = 1 / 576 := by
      rw [exp_neg, show (2 : ℝ) * log 24 = log ((24 : ℝ) ^ (2 : ℕ)) by rw [log_pow]; norm_num,
        exp_log (by norm_num)]
      norm_num
    exact (exp_le_exp.mpr h1).trans h2.le
  obtain ⟨s, hs3, h3s, h6s, hsample⟩ := hLaw.samples_sharp ht hn hcost
  have hn3 : 3 ≤ n := by omega
  have hsn : s ≤ n := by omega
  have h2sn : 2 * s ≤ n := by omega
  have hNs_ge : 1 ≤ N n n n s := (hLaw.pos n n n s hn3 hn3 hn3 hs3).1
  have hNn_ge : 1 ≤ N n n n n := (hLaw.pos n n n n hn3 hn3 hn3 hn3).1
  have hRs_nn : 0 ≤ R n n n s := (hLaw.pos n n n s hn3 hn3 hn3 hs3).2
  have hRn_nn : 0 ≤ R n n n n := (hLaw.pos n n n n hn3 hn3 hn3 hn3).2
  have hNs_le : N n n n s ≤ 1 + δ := by
    linarith [hsample, hRs_nn, sq_nonneg (N n n n s - 1)]
  have hRs_le : R n n n s ≤ δ := by
    have h1 : 1 ≤ N n n n s ^ 2 := one_le_pow₀ hNs_ge
    linarith [hsample]
  have hRn_le : R n n n n ≤ δ :=
    (hLaw.anti n n n s n hn3 hn3 hn3 hs3 hsn).2.trans hRs_le

  let Zn : Twist → ℝ := fun T => ∑ e : Bits, (8 * Binary.w T.2 e) * F n T.1 e
  have hsec_eq : ∀ m e : Bits, sector Binary.w Zn m e = F n m e := by
    intro m e
    unfold sector Zn
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ e' : Bits,
        ∑ k : Bits, Binary.w k e * (8 * Binary.w k e' * F n m e') =
          (if e' = e then 1 else 0) * F n m e' := by
      intro e'
      have hrew : ∀ k : Bits, Binary.w k e * (8 * Binary.w k e' * F n m e') =
          ((8 * Binary.w k e') * Binary.w k e) * F n m e' := fun k => by ring
      simp_rw [hrew, ← Finset.sum_mul, w_orth]
    simp_rw [hinner]
    simp
  have hN_sym : hZ_sym.N = N n n n n := by
    unfold SymTwistArray.N; rw [hsec_eq, hF_N n hn3]
  have hA_eq : ∀ m e : Bits, hZ_sym.A m e = F n m e / N n n n n := by
    intro m e; unfold SymTwistArray.A; rw [hsec_eq, hN_sym]
  have heps_le : hZ_sym.eps ≤ δ := by
    rw [hZ_sym.eps_eq_sum]
    have hsum : ∑ m : Bits, ∑ e : Bits, hZ_sym.A m e * hZ_sym.A e m =
        (∑ m : Bits, ∑ e : Bits, F n m e * F n e m) / N n n n n ^ 2 := by
      simp_rw [hA_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => by ring
    rw [hsum]
    have hR := hF_R n hn3
    rw [hF_N n hn3] at hR
    have hN2 : 1 ≤ N n n n n ^ 2 := one_le_pow₀ hNn_ge
    have hN2_pos : 0 < N n n n n ^ 2 := by linarith
    have heq : (∑ m : Bits, ∑ e : Bits, F n m e * F n e m) / N n n n n ^ 2 - 1 =
        R n n n n / N n n n n ^ 2 := by
      rw [sub_eq_iff_eq_add,
        show R n n n n / N n n n n ^ 2 + 1 = (R n n n n + N n n n n ^ 2) / N n n n n ^ 2 by
          field_simp [hN2_pos.ne'],
        ← hR]
      ring
    rw [heq]
    exact (div_le_self hRn_nn hN2).trans hRn_le

  have hrem_E : ∀ E' : ℝ, exp (-a * E') ^ s ≤ 24 * η → log (125 / 32) / (8 * τ) ≤ E' := by
    intro E' hE'
    have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have h1 := FluxPair.remainder_energy hs_pos ha (by linarith) hE'
    have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos (by exact_mod_cast (show 0 < t by omega)) ha) htime
    have h3sR : 3 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3s
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hL_ge : log (125 / 32) / (8 * τ) ≤ L / (2 * (s : ℝ) * a) := by
      dsimp only [L]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlog_nn : 0 ≤ log (125 / 32) := log_nonneg (by norm_num)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 12 * (t : ℝ))]
      have hmul1 : log (125 / 32) * (3 * (s : ℝ)) * (t * a) ≤
          log (125 / 32) * (n : ℝ) * τ := by
        have hst : 3 * (s : ℝ) * (t * a) ≤ (n : ℝ) * τ :=
          mul_le_mul h3sR htime (mul_nonneg ht_pos.le ha.le) (Nat.cast_nonneg n)
        nlinarith [mul_le_mul_of_nonneg_left hst hlog_nn]
      nlinarith
    exact hL_ge.trans h1

  have hpair_s : ∀ m e : Bits, (m, e) ≠ (zeroBits, zeroBits) → F s m e * F s e m ≤ δ := by
    intro m e hne
    have hR := hF_R s hs3
    have hmem : (m, e) ∈ (Finset.univ : Finset (Bits × Bits)).erase (zeroBits, zeroBits) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hle := Finset.single_le_sum (f := fun p : Bits × Bits => F s p.1 p.2 * F s p.2 p.1)
      (fun p _ => mul_nonneg (hF_nn s p.1 p.2 hs3) (hF_nn s p.2 p.1 hs3)) hmem
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Bits × Bits))
      (fun p => F s p.1 p.2 * F s p.2 p.1) (Finset.mem_univ (zeroBits, zeroBits))
    rw [Fintype.sum_prod_type] at hsplit
    have hsq : F s zeroBits zeroBits * F s zeroBits zeroBits = F s zeroBits zeroBits ^ 2 := by ring
    linarith [hle, hsplit, hsq, hR, hRs_le]
  refine ⟨s, hs3, h3s, h6s, ?_⟩
  by_cases hbranch : hZ_sym.a ≤ 1 / 2
  ·
    left
    have ⟨ha_le, _, _, hA0_all, _⟩ := hZ_sym.magnetic_branch hbranch
    have h6h : 6 * hZ_sym.hh ≤ 2 * Real.sqrt (3 * hZ_sym.eps) := by
      have hhh0 : 0 ≤ hZ_sym.hh := hZ_sym.A_nonneg (unitBit 0) (unitBit 0)
      have hsq : (6 * hZ_sym.hh) ^ 2 ≤ (2 * Real.sqrt (3 * hZ_sym.eps)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hZ_sym.eps_nonneg])]
        linarith [hZ_sym.eps_lower_bounds.2]
      exact (sq_le_sq₀ (by linarith) (by positivity)).mp hsq
    have hsqrt_le : 2 * Real.sqrt (3 * hZ_sym.eps) ≤ 4 * η := by
      have h3 : 3 * hZ_sym.eps ≤ 4 * η ^ 2 := by linarith [heps_le, hδ_eq, sq_nonneg η]
      have hsq : (2 * Real.sqrt (3 * hZ_sym.eps)) ^ 2 ≤ (4 * η) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith [hZ_sym.eps_nonneg])]
        nlinarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hFm0_ge : ∀ m : Bits, 1 - 8 * η ≤ F n m zeroBits := by
      intro m
      have hA_lo : 1 - (18 * hZ_sym.a + 6 * hZ_sym.hh) ≤ hZ_sym.A m zeroBits := by
        linarith [(abs_le.mp (hA0_all m)).1]
      have h18a : 18 * hZ_sym.a ≤ 48 * η ^ 2 := by linarith [ha_le, heps_le, hδ_eq]
      have h48 : 48 * η ^ 2 ≤ 4 * η := by nlinarith [hη_pos, hη_le]
      have hA8 : 1 - 8 * η ≤ hZ_sym.A m zeroBits := by linarith
      have hAN : hZ_sym.A m zeroBits ≤ F n m zeroBits := by
        rw [hA_eq]; exact div_le_self (hF_nn n m zeroBits hn3) hNn_ge
      linarith
    have hF0e_s : ∀ e : Bits, e ≠ zeroBits → F s zeroBits e ≤ 2 * δ := by
      intro e he0
      have hge : 1 / 2 ≤ F s e zeroBits := by
        have h1 := hFm0_ge e
        have h2 := hF_anti s n e zeroBits hs3 hsn
        linarith [hη_le]
      exact FluxPair.opposite_small (hF_nn s zeroBits e hs3) hge
        (by rw [mul_comm]; exact hpair_s zeroBits e (fun h0 => he0 (congrArg Prod.snd h0)))
    have hbudget : ∀ m : Bits, ∑ e : Bits, F s m e ≤ 1 + 8 * η := by
      intro m
      have h1 := hZ_dom_s s m hs3
      have hsum0 : ∑ e : Bits, F s zeroBits e =
          F s zeroBits zeroBits + ∑ e ∈ (Finset.univ : Finset Bits).erase zeroBits, F s zeroBits e :=
        (Finset.add_sum_erase Finset.univ (fun e => F s zeroBits e) (Finset.mem_univ zeroBits)).symm
      have herase : ∑ e ∈ (Finset.univ : Finset Bits).erase zeroBits, F s zeroBits e ≤ 7 * (2 * δ) := by
        calc ∑ e ∈ (Finset.univ : Finset Bits).erase zeroBits, F s zeroBits e
            ≤ ∑ _e ∈ (Finset.univ : Finset Bits).erase zeroBits, (2 * δ) :=
              Finset.sum_le_sum fun e he => hF0e_s e (Finset.mem_erase.mp he).1
          _ = 7 * (2 * δ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
              norm_num
      rw [hF_N s hs3] at hsum0
      have h15 : 15 * δ ≤ 8 * η := by rw [hδ_eq]; nlinarith [hη_pos, hη_le]
      linarith [h1, hsum0, herase, hNs_le]
    intro m
    have hiso := FluxPair.isolate (hrTop m zeroBits).1 (hrTop m zeroBits).2 h2sn
      (by positivity : 0 ≤ 8 * η) (hFm0_ge m) (hbudget m) (hTop_mag s m hs3 hsn)
    refine ⟨by linarith [hiso.1], by linarith [hiso.2], fun E' hE' => hrem_E E' (by linarith [hiso.2])⟩
  ·
    right
    have ⟨_, _, _, hA0e_all⟩ := hZ_sym.electric_branch (le_of_not_ge hbranch)
    have hF0e_ge : ∀ e : Bits, 1 - 8 * η ≤ F n zeroBits e := by
      intro e
      have hA_lo : 1 - 8 * hZ_sym.eps / 3 ≤ hZ_sym.A zeroBits e := by linarith [hA0e_all e]
      have h83 : 8 * hZ_sym.eps / 3 ≤ 8 * η := by
        have : hZ_sym.eps ≤ η ^ 2 := heps_le.trans hδ_eq.le
        nlinarith [hη_pos, hη_le]
      have hAN : hZ_sym.A zeroBits e ≤ F n zeroBits e := by
        rw [hA_eq]; exact div_le_self (hF_nn n zeroBits e hn3) hNn_ge
      linarith
    have hF0e_le : ∀ e : Bits, F s zeroBits e ≤ 1 + 8 * η := by
      intro e

      have hle0 : F s zeroBits e ≤ F s zeroBits zeroBits := by
        have hF_inv (e' : Bits) :
            F s zeroBits e' = (1 / 8 : ℝ) * ∑ k : Bits, (8 * Binary.w k e') *
              (∑ e'' : Bits, (8 * Binary.w k e'') * F s zeroBits e'') := by
          have hsec : sector Binary.w (fun T => ∑ e'' : Bits, (8 * Binary.w T.2 e'') * F s T.1 e'')
              zeroBits e' = F s zeroBits e' := by
            unfold sector
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            have hin : ∀ e'' : Bits,
                ∑ k : Bits, Binary.w k e' * (8 * Binary.w k e'' * F s zeroBits e'') =
                  (if e'' = e' then 1 else 0) * F s zeroBits e'' := by
              intro e''
              have hr : ∀ k : Bits, Binary.w k e' * (8 * Binary.w k e'' * F s zeroBits e'') =
                  ((8 * Binary.w k e'') * Binary.w k e') * F s zeroBits e'' := fun k => by ring
              simp_rw [hr, ← Finset.sum_mul, w_orth]
            simp_rw [hin]; simp
          rw [← hsec]; unfold sector; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hF_inv e, hF_inv zeroBits]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
        have h1 : 8 * Binary.w k e ≤ 1 := by rw [eight_mul_w_eq]; split_ifs <;> norm_num
        have h0 : 8 * Binary.w k zeroBits = 1 := by
          rw [eight_mul_w_eq]; rcases k with ⟨k1, k2, k3⟩; simp [zeroBits, bitDot]
        rw [h0, one_mul]
        exact mul_le_of_le_one_left (hZ_pos_s s zeroBits k hs3) h1
      rw [hF_N s hs3] at hle0
      have hδ8 : δ ≤ 8 * η := by rw [hδ_eq]; nlinarith [hη_pos, hη_le]
      linarith [hle0, hNs_le, hδ8]
    have hFme_small : ∀ m : Bits, m ≠ zeroBits → ∀ e' : Bits, F s m e' ≤ 24 * η := by
      intro m hm0 e'
      have hle0 : F s m e' ≤ F s m zeroBits := by
        have hF_inv (e'' : Bits) :
            F s m e'' = (1 / 8 : ℝ) * ∑ k : Bits, (8 * Binary.w k e'') *
              (∑ e''' : Bits, (8 * Binary.w k e''') * F s m e''') := by
          have hsec : sector Binary.w (fun T => ∑ e''' : Bits, (8 * Binary.w T.2 e''') * F s T.1 e''')
              m e'' = F s m e'' := by
            unfold sector; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
            have hin : ∀ e''' : Bits,
                ∑ k : Bits, Binary.w k e'' * (8 * Binary.w k e''' * F s m e''') =
                  (if e''' = e'' then 1 else 0) * F s m e''' := by
              intro e'''
              have hr : ∀ k : Bits, Binary.w k e'' * (8 * Binary.w k e''' * F s m e''') =
                  ((8 * Binary.w k e''') * Binary.w k e'') * F s m e''' := fun k => by ring
              simp_rw [hr, ← Finset.sum_mul, w_orth]
            simp_rw [hin]; simp
          rw [← hsec]; unfold sector; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hF_inv e', hF_inv zeroBits]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
        have h1 : 8 * Binary.w k e' ≤ 1 := by rw [eight_mul_w_eq]; split_ifs <;> norm_num
        have h0 : 8 * Binary.w k zeroBits = 1 := by
          rw [eight_mul_w_eq]; rcases k with ⟨k1, k2, k3⟩; simp [zeroBits, bitDot]
        rw [h0, one_mul]
        exact mul_le_of_le_one_left (hZ_pos_s s m k hs3) h1
      have hge : 1 / 2 ≤ F s zeroBits m := by
        have h1 := hF0e_ge m
        have h2 := hF_anti s n zeroBits m hs3 hsn
        linarith [hη_le]
      have hm_le : F s m zeroBits ≤ 2 * δ :=
        FluxPair.opposite_small (hF_nn s m zeroBits hs3) hge
          (hpair_s zeroBits m (fun h0 => hm0 (congrArg Prod.snd h0)))
      have h2δ : 2 * δ ≤ 24 * η := by rw [hδ_eq]; nlinarith [hη_pos, hη_le]
      linarith
    intro e
    have hiso := FluxPair.isolate (hrTop zeroBits e).1 (hrTop zeroBits e).2 h2sn
      (by positivity : 0 ≤ 8 * η) (hF0e_ge e) (hF0e_le e) (hTop_elec s e hs3 hsn)
    exact ⟨by linarith [hiso.1], by linarith [hiso.2], hFme_small, hrem_E⟩

theorem holder_interp {y W : ℕ → ℝ} {C : ℝ} {n s : ℕ}
    (hs : 1 ≤ s) (hC : 1 ≤ C)
    (hy_nn : 0 ≤ y n) (hy1_nn : 0 ≤ y (n + 1))
    (hWn : 1 ≤ W n) (hWn1 : 1 ≤ W (n + 1)) (hWC : W n ≤ C)
    (hW_dec : W (n + 1) ≤ W n)
    (hyW_dec : y (n + 1) * W (n + 1) ≤ y n * W n)
    (hyW_prev : y (n - s) * W (n - s) ≤ C)
    (hyW_lc : (y n * W n) ^ (s + 1) ≤ (y (n - s) * W (n - s)) * (y (n + 1) * W (n + 1)) ^ s) :
    y (n + 1) ≤ C * y n ∧
    (y n) ^ (s + 1) ≤ C * (y (n + 1)) ^ s ∧
    (0 < y n → y n ≤ 1 → 0 < y (n + 1) →
      1 - y (n + 1) ≤ (1 + 1 / (s : ℝ)) * (1 - y n) + log C / (s : ℝ)) := by
  have h1 : y (n + 1) ≤ C * y n := by
    have hle1 : y (n + 1) ≤ y (n + 1) * W (n + 1) := le_mul_of_one_le_right hy1_nn hWn1
    have hle2 : y n * W n ≤ C * y n := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hWC hy_nn
    linarith
  have h2 : (y n) ^ (s + 1) ≤ C * (y (n + 1)) ^ s := by
    have hWn_pos : 0 < W n := by linarith
    have hpow_le : (y (n + 1) * W (n + 1)) ^ s ≤ (y (n + 1) * W n) ^ s :=
      pow_le_pow_left₀ (mul_nonneg hy1_nn (by linarith)) (mul_le_mul_of_nonneg_left hW_dec hy1_nn) s
    have hstep1 : (y n * W n) ^ (s + 1) ≤ C * (y (n + 1) * W n) ^ s := by
      have h0 : 0 ≤ (y (n + 1) * W (n + 1)) ^ s := pow_nonneg (mul_nonneg hy1_nn (by linarith)) s
      exact hyW_lc.trans ((mul_le_mul_of_nonneg_right hyW_prev h0).trans
        (mul_le_mul_of_nonneg_left hpow_le (by linarith)))
    rw [mul_pow, mul_pow, pow_succ (W n) s] at hstep1
    have hWns : 0 < (W n) ^ s := pow_pos hWn_pos s
    have hstep2 : (y n) ^ (s + 1) * W n ≤ C * (y (n + 1)) ^ s := by
      apply le_of_mul_le_mul_right _ hWns
      linarith
    have hle3 : (y n) ^ (s + 1) ≤ (y n) ^ (s + 1) * W n :=
      le_mul_of_one_le_right (pow_nonneg hy_nn _) hWn
    linarith
  refine ⟨h1, h2, fun hy_pos hy_le1 hy1_pos => ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hC_pos : 0 < C := by linarith
  have hlog := log_le_log (pow_pos hy_pos _) h2
  rw [log_pow, log_mul hC_pos.ne' (pow_pos hy1_pos _).ne', log_pow] at hlog

  have hpow_y1 : y n ^ (1 + 1 / (s : ℝ)) * C ^ (-(1 / (s : ℝ))) ≤ y (n + 1) := by
    have hlog_div : (1 + 1 / (s : ℝ)) * log (y n) - log C / (s : ℝ) ≤ log (y (n + 1)) := by
      have hdiv := div_le_div_of_nonneg_right hlog hs_pos.le
      have hlhs : ((↑(s + 1) : ℝ) * log (y n)) / (s : ℝ) = (1 + 1 / (s : ℝ)) * log (y n) := by
        push_cast; field_simp [hs_pos.ne']
      have hrhs : (log C + (s : ℝ) * log (y (n + 1))) / (s : ℝ) =
          log C / (s : ℝ) + log (y (n + 1)) := by
        field_simp [hs_pos.ne']
      linarith
    have hexp := exp_le_exp.mpr hlog_div
    rw [exp_log hy1_pos, sub_eq_add_neg, exp_add] at hexp
    have hA : exp ((1 + 1 / (s : ℝ)) * log (y n)) = y n ^ (1 + 1 / (s : ℝ)) := by
      rw [rpow_def_of_pos hy_pos, mul_comm]
    have hB : exp (-(log C / (s : ℝ))) = C ^ (-(1 / (s : ℝ))) := by
      rw [rpow_def_of_pos hC_pos]; congr 1; ring
    rw [hA, hB] at hexp
    exact hexp
  have hbern : 1 - (1 + 1 / (s : ℝ)) * (1 - y n) ≤ y n ^ (1 + 1 / (s : ℝ)) := by
    let p : ℝ := 1 + 1 / (s : ℝ)
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have hw1 : 0 ≤ 1 / p := by positivity
    have hw2 : 0 ≤ 1 - 1 / p := by
      have hp1 : 1 ≤ p := by dsimp only [p]; linarith [div_nonneg zero_le_one hs_pos.le]
      rw [sub_nonneg, div_le_one hp_pos]; exact hp1
    have hmean := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (rpow_nonneg hy_pos.le p) zero_le_one (by ring)
    have hlhs : (y n ^ p) ^ (1 / p) * (1 : ℝ) ^ (1 - 1 / p) = y n := by
      rw [one_rpow, mul_one, ← rpow_mul hy_pos.le, mul_one_div_cancel hp_pos.ne', rpow_one]
    rw [hlhs, mul_one] at hmean
    have hmul := mul_le_mul_of_nonneg_left hmean hp_pos.le
    have hrhs : p * (1 / p * y n ^ p + (1 - 1 / p)) = y n ^ p + (p - 1) := by
      field_simp [hp_pos.ne']
    linarith
  have hC_exp : 1 - log C / (s : ℝ) ≤ C ^ (-(1 / (s : ℝ))) := by
    rw [rpow_def_of_pos hC_pos, show log C * -(1 / (s : ℝ)) = -(log C / (s : ℝ)) by ring]
    linarith [add_one_le_exp (-(log C / (s : ℝ)))]
  have hprod : 1 - (1 + 1 / (s : ℝ)) * (1 - y n) - log C / (s : ℝ) ≤
      y n ^ (1 + 1 / (s : ℝ)) * C ^ (-(1 / (s : ℝ))) := by
    have hA_le1 : y n ^ (1 + 1 / (s : ℝ)) ≤ 1 := rpow_le_one hy_pos.le hy_le1 (by positivity)
    have hB_le1 : C ^ (-(1 / (s : ℝ))) ≤ 1 := by
      rw [rpow_def_of_pos hC_pos]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (log_nonneg hC)
        (neg_nonpos.mpr (by positivity)))
    have hA_nn : 0 ≤ y n ^ (1 + 1 / (s : ℝ)) := rpow_nonneg hy_pos.le _
    have hB_nn : 0 ≤ C ^ (-(1 / (s : ℝ))) := rpow_nonneg hC_pos.le _
    nlinarith
  linarith

theorem cube_branch_no_switch {p₀ p₁ p₂ p₃ p₄ : ℝ}
    (h₀ : p₀ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ))
    (h₁ : p₁ ≤ 16 * p₀) (h₂ : p₂ ≤ 16 * p₁)
    (h₃ : (1 - p₂) ^ 2 ≤ 16 * (1 - p₃)) (h₄ : (1 - p₃) ^ 2 ≤ 16 * (1 - p₄))
    (h_dich : p₄ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ) ∨ 1 - p₄ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ)) :
    p₄ ≤ 64 / 3 * (2 : ℝ) ^ (-22 : ℤ) := by
  have hgt := FluxPair.no_switch h₀ h₁ h₂ h₃ h₄
  rcases h_dich with hok | hbad
  · exact hok
  · exfalso; linarith

theorem eventual_branch_constant {branch : ℕ → Bool} {N₀ : ℕ}
    (hstep : ∀ n ≥ N₀, branch (n + 1) = branch n) :
    ∀ n ≥ N₀, branch n = branch N₀ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [hstep k hk, ih]

theorem branch_constant_on_connected {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsPreconnected U) (branch : X → Bool) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 2)
    (hloc : ∀ β ∈ U, ∃ (V : Set X) (r : X → ℝ),
      IsOpen V ∧ β ∈ V ∧ ContinuousOn r V ∧
      (∀ β' ∈ V ∩ U, branch β' = false → 1 - δ₀ ≤ r β') ∧
      (∀ β' ∈ V ∩ U, branch β' = true → r β' ≤ δ₀)) :
    ∀ β₁ ∈ U, ∀ β₂ ∈ U, branch β₁ = branch β₂ := by

  let O_false : Set X := ⋃ (p : {β : X // β ∈ U}),
    let h := (hloc p.1 p.2).choose_spec
    let V := (hloc p.1 p.2).choose
    let r := h.choose
    V ∩ r ⁻¹' Ioi (1 / 2 : ℝ)
  let O_true : Set X := ⋃ (p : {β : X // β ∈ U}),
    let h := (hloc p.1 p.2).choose_spec
    let V := (hloc p.1 p.2).choose
    let r := h.choose
    V ∩ r ⁻¹' Iio (1 / 2 : ℝ)
  have hOf_open : IsOpen O_false := by
    refine isOpen_iUnion fun p => ?_
    let h := (hloc p.1 p.2).choose_spec
    exact h.choose_spec.2.2.1.isOpen_inter_preimage h.choose_spec.1 isOpen_Ioi
  have hOt_open : IsOpen O_true := by
    refine isOpen_iUnion fun p => ?_
    let h := (hloc p.1 p.2).choose_spec
    exact h.choose_spec.2.2.1.isOpen_inter_preimage h.choose_spec.1 isOpen_Iio
  have hmem_false : ∀ β ∈ U, branch β = false → β ∈ O_false := by
    intro β hβ hbr
    refine Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, ?_⟩
    let h := (hloc β hβ).choose_spec
    have hV : β ∈ (hloc β hβ).choose := h.choose_spec.2.1
    have hr := h.choose_spec.2.2.2.1 β ⟨hV, hβ⟩ hbr
    exact ⟨hV, by change (1 / 2 : ℝ) < _; linarith⟩
  have hmem_true : ∀ β ∈ U, branch β = true → β ∈ O_true := by
    intro β hβ hbr
    refine Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, ?_⟩
    let h := (hloc β hβ).choose_spec
    have hV : β ∈ (hloc β hβ).choose := h.choose_spec.2.1
    have hr := h.choose_spec.2.2.2.2 β ⟨hV, hβ⟩ hbr
    exact ⟨hV, by change _ < (1 / 2 : ℝ); linarith⟩
  have h_not_both : ∀ β ∈ U, ¬ (β ∈ O_false ∧ β ∈ O_true) := by
    rintro β hβ ⟨hf, ht⟩
    obtain ⟨p, hpV, hpr⟩ := Set.mem_iUnion.mp hf
    obtain ⟨q, hqV, hqr⟩ := Set.mem_iUnion.mp ht
    cases hbr : branch β with
    | false =>
      have hspec := (hloc q.1 q.2).choose_spec.choose_spec.2.2.2.1 β ⟨hqV, hβ⟩ hbr
      change _ < (1 / 2 : ℝ) at hqr
      linarith
    | true =>
      have hspec := (hloc p.1 p.2).choose_spec.choose_spec.2.2.2.2 β ⟨hpV, hβ⟩ hbr
      change (1 / 2 : ℝ) < _ at hpr
      linarith
  have hcover : U ⊆ O_false ∪ O_true := by
    intro β hβ
    cases hbr : branch β with
    | false => exact Or.inl (hmem_false β hβ hbr)
    | true => exact Or.inr (hmem_true β hβ hbr)
  intro β₁ hβ₁ β₂ hβ₂
  by_contra hne
  have hne1 : (U ∩ O_false).Nonempty := by
    cases h1 : branch β₁ with
    | false => exact ⟨β₁, hβ₁, hmem_false β₁ hβ₁ h1⟩
    | true =>
      have h2 : branch β₂ = false := by cases h2' : branch β₂ <;> simp_all
      exact ⟨β₂, hβ₂, hmem_false β₂ hβ₂ h2⟩
  have hne2 : (U ∩ O_true).Nonempty := by
    cases h1 : branch β₁ with
    | true => exact ⟨β₁, hβ₁, hmem_true β₁ hβ₁ h1⟩
    | false =>
      have h2 : branch β₂ = true := by cases h2' : branch β₂ <;> simp_all
      exact ⟨β₂, hβ₂, hmem_true β₂ hβ₂ h2⟩
  obtain ⟨β, hβU, hβf, hβt⟩ := hU O_false O_true hOf_open hOt_open hcover hne1 hne2
  exact h_not_both β hβU ⟨hβf, hβt⟩

theorem magnetic_continuation_from_basepoint {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsPreconnected U) (branch : X → Bool) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 2)
    (hloc : ∀ β ∈ U, ∃ (V : Set X) (r : X → ℝ),
      IsOpen V ∧ β ∈ V ∧ ContinuousOn r V ∧
      (∀ β' ∈ V ∩ U, branch β' = false → 1 - δ₀ ≤ r β') ∧
      (∀ β' ∈ V ∩ U, branch β' = true → r β' ≤ δ₀))
    {β₀ : X} (hβ₀ : β₀ ∈ U) (hmag : branch β₀ = false) :
    ∀ β ∈ U, branch β = false :=
  fun β hβ => (branch_constant_on_connected hU branch hδ₀ hloc β hβ β₀ hβ₀).trans hmag

theorem spectrum_edge_mul_M_le_second_div_D (S : YMMassGap.Bending.Spectrum)
    {t : ℝ} (ht : S.cut < t) :
    S.edge * S.M t ≤ YMMassGap.Response.second S t / S.D t := by
  have hD_pos : 0 < S.D t := S.pos ht
  rw [YMMassGap.Bending.Spectrum.M, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hD_pos.le
  unfold YMMassGap.Bending.Spectrum.N YMMassGap.Response.second
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_ae ((S.moment ht).const_mul S.edge)
    (YMMassGap.Response.second_deriv S ht).1 ?_
  filter_upwards [S.lower] with E hE
  have hE_nn : 0 ≤ E := S.nonneg.trans hE
  have hexp : 0 ≤ exp (-t * E) := (exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hE_nn) hexp
  linarith

theorem fluxPair_cutoff_bending_lower
    {S : YMMassGap.Bending.Spectrum} (E : YMMassGap.Vacuum.Experiment S) (n : ℕ)
    {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw N R c)
    {t₀ m : ℕ} (ht₀ : 3 ≤ t₀) (hm : 3 * t₀ ≤ m) (hcost : cost N R t₀ ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (htime : t₀ * a ≤ τ)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * (E.cutoff n).edge) ^ s ≤ N m m m s - 1 + R m m m s)
    {t : ℝ} (ht : (E.cutoff n).cut < t) :
    let δ : ℝ := log (125 / 32) / τ
    δ * (E.cutoff n).M t ≤ E.net n t ∧
    δ * (E.cutoff n).M t - (E.κ n / 2 * (E.cutoff n).M t + E.split.vacuum n t) ≤
      E.split.bend n t := by
  dsimp only
  have hedge : log (125 / 32) / τ ≤ (E.cutoff n).edge :=
    hLaw.physical_sharp ht₀ hm hcost ha htime (E.cutoff n).nonneg htrace
  have hM_nn : 0 ≤ (E.cutoff n).M t :=
    (E.cutoff n).nonneg.trans ((E.cutoff n).le_mean ht)
  have h1 : (log (125 / 32) / τ) * (E.cutoff n).M t ≤ (E.cutoff n).edge * (E.cutoff n).M t :=
    mul_le_mul_of_nonneg_right hedge hM_nn
  have h2 := spectrum_edge_mul_M_le_second_div_D (E.cutoff n) ht
  have hbal := E.split.balance n t ht
  have hnet : E.net n t = E.split.bend n t + E.κ n / 2 * (E.cutoff n).M t + E.split.vacuum n t :=
    rfl
  constructor
  · linarith
  · linarith

theorem fluxPair_controls_vacuum_balance
    {S : YMMassGap.Bending.Spectrum} (E : YMMassGap.Vacuum.Experiment S) (live : S.Excited)
    {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw N R c)
    {t₀ m : ℕ} (ht₀ : 3 ≤ t₀) (hm : 3 * t₀ ≤ m) (hcost : cost N R t₀ ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (htime : t₀ * a ≤ τ)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * S.edge) ^ s ≤ N m m m s - 1 + R m m m s) :
    let δ : ℝ := log (125 / 32) / τ
    δ ≤ S.edge ∧
    E.Survives δ ∧
    (∀ r : ℝ, r < δ → ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
      r * (E.cutoff n).M t - (E.κ n / 2 * (E.cutoff n).M t + E.split.vacuum n t) ≤
        E.split.bend n t) := by
  dsimp only
  have hedge : log (125 / 32) / τ ≤ S.edge :=
    hLaw.physical_sharp ht₀ hm hcost ha htime S.nonneg htrace
  have hsurv : E.Survives (log (125 / 32) / τ) := (E.survives_iff live).mpr hedge
  refine ⟨hedge, hsurv, fun r hr => ?_⟩
  exact (hsurv r hr).mono fun t ht => ht.mono fun n hn => by
    unfold YMMassGap.Vacuum.Experiment.net at hn
    linarith

theorem fluxPair_family_mass_gap
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref) (F : YMMassGap.Vacuum.Family Q.sector)
    {τ : ℝ} (hτ : 0 < τ)
    (hflux : ∀ x, ∀ _hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ (N R : Boxes) (c : ℕ → ℕ → ℕ → ℝ) (t₀ m : ℕ) (a : ℝ),
        ConvexLaw N R c ∧ 3 ≤ t₀ ∧ 3 * t₀ ≤ m ∧ cost N R t₀ ≤ 1 / 1000 ∧
        0 < a ∧ t₀ * a ≤ τ ∧
        (∀ s : ℕ, 3 ≤ s →
          exp (-a * (YMMassGap.Vacuum.detector Q.sector h).edge) ^ s ≤ N m m m s - 1 + R m m m s)) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ log (125 / 32) / τ ≤ m := by
  have hδ : 0 < log (125 / 32) / τ := div_pos (log_pos (by norm_num)) hτ
  refine YMMassGap.Final.from_vacuum Q F hδ fun x hx h => ?_
  obtain ⟨N, R, c, t₀, m, a, hLaw, ht₀, hm, hcost, ha, htime, htrace⟩ := hflux x hx h
  exact (fluxPair_controls_vacuum_balance (F.read x hx h) (YMMassGap.Vacuum.excited Q.sector h)
    hLaw ht₀ hm hcost ha htime htrace).2.1

end Gromov.Quantum.RigidityFeedback.FluxPairSharp
