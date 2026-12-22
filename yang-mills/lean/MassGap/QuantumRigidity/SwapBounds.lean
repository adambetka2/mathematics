module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset Real

namespace YMMassGap.SwapBounds

theorem trace_spreading_holder {ι κ : Type*} [Fintype ι] [Fintype κ]
    {m : ℕ} (hm : 1 ≤ m) :
    let T : ℕ := 2 * m
    (∀ (p h : κ → ℝ), (∀ j, 0 ≤ p j) → ∑ j : κ, p j = 1 →
      |∑ j : κ, p j * h j| ^ T ≤ ∑ j : κ, p j * (h j) ^ T) ∧
    (∀ (a H_diag HT_diag : ι → ℝ),
      (∀ i, |H_diag i| ^ T ≤ HT_diag i) →
      0 < ∑ i : ι, (a i) ^ T →
      (∑ i : ι, H_diag i * (a i) ^ (T - 1)) / (∑ i : ι, (a i) ^ T) ≤
        ((∑ i : ι, HT_diag i) / (∑ i : ι, (a i) ^ T)) ^ (1 / (T : ℝ))) := by
  intro T
  have hT_ge2 : 2 ≤ T := by dsimp [T]; omega
  have hT_even : Even T := ⟨m, by dsimp [T]; omega⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  refine ⟨?_, ?_⟩
  · intro p h hp hpsum
    have htri : |∑ j : κ, p j * h j| ≤ ∑ j : κ, p j * |h j| := by
      calc |∑ j : κ, p j * h j|
          ≤ ∑ j : κ, |p j * h j| := Finset.abs_sum_le_sum_abs ..
        _ = ∑ j : κ, p j * |h j| := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_of_nonneg (hp j)]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) htri T
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ T) := convexOn_pow T
    have hjensen := hconv.map_sum_le (t := Finset.univ) (w := p) (p := fun j => |h j|)
      (fun j _ => hp j) hpsum (fun j _ => abs_nonneg (h j))
    simp only [smul_eq_mul] at hjensen
    have habs_eq : ∑ j : κ, p j * |h j| ^ T = ∑ j : κ, p j * (h j) ^ T :=
      Finset.sum_congr rfl fun j _ => by rw [hT_even.pow_abs]
    linarith [hpow.trans hjensen]
  · intro a H_diag HT_diag hHT hA_pos
    have hHT_nn : ∀ i, 0 ≤ HT_diag i := fun i => le_trans (pow_nonneg (abs_nonneg _) T) (hHT i)
    have hHT_sum_nn : 0 ≤ ∑ i : ι, HT_diag i := Finset.sum_nonneg fun i _ => hHT_nn i
    have hAT_nn : ∀ i, 0 ≤ (a i) ^ T := fun i => hT_even.pow_nonneg (a i)
    set p : ℝ := (T : ℝ)
    set q : ℝ := (T : ℝ) / ((T : ℝ) - 1)
    have hp1 : 1 < p := by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
      linarith
    have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      dsimp [p, q]; field_simp [hT_pos.ne', hTm1_pos.ne']; ring
    have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset ι)
      (fun i => |H_diag i|) (fun i => |a i| ^ (T - 1)) hpq
    have hlhs_le : ∑ i : ι, H_diag i * (a i) ^ (T - 1) ≤
        ∑ i : ι, |H_diag i| * |a i| ^ (T - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc H_diag i * (a i) ^ (T - 1)
          ≤ |H_diag i * (a i) ^ (T - 1)| := le_abs_self _
        _ = |H_diag i| * |a i| ^ (T - 1) := by rw [abs_mul, abs_pow]
    have hterm1 : (∑ i : ι, |H_diag i| ^ p) ^ (1 / p) ≤ (∑ i : ι, HT_diag i) ^ (1 / p) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [p]; rw [Real.rpow_natCast]; exact hHT i
    have hterm2 : (∑ i : ι, (|a i| ^ (T - 1)) ^ q) ^ (1 / q) = (∑ i : ι, (a i) ^ T) ^ (1 - 1 / p) := by
      have h1q : 1 / q = 1 - 1 / p := by
        dsimp [p, q]; field_simp [hT_pos.ne', hTm1_pos.ne']
      rw [h1q]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast |a i| (T - 1), ← Real.rpow_mul (abs_nonneg _)]
      have hexp : ((T - 1 : ℕ) : ℝ) * q = (T : ℝ) := by
        have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
        rw [hcast]; dsimp [q]; field_simp [hTm1_pos.ne']
      rw [hexp, Real.rpow_natCast, hT_even.pow_abs]
    have hnum_le : ∑ i : ι, H_diag i * (a i) ^ (T - 1) ≤
        (∑ i : ι, HT_diag i) ^ (1 / p) * (∑ i : ι, (a i) ^ T) ^ (1 - 1 / p) := by
      have hnonneg2 : 0 ≤ (∑ i : ι, (|a i| ^ (T - 1)) ^ q) ^ (1 / q) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (pow_nonneg (abs_nonneg _) _) _) _
      have hmul : (∑ i : ι, |H_diag i| ^ p) ^ (1 / p) * (∑ i : ι, (|a i| ^ (T - 1)) ^ q) ^ (1 / q) ≤
          (∑ i : ι, HT_diag i) ^ (1 / p) * (∑ i : ι, (a i) ^ T) ^ (1 - 1 / p) := by
        rw [← hterm2]
        exact mul_le_mul_of_nonneg_right hterm1 hnonneg2
      have hH_clean : ∑ i : ι, |H_diag i| * |a i| ^ (T - 1) ≤
          (∑ i : ι, |H_diag i| ^ p) ^ (1 / p) * (∑ i : ι, (|a i| ^ (T - 1)) ^ q) ^ (1 / q) := by
        have h1 : ∀ i : ι, |(|H_diag i|)| = |H_diag i| := fun i => abs_abs _
        have h2 : ∀ i : ι, |(|a i| ^ (T - 1))| = |a i| ^ (T - 1) := fun i =>
          abs_of_nonneg (pow_nonneg (abs_nonneg (a i)) (T - 1))
        simpa only [h1, h2] using hholder
      exact hlhs_le.trans (hH_clean.trans hmul)
    rw [div_le_iff₀ hA_pos, Real.div_rpow hHT_sum_nn hA_pos.le]
    have hpow_comb : (∑ i : ι, HT_diag i) ^ (1 / p) / (∑ i : ι, (a i) ^ T) ^ (1 / p) * (∑ i : ι, (a i) ^ T) =
        (∑ i : ι, HT_diag i) ^ (1 / p) * (∑ i : ι, (a i) ^ T) ^ (1 - 1 / p) := by
      rw [div_mul_eq_mul_div, Real.rpow_sub hA_pos, Real.rpow_one]
      ring
    linarith

private lemma sum_cos_roots_of_unity {b m : ℕ} (hb : 0 < b) (hndiv : ¬ (b ∣ m)) :
    ∑ k : Fin b, Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (b : ℝ)) = 0 := by
  set ζ : ℂ := Complex.exp ((2 * Real.pi * (m : ℝ) / (b : ℝ) : ℝ) * Complex.I)
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hIm := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_im, Complex.intCast_re,
      Complex.re_ofNat, Complex.im_ofNat] at hIm
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hcast : (m : ℝ) = (n : ℝ) * (b : ℝ) := by
      have : (2 * Real.pi * (m : ℝ) / (b : ℝ)) = (n : ℝ) * (2 * Real.pi) := by linarith
      field_simp [hb_ne] at this
      nlinarith [Real.pi_pos]
    have hnat : (m : ℤ) = n * (b : ℤ) := by exact_mod_cast hcast
    have hdvd : (b : ℤ) ∣ (m : ℤ) := ⟨n, by linarith⟩
    exact hndiv (Int.ofNat_dvd.mp hdvd)
  have hζ_pow : ζ ^ b = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul]
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have harg : (b : ℂ) * ((2 * Real.pi * (m : ℝ) / (b : ℝ) : ℝ) * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hb_ne]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I m
  have hgeom : ∑ k : Fin b, ζ ^ (k : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k), geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
  have hre := congrArg Complex.re hgeom
  rw [Complex.re_sum, Complex.zero_re] at hre
  convert hre using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [ζ]
  rw [← Complex.exp_natCast_mul]
  have harg : ((k : ℕ) : ℂ) * ((2 * Real.pi * (m : ℝ) / (b : ℝ) : ℝ) * Complex.I) =
      ((2 * Real.pi * (m : ℝ) * ((k : ℕ) : ℝ) / (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

theorem swap_correlation_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (p : Ω → Ω → ℝ) (f : Ω → ℝ)
    (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x : Ω, μ x = 1)
    (_hp_nn : ∀ x y, 0 ≤ p x y) (hp_sum : ∀ x, ∑ y : Ω, p x y = 1)
    (hrev : ∀ x y, μ x * p x y = μ y * p y x)
    (hf_mean : ∑ x : Ω, μ x * f x = 0)
    (hf_norm : ∑ x : Ω, μ x * (f x) ^ 2 = 1) :
    let B : Ω → Ω → ℝ := fun x z => ∑ y : Ω, ∑ w : Ω, min (p x y * p z w) (p x w * p z y)
    let o : Ω → Ω → ℝ := fun x z => ∑ y : Ω, min (p x y) (p z y)
    let r_f : ℝ := ∑ x : Ω, ∑ y : Ω, μ x * p x y * f x * f y
    (∀ x z, B x z ≤ o x z) ∧
    |r_f| ≤ 1 - (1 / 2 : ℝ) * ∑ x : Ω, ∑ z : Ω, μ x * μ z * (f x - f z) ^ 2 * B x z := by
  intro B o r_f
  refine ⟨?_, ?_⟩
  · intro x z
    dsimp [B, o]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 : ∑ w : Ω, min (p x y * p z w) (p x w * p z y) ≤ ∑ w : Ω, p x y * p z w :=
      Finset.sum_le_sum fun w _ => min_le_left _ _
    have h2 : ∑ w : Ω, min (p x y * p z w) (p x w * p z y) ≤ ∑ w : Ω, p x w * p z y :=
      Finset.sum_le_sum fun w _ => min_le_right _ _
    rw [← Finset.mul_sum, hp_sum z, mul_one] at h1
    rw [← Finset.sum_mul, hp_sum x, one_mul] at h2
    exact le_min h1 h2
  ·
    have h4r : 4 * r_f = ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
        μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y) := by
      have hterm : ∀ x z y w : Ω,
          μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y) =
            (μ x * p x y * f x * f y) * (μ z * p z w) -
            (μ x * p x w * f x * f y) * (μ z * p z y) -
            (μ x * p x y * f x * f w) * (μ z * p z w) +
            (μ x * p x w * f x * f w) * (μ z * p z y) -
            (μ z * p z w * f z * f y) * (μ x * p x y) +
            (μ z * p z y * f z * f y) * (μ x * p x w) +
            (μ z * p z w * f z * f w) * (μ x * p x y) -
            (μ z * p z y * f z * f w) * (μ x * p x w) := fun _ _ _ _ => by ring

      have hmarg : ∀ y : Ω, ∑ x : Ω, μ x * p x y = μ y := fun y => by
        calc ∑ x : Ω, μ x * p x y = ∑ x : Ω, μ y * p y x := Finset.sum_congr rfl fun x _ => hrev x y
          _ = μ y * ∑ x : Ω, p y x := (Finset.mul_sum ..).symm
          _ = μ y := by rw [hp_sum y, mul_one]
      have hS1 : ∑ x : Ω, ∑ y : Ω, μ x * p x y * f x = 0 := by
        calc ∑ x : Ω, ∑ y : Ω, μ x * p x y * f x
            = ∑ x : Ω, (μ x * f x) * ∑ y : Ω, p x y :=
              Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
          _ = ∑ x : Ω, μ x * f x := Finset.sum_congr rfl fun x _ => by rw [hp_sum x, mul_one]
          _ = 0 := hf_mean
      have hS2 : ∑ x : Ω, ∑ y : Ω, μ x * p x y * f y = 0 := by
        rw [Finset.sum_comm]
        calc ∑ y : Ω, ∑ x : Ω, μ x * p x y * f y
            = ∑ y : Ω, (∑ x : Ω, μ x * p x y) * f y :=
              Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
          _ = ∑ y : Ω, μ y * f y := Finset.sum_congr rfl fun y _ => by rw [hmarg y]
          _ = 0 := hf_mean

      have hswap : ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
          μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y) =
          2 * ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
            μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w) := by
        have hpart : ∀ x z : Ω,
            ∑ y : Ω, ∑ w : Ω, μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y) =
            2 * ∑ y : Ω, ∑ w : Ω, μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w) := fun x z => by
          have hsub : ∀ y w, μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y) =
              μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w) -
              μ x * μ z * (f x - f z) * (f y - f w) * (p x w * p z y) := fun _ _ => by ring
          simp_rw [hsub, Finset.sum_sub_distrib]
          have hsw : ∑ y : Ω, ∑ w : Ω, μ x * μ z * (f x - f z) * (f y - f w) * (p x w * p z y) =
              - ∑ y : Ω, ∑ w : Ω, μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w) := by
            rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
          linarith
        simp_rw [hpart, ← Finset.mul_sum]
      rw [hswap]

      have hinner : ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
          μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w) = 2 * r_f := by
        have h1 : ∀ x z y w : Ω,
            μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w) =
            (μ x * p x y * f x * f y) * (μ z * p z w) -
            (μ x * p x y * f x) * (μ z * p z w * f w) -
            (μ x * p x y * f y) * (μ z * p z w * f z) +
            (μ x * p x y) * (μ z * p z w * f z * f w) := fun _ _ _ _ => by ring
        have hsum_all : ∑ x : Ω, ∑ y : Ω, μ x * p x y = 1 := by
          simp_rw [← Finset.mul_sum, hp_sum, mul_one]; exact hμ_sum
        have hprod : ∀ (g1 g2 : Ω → Ω → ℝ),
            ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω, g1 x y * g2 z w =
            (∑ x : Ω, ∑ y : Ω, g1 x y) * (∑ z : Ω, ∑ w : Ω, g2 z w) := fun g1 g2 => by
          calc ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω, g1 x y * g2 z w
              = ∑ x : Ω, ∑ z : Ω, (∑ y : Ω, g1 x y) * (∑ w : Ω, g2 z w) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => (Finset.sum_mul_sum ..).symm
            _ = (∑ x : Ω, ∑ y : Ω, g1 x y) * (∑ z : Ω, ∑ w : Ω, g2 z w) := (Finset.sum_mul_sum ..).symm
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod, hsum_all, hS1, hS2]
        dsimp [r_f]; ring
      linarith

    have hbound : 4 * |r_f| ≤ ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
        μ x * μ z * (((f x - f z) ^ 2 + (f y - f w) ^ 2) / 2) * |p x y * p z w - p x w * p z y| := by
      rw [show (4 : ℝ) * |r_f| = |4 * r_f| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)], h4r]
      calc |∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
              μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y)|
          ≤ ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
              |μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y)| := by
            refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => ?_)
            refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z _ => ?_)
            refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun y _ => ?_)
            exact Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
              μ x * μ z * (((f x - f z) ^ 2 + (f y - f w) ^ 2) / 2) * |p x y * p z w - p x w * p z y| := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun w _ => ?_
            have hμ : 0 ≤ μ x * μ z := mul_nonneg (hμ_nn x) (hμ_nn z)
            have habs : |μ x * μ z * (f x - f z) * (f y - f w) * (p x y * p z w - p x w * p z y)| =
                μ x * μ z * (|f x - f z| * |f y - f w|) * |p x y * p z w - p x w * p z y| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ]; ring
            rw [habs]
            have hamgm : |f x - f z| * |f y - f w| ≤ ((f x - f z) ^ 2 + (f y - f w) ^ 2) / 2 := by
              have : 0 ≤ (|f x - f z| - |f y - f w|) ^ 2 := sq_nonneg _
              nlinarith [sq_abs (f x - f z), sq_abs (f y - f w)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamgm hμ) (abs_nonneg _)

    have hrev_sym : ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
        μ x * μ z * (f y - f w) ^ 2 * |p x y * p z w - p x w * p z y| =
        ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
          μ x * μ z * (f x - f z) ^ 2 * |p x y * p z w - p x w * p z y| := by
      have hpt : ∀ x z y w : Ω,
          μ x * μ z * |p x y * p z w - p x w * p z y| =
          μ y * μ w * |p y x * p w z - p y z * p w x| := fun x z y w => by
        have hμ1 : 0 ≤ μ x * μ z := mul_nonneg (hμ_nn x) (hμ_nn z)
        have hμ2 : 0 ≤ μ y * μ w := mul_nonneg (hμ_nn y) (hμ_nn w)
        rw [← abs_of_nonneg hμ1, ← abs_of_nonneg hμ2, ← abs_mul, ← abs_mul]
        congr 1
        calc μ x * μ z * (p x y * p z w - p x w * p z y)
            = (μ x * p x y) * (μ z * p z w) - (μ x * p x w) * (μ z * p z y) := by ring
          _ = (μ y * p y x) * (μ w * p w z) - (μ w * p w x) * (μ y * p y z) := by
              rw [hrev x y, hrev z w, hrev x w, hrev z y]
          _ = μ y * μ w * (p y x * p w z - p y z * p w x) := by ring
      have hrew : ∀ x z y w : Ω,
          μ x * μ z * (f y - f w) ^ 2 * |p x y * p z w - p x w * p z y| =
          μ y * μ w * (f y - f w) ^ 2 * |p y x * p w z - p y z * p w x| := fun x z y w => by
        have := congrArg (· * (f y - f w) ^ 2) (hpt x z y w)
        linarith

      calc ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
            μ x * μ z * (f y - f w) ^ 2 * |p x y * p z w - p x w * p z y|
          = ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
            μ y * μ w * (f y - f w) ^ 2 * |p y x * p w z - p y z * p w x| :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
                Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => hrew x z y w
        _ = ∑ x : Ω, ∑ y : Ω, ∑ z : Ω, ∑ w : Ω,
            μ y * μ w * (f y - f w) ^ 2 * |p y x * p w z - p y z * p w x| :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y : Ω, ∑ x : Ω, ∑ z : Ω, ∑ w : Ω,
            μ y * μ w * (f y - f w) ^ 2 * |p y x * p w z - p y z * p w x| := Finset.sum_comm
        _ = ∑ y : Ω, ∑ x : Ω, ∑ w : Ω, ∑ z : Ω,
            μ y * μ w * (f y - f w) ^ 2 * |p y x * p w z - p y z * p w x| :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y : Ω, ∑ w : Ω, ∑ x : Ω, ∑ z : Ω,
            μ y * μ w * (f y - f w) ^ 2 * |p y x * p w z - p y z * p w x| :=
              Finset.sum_congr rfl fun y _ => Finset.sum_comm

    have hdiff_sum : ∀ x z : Ω,
        ∑ y : Ω, ∑ w : Ω, |p x y * p z w - p x w * p z y| = 2 * (1 - B x z) := fun x z => by
      have hpt : ∀ a b : ℝ, |a - b| = a + b - 2 * min a b := fun a b => by
        rcases le_total a b with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ y : Ω, ∑ w : Ω, p x y * p z w = 1 := by
        simp_rw [← Finset.mul_sum, hp_sum, mul_one]; exact hp_sum x
      have hs2 : ∑ y : Ω, ∑ w : Ω, p x w * p z y = 1 := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hp_sum, mul_one]; exact hp_sum x
      have hs3 : ∑ y : Ω, ∑ w : Ω, 2 * min (p x y * p z w) (p x w * p z y) = 2 * B x z := by
        dsimp [B]; simp_rw [← Finset.mul_sum]
      linarith

    have hvar : ∑ x : Ω, ∑ z : Ω, μ x * μ z * (f x - f z) ^ 2 = 2 := by
      have hpt : ∀ x z : Ω, μ x * μ z * (f x - f z) ^ 2 =
          (μ x * (f x) ^ 2) * μ z - 2 * (μ x * f x) * (μ z * f z) + μ x * (μ z * (f z) ^ 2) :=
        fun _ _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hp1 : ∑ x : Ω, ∑ z : Ω, (μ x * (f x) ^ 2) * μ z = 1 := by
        simp_rw [← Finset.mul_sum, hμ_sum, mul_one]; exact hf_norm
      have hp2 : ∑ x : Ω, ∑ z : Ω, 2 * (μ x * f x) * (μ z * f z) = 0 := by
        calc ∑ x : Ω, ∑ z : Ω, 2 * (μ x * f x) * (μ z * f z)
            = ∑ x : Ω, (2 * (μ x * f x)) * ∑ z : Ω, μ z * f z :=
              Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
          _ = 0 := by simp [hf_mean]
      have hp3 : ∑ x : Ω, ∑ z : Ω, μ x * (μ z * (f z) ^ 2) = 1 := by
        simp_rw [← Finset.mul_sum, hf_norm, mul_one]; exact hμ_sum
      linarith

    have hsplit_rhs : ∑ x : Ω, ∑ z : Ω, ∑ y : Ω, ∑ w : Ω,
        μ x * μ z * (((f x - f z) ^ 2 + (f y - f w) ^ 2) / 2) * |p x y * p z w - p x w * p z y| =
        ∑ x : Ω, ∑ z : Ω, μ x * μ z * (f x - f z) ^ 2 * (2 * (1 - B x z)) := by
      have h1 : ∀ x z y w : Ω,
          μ x * μ z * (((f x - f z) ^ 2 + (f y - f w) ^ 2) / 2) * |p x y * p z w - p x w * p z y| =
          (μ x * μ z * (f x - f z) ^ 2 * |p x y * p z w - p x w * p z y| +
           μ x * μ z * (f y - f w) ^ 2 * |p x y * p z w - p x w * p z y|) / 2 := fun _ _ _ _ => by ring
      simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hrev_sym]
      have hhalf : ∀ s : ℝ, (s + s) / 2 = s := fun s => by ring
      rw [hhalf]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      rw [← hdiff_sum x z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
    rw [hsplit_rhs] at hbound
    have hfin : ∑ x : Ω, ∑ z : Ω, μ x * μ z * (f x - f z) ^ 2 * (2 * (1 - B x z)) =
        4 - 2 * ∑ x : Ω, ∑ z : Ω, μ x * μ z * (f x - f z) ^ 2 * B x z := by
      have hpt : ∀ x z : Ω, μ x * μ z * (f x - f z) ^ 2 * (2 * (1 - B x z)) =
          2 * (μ x * μ z * (f x - f z) ^ 2) - 2 * (μ x * μ z * (f x - f z) ^ 2 * B x z) :=
        fun _ _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hvar]
      ring
    linarith

theorem independent_signs_mean_row_affinity (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let q : Bool → Bool → ℝ := fun b b' => (1 + if b = b' then r else -r) / 2
    let h1 : Bool → Bool → ℝ := fun b1 b2 => ∑ y : Bool, √(q b1 y * q b2 y)
    (∀ b1 b2 : Bool, h1 b1 b2 = if b1 = b2 then 1 else √(1 - r ^ 2)) ∧
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, ∏ i : Fin n, h1 (x i) (z i) =
      ((1 + √(1 - r ^ 2)) / 2) ^ n := by
  intro q h1
  have h1p : 0 ≤ (1 + r) / 2 := by linarith
  have h1m : 0 ≤ (1 - r) / 2 := by linarith
  have hbit : ∀ b1 b2 : Bool, h1 b1 b2 = if b1 = b2 then 1 else √(1 - r ^ 2) := by
    intro b1 b2
    cases b1 <;> cases b2 <;> simp only [h1, q, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
    ·
      have hs1 : √((1 + r) / 2 * ((1 + r) / 2)) = (1 + r) / 2 := Real.sqrt_mul_self h1p
      have hs2 : √((1 + -r) / 2 * ((1 + -r) / 2)) = (1 - r) / 2 := by
        simpa [sub_eq_add_neg] using Real.sqrt_mul_self h1m
      linarith
    ·
      have hp1 : ((1 + r) / 2) * ((1 + -r) / 2) = (1 - r ^ 2) / 4 := by ring
      have hp2 : ((1 + -r) / 2) * ((1 + r) / 2) = (1 - r ^ 2) / 4 := by ring
      rw [hp1, hp2, Real.sqrt_div (by nlinarith : 0 ≤ 1 - r ^ 2),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    ·
      have hp1 : ((1 + -r) / 2) * ((1 + r) / 2) = (1 - r ^ 2) / 4 := by ring
      have hp2 : ((1 + r) / 2) * ((1 + -r) / 2) = (1 - r ^ 2) / 4 := by ring
      rw [hp1, hp2, Real.sqrt_div (by nlinarith : 0 ≤ 1 - r ^ 2),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    ·
      have hs1 : √((1 + -r) / 2 * ((1 + -r) / 2)) = (1 - r) / 2 := by
        simpa [sub_eq_add_neg] using Real.sqrt_mul_self h1m
      have hs2 : √((1 + r) / 2 * ((1 + r) / 2)) = (1 + r) / 2 := Real.sqrt_mul_self h1p
      linarith
  refine ⟨hbit, ?_⟩

  have hone : ∑ b1 : Bool, ∑ b2 : Bool, h1 b1 b2 = 2 * (1 + √(1 - r ^ 2)) := by
    simp only [Fintype.sum_bool, hbit, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    ring
  have hsum_ind : ∀ m : ℕ,
      ∑ x : Fin m → Bool, ∑ z : Fin m → Bool, ∏ i : Fin m, h1 (x i) (z i) =
        (2 * (1 + √(1 - r ^ 2))) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; refine Fin.cases rfl (fun j => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      have hsplit : ∀ (F : (Fin (m + 1) → Bool) → ℝ),
          ∑ x : Fin (m + 1) → Bool, F x =
            ∑ b : Bool, ∑ x' : Fin m → Bool, F (Fin.cons b x') := fun F => by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        rfl
      rw [hsplit]
      have hinner : ∀ b1 : Bool, ∀ x' : Fin m → Bool,
          ∑ z : Fin (m + 1) → Bool, ∏ i : Fin (m + 1), h1 (Fin.cons (α := fun _ => Bool) b1 x' i) (z i) =
            (∑ b2 : Bool, h1 b1 b2) * ∑ z' : Fin m → Bool, ∏ i : Fin m, h1 (x' i) (z' i) := fun b1 x' => by
        rw [hsplit]
        have hterm : ∀ b2 : Bool, ∀ z' : Fin m → Bool,
            ∏ i : Fin (m + 1), h1 (Fin.cons (α := fun _ => Bool) b1 x' i)
                (Fin.cons (α := fun _ => Bool) b2 z' i) =
              h1 b1 b2 * ∏ i : Fin m, h1 (x' i) (z' i) := fun b2 z' => by
          rw [Fin.prod_univ_succ]; rfl
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hinner, ← Finset.mul_sum, ih, ← Finset.sum_mul]
      have hsum_b : ∑ b1 : Bool, ∑ b2 : Bool, h1 b1 b2 = 2 * (1 + √(1 - r ^ 2)) := hone
      rw [hsum_b, ← pow_succ']
  rw [hsum_ind n]
  rw [div_pow, mul_pow, show (2 : ℝ) ^ (2 * n) = (2 ^ n) * (2 ^ n) by rw [← pow_add]; congr 1; omega]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2n]

theorem row_sum_l2_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM_sym : M.transpose = M) (hM_nn : ∀ i j, 0 ≤ M i j)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j : ι, M i j ≤ ρ) :
    (∀ v : ι → ℝ, ∑ i : ι, (M.mulVec v i) ^ 2 ≤ ρ ^ 2 * ∑ j : ι, (v j) ^ 2) ∧
    (∀ (N : ℕ) (v : ι → ℝ),
      √(∑ i : ι, ((∑ j ∈ Finset.range N, M ^ j).mulVec v i) ^ 2) ≤
        (1 / (1 - ρ)) * √(∑ j : ι, (v j) ^ 2)) := by
  have hcol : ∀ j : ι, ∑ i : ι, M i j ≤ ρ := fun j => by
    have : ∀ i : ι, M i j = M j i := fun i => by
      have := congrFun (congrFun hM_sym j) i
      simpa [Matrix.transpose_apply] using this
    simp_rw [this]; exact hrow j

  have hschur : ∀ v : ι → ℝ, ∑ i : ι, (M.mulVec v i) ^ 2 ≤ ρ ^ 2 * ∑ j : ι, (v j) ^ 2 := fun v => by
    have hpt : ∀ i : ι, (M.mulVec v i) ^ 2 ≤ ρ * ∑ j : ι, M i j * (v j) ^ 2 := fun i => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun j => √(M i j)) (fun j => √(M i j) * v j)
      have hl : ∑ j : ι, √(M i j) * (√(M i j) * v j) = M.mulVec v i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hM_nn i j)]
      have hr1 : ∑ j : ι, (√(M i j)) ^ 2 = ∑ j : ι, M i j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hM_nn i j)
      have hr2 : ∑ j : ι, (√(M i j) * v j) ^ 2 = ∑ j : ι, M i j * (v j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hM_nn i j)]
      rw [hl, hr1, hr2] at hcs
      have hnn : 0 ≤ ∑ j : ι, M i j * (v j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hM_nn i j) (sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right (hrow i) hnn)
    calc ∑ i : ι, (M.mulVec v i) ^ 2
        ≤ ∑ i : ι, ρ * ∑ j : ι, M i j * (v j) ^ 2 := Finset.sum_le_sum fun i _ => hpt i
      _ = ρ * ∑ i : ι, ∑ j : ι, M i j * (v j) ^ 2 := (Finset.mul_sum ..).symm
      _ = ρ * ∑ j : ι, (∑ i : ι, M i j) * (v j) ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
      _ ≤ ρ * ∑ j : ι, ρ * (v j) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hρ0
      _ = ρ ^ 2 * ∑ j : ι, (v j) ^ 2 := by rw [← Finset.mul_sum]; ring
  refine ⟨hschur, ?_⟩

  have hpow : ∀ (k : ℕ) (v : ι → ℝ),
      √(∑ i : ι, ((M ^ k).mulVec v i) ^ 2) ≤ ρ ^ k * √(∑ j : ι, (v j) ^ 2) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      have hmul : (M ^ (k + 1)).mulVec v = M.mulVec ((M ^ k).mulVec v) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hmul]
      have h1 := Real.sqrt_le_sqrt (hschur ((M ^ k).mulVec v))
      rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0] at h1
      calc √(∑ i : ι, (M.mulVec ((M ^ k).mulVec v) i) ^ 2)
          ≤ ρ * √(∑ j : ι, ((M ^ k).mulVec v j) ^ 2) := h1
        _ ≤ ρ * (ρ ^ k * √(∑ j : ι, (v j) ^ 2)) := mul_le_mul_of_nonneg_left (ih v) hρ0
        _ = ρ ^ (k + 1) * √(∑ j : ι, (v j) ^ 2) := by rw [pow_succ']; ring

  have htri : ∀ u w : ι → ℝ,
      √(∑ i : ι, (u i + w i) ^ 2) ≤ √(∑ i : ι, (u i) ^ 2) + √(∑ i : ι, (w i) ^ 2) := by
    intro u w
    have hnu : 0 ≤ ∑ i : ι, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnw : 0 ≤ ∑ i : ι, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs : ∑ i : ι, u i * w i ≤ √(∑ i : ι, (u i) ^ 2) * √(∑ i : ι, (w i) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u w
      have hsq : (∑ i : ι, u i * w i) ^ 2 ≤ (√(∑ i : ι, (u i) ^ 2) * √(∑ i : ι, (w i) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnu, Real.sq_sqrt hnw]; exact h1
      nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ i : ι, (u i) ^ 2)) (Real.sqrt_nonneg (∑ i : ι, (w i) ^ 2))]
    have hsq_le : ∑ i : ι, (u i + w i) ^ 2 ≤ (√(∑ i : ι, (u i) ^ 2) + √(∑ i : ι, (w i) ^ 2)) ^ 2 := by
      have hexp : ∑ i : ι, (u i + w i) ^ 2 =
          (∑ i : ι, (u i) ^ 2) + 2 * (∑ i : ι, u i * w i) + ∑ i : ι, (w i) ^ 2 := by
        have : ∀ i : ι, (u i + w i) ^ 2 = (u i) ^ 2 + 2 * (u i * w i) + (w i) ^ 2 := fun _ => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt hnu, Real.sq_sqrt hnw]; linarith
    calc √(∑ i : ι, (u i + w i) ^ 2)
        ≤ √((√(∑ i : ι, (u i) ^ 2) + √(∑ i : ι, (w i) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = √(∑ i : ι, (u i) ^ 2) + √(∑ i : ι, (w i) ^ 2) := Real.sqrt_sq (by positivity)
  intro N v
  have hsum_tri : ∀ m : ℕ,
      √(∑ i : ι, ((∑ j ∈ Finset.range m, M ^ j).mulVec v i) ^ 2) ≤
        (∑ j ∈ Finset.range m, ρ ^ j) * √(∑ j : ι, (v j) ^ 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, Matrix.add_mulVec]
      exact (htri _ _).trans (add_le_add ih (hpow m v))
  have hgeom : ∑ j ∈ Finset.range N, ρ ^ j ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq (ne_of_lt hρ1)]
    have h1m : 0 < 1 - ρ := by linarith
    have hm1 : ρ - 1 ≠ 0 := by linarith
    have hrew : (ρ ^ N - 1) / (ρ - 1) = (1 - ρ ^ N) / (1 - ρ) := by
      field_simp [hm1, h1m.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 N]) h1m.le
  exact (hsum_tri N).trans (mul_le_mul_of_nonneg_right hgeom (Real.sqrt_nonneg _))

theorem hoeffding_log_mgf_bound {Ω : Type*} [Fintype Ω]
    (p X : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (hmean : ∑ ω : Ω, p ω * X ω = 0) {a b : ℝ}
    (hlo : ∀ ω, a ≤ X ω) (hhi : ∀ ω, X ω ≤ b) (s : ℝ) :
    Real.log (∑ ω : Ω, p ω * Real.exp (s * X ω)) ≤ s ^ 2 * (b - a) ^ 2 / 8 := by
  let Z : ℝ → ℝ := fun t => ∑ ω : Ω, p ω * Real.exp (t * X ω)
  let Z1 : ℝ → ℝ := fun t => ∑ ω : Ω, p ω * X ω * Real.exp (t * X ω)
  let Z2 : ℝ → ℝ := fun t => ∑ ω : Ω, p ω * (X ω) ^ 2 * Real.exp (t * X ω)
  have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t => by
    have hne : ∃ ω : Ω, 0 < p ω := by
      by_contra h
      push Not at h
      have h0 : ∑ ω : Ω, p ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (hp ω)
      linarith
    rcases hne with ⟨ω₀, hω₀⟩
    have hle := Finset.single_le_sum (f := fun ω => p ω * Real.exp (t * X ω))
      (fun ω _ => mul_nonneg (hp ω) (Real.exp_pos _).le) (Finset.mem_univ ω₀)
    exact lt_of_lt_of_le (mul_pos hω₀ (Real.exp_pos _)) hle
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Z1 t) t := fun t => by
    have hpt : ∀ ω : Ω, HasDerivAt (fun r => p ω * Real.exp (r * X ω)) (p ω * X ω * Real.exp (t * X ω)) t :=
      fun ω => by
        have h1 : HasDerivAt (fun r => r * X ω) (X ω) t := by simpa using (hasDerivAt_id t).mul_const (X ω)
        have h2 := h1.exp.const_mul (p ω)
        exact h2.congr_deriv (by ring)
    exact HasDerivAt.fun_sum fun ω _ => hpt ω
  have hZ1_deriv : ∀ t : ℝ, HasDerivAt Z1 (Z2 t) t := fun t => by
    have hpt : ∀ ω : Ω, HasDerivAt (fun r => p ω * X ω * Real.exp (r * X ω))
        (p ω * (X ω) ^ 2 * Real.exp (t * X ω)) t := fun ω => by
      have h1 : HasDerivAt (fun r => r * X ω) (X ω) t := by simpa using (hasDerivAt_id t).mul_const (X ω)
      have h2 := h1.exp.const_mul (p ω * X ω)
      exact h2.congr_deriv (by ring)
    exact HasDerivAt.fun_sum fun ω _ => hpt ω

  have hvar_le : ∀ t : ℝ, (Z2 t * Z t - (Z1 t) ^ 2) / (Z t) ^ 2 ≤ (b - a) ^ 2 / 4 := fun t => by
    set μt := Z1 t / Z t
    set c := (a + b) / 2
    have hZ_ne : Z t ≠ 0 := (hZ_pos t).ne'
    have htilted : (Z2 t * Z t - (Z1 t) ^ 2) / (Z t) ^ 2 =
        (∑ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - μt) ^ 2) / Z t := by
      have hexp : ∑ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - μt) ^ 2 =
          Z2 t - 2 * μt * Z1 t + μt ^ 2 * Z t := by
        have hpt : ∀ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - μt) ^ 2 =
            p ω * (X ω) ^ 2 * Real.exp (t * X ω) - 2 * μt * (p ω * X ω * Real.exp (t * X ω)) +
            μt ^ 2 * (p ω * Real.exp (t * X ω)) := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hexp]; dsimp [μt]; field_simp [hZ_ne]; ring
    have hshift : ∑ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - μt) ^ 2 ≤
        ∑ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - c) ^ 2 := by
      have hid : ∑ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - c) ^ 2 =
          (∑ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - μt) ^ 2) + (μt - c) ^ 2 * Z t := by
        have hpt : ∀ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - c) ^ 2 =
            p ω * Real.exp (t * X ω) * (X ω - μt) ^ 2 +
            2 * (μt - c) * (p ω * X ω * Real.exp (t * X ω) - μt * (p ω * Real.exp (t * X ω))) +
            (μt - c) ^ 2 * (p ω * Real.exp (t * X ω)) := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hzero : Z1 t - μt * Z t = 0 := by dsimp [μt]; field_simp [hZ_ne]; ring
        dsimp [Z1, Z] at hzero; rw [hzero, mul_zero, add_zero]
      have hnn : 0 ≤ (μt - c) ^ 2 * Z t := mul_nonneg (sq_nonneg _) (hZ_pos t).le
      linarith
    have hbound : ∑ ω : Ω, p ω * Real.exp (t * X ω) * (X ω - c) ^ 2 ≤ ((b - a) ^ 2 / 4) * Z t := by
      dsimp [Z]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hsq : (X ω - c) ^ 2 ≤ (b - a) ^ 2 / 4 := by
        have h1 : -(b - a) / 2 ≤ X ω - c := by dsimp [c]; linarith [hlo ω]
        have h2 : X ω - c ≤ (b - a) / 2 := by dsimp [c]; linarith [hhi ω]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (hp ω) (Real.exp_pos (t * X ω)).le)
      simpa [mul_comm] using hmul
    rw [htilted, div_le_iff₀ (hZ_pos t)]
    exact hshift.trans hbound

  let g : ℝ → ℝ := fun t => (b - a) ^ 2 / 8 * t ^ 2 - Real.log (Z t)
  let g' : ℝ → ℝ := fun t => (b - a) ^ 2 / 4 * t - Z1 t / Z t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => (b - a) ^ 2 / 8 * r ^ 2) ((b - a) ^ 2 / 4 * t) t := by
      have hp2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (hp2.const_mul ((b - a) ^ 2 / 8)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r : ℝ => Real.log (Z r)) (Z1 t / Z t) t :=
      (hZ_deriv t).log (hZ_pos t).ne'
    exact h1.fun_sub h2
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' ((b - a) ^ 2 / 4 - (Z2 t * Z t - (Z1 t) ^ 2) / (Z t) ^ 2) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => (b - a) ^ 2 / 4 * r) ((b - a) ^ 2 / 4) t := by
      simpa using (hasDerivAt_id t).const_mul ((b - a) ^ 2 / 4)
    have h2 : HasDerivAt (fun r : ℝ => Z1 r / Z r) ((Z2 t * Z t - Z1 t * Z1 t) / (Z t) ^ 2) t :=
      (hZ1_deriv t).div (hZ_deriv t) (hZ_pos t).ne'
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun t => (hg'_deriv t).differentiableAt) (fun t => by
      rw [(hg'_deriv t).deriv]; linarith [hvar_le t])
  have hg0 : g 0 = 0 := by
    have hZ0 : Z 0 = 1 := by simp [Z, hp_sum]
    simp [g, hZ0]
  have hg'0 : g' 0 = 0 := by
    have hZ10 : Z1 0 = 0 := by simp [Z1, hmean]
    simp [g', hZ10]
  have hg_nn : 0 ≤ g s := by
    rcases le_total 0 s with hs | hs
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hg_deriv t).deriv]
            have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
            linarith [hg'_mono ht0])
      linarith [hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs]
    · have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hg_deriv t).deriv]
            have ht0 : t ≤ 0 := Set.mem_Iic.mp (interior_subset ht)
            linarith [hg'_mono ht0])
      linarith [hanti hs (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) hs]
  dsimp [g, Z] at hg_nn
  linarith

end YMMassGap.SwapBounds
