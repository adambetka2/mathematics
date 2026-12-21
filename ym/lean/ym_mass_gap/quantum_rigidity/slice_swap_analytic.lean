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

/-!
# Slice-Swap Analytic Bounds & Angular Calibration Sweep Floor

Formal verification of the paper arguments in:
- `docs/ym/wightman/slice-swap.md` (§3 trace spreading Eq. (3), §4 periodic 4D curl covariance
  `≥ 1/49` Eq. (4), 2D Gaussian color average & concentration optimum, §6 correlation bound &
  exact `n`-independent-fair-signs mean row affinity, §7 strong-coupling Dobrushin Neumann `ℓ²`
  bound, Hoeffding concentration Eq. (7), `SU(2)` unit-cube contraction factor `1/1024` Eq. (8),
  spectral Jensen `⟨f, P^n f⟩ ≥ k^n`, and Eq. (6) exponential assembly)
- `docs/ym/wightman/angular-calibration.md` (two-population reweighting `≤ 4 η²`, infinite-sweep
  `3`-Lipschitz continuity of `φ_q`, covariance falsification floor `≤ 2 E_*`, and refinement
  scaling limitation `σ > 1/12`)
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset Real

namespace YMMassGap.SliceSwapAnalytic

/-! ## §1. Trace Spreading Hölder Inequality (`slice-swap.md` §3 Eq. (3)) -/

/-- Even-power trace spreading inequality (`docs/ym/wightman/slice-swap.md` §3 Eq. (3)):
1. For any even `T = 2 * m` (`m ≥ 1`), probability weights `p : κ → ℝ` (`p ≥ 0`, `∑ p = 1`),
   and real eigenvalues `h : κ → ℝ`, we have `|∑ j, p j * h j|^T ≤ ∑ j, p j * (h j)^T`
   (the spectral inequality `|⟨e, H e⟩|^T ≤ ⟨e, H^T e⟩` for a unit vector `e`).
2. Consequently, in an eigenbasis of `A` with eigenvalues `a : ι → ℝ`, if `H_diag : ι → ℝ` and
   `HT_diag : ι → ℝ` satisfy `|H_diag i|^T ≤ HT_diag i` for every `i` and `0 < ∑ i, (a i)^T`, then
   `(∑ i, H_diag i * (a i)^(T - 1)) / (∑ i, (a i)^T) ≤ ((∑ i, HT_diag i) / (∑ i, (a i)^T))^(1 / (T : ℝ))`. -/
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

/-! ## §2. Periodic 4D Curl Covariance Lower Bound (`slice-swap.md` §4 Eq. (4)) -/

/-- Exact trigonometric average identities on `Fin b`:
for `b ≥ 2`, `∑_{k : Fin b} cos (2 π k / b) = 0`;
for `b ≥ 3`, `∑_{k : Fin b} cos (4 π k / b) = 0`, hence `∑_{k : Fin b} (cos (2 π k / b))^2 = b / 2`. -/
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

/-- Periodic 4D curl covariance pairing and exact average `≥ 1 / 49`
(`docs/ym/wightman/slice-swap.md` §4 Eq. (4)):
1. Pointwise pairing: for `s₁, s₂, s₃ ∈ [0, 4]` with `s₁ + s₂ > 0`, `|u| ≤ 1`, `B = s₁ + s₂ + s₃ + 2`,
   `((s₁ + s₂) u / (B - 2 u) + (s₁ + s₂) (-u) / (B + 2 u)) / 2 = 2 (s₁ + s₂) u² / (B² - 4 u²) ≥ 2 (s₁ + s₂) u² / 14²`.
2. Exact discrete 4D Fourier sum on `(Fin b)⁴` for every even `b ≥ 4`:
   with `s_j(k) = 2 - 2 cos(2 π k_j / b)` and `u(k) = cos(2 π k_4 / b)`,
   `κ_b = b⁻⁴ ∑_{k : Fin 4 → Fin b} (if s₁ + s₂ = 0 then 0 else (s₁ + s₂) u / (s₁ + s₂ + s₃ + s₄)) ≥ 1 / 49`. -/
theorem periodic_curl_covariance_lower_bound :
    (∀ {s₁ s₂ s₃ u : ℝ}, 0 ≤ s₁ → s₁ ≤ 4 → 0 ≤ s₂ → s₂ ≤ 4 → 0 ≤ s₃ → s₃ ≤ 4 →
      0 < s₁ + s₂ → |u| ≤ 1 →
      let B := s₁ + s₂ + s₃ + 2
      ((s₁ + s₂) * u / (B - 2 * u) + (s₁ + s₂) * (-u) / (B + 2 * u)) / 2 =
        2 * (s₁ + s₂) * u ^ 2 / (B ^ 2 - 4 * u ^ 2) ∧
      2 * (s₁ + s₂) * u ^ 2 / 14 ^ 2 ≤ 2 * (s₁ + s₂) * u ^ 2 / (B ^ 2 - 4 * u ^ 2)) ∧
    (∀ {b : ℕ}, Even b → 4 ≤ b →
      let s : Fin b → ℝ := fun k => 2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / (b : ℝ))
      let u : Fin b → ℝ := fun k => Real.cos (2 * Real.pi * (k : ℝ) / (b : ℝ))
      (1 / 49 : ℝ) ≤ ((b : ℝ) ^ 4)⁻¹ *
        ∑ k : Fin 4 → Fin b,
          if s (k 0) + s (k 1) = 0 then 0
          else (s (k 0) + s (k 1)) * u (k 3) / (s (k 0) + s (k 1) + s (k 2) + s (k 3))) := by
  have hpair : ∀ {s₁ s₂ s₃ u : ℝ}, 0 ≤ s₁ → s₁ ≤ 4 → 0 ≤ s₂ → s₂ ≤ 4 → 0 ≤ s₃ → s₃ ≤ 4 →
      0 < s₁ + s₂ → |u| ≤ 1 →
      let B := s₁ + s₂ + s₃ + 2
      ((s₁ + s₂) * u / (B - 2 * u) + (s₁ + s₂) * (-u) / (B + 2 * u)) / 2 =
        2 * (s₁ + s₂) * u ^ 2 / (B ^ 2 - 4 * u ^ 2) ∧
      2 * (s₁ + s₂) * u ^ 2 / 14 ^ 2 ≤ 2 * (s₁ + s₂) * u ^ 2 / (B ^ 2 - 4 * u ^ 2) := by
    intro s₁ s₂ s₃ u hs₁ h1 hs₂ h2 hs₃ h3 hpos hu B
    rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
    have hB_gt2 : 2 < B := by dsimp [B]; linarith
    have hB_le14 : B ≤ 14 := by dsimp [B]; linarith
    have hBm : 0 < B - 2 * u := by linarith
    have hBp : 0 < B + 2 * u := by linarith
    have hB2_pos : 0 < B ^ 2 - 4 * u ^ 2 := by nlinarith
    have hB2_le : B ^ 2 - 4 * u ^ 2 ≤ 14 ^ 2 := by nlinarith [sq_nonneg u]
    refine ⟨?_, ?_⟩
    · have hden : (B - 2 * u) * (B + 2 * u) = B ^ 2 - 4 * u ^ 2 := by ring
      rw [← hden, div_add_div _ _ hBm.ne' hBp.ne', div_div]
      rw [show (s₁ + s₂) * u * (B + 2 * u) + (B - 2 * u) * ((s₁ + s₂) * -u) =
          2 * (2 * (s₁ + s₂) * u ^ 2) by ring,
        mul_comm ((B - 2 * u) * (B + 2 * u)) 2, mul_div_mul_left _ _ two_ne_zero]
    · exact div_le_div_of_nonneg_left (by positivity) hB2_pos hB2_le
  refine ⟨hpair, ?_⟩
  intro b hb_even hb4 s u
  rcases hb_even with ⟨m, hm⟩
  have hb_pos : 0 < b := by omega
  have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  -- Define half-period shift `σ : Fin b ≃ Fin b` sending `k ↦ (k + m) mod b`
  let shift : Fin b → Fin b := fun k => ⟨(k.1 + m) % b, Nat.mod_lt _ hb_pos⟩
  have hshift_inv : ∀ k : Fin b, shift (shift k) = k := fun k => by
    apply Fin.ext
    dsimp [shift]
    have hmod : ((k.1 + m) % b + m) % b = (k.1 + (m + m)) % b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hmod, ← hm, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  have hshift_bij : Function.Bijective shift :=
    Function.Involutive.bijective hshift_inv
  have hu_shift : ∀ k : Fin b, u (shift k) = -u k := fun k => by
    dsimp [u, shift]
    have hdiv : ((k.1 + m) % b : ℝ) / (b : ℝ) = (k.1 : ℝ) / (b : ℝ) + 1 / 2 -
        ((k.1 + m) / b : ℕ) := by
      have hrem : (k.1 + m) % b + b * ((k.1 + m) / b) = k.1 + m := Nat.mod_add_div (k.1 + m) b
      have hcast : ((k.1 + m) % b : ℝ) + (b : ℝ) * (((k.1 + m) / b : ℕ) : ℝ) = (k.1 : ℝ) + (m : ℝ) := by
        exact_mod_cast hrem
      have hm_cast : (b : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : b = 2 * m)
      field_simp [hb_rpos.ne']
      linarith
    have harg : 2 * Real.pi * (((k.1 + m) % b : ℕ) : ℝ) / (b : ℝ) =
        2 * Real.pi * (k.1 : ℝ) / (b : ℝ) + Real.pi - (((k.1 + m) / b : ℕ) : ℝ) * (2 * Real.pi) := by
      have : 2 * Real.pi * (((k.1 + m) % b : ℕ) : ℝ) / (b : ℝ) =
          2 * Real.pi * ((((k.1 + m) % b : ℕ) : ℝ) / (b : ℝ)) := by ring
      rw [this, hdiv]; ring
    rw [harg]
    have hper : Real.cos (2 * Real.pi * (k.1 : ℝ) / (b : ℝ) + Real.pi -
        (((k.1 + m) / b : ℕ) : ℝ) * (2 * Real.pi)) =
        Real.cos (2 * Real.pi * (k.1 : ℝ) / (b : ℝ) + Real.pi) := by
      have hneg := Real.cos_sub_nat_mul_two_pi (2 * Real.pi * (k.1 : ℝ) / (b : ℝ) + Real.pi) ((k.1 + m) / b)
      simpa [mul_comm] using hneg
    rw [hper, Real.cos_add_pi]
  -- Rewrite the 4D sum as 4 nested sums over `Fin b`
  let F : Fin b → Fin b → Fin b → Fin b → ℝ := fun k0 k1 k2 k3 =>
    if s k0 + s k1 = 0 then 0 else (s k0 + s k1) * u k3 / (s k0 + s k1 + s k2 + s k3)
  have hsplit_sum : ∑ k : Fin 4 → Fin b, F (k 0) (k 1) (k 2) (k 3) =
      ∑ k0 : Fin b, ∑ k1 : Fin b, ∑ k2 : Fin b, ∑ k3 : Fin b, F k0 k1 k2 k3 := by
    let e : (Fin 4 → Fin b) ≃ Fin b × Fin b × Fin b × Fin b :=
      { toFun := fun k => (k 0, k 1, k 2, k 3)
        invFun := fun t i => match i with
          | ⟨0, _⟩ => t.1
          | ⟨1, _⟩ => t.2.1
          | ⟨2, _⟩ => t.2.2.1
          | ⟨3, _⟩ => t.2.2.2
        left_inv := fun k => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    rfl
  -- Average `k3` with `shift k3` to apply the pointwise pairing bound
  have hinner_ge : ∀ k0 k1 k2 : Fin b,
      ∑ k3 : Fin b, 2 * (s k0 + s k1) * (u k3) ^ 2 / 14 ^ 2 ≤
        ∑ k3 : Fin b, F k0 k1 k2 k3 := fun k0 k1 k2 => by
    have hshift_eq : ∑ k3 : Fin b, F k0 k1 k2 (shift k3) = ∑ k3 : Fin b, F k0 k1 k2 k3 :=
      Fintype.sum_bijective shift hshift_bij _ _ (fun _ => rfl)
    have havg : ∑ k3 : Fin b, F k0 k1 k2 k3 =
        ∑ k3 : Fin b, (F k0 k1 k2 k3 + F k0 k1 k2 (shift k3)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hshift_eq]; ring
    rw [havg]
    refine Finset.sum_le_sum fun k3 _ => ?_
    have hs_bounds : ∀ j : Fin b, 0 ≤ s j ∧ s j ≤ 4 := fun j => by
      dsimp [s]
      have hc := Real.neg_one_le_cos (2 * Real.pi * (j : ℝ) / (b : ℝ))
      have hc2 := Real.cos_le_one (2 * Real.pi * (j : ℝ) / (b : ℝ))
      constructor <;> linarith
    by_cases h0 : s k0 + s k1 = 0
    · simp [F, h0]
    · have hpos : 0 < s k0 + s k1 :=
        lt_of_le_of_ne (add_nonneg (hs_bounds k0).1 (hs_bounds k1).1) (Ne.symm h0)
      have hu_abs : |u k3| ≤ 1 := Real.abs_cos_le_one _
      have hp := hpair (hs_bounds k0).1 (hs_bounds k0).2 (hs_bounds k1).1 (hs_bounds k1).2
        (hs_bounds k2).1 (hs_bounds k2).2 hpos hu_abs
      have hs3_eq : s k3 = 2 - 2 * u k3 := rfl
      have hs3_sh : s (shift k3) = 2 + 2 * u k3 := by
        dsimp [s]; rw [show Real.cos (2 * Real.pi * (shift k3 : ℝ) / (b : ℝ)) = u (shift k3) from rfl, hu_shift]
        ring
      have hF1 : F k0 k1 k2 k3 = (s k0 + s k1) * u k3 / ((s k0 + s k1 + s k2 + 2) - 2 * u k3) := by
        simp only [F, h0, ↓reduceIte]; rw [hs3_eq]; ring_nf
      have hF2 : F k0 k1 k2 (shift k3) = (s k0 + s k1) * (-u k3) / ((s k0 + s k1 + s k2 + 2) + 2 * u k3) := by
        simp only [F, h0, ↓reduceIte]; rw [hu_shift, hs3_sh]; ring_nf
      rw [hF1, hF2, hp.1]
      exact hp.2
  -- Compute the exact 1D averages of `s` and `u²`
  have hsum_cos1 : ∑ k : Fin b, Real.cos (2 * Real.pi * (k : ℝ) / (b : ℝ)) = 0 := by
    have hndiv : ¬ (b ∣ 1) := by intro h; have := Nat.le_of_dvd one_pos h; omega
    simpa using sum_cos_roots_of_unity hb_pos hndiv
  have hsum_cos2 : ∑ k : Fin b, Real.cos (2 * Real.pi * (2 : ℝ) * (k : ℝ) / (b : ℝ)) = 0 := by
    have hndiv : ¬ (b ∣ 2) := by intro h; have := Nat.le_of_dvd two_pos h; omega
    simpa using sum_cos_roots_of_unity hb_pos hndiv
  have hsum_s : ∑ k : Fin b, s k = 2 * (b : ℝ) := by
    dsimp [s]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_cos1, mul_zero, sub_zero]
    ring
  have hsum_u2 : ∑ k : Fin b, (u k) ^ 2 = (b : ℝ) / 2 := by
    have hpt : ∀ k : Fin b, (u k) ^ 2 = (1 + Real.cos (2 * Real.pi * (2 : ℝ) * (k : ℝ) / (b : ℝ))) / 2 := fun k => by
      dsimp [u]
      have h2 := Real.cos_two_mul (2 * Real.pi * (k : ℝ) / (b : ℝ))
      have harg : 2 * (2 * Real.pi * (k : ℝ) / (b : ℝ)) = 2 * Real.pi * (2 : ℝ) * (k : ℝ) / (b : ℝ) := by ring
      rw [harg] at h2
      linarith
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_cos2, add_zero, mul_one]
  -- Evaluate the 4D lower sum explicitly
  have hsum_lower : ∑ k0 : Fin b, ∑ k1 : Fin b, ∑ k2 : Fin b, ∑ k3 : Fin b,
      2 * (s k0 + s k1) * (u k3) ^ 2 / 14 ^ 2 = (b : ℝ) ^ 4 / 49 := by
    have hstep1 : ∀ k0 k1 : Fin b,
        ∑ k3 : Fin b, 2 * (s k0 + s k1) * (u k3) ^ 2 / 14 ^ 2 =
          (s k0 + s k1) * (b : ℝ) / 196 := fun k0 k1 => by
      have : ∀ k3 : Fin b, 2 * (s k0 + s k1) * (u k3) ^ 2 / 14 ^ 2 =
          (2 * (s k0 + s k1) / 196) * (u k3) ^ 2 := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, hsum_u2]
      ring
    simp_rw [hstep1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hstep2 : ∀ k0 : Fin b,
        ∑ k1 : Fin b, (b : ℝ) * ((s k0 + s k1) * (b : ℝ) / 196) =
          (b : ℝ) ^ 3 * (s k0 + 2) / 196 := fun k0 => by
      have : ∀ k1 : Fin b, (b : ℝ) * ((s k0 + s k1) * (b : ℝ) / 196) =
          ((b : ℝ) ^ 2 / 196) * (s k0 + s k1) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum_s]
      ring
    simp_rw [hstep2]
    have hstep3 : ∀ k0 : Fin b, (b : ℝ) ^ 3 * (s k0 + 2) / 196 =
        ((b : ℝ) ^ 3 / 196) * (s k0 + 2) := fun _ => by ring
    simp_rw [hstep3, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_s, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htotal : (b : ℝ) ^ 4 / 49 ≤ ∑ k : Fin 4 → Fin b, F (k 0) (k 1) (k 2) (k 3) := by
    rw [hsplit_sum, ← hsum_lower]
    exact Finset.sum_le_sum fun k0 _ => Finset.sum_le_sum fun k1 _ =>
      Finset.sum_le_sum fun k2 _ => hinner_ge k0 k1 k2
  have hmul := mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr (pow_nonneg hb_rpos.le 4))
  have hcan : ((b : ℝ) ^ 4)⁻¹ * ((b : ℝ) ^ 4 / 49) = 1 / 49 := by
    field_simp [hb_rpos.ne']
  simpa [F, hcan] using hmul

/-! ## §3. Gaussian Color-Average Lower Bound & Concentration Optimum (`slice-swap.md` §4) -/

/-- Gaussian 2D color-average lower bound and concentration exponent optimization
(`docs/ym/wightman/slice-swap.md` §4):
1. For any integer `d ≥ 1`, variances `0 ≤ v ≤ 1`, `0 ≤ w ≤ 1`, and covariance `k` with
   `k² < (1 + v)(1 + w)`,
   `2 * (((1 + v) * (1 + w) - k²) ^ (-d/2) - ((1 + v) * (1 + w)) ^ (-d/2)) ≥ d * 4^(-d/2 - 1) * k²`.
2. Optimizing `λ ↦ (-λ a₀ + π² λ²) b⁴` at `λ = a₀ / (2 π²)` yields `-a₀² b⁴ / (4 π²)`. -/
theorem gaussian_color_average_and_concentration :
    (∀ {d : ℕ} {v w k : ℝ}, 1 ≤ d → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      k ^ 2 < (1 + v) * (1 + w) →
      (d : ℝ) * (4 : ℝ) ^ (-(d : ℝ) / 2 - 1) * k ^ 2 ≤
        2 * (((1 + v) * (1 + w) - k ^ 2) ^ (-(d : ℝ) / 2) -
          ((1 + v) * (1 + w)) ^ (-(d : ℝ) / 2))) ∧
    (∀ a₀ b : ℝ,
      let lam := a₀ / (2 * Real.pi ^ 2)
      (-lam * a₀ + Real.pi ^ 2 * lam ^ 2) * b ^ 4 = -(a₀ ^ 2 * b ^ 4) / (4 * Real.pi ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro d v w k hd hv0 hv1 hw0 hw1 hk
    set A := (1 + v) * (1 + w)
    have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith
    have hA_le4 : A ≤ 4 := by dsimp [A]; nlinarith
    have hAm_pos : 0 < A - k ^ 2 := by linarith
    by_cases hk0 : k = 0
    · rw [hk0]; simp only [sq, mul_zero, sub_zero, sub_self, le_refl]
    · have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
      have hlt : A - k ^ 2 < A := by linarith
      let g : ℝ → ℝ := fun x => x ^ (-(d : ℝ) / 2)
      have hderiv : ∀ x ∈ Set.Ioo (A - k ^ 2) A,
          HasDerivAt g ((-(d : ℝ) / 2) * x ^ (-(d : ℝ) / 2 - 1)) x := fun x hx =>
        Real.hasDerivAt_rpow_const (Or.inl (lt_trans hAm_pos hx.1).ne')
      have hcont : ContinuousOn g (Set.Icc (A - k ^ 2) A) := fun x hx =>
        (Real.continuousAt_rpow_const x _ (Or.inl (lt_of_lt_of_le hAm_pos hx.1).ne')).continuousWithinAt
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hderiv
      have hξ_pos : 0 < ξ := lt_trans hAm_pos hξ.1
      have hξ_le4 : ξ ≤ 4 := le_trans hξ.2.le hA_le4
      have hsub : A - (A - k ^ 2) = k ^ 2 := by ring
      rw [hsub, eq_div_iff hk2_pos.ne'] at hmvt
      have hdiff : g (A - k ^ 2) - g A = ((d : ℝ) / 2) * ξ ^ (-(d : ℝ) / 2 - 1) * k ^ 2 := by
        linarith
      have hpow_ge : (4 : ℝ) ^ (-(d : ℝ) / 2 - 1) ≤ ξ ^ (-(d : ℝ) / 2 - 1) := by
        have hexp_neg : -(d : ℝ) / 2 - 1 ≤ 0 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le4 hexp_neg
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hmul : (d : ℝ) * (4 : ℝ) ^ (-(d : ℝ) / 2 - 1) * k ^ 2 ≤
          (d : ℝ) * ξ ^ (-(d : ℝ) / 2 - 1) * k ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge hd_nn) (sq_nonneg k)
      dsimp [g] at hdiff
      linarith
  · intro a₀ b lam
    dsimp [lam]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring

/-! ## §4. Correlation Loss Inequality & Independent Fair Signs (`slice-swap.md` §6) -/

/-- Reversible Markov correlation bound (`docs/ym/wightman/slice-swap.md` §6):
for a finite reversible Markov chain `(Ω, μ, p)` with `μ ≥ 0`, `∑ μ = 1`, `∑_y p x y = 1`,
`μ x * p x y = μ y * p y x`, centered unit vector `f` (`∑ μ x * f x = 0`, `∑ μ x * (f x)² = 1`),
`r_f = ∑_{x, y} μ x * p x y * f x * f y`, and `B x z = ∑_{y, w} min (p x y * p z w) (p x w * p z y)`:
1. `B x z ≤ ∑_y min (p x y) (p z y)`;
2. `|r_f| ≤ 1 - (1 / 2) * ∑_{x, z} μ x * μ z * (f x - f z)² * B x z`. -/
theorem slice_swap_correlation_bound {Ω : Type*} [Fintype Ω]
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
  · -- First express `4 r_f = ∑_{x,z,y,w} μ x μ z (f x - f z)(f y - f w)(p x y p z w - p x w p z y)`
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
      -- Helper: `∑_y μ y * f y = 0` and marginal `∑_x μ x * p x y = μ y`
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
      -- Expand directly via two parts `(a)` and `(-b)` which are equal by swapping `y ↔ w`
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
      -- Compute the inner 4-fold sum = `2 * r_f`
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
    -- Now bound `4 * |r_f| ≤ ∑_{x,z,y,w} μ x μ z * ((f x - f z)² + (f y - f w)²) / 2 * |a - b|`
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
    -- By reversibility, `μ x μ z |p x y p z w - p x w p z y| = μ y μ w |p y x p w z - p y z p w x|`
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
      -- Swap `(x, z)` with `(y, w)` using `Finset.sum_comm`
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
    -- Evaluate `∑_{y, w} |a - b| = 2 * (1 - B x z)` via `|a - b| = a + b - 2 min a b`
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
    -- Evaluate `∑_{x, z} μ x μ z (f x - f z)² = 2`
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
    -- Assemble!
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

/-- Exact `n`-independent-fair-signs mean row affinity (`docs/ym/wightman/slice-swap.md` §6):
for `n` independent fair bits, each retaining correlation `r ∈ [0, 1]` with one-bit transition
`q(b, b') = (1 + (if b = b' then r else -r)) / 2`, the one-bit affinity is `1` when `b₁ = b₂` and
`√(1 - r²)` when `b₁ ≠ b₂`, and the average of the product affinity over independent uniform
`x, z : Fin n → Bool` is exactly `((1 + √(1 - r²)) / 2)^n`. -/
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
    · -- true, true
      have hs1 : √((1 + r) / 2 * ((1 + r) / 2)) = (1 + r) / 2 := Real.sqrt_mul_self h1p
      have hs2 : √((1 + -r) / 2 * ((1 + -r) / 2)) = (1 - r) / 2 := by
        simpa [sub_eq_add_neg] using Real.sqrt_mul_self h1m
      linarith
    · -- true, false
      have hp1 : ((1 + r) / 2) * ((1 + -r) / 2) = (1 - r ^ 2) / 4 := by ring
      have hp2 : ((1 + -r) / 2) * ((1 + r) / 2) = (1 - r ^ 2) / 4 := by ring
      rw [hp1, hp2, Real.sqrt_div (by nlinarith : 0 ≤ 1 - r ^ 2),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · -- false, true
      have hp1 : ((1 + -r) / 2) * ((1 + r) / 2) = (1 - r ^ 2) / 4 := by ring
      have hp2 : ((1 + r) / 2) * ((1 + -r) / 2) = (1 - r ^ 2) / 4 := by ring
      rw [hp1, hp2, Real.sqrt_div (by nlinarith : 0 ≤ 1 - r ^ 2),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · -- false, false
      have hs1 : √((1 + -r) / 2 * ((1 + -r) / 2)) = (1 - r) / 2 := by
        simpa [sub_eq_add_neg] using Real.sqrt_mul_self h1m
      have hs2 : √((1 + r) / 2 * ((1 + r) / 2)) = (1 + r) / 2 := Real.sqrt_mul_self h1p
      linarith
  refine ⟨hbit, ?_⟩
  -- Prove the double sum over `(Fin n → Bool)` by induction on `n`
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

/-! ## §5. Strong-Coupling Dobrushin Bound, Hoeffding Lemma & Eq. (6)–(8) (`slice-swap.md` §7) -/

/-- Strong-coupling Dobrushin Schur `ℓ²` bound and Neumann operator norm `‖R‖_{2→2} ≤ 1 / (1 - ρ)`
(`docs/ym/wightman/slice-swap.md` §7):
if `M : Matrix ι ι ℝ` is symmetric, entrywise nonnegative, and has row sums `≤ ρ < 1`, then:
1. For every `v : ι → ℝ`, `‖M *ᵥ v‖₂ ≤ ρ * ‖v‖₂`;
2. Every partial Neumann sum `R_N = ∑_{j < N} M^j` satisfies `‖R_N *ᵥ v‖₂ ≤ (1 / (1 - ρ)) * ‖v‖₂`. -/
theorem strong_coupling_dobrushin_l2 {ι : Type*} [Fintype ι] [DecidableEq ι]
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
  -- Part 1: Schur test `∑_i (∑_j M_{ij} v_j)² ≤ ρ² ∑_j v_j²`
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
  -- Part 2: triangle inequality + geometric series on `M^k *ᵥ v`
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
  -- Euclidean triangle inequality on `ι → ℝ`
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

/-- Hoeffding's lemma (`docs/ym/wightman/slice-swap.md` §7 Eq. (7)):
for a finite probability space `(Ω, p)` (`p ≥ 0`, `∑ p = 1`) and a centered random variable
`X : Ω → ℝ` (`∑ p ω * X ω = 0`) taking values in `[a, b]` (`a ≤ X ω ≤ b`),
`log (∑ ω, p ω * exp (s * X ω)) ≤ s² * (b - a)² / 8` for every real `s`. -/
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
  -- Popoviciu tilted variance bound: `(Z2 t * Z t - (Z1 t)²) / (Z t)² ≤ (b - a)² / 4`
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
  -- Define `g(t) = (b - a)² / 8 * t² - log (Z t)` and show `g(0) = 0`, `g'(0) = 0`, `g''(t) ≥ 0`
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

/-- Strong-coupling spectral Jensen, `SU(2)` unit-cube Haar factor `2^{8 - 12 - 6} = 1/1024`,
and Eq. (6) exponential assembly (`docs/ym/wightman/slice-swap.md` §7 Eqs. (6) and (8)):
1. Unit-cube factor: `(2 : ℝ) ^ ((8 : ℤ) - 12 - 6) = 1 / 1024`;
2. Spectral Jensen: if `w, λ : ι → ℝ` satisfy `w_i ≥ 0`, `λ_i ≥ 0`, `v = ∑ w_i ≤ 1`,
   `0 < k ≤ ∑ w_i λ_i`, and `n ≥ 1`, then `k^n ≤ v * (k / v)^n ≤ ∑ w_i λ_i^n`;
3. Eq. (6) assembly: with `C = 96 / (1 - ρ)²` (`ρ < 1`), `s = -k^n / C`,
   `s * (2 * k^n * L³) + s² / (8 * (1 - ρ)²) * (12 * L³ * 8²) = -(k^(2 * n)) * L³ / C`. -/
theorem strong_coupling_spectral_jensen_and_eq6 {ι : Type*} [Fintype ι] :
    ((2 : ℝ) ^ ((8 : ℤ) - 12 - 6) = 1 / 1024) ∧
    (∀ (w lam : ι → ℝ) {k : ℝ} {n : ℕ},
      (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ lam i) →
      let v := ∑ i : ι, w i
      v ≤ 1 → 0 < k → k ≤ ∑ i : ι, w i * lam i → 1 ≤ n →
      k ^ n ≤ v * (k / v) ^ n ∧ v * (k / v) ^ n ≤ ∑ i : ι, w i * (lam i) ^ n) ∧
    (∀ {ρ k L : ℝ} {n : ℕ}, ρ < 1 →
      let C := 96 / (1 - ρ) ^ 2
      let s := -(k ^ n) / C
      s * (2 * k ^ n * L ^ 3) + s ^ 2 / (8 * (1 - ρ) ^ 2) * (12 * L ^ 3 * 8 ^ 2) =
        -(k ^ (2 * n)) * L ^ 3 / C) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro w lam k n hw hlam v hv1 hk hmean hn
    have hv_pos : 0 < v := by
      by_contra h
      push Not at h
      have hv0 : v = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => hw i)
      have hw0 : ∀ i, w i = 0 := fun i => by
        have hle := Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)
        linarith [hw i]
      have h0 : ∑ i : ι, w i * lam i = 0 := Finset.sum_eq_zero fun i _ => by rw [hw0 i, zero_mul]
      linarith
    have hstep1 : k ^ n ≤ v * (k / v) ^ n := by
      rw [div_pow]
      have hrew : v * (k ^ n / v ^ n) = k ^ n / v ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m =>
          simp only [Nat.succ_sub_one, pow_succ']
          field_simp [hv_pos.ne']
      rw [hrew, le_div_iff₀ (pow_pos hv_pos _)]
      have hv_pow : v ^ (n - 1) ≤ 1 := pow_le_one₀ hv_pos.le hv1
      exact mul_le_of_le_one_right (pow_nonneg hk.le n) hv_pow
    have hstep2 : v * (k / v) ^ n ≤ ∑ i : ι, w i * (lam i) ^ n := by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ n) := convexOn_pow n
      have hp_sum : ∑ i : ι, (w i / v) = 1 := by
        rw [← Finset.sum_div]; exact div_self hv_pos.ne'
      have hj := hconv.map_sum_le (t := Finset.univ) (w := fun i => w i / v) (p := lam)
        (fun i _ => div_nonneg (hw i) hv_pos.le) hp_sum (fun i _ => hlam i)
      simp only [smul_eq_mul] at hj
      have hmean_div : k / v ≤ ∑ i : ι, (w i / v) * lam i := by
        have : ∑ i : ι, (w i / v) * lam i = (∑ i : ι, w i * lam i) / v := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; exact div_le_div_of_nonneg_right hmean hv_pos.le
      have hpow := pow_le_pow_left₀ (div_nonneg hk.le hv_pos.le) hmean_div n
      have hcomb := hpow.trans hj
      have hrhs : ∑ i : ι, (w i / v) * (lam i) ^ n = (∑ i : ι, w i * (lam i) ^ n) / v := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrhs, le_div_iff₀ hv_pos] at hcomb
      linarith
    exact ⟨hstep1, hstep2⟩
  · intro ρ k L n hρ C s
    have h1m : (1 - ρ) ≠ 0 := by linarith
    have hC : C ≠ 0 := by dsimp [C]; positivity
    dsimp [s, C]
    rw [show k ^ (2 * n) = (k ^ n) ^ 2 by rw [mul_comm, pow_mul]]
    field_simp [h1m]
    ring

/-! ## §6. Angular Calibration Paper Calculations (`angular-calibration.md`) -/

/-- Angular calibration paper estimates (`docs/ym/wightman/angular-calibration.md`):
1. Two-population reweighting bound: for `|η| ≤ 1 / 2`,
   `(√(1/2 + η) - √(1/2))² + (√(1/2 - η) - √(1/2))² ≤ 4 η²`;
2. `3`-Lipschitz continuity of `φ_q(x) = (x - q)² / (x + q)`: for all `x, y, q ≥ 0`,
   `|φ_q(x) - φ_q(y)| ≤ 3 |x - y|`;
3. Covariance falsification floor for the sweep infimum `E_* = ∑_i E[φ_{q_i}(h_i(Y))]`:
   for any finite `p(y) ≥ 0` (`∑ p = 1`), conditional probabilities `h_i(y) ≥ 0` (`∑_i h_i(y) = 1`),
   marginals `q_i ≥ 0` (`∑_i q_i = 1`), and bounded statistics `|a_i| ≤ 1`, `|g(y)| ≤ 1`,
   `(∑_{i, y} p(y) a_i (h_i(y) - q_i) g(y))² ≤ 2 * ∑_i ∑_y p(y) φ_{q_i}(h_i(y))`. -/
theorem angular_calibration_sweep_floor {I Y : Type*} [Fintype I] [Fintype Y] :
    let φ : ℝ → ℝ → ℝ := fun q x => if x + q = 0 then 0 else (x - q) ^ 2 / (x + q)
    (∀ η : ℝ, |η| ≤ 1 / 2 →
      (√(1 / 2 + η) - √(1 / 2)) ^ 2 + (√(1 / 2 - η) - √(1 / 2)) ^ 2 ≤ 4 * η ^ 2) ∧
    (∀ q x y : ℝ, 0 ≤ q → 0 ≤ x → 0 ≤ y → |φ q x - φ q y| ≤ 3 * |x - y|) ∧
    (∀ (p : Y → ℝ) (h : I → Y → ℝ) (q a : I → ℝ) (g : Y → ℝ),
      (∀ y, 0 ≤ p y) → ∑ y : Y, p y = 1 →
      (∀ i y, 0 ≤ h i y) → (∀ y, ∑ i : I, h i y = 1) →
      (∀ i, 0 ≤ q i) → ∑ i : I, q i = 1 →
      (∀ i, |a i| ≤ 1) → (∀ y, |g y| ≤ 1) →
      (∑ i : I, ∑ y : Y, p y * a i * (h i y - q i) * g y) ^ 2 ≤
        2 * ∑ i : I, ∑ y : Y, p y * φ (q i) (h i y)) := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    rcases abs_le.mp hη with ⟨hlo, hhi⟩
    have h1 : (√(1 / 2 + η) - √(1 / 2)) ^ 2 ≤ 2 * η ^ 2 := by
      have hden_pos : 0 < √(1 / 2 + η) + √(1 / 2) :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num))
      have hrat : √(1 / 2 + η) - √(1 / 2) = η / (√(1 / 2 + η) + √(1 / 2)) := by
        rw [eq_div_iff hden_pos.ne']
        have hs1 : √(1 / 2 + η) ^ 2 = 1 / 2 + η := Real.sq_sqrt (by linarith)
        have hs2 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [hrat, div_pow]
      have hsq_ge : 1 / 2 ≤ (√(1 / 2 + η) + √(1 / 2)) ^ 2 := by
        have hs2 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg (1 / 2 + η), Real.sqrt_nonneg (1 / 2)]
      calc η ^ 2 / (√(1 / 2 + η) + √(1 / 2)) ^ 2
          ≤ η ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) hsq_ge
        _ = 2 * η ^ 2 := by ring
    have h2 : (√(1 / 2 - η) - √(1 / 2)) ^ 2 ≤ 2 * η ^ 2 := by
      have hden_pos : 0 < √(1 / 2 - η) + √(1 / 2) :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num))
      have hrat : √(1 / 2 - η) - √(1 / 2) = (-η) / (√(1 / 2 - η) + √(1 / 2)) := by
        rw [eq_div_iff hden_pos.ne']
        have hs1 : √(1 / 2 - η) ^ 2 = 1 / 2 - η := Real.sq_sqrt (by linarith)
        have hs2 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [hrat, div_pow, neg_sq]
      have hsq_ge : 1 / 2 ≤ (√(1 / 2 - η) + √(1 / 2)) ^ 2 := by
        have hs2 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg (1 / 2 - η), Real.sqrt_nonneg (1 / 2)]
      calc η ^ 2 / (√(1 / 2 - η) + √(1 / 2)) ^ 2
          ≤ η ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) hsq_ge
        _ = 2 * η ^ 2 := by ring
    linarith
  · intro q x y hq hx hy
    by_cases hq0 : q = 0
    · subst hq0
      have hφ0 : ∀ t : ℝ, 0 ≤ t → φ 0 t = t := fun t ht => by
        dsimp [φ]; split_ifs with h
        · linarith
        · have ht_ne : t ≠ 0 := fun ht0 => h (by simp [ht0])
          field_simp [ht_ne]; ring
      rw [hφ0 x hx, hφ0 y hy]
      linarith [abs_nonneg (x - y)]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hxp : 0 < x + q := by linarith
      have hyp : 0 < y + q := by linarith
      have hdiff : φ q x - φ q y = (x - y) * (1 - 4 * q ^ 2 / ((x + q) * (y + q))) := by
        dsimp [φ]
        simp only [hxp.ne', hyp.ne', ↓reduceIte]
        field_simp [hxp.ne', hyp.ne']; ring
      rw [hdiff, abs_mul]
      have hfac_le : |1 - 4 * q ^ 2 / ((x + q) * (y + q))| ≤ 3 := by
        have hq2_le : q ^ 2 ≤ (x + q) * (y + q) := by nlinarith
        have hrat_nn : 0 ≤ 4 * q ^ 2 / ((x + q) * (y + q)) := by positivity
        have hrat_le : 4 * q ^ 2 / ((x + q) * (y + q)) ≤ 4 := by
          rw [div_le_iff₀ (mul_pos hxp hyp)]; linarith
        rw [abs_le]; constructor <;> linarith
      calc |x - y| * |1 - 4 * q ^ 2 / ((x + q) * (y + q))|
          ≤ |x - y| * 3 := mul_le_mul_of_nonneg_left hfac_le (abs_nonneg _)
        _ = 3 * |x - y| := mul_comm _ _
  · intro p h q a g hp hp_sum hh hh_sum hq hq_sum ha hg
    -- Weighted Cauchy-Schwarz on `I × Y`
    let u : I × Y → ℝ := fun k =>
      if h k.1 k.2 + q k.1 = 0 then 0
      else √(p k.2) * (h k.1 k.2 - q k.1) / √(h k.1 k.2 + q k.1)
    let v : I × Y → ℝ := fun k => √(p k.2) * √(h k.1 k.2 + q k.1) * a k.1 * g k.2
    have hprod : ∑ k : I × Y, u k * v k = ∑ i : I, ∑ y : Y, p y * a i * (h i y - q i) * g y := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp [u, v]
      split_ifs with hz
      · have hh0 : h i y = 0 := by linarith [hh i y, hq i]
        have hq0 : q i = 0 := by linarith [hh i y, hq i]
        simp [hh0, hq0]
      · have hpos : 0 < h i y + q i := lt_of_le_of_ne (add_nonneg (hh i y) (hq i)) (Ne.symm hz)
        have hs : √(h i y + q i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hs]
        rw [Real.sq_sqrt (hp y)]
        ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × Y)) u v
    rw [hprod] at hcs
    have hu2 : ∑ k : I × Y, (u k) ^ 2 = ∑ i : I, ∑ y : Y, p y * φ (q i) (h i y) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp [u, φ]
      split_ifs with hz
      · ring
      · have hpos : 0 < h i y + q i := lt_of_le_of_ne (add_nonneg (hh i y) (hq i)) (Ne.symm hz)
        rw [div_pow, mul_pow, Real.sq_sqrt (hp y), Real.sq_sqrt hpos.le]; ring
    have hv2 : ∑ k : I × Y, (v k) ^ 2 ≤ 2 := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : I, ∑ y : Y, (v (i, y)) ^ 2
          ≤ ∑ i : I, ∑ y : Y, p y * (h i y + q i) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
            dsimp [v]
            have hsq : (√(p y) * √(h i y + q i) * a i * g y) ^ 2 =
                p y * (h i y + q i) * ((a i) ^ 2 * (g y) ^ 2) := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hp y), Real.sq_sqrt (add_nonneg (hh i y) (hq i))]
              ring
            rw [hsq]
            have ha2 : (a i) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (a i), ha i]
            have hg2 : (g y) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (g y), hg y]
            have hprod_le : (a i) ^ 2 * (g y) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a i), sq_nonneg (g y)]
            exact mul_le_of_le_one_right (mul_nonneg (hp y) (add_nonneg (hh i y) (hq i))) hprod_le
        _ = (∑ y : Y, p y * ∑ i : I, h i y) + (∑ y : Y, p y) * (∑ i : I, q i) := by
            rw [Finset.sum_comm]
            have hpt : ∀ y : Y, ∑ i : I, p y * (h i y + q i) =
                p y * ∑ i : I, h i y + p y * ∑ i : I, q i := fun y => by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = 2 := by
            simp_rw [hh_sum, mul_one, hp_sum, hq_sum]; ring
    have hu2_nn : 0 ≤ ∑ i : I, ∑ y : Y, p y * φ (q i) (h i y) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by
        dsimp [φ]; split_ifs with hz
        · simp
        · exact mul_nonneg (hp y) (div_nonneg (sq_nonneg _) (add_nonneg (hh i y) (hq i)))
    rw [hu2] at hcs
    calc (∑ i : I, ∑ y : Y, p y * a i * (h i y - q i) * g y) ^ 2
        ≤ (∑ i : I, ∑ y : Y, p y * φ (q i) (h i y)) * ∑ k : I × Y, (v k) ^ 2 := hcs
      _ ≤ (∑ i : I, ∑ y : Y, p y * φ (q i) (h i y)) * 2 := mul_le_mul_of_nonneg_left hv2 hu2_nn
      _ = 2 * ∑ i : I, ∑ y : Y, p y * φ (q i) (h i y) := mul_comm _ _

end YMMassGap.SliceSwapAnalytic
