module

public import gromov.quantum.gtg.orbit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Spin-2 Bond-Projector Algebra & Conditional-Interior Odd-Slab `dGTG`

Provides:
1. **Exact Spin-2 Bond-Projector Decomposition (`§1`)**:
   Symbolic verification of the aligned AKLT-to-Heisenberg decomposition
   `S₁ · S₂ + 3 I = (3 P₃ + 7 P₄) - (3 P₀ + 2 P₁)` and positive-shift decomposition
   `S₁ · S₂ + 6 I = P₁ + 3 P₂ + 6 P₃ + 10 P₄` on the 5 total-spin channels `J ∈ {0, 1, 2, 3, 4}`.
2. **Euclidean Conditional Interior Integration Monotonicity & UV Suppression (`§2`)**:
   Proves that the conditionally interior-integrated odd-slab spectral weight
   `w(h, E) = E² e^{-2 h E} / (1 - e^{-2 h E})` is strictly positive, monotonically
   shrinking in slab half-width `h` (yielding PSD Gram shrinkage `G^{(h₂)} ⪯ G^{(h₁)}`),
   and exponentially UV-suppressed as `E → ∞` (`Tendsto (w h) atTop (nhds 0)`).
3. **Multi-Scale Odd-Slab `dGTG` Drop Bound & Recurrent Orbit Exponential Decay (`§3`)**:
   Proves `(∑_k c_k r_k)² ≤ (D(t_A - h) - D(t_A)) * (cᵀ G^{(h)} c)` for arbitrary finite
   multi-scale spin-observable dictionaries and connects directly to `Gromov.Quantum.GTG.recurrent`
   to certify exponential Euclidean correlation decay `D(n h) ≤ (1 + η)⁻ⁿ D(0)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Finset Real Filter Topology

namespace HaldaneSpin2.OddSlabDGTG

/-! ## 1. Exact Spin-2 Bond-Projector Algebra -/

section Spin2Algebra

/-- Exact eigenvalues of `S₁ · S₂ = (1/2) (J (J + 1) - 2 S (S + 1))` for `S = 2`,
indexed by total spin `J : Fin 5` (`J = 0, 1, 2, 3, 4`): `(-6, -5, -3, 0, +4)`. -/
def spin2BondEig (J : Fin 5) : ℝ :=
  ((J : ℕ) * ((J : ℕ) + 1) : ℝ) / 2 - 6

/-- **Exact Spin-2 AKLT-to-Heisenberg Aligned Channel Decomposition**:
For any 5-channel spectral probabilities / projector expectations `p : Fin 5 → ℝ` summing
to `1` (`∑ J, p J = 1`, e.g. `p J = ⟨ψ | P^{(J)} | ψ⟩`):
1. `∑ J, spin2BondEig J * p J + 3 = (3 * p 3 + 7 * p 4) - (3 * p 0 + 2 * p 1)`,
2. `∑ J, spin2BondEig J * p J + 6 = p 1 + 3 * p 2 + 6 * p 3 + 10 * p 4`,
3. If `∀ J, 0 ≤ p J`, then `6 * p 3 + 10 * p 4 ≤ ∑ J, spin2BondEig J * p J + 6`. -/
theorem spin2_aklt_projector_decomposition (p : Fin 5 → ℝ)
    (hsum : ∑ J : Fin 5, p J = 1) :
    (∑ J : Fin 5, spin2BondEig J * p J) + 3 =
      (3 * p 3 + 7 * p 4) - (3 * p 0 + 2 * p 1) ∧
    (∑ J : Fin 5, spin2BondEig J * p J) + 6 =
      p 1 + 3 * p 2 + 6 * p 3 + 10 * p 4 ∧
    ((∀ J : Fin 5, 0 ≤ p J) →
      6 * p 3 + 10 * p 4 ≤ (∑ J : Fin 5, spin2BondEig J * p J) + 6) := by
  have hs : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by
    simpa [Fin.sum_univ_five] using hsum
  have hb : ∑ J : Fin 5, spin2BondEig J * p J =
      (-6) * p 0 + (-5) * p 1 + (-3) * p 2 + 0 * p 3 + 4 * p 4 := by
    simp only [Fin.sum_univ_five, spin2BondEig]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]; linarith
  · rw [hb]; linarith
  · intro hnn
    rw [hb]
    have h1 := hnn 1
    have h2 := hnn 2
    linarith

end Spin2Algebra

/-! ## 2. Conditional Interior Integration Spectral Weight Monotonicity & UV Suppression -/

section ConditionalWeight

/-- Conditionally interior-integrated odd-slab Euclidean Gram weight
`w(h, E) = E² e^{-2 h E} / (1 - e^{-2 h E})` for slab half-width `h > 0` and mode energy `E > 0`. -/
def condWeight (h E : ℝ) : ℝ :=
  E ^ 2 * exp (-2 * h * E) / (1 - exp (-2 * h * E))

/-- **Positivity, Slab-Width Monotonicity (PSD Gram Shrinkage!), and Exponential UV Suppression
of `condWeight`**:
1. `0 < condWeight h E` for all `h > 0, E > 0`;
2. `0 < h₁ ≤ h₂ → condWeight h₂ E ≤ condWeight h₁ E` (wider conditional interior integration
   monotonically shrinks every mode weight, hence shrinks the multi-scale Gram matrix in PSD order!);
3. For every fixed `h > 0` and `E₀ > 0`, `condWeight h E ≤ (1 - e^{-2 h E₀})⁻¹ * (E² e^{-2 h E})`
   for all `E ≥ E₀`, and `Tendsto (condWeight h) atTop (nhds 0)` (exponential UV killing!). -/
theorem conditional_odd_slab_weight_properties :
    (∀ h E : ℝ, 0 < h → 0 < E → 0 < condWeight h E) ∧
    (∀ h₁ h₂ E : ℝ, 0 < h₁ → h₁ ≤ h₂ → 0 < E → condWeight h₂ E ≤ condWeight h₁ E) ∧
    (∀ h E₀ : ℝ, 0 < h → 0 < E₀ →
      (∀ E : ℝ, E₀ ≤ E →
        condWeight h E ≤ (1 - exp (-2 * h * E₀))⁻¹ * (E ^ 2 * exp (-2 * h * E))) ∧
      Tendsto (condWeight h) atTop (nhds 0)) := by
  have hden_pos : ∀ h E : ℝ, 0 < h → 0 < E → 0 < 1 - exp (-2 * h * E) := by
    intro h E hh hE
    have hlt : exp (-2 * h * E) < 1 := exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hpos : ∀ h E : ℝ, 0 < h → 0 < E → 0 < condWeight h E := by
    intro h E hh hE
    unfold condWeight
    exact div_pos (mul_pos (sq_pos_of_pos hE) (exp_pos _)) (hden_pos h E hh hE)
  have hmono : ∀ h₁ h₂ E : ℝ, 0 < h₁ → h₁ ≤ h₂ → 0 < E → condWeight h₂ E ≤ condWeight h₁ E := by
    intro h₁ h₂ E hh₁ h12 hE
    have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ h12
    unfold condWeight
    have hexp_le : exp (-2 * h₂ * E) ≤ exp (-2 * h₁ * E) := exp_le_exp.mpr (by nlinarith)
    have hd1 : 0 < 1 - exp (-2 * h₁ * E) := hden_pos h₁ E hh₁ hE
    have hd2 : 0 < 1 - exp (-2 * h₂ * E) := hden_pos h₂ E hh₂ hE
    rw [div_le_div_iff₀ hd2 hd1]
    have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
    have hcore : exp (-2 * h₂ * E) * (1 - exp (-2 * h₁ * E)) ≤
        exp (-2 * h₁ * E) * (1 - exp (-2 * h₂ * E)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hcore hE2]
  refine ⟨hpos, hmono, ?_⟩
  intro h E₀ hh hE₀
  have hd0 : 0 < 1 - exp (-2 * h * E₀) := hden_pos h E₀ hh hE₀
  have htail : ∀ E : ℝ, E₀ ≤ E →
      condWeight h E ≤ (1 - exp (-2 * h * E₀))⁻¹ * (E ^ 2 * exp (-2 * h * E)) := by
    intro E hE
    unfold condWeight
    have hexp_le : exp (-2 * h * E) ≤ exp (-2 * h * E₀) := exp_le_exp.mpr (by nlinarith)
    have hden_ge : 1 - exp (-2 * h * E₀) ≤ 1 - exp (-2 * h * E) := by linarith
    have hnum_nn : 0 ≤ E ^ 2 * exp (-2 * h * E) := by positivity
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hnum_nn hd0 hden_ge
  refine ⟨htail, ?_⟩
  have h2h : 0 < 2 * h := by linarith
  have hlim_pow : Tendsto (fun x : ℝ => x ^ 2 * exp (-x)) atTop (nhds 0) :=
    tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hlim_comp : Tendsto (fun E : ℝ => (2 * h * E) ^ 2 * exp (-(2 * h * E))) atTop (nhds 0) :=
    hlim_pow.comp (tendsto_id.const_mul_atTop h2h)
  have hlim_scaled :
      Tendsto (fun E : ℝ => (1 - exp (-2 * h * E₀))⁻¹ * ((2 * h) ^ 2)⁻¹ *
        ((2 * h * E) ^ 2 * exp (-(2 * h * E)))) atTop (nhds 0) := by
    have h0 := hlim_comp.const_mul ((1 - exp (-2 * h * E₀))⁻¹ * ((2 * h) ^ 2)⁻¹)
    simpa [mul_zero] using h0
  have hlim_ub :
      Tendsto (fun E : ℝ => (1 - exp (-2 * h * E₀))⁻¹ * (E ^ 2 * exp (-2 * h * E)))
        atTop (nhds 0) := by
    refine hlim_scaled.congr fun E => ?_
    have hne : (2 * h) ^ 2 ≠ 0 := pow_ne_zero 2 h2h.ne'
    have hexp_eq : -(2 * h * E) = -2 * h * E := by ring
    rw [hexp_eq]
    field_simp [hne]
  refine squeeze_zero' ?_ ?_ hlim_ub
  · filter_upwards [eventually_ge_atTop E₀] with E hE
    exact (hpos h E hh (lt_of_lt_of_le hE₀ hE)).le
  · filter_upwards [eventually_ge_atTop E₀] with E hE
    exact htail E hE

end ConditionalWeight

/-! ## 3. Multi-Scale Spin Odd-Slab `dGTG` Drop Bound & Recurrent Orbit Decay -/

section MultiScaleSpinDGTG

variable {M K : ℕ}

/-- Euclidean two-point correlation function `D(t) = ∑_n a_n² e^{-2 t E_n}`. -/
def euclCorr (E a : Fin M → ℝ) (t : ℝ) : ℝ :=
  ∑ n : Fin M, a n ^ 2 * exp (-2 * t * E n)

/-- Conditionally interior-integrated odd-slab response vector
`r_k = ∑_n a_n O_{k,n} E_n e^{-t_A E_n}` (independent of slab width `h`!). -/
def condResp (E a : Fin M → ℝ) (O : Fin K → Fin M → ℝ) (t_A : ℝ) (k : Fin K) : ℝ :=
  ∑ n : Fin M, a n * O k n * E n * exp (-t_A * E n)

/-- Conditionally interior-integrated multi-scale odd-slab Gram matrix
`G^{(h)}_{k l} = ∑_n O_{k,n} O_{l,n} w(h, E_n)`. -/
def condGram (E : Fin M → ℝ) (O : Fin K → Fin M → ℝ) (h : ℝ) (k l : Fin K) : ℝ :=
  ∑ n : Fin M, O k n * O l n * condWeight h (E n)

/-- **PSD Gram Shrinkage Under Wider Conditional Interior Integration (`spin_odd_slab_gram_shrink`)**:
For any multi-scale spin dictionary `O`, `0 < h₁ ≤ h₂` implies
`cᵀ G^{(h₂)} c ≤ cᵀ G^{(h₁)} c` for EVERY coefficient vector `c : Fin K → ℝ`! -/
theorem spin_odd_slab_gram_shrink (E : Fin M → ℝ) (O : Fin K → Fin M → ℝ)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hE : ∀ n, 0 < E n) (c : Fin K → ℝ) :
    (∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h₂ k l) ≤
      ∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h₁ k l := by
  have hquad : ∀ h : ℝ,
      (∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h k l) =
        ∑ n : Fin M, (∑ k : Fin K, c k * O k n) ^ 2 * condWeight h (E n) := by
    intro h
    unfold condGram
    have h1 : ∀ k l : Fin K,
        c k * c l * (∑ n : Fin M, O k n * O l n * condWeight h (E n)) =
          ∑ n : Fin M, (c k * O k n) * (c l * O l n) * condWeight h (E n) := fun k l => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ k : Fin K,
        (∑ l : Fin K, ∑ n : Fin M, (c k * O k n) * (c l * O l n) * condWeight h (E n)) =
          ∑ n : Fin M, ∑ l : Fin K, (c k * O k n) * (c l * O l n) * condWeight h (E n) :=
      fun _ => Finset.sum_comm
    -- Swap outer `(l, k)` and `n`
    calc ∑ l : Fin K, ∑ k : Fin K, ∑ n : Fin M, (c k * O k n) * (c l * O l n) * condWeight h (E n)
        = ∑ l : Fin K, ∑ n : Fin M, ∑ k : Fin K, (c k * O k n) * (c l * O l n) * condWeight h (E n) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n : Fin M, ∑ l : Fin K, ∑ k : Fin K, (c k * O k n) * (c l * O l n) * condWeight h (E n) :=
          Finset.sum_comm
      _ = ∑ n : Fin M, (∑ k : Fin K, c k * O k n) ^ 2 * condWeight h (E n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [hquad h₂, hquad h₁]
  refine Finset.sum_le_sum fun n _ => ?_
  exact mul_le_mul_of_nonneg_left
    (conditional_odd_slab_weight_properties.2.1 h₁ h₂ (E n) hh₁ h12 (hE n)) (sq_nonneg _)

/-- **Exact Multi-Scale Odd-Slab `dGTG` Drop Bound (`spin_odd_slab_dgtg_drop_bound`)**:
For ANY finite positive spectrum `E n > 0`, future observable `a`, multi-scale odd-slab
dictionary `O`, slab half-width `h > 0`, time `t_A`, and coefficient vector `c : Fin K → ℝ`:
`(∑_k c_k r_k)² ≤ (D(t_A - h) - D(t_A)) * (cᵀ G^{(h)} c)`! -/
theorem spin_odd_slab_dgtg_drop_bound (E a : Fin M → ℝ) (O : Fin K → Fin M → ℝ)
    {h t_A : ℝ} (hh : 0 < h) (hE : ∀ n, 0 < E n) (c : Fin K → ℝ) :
    (∑ k : Fin K, c k * condResp E a O t_A k) ^ 2 ≤
      (euclCorr E a (t_A - h) - euclCorr E a t_A) *
        (∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h k l) := by
  -- Express LHS as `(∑_n f_n * g_n)²` where `f_n² = a_n² e^{-2(t_A - h) E_n} (1 - e^{-2 h E_n})`
  -- and `g_n² = (∑_k c_k O_{k,n})² condWeight h (E n)`.
  let s : Fin M → ℝ := fun n => 1 - exp (-2 * h * E n)
  have hs_pos : ∀ n, 0 < s n := fun n => by
    dsimp only [s]
    have : exp (-2 * h * E n) < 1 := exp_lt_one_iff.mpr (by nlinarith [hE n])
    linarith
  let f : Fin M → ℝ := fun n => a n * exp (-(t_A - h) * E n) * sqrt (s n)
  let g : Fin M → ℝ := fun n =>
    (∑ k : Fin K, c k * O k n) * E n * exp (-h * E n) / sqrt (s n)
  have hinner : (∑ k : Fin K, c k * condResp E a O t_A k) = ∑ n : Fin M, f n * g n := by
    unfold condResp
    have h1 : ∀ k : Fin K,
        c k * (∑ n : Fin M, a n * O k n * E n * exp (-t_A * E n)) =
          ∑ n : Fin M, c k * O k n * (a n * E n * exp (-t_A * E n)) := fun k => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul]
    dsimp only [f, g]
    have hsq_ne : sqrt (s n) ≠ 0 := (sqrt_pos.mpr (hs_pos n)).ne'
    have hexp_mul : exp (-(t_A - h) * E n) * exp (-h * E n) = exp (-t_A * E n) := by
      rw [← exp_add]; congr 1; ring
    rw [← hexp_mul, ← mul_div_assoc, eq_div_iff hsq_ne]
    ring
  have hf_sq : (∑ n : Fin M, f n ^ 2) = euclCorr E a (t_A - h) - euclCorr E a t_A := by
    unfold euclCorr
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f, s]
    rw [mul_pow, mul_pow, sq_sqrt (hs_pos n).le]
    have h1 : (exp (-(t_A - h) * E n)) ^ 2 = exp (-2 * (t_A - h) * E n) := by
      rw [sq, ← exp_add]; congr 1; ring
    have h2 : exp (-2 * (t_A - h) * E n) * exp (-2 * h * E n) = exp (-2 * t_A * E n) := by
      rw [← exp_add]; congr 1; ring
    rw [h1]
    linear_combination -a n ^ 2 * h2
  have hg_sq : (∑ n : Fin M, g n ^ 2) =
      ∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h k l := by
    have hquad :
        (∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h k l) =
          ∑ n : Fin M, (∑ k : Fin K, c k * O k n) ^ 2 * condWeight h (E n) := by
      unfold condGram
      have h1 : ∀ k l : Fin K,
          c k * c l * (∑ n : Fin M, O k n * O l n * condWeight h (E n)) =
            ∑ n : Fin M, (c k * O k n) * (c l * O l n) * condWeight h (E n) := fun k l => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [h1]
      calc ∑ k : Fin K, ∑ l : Fin K, ∑ n : Fin M, (c k * O k n) * (c l * O l n) * condWeight h (E n)
          = ∑ k : Fin K, ∑ n : Fin M, ∑ l : Fin K, (c k * O k n) * (c l * O l n) * condWeight h (E n) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ n : Fin M, ∑ k : Fin K, ∑ l : Fin K, (c k * O k n) * (c l * O l n) * condWeight h (E n) :=
            Finset.sum_comm
        _ = ∑ n : Fin M, (∑ k : Fin K, c k * O k n) ^ 2 * condWeight h (E n) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sq, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    rw [hquad]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [g, s]
    unfold condWeight
    rw [div_pow, mul_pow, mul_pow, sq_sqrt (hs_pos n).le]
    have h1 : (exp (-h * E n)) ^ 2 = exp (-2 * h * E n) := by
      rw [sq, ← exp_add]; congr 1; ring
    rw [h1]
    ring
  rw [hinner, ← hf_sq, ← hg_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

/-- **Recurrent Multi-Scale Odd-Slab `dGTG` Exponential Orbit Decay (`spin_odd_slab_orbit_gap_bound`)**:
If at step size `h > 0`, the conditionally interior-integrated odd-slab `dGTG` innovation
captures a uniform positive fraction `η > 0` on an arbitrary recurrent sequence of times `n`,
then via exact log-convexity of `n ↦ D(n h)` and `Gromov.Quantum.GTG.recurrent`:
`∀ n, D(n h) ≤ (1 / (1 + η)) ^ n * D(0)`! -/
theorem spin_odd_slab_orbit_gap_bound (E a : Fin M → ℝ) {h η : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hE : ∀ n, 0 < E n)
    (hhits : ∀ m : ℕ, ∃ n ≥ m, ∃ (K : ℕ) (O : Fin K → Fin M → ℝ) (c : Fin K → ℝ),
      0 < (∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h k l) ∧
      η * euclCorr E a (((n + 1 : ℕ) : ℝ) * h) *
        (∑ k : Fin K, ∑ l : Fin K, c k * c l * condGram E O h k l) ≤
        (∑ k : Fin K, c k * condResp E a O (((n + 1 : ℕ) : ℝ) * h) k) ^ 2) :
    ∀ n : ℕ, euclCorr E a ((n : ℝ) * h) ≤ (1 / (1 + η)) ^ n * euclCorr E a 0 := by
  let D : ℕ → ℝ := fun n => euclCorr E a ((n : ℝ) * h)
  have hpos : ∀ n, 0 ≤ D n := fun n =>
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hconv : ∀ n, D (n + 1) ^ 2 ≤ D n * D (n + 2) := by
    intro n
    dsimp only [D, euclCorr]
    let f : Fin M → ℝ := fun k => a k * exp (-((n : ℝ) * h) * E k)
    let g : Fin M → ℝ := fun k => a k * exp (-(((n + 2 : ℕ) : ℝ) * h) * E k)
    have hmid : (∑ k : Fin M, a k ^ 2 * exp (-2 * (((n + 1 : ℕ) : ℝ) * h) * E k)) =
        ∑ k : Fin M, f k * g k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f, g]
      have h1 : exp (-((n : ℝ) * h) * E k) * exp (-(((n + 2 : ℕ) : ℝ) * h) * E k) =
          exp (-2 * (((n + 1 : ℕ) : ℝ) * h) * E k) := by
        rw [← exp_add]; congr 1; push_cast; ring
      linear_combination -a k ^ 2 * h1
    have hf2 : (∑ k : Fin M, f k ^ 2) = ∑ k : Fin M, a k ^ 2 * exp (-2 * ((n : ℝ) * h) * E k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f]
      have hexp2 : exp (-((n : ℝ) * h) * E k) ^ 2 = exp (-2 * ((n : ℝ) * h) * E k) := by
        rw [sq, ← exp_add]; congr 1; ring
      rw [mul_pow, hexp2]
    have hg2 : (∑ k : Fin M, g k ^ 2) =
        ∑ k : Fin M, a k ^ 2 * exp (-2 * (((n + 2 : ℕ) : ℝ) * h) * E k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [g]
      have hexp2 : exp (-(((n + 2 : ℕ) : ℝ) * h) * E k) ^ 2 =
          exp (-2 * (((n + 2 : ℕ) : ℝ) * h) * E k) := by
        rw [sq, ← exp_add]; congr 1; ring
      rw [mul_pow, hexp2]
    rw [hmid, ← hf2, ← hg2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hstep : ∀ m : ℕ, ∃ n ≥ m, D (n + 1) ≤ (1 / (1 + η)) * D n := by
    intro m
    obtain ⟨n, hn, K, O, c, hGpos, hcap⟩ := hhits m
    refine ⟨n, hn, ?_⟩
    have hdrop := spin_odd_slab_dgtg_drop_bound E a O (t_A := ((n + 1 : ℕ) : ℝ) * h) hh hE c
    have hsub_t : ((n + 1 : ℕ) : ℝ) * h - h = (n : ℝ) * h := by push_cast; ring
    rw [hsub_t] at hdrop
    have hmul : η * D (n + 1) ≤ D n - D (n + 1) := by
      have h1 : η * D (n + 1) * (∑ k, ∑ l, c k * c l * condGram E O h k l) ≤
          (D n - D (n + 1)) * (∑ k, ∑ l, c k * c l * condGram E O h k l) :=
        hcap.trans hdrop
      exact le_of_mul_le_mul_right h1 hGpos
    have h1p : 0 < 1 + η := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀ h1p]
    linarith
  have hrec := Gromov.Quantum.GTG.recurrent (D := D) (q := 1 / (1 + η)) (by positivity)
    hpos hconv hstep
  intro n
  simpa [D] using hrec n

end MultiScaleSpinDGTG

end HaldaneSpin2.OddSlabDGTG
