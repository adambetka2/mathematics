module

public import plurality_stablest.simplex_kernel
public import plurality_stablest.bessel_potential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Exact Fourier–Bessel & Mirror Layer-Cake Bridge (`q = 3`)

Closes the analytic bridge between the piecewise-quadratic indicator kernel `psiInd` in
`simplex_kernel.lean`, the literal circular Von Mises overlap `psiVM`, and the Fourier–Bessel
operators `D3_vm`, `A_vm` in `bessel_potential.lean`:

1. **Literal Circular Von Mises Overlap `psiVM z a b`**:
   $$\psi^{\mathrm{vm}}(z, a, b) = \int_{-a/2}^{a/2} \int_{-b/2}^{b/2} e^{z \cos(2\pi(x - y))}\, dy\, dx.$$
2. **Jacobi–Anger Identity (`exp_mul_cos_eq_tsum_besselI`)**:
   Proved directly from the complex Cauchy product `exp((z/2) w) * exp((z/2) w⁻¹)` (`w = e^{2πiu}`),
   yielding for ALL `z, a, b : ℝ`:
   $$\psi^{\mathrm{vm}}(z, a, b) = a b \, I_0(z) + 2 \sum_{n=1}^\infty I_n(z)
     \frac{\sin(\pi n a)\sin(\pi n b)}{\pi^2 n^2}.$$
3. **Exact Linear-Combination Identification**:
   - `D3_vm_eq_psiVM`: `D3_vm z = (9/2) * psiVM z (1/3) (1/3) - 2 * psiVM z (1/2) (1/2)`,
   - `A_vm_eq_psiVM`: `A_vm z = 8 * psiVM z (1/2) (1/2) - 9 * psiVM z (1/3) (1/3)`.
4. **Exact Indicator Convolution & Layer-Cake Identity**:
   - `psiInd_eq_conv`: `psiInd s a b = ∫_{-a/2}^{a/2} ∫_{-b/2}^{b/2} 1_{cos(π s) ≤ cos(2π(x-y))} dy dx`,
   - `psiVM_eq_layerCake`: `psiVM z a b = e^{-z} a b + ∫_0^1 layerCakeDensity z s * psiInd s a b ds`,
   - `psiVM_neg_eq_layerCake`: `psiVM (-z) a b = e^{-z} a b + ∫_0^1 layerCakeDensity z s * (a b - psiInd (1-s) a b) ds`.
5. **End-to-End Positive Von Mises Simplex Majorant (`pos_von_mises_simplex_majorant`)**:
   Lifts `mirror_layer_cake_integral_nonneg` directly to `phiVM z u v - phiVM z m0Simplex m0Simplex`
   with exact coefficients `A_vm z - 2 * D3_vm z`, `D3_vm z`, and `deltaAlg z`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Nat
open Real Set Filter Topology MeasureTheory

namespace PluralityStablest

/-! ## 1. Literal Circular Von Mises Overlap `psiVM` and 3-Part `phiVM` -/

/-- Literal circular Von Mises overlap of two centered arcs of lengths `a, b` on `ℝ / ℤ`:
`ψ_z(a, b) = ∫_{-a/2}^{a/2} ∫_{-b/2}^{b/2} exp(z cos(2π(x - y))) dy dx`. -/
def psiVM (z a b : ℝ) : ℝ :=
  ∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))

/-- Three-part circular Von Mises overlap `Φ_z(u, v) = ∑_{i=1}^3 ψ_z(u_i, v_i)`. -/
def phiVM (z : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  psiVM z (u 0) (v 0) + psiVM z (u 1) (v 1) + psiVM z (u 2) (v 2)

/-- The balanced center `m₀ = (1/3, 1/3, 1/3) ∈ Δ₃`. -/
def m0Simplex : Fin 3 → ℝ := fun _ => 1 / 3

lemma isSimplex3_m0 : IsSimplex3 m0Simplex :=
  ⟨fun _ => by unfold m0Simplex; norm_num, by unfold m0Simplex; norm_num⟩

lemma phiVM_m0 (z : ℝ) : phiVM z m0Simplex m0Simplex = 3 * psiVM z (1 / 3) (1 / 3) := by
  unfold phiVM m0Simplex; ring

/-- Exact mirror-layer-cake skew amplitude `δ_alg(z)` matching `mirror_layer_cake_integral_nonneg`. -/
def deltaAlg (z : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * deltaStar_A s)
  + (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ),
      (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * deltaStar_A s)

/-! ## 2. Jacobi–Anger Series via Complex Cauchy Product of `Complex.exp` -/

private lemma complex_exp_mul_exp_inv (z u : ℝ) :
    ((Real.exp (z * Real.cos (2 * Real.pi * u)) : ℝ) : ℂ) =
      Complex.exp (((z / 2 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)) *
      Complex.exp (((z / 2 : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I)) := by
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

private lemma summable_exp_term_complex (z : ℝ) (w : ℂ) :
    Summable (fun k : ℕ => ‖(((z / 2 : ℝ) : ℂ) * w) ^ k / (k.factorial : ℂ)‖) := by
  have h := Real.summable_pow_div_factorial ‖((z / 2 : ℝ) : ℂ) * w‖
  refine h.congr fun k => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

private lemma prod_tsum_index_split (f : ℕ × ℕ → ℂ) (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) =
      (∑' k : ℕ, f (k, k))
      + (∑' n : ℕ, ∑' k : ℕ, f (k + (n + 1), k))
      + (∑' n : ℕ, ∑' k : ℕ, f (k, k + (n + 1))) := by
  let e : (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))) ≃ ℕ × ℕ :=
    { toFun := fun x => match x with
        | Sum.inl k => (k, k)
        | Sum.inr (Sum.inl (n, k)) => (k + (n + 1), k)
        | Sum.inr (Sum.inr (n, k)) => (k, k + (n + 1))
      invFun := fun p =>
        if h1 : p.1 = p.2 then Sum.inl p.1
        else if h2 : p.2 < p.1 then Sum.inr (Sum.inl (p.1 - p.2 - 1, p.2))
        else Sum.inr (Sum.inr (p.2 - p.1 - 1, p.1))
      left_inv := by
        rintro (k | ⟨n, k⟩ | ⟨n, k⟩)
        · simp
        · have h2 : k < k + (n + 1) := by omega
          simp [h2]
        · have h2 : ¬ (k + (n + 1) < k) := by omega
          simp [h2]
      right_inv := by
        rintro ⟨j, k⟩
        by_cases h1 : j = k
        · simp [h1]
        · by_cases h2 : k < j
          · simp [h1, h2]; omega
          · simp [h1, h2]; omega }
  have hfe : Summable (f ∘ e) := hf.comp_injective e.injective
  rw [← e.tsum_eq f]
  have h1 : Summable (fun k : ℕ => f (e (Sum.inl k))) := hfe.comp_injective Sum.inl_injective
  have h23 : Summable (fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) => f (e (Sum.inr x))) :=
    hfe.comp_injective Sum.inr_injective
  have h2 : Summable (fun p : ℕ × ℕ => f (e (Sum.inr (Sum.inl p)))) :=
    h23.comp_injective Sum.inl_injective
  have h3 : Summable (fun p : ℕ × ℕ => f (e (Sum.inr (Sum.inr p)))) :=
    h23.comp_injective Sum.inr_injective
  change (∑' x, (f ∘ e) x) = _
  rw [Summable.tsum_sum h1 h23]
  change (∑' k, f (e (Sum.inl k))) + (∑' x, ((f ∘ e) ∘ Sum.inr) x) = _
  rw [Summable.tsum_sum h2 h3]
  have h2' : (∑' i : ℕ × ℕ, ((f ∘ e) ∘ Sum.inr) (Sum.inl i)) = ∑' n : ℕ, ∑' k : ℕ, f (k + (n + 1), k) := h2.tsum_prod
  have h3' : (∑' i : ℕ × ℕ, ((f ∘ e) ∘ Sum.inr) (Sum.inr i)) = ∑' n : ℕ, ∑' k : ℕ, f (k, k + (n + 1)) := h3.tsum_prod
  rw [h2', h3', add_assoc]
  rfl

private lemma complex_exp_pow_nat (u : ℝ) (m : ℕ) :
    (Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)) ^ m =
      Complex.exp (((m : ℝ) * (2 * Real.pi * u) : ℝ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

private lemma complex_exp_neg_pow_nat (u : ℝ) (m : ℕ) :
    (Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I)) ^ m =
      Complex.exp (-((m : ℝ) * (2 * Real.pi * u) : ℝ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

lemma besselI_abs_le_exp (n : ℕ) (z : ℝ) :
    |besselI n z| ≤ (|z| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|z| / 2) ^ 2) := by
  have hterm : ∀ k : ℕ, |besselTerm n k z| ≤ (|z| / 2) ^ n / (n.factorial : ℝ) * (((|z| / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    unfold besselTerm
    rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * ((n + k).factorial : ℝ))]
    rw [pow_add, pow_mul]
    have hfac : (n.factorial : ℝ) * (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((n + k).factorial : ℝ) := by
      have h1 : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
      have hk : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
      nlinarith
    calc (|z| / 2) ^ n * ((|z| / 2) ^ 2) ^ k / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))
        ≤ (|z| / 2) ^ n * ((|z| / 2) ^ 2) ^ k / ((n.factorial : ℝ) * (k.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (|z| / 2) ^ n / (n.factorial : ℝ) * (((|z| / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by ring
  have hg_sum : Summable (fun k : ℕ => (|z| / 2) ^ n / (n.factorial : ℝ) * (((|z| / 2) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hnorm := norm_tsum_le_tsum_norm (besselI_summable n z).norm
  rw [Real.norm_eq_abs] at hnorm
  calc |besselI n z| ≤ ∑' k : ℕ, |besselTerm n k z| := by simpa only [besselI, Real.norm_eq_abs] using hnorm
    _ ≤ ∑' k : ℕ, (|z| / 2) ^ n / (n.factorial : ℝ) * (((|z| / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
        (besselI_summable n z).norm.tsum_le_tsum hterm hg_sum
    _ = (|z| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|z| / 2) ^ 2) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma summable_abs_besselI_succ (z : ℝ) : Summable (fun n : ℕ => |besselI (n + 1) z|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => besselI_abs_le_exp (n + 1) z) ?_
  exact ((Real.summable_pow_div_factorial (|z| / 2)).comp_injective Nat.succ_injective).mul_right _

/-- **Exact Jacobi–Anger Series** for ALL `z, u : ℝ`:
`exp(z cos(2π u)) = I₀(z) + 2 ∑_{n=1}^∞ I_n(z) cos(2π n u)`. -/
theorem exp_mul_cos_eq_tsum_besselI (z u : ℝ) :
    Real.exp (z * Real.cos (2 * Real.pi * u)) =
      besselI 0 z + 2 * ∑' n : ℕ, besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) := by
  set w : ℂ := Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)
  set w' : ℂ := Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I)
  have hww' : w * w' = 1 := by
    rw [← Complex.exp_add]
    have : ((2 * Real.pi * u : ℝ) * Complex.I) + (-(2 * Real.pi * u : ℝ) * Complex.I) = 0 := by ring
    rw [this, Complex.exp_zero]
  let a : ℕ → ℂ := fun j => (((z / 2 : ℝ) : ℂ) * w) ^ j / (j.factorial : ℂ)
  let b : ℕ → ℂ := fun k => (((z / 2 : ℝ) : ℂ) * w') ^ k / (k.factorial : ℂ)
  have ha_norm : Summable (fun j => ‖a j‖) := summable_exp_term_complex z w
  have hb_norm : Summable (fun k => ‖b k‖) := summable_exp_term_complex z w'
  have hab_prod : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    (Summable.mul_of_nonneg ha_norm hb_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded_eventually
      (Filter.Eventually.of_forall fun p => by rw [norm_mul])
  have hmul : Complex.exp (((z / 2 : ℝ) : ℂ) * w) * Complex.exp (((z / 2 : ℝ) : ℂ) * w') =
      ∑' p : ℕ × ℕ, a p.1 * b p.2 := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact tsum_mul_tsum_of_summable_norm ha_norm hb_norm
  have hsplit := prod_tsum_index_split (fun p : ℕ × ℕ => a p.1 * b p.2) hab_prod
  have hdiag : ∀ k : ℕ, a k * b k = ((besselTerm 0 k z : ℝ) : ℂ) := by
    intro k
    simp only [a, b, besselTerm, zero_add]
    rw [mul_pow, mul_pow]
    have hwpow : w ^ k * w' ^ k = 1 := by rw [← mul_pow, hww', one_pow]
    push_cast
    have hpow2 : ((z : ℂ) / 2) ^ k * ((z : ℂ) / 2) ^ k = ((z : ℂ) / 2) ^ (2 * k) := by
      rw [← pow_add, two_mul]
    calc ((z : ℂ) / 2) ^ k * w ^ k / (k.factorial : ℂ) * (((z : ℂ) / 2) ^ k * w' ^ k / (k.factorial : ℂ))
        = (((z : ℂ) / 2) ^ k * ((z : ℂ) / 2) ^ k) * (w ^ k * w' ^ k) / ((k.factorial : ℂ) * (k.factorial : ℂ)) := by ring
      _ = ((z : ℂ) / 2) ^ (2 * k) * 1 / ((k.factorial : ℂ) * (k.factorial : ℂ)) := by rw [hpow2, hwpow]
      _ = ((z : ℂ) / 2) ^ (2 * k) / ((k.factorial : ℂ) * (k.factorial : ℂ)) := by ring
  have hpos : ∀ n k : ℕ, a (k + (n + 1)) * b k = ((besselTerm (n + 1) k z : ℝ) : ℂ) * w ^ (n + 1) := by
    intro n k
    simp only [a, b, besselTerm]
    rw [mul_pow, mul_pow, pow_add w k (n + 1)]
    have hwpow : w ^ k * w' ^ k = 1 := by rw [← mul_pow, hww', one_pow]
    have hcomm : k + (n + 1) = n + 1 + k := by omega
    push_cast
    have hpow2 : ((z : ℂ) / 2) ^ (k + (n + 1)) * ((z : ℂ) / 2) ^ k = ((z : ℂ) / 2) ^ (n + 1 + 2 * k) := by
      rw [← pow_add]; congr 1; omega
    calc ((z : ℂ) / 2) ^ (k + (n + 1)) * (w ^ k * w ^ (n + 1)) / ((k + (n + 1)).factorial : ℂ) *
          (((z : ℂ) / 2) ^ k * w' ^ k / (k.factorial : ℂ))
        = (((z : ℂ) / 2) ^ (k + (n + 1)) * ((z : ℂ) / 2) ^ k) * (w ^ k * w' ^ k) * w ^ (n + 1) /
          ((k.factorial : ℂ) * ((n + 1 + k).factorial : ℂ)) := by rw [hcomm]; ring
      _ = ((z : ℂ) / 2) ^ (n + 1 + 2 * k) * 1 * w ^ (n + 1) /
          ((k.factorial : ℂ) * ((n + 1 + k).factorial : ℂ)) := by rw [hpow2, hwpow]
      _ = ((z : ℂ) / 2) ^ (n + 1 + 2 * k) / ((k.factorial : ℂ) * ((n + 1 + k).factorial : ℂ)) * w ^ (n + 1) := by ring
  have hneg : ∀ n k : ℕ, a k * b (k + (n + 1)) = ((besselTerm (n + 1) k z : ℝ) : ℂ) * w' ^ (n + 1) := by
    intro n k
    simp only [a, b, besselTerm]
    rw [mul_pow, mul_pow, pow_add w' k (n + 1)]
    have hwpow : w ^ k * w' ^ k = 1 := by rw [← mul_pow, hww', one_pow]
    have hcomm : k + (n + 1) = n + 1 + k := by omega
    push_cast
    have hpow2 : ((z : ℂ) / 2) ^ k * ((z : ℂ) / 2) ^ (k + (n + 1)) = ((z : ℂ) / 2) ^ (n + 1 + 2 * k) := by
      rw [← pow_add]; congr 1; omega
    calc ((z : ℂ) / 2) ^ k * w ^ k / (k.factorial : ℂ) *
          (((z : ℂ) / 2) ^ (k + (n + 1)) * (w' ^ k * w' ^ (n + 1)) / ((k + (n + 1)).factorial : ℂ))
        = (((z : ℂ) / 2) ^ k * ((z : ℂ) / 2) ^ (k + (n + 1))) * (w ^ k * w' ^ k) * w' ^ (n + 1) /
          ((k.factorial : ℂ) * ((n + 1 + k).factorial : ℂ)) := by rw [hcomm]; ring
      _ = ((z : ℂ) / 2) ^ (n + 1 + 2 * k) * 1 * w' ^ (n + 1) /
          ((k.factorial : ℂ) * ((n + 1 + k).factorial : ℂ)) := by rw [hpow2, hwpow]
      _ = ((z : ℂ) / 2) ^ (n + 1 + 2 * k) / ((k.factorial : ℂ) * ((n + 1 + k).factorial : ℂ)) * w' ^ (n + 1) := by ring
  have htsum_diag : (∑' k : ℕ, a k * b k) = ((besselI 0 z : ℝ) : ℂ) := by
    simp_rw [hdiag]; rw [← Complex.ofReal_tsum]; rfl
  have htsum_pos_n : ∀ n : ℕ, (∑' k : ℕ, a (k + (n + 1)) * b k) = ((besselI (n + 1) z : ℝ) : ℂ) * w ^ (n + 1) := by
    intro n; simp_rw [hpos n]; rw [tsum_mul_right, ← Complex.ofReal_tsum]; rfl
  have htsum_neg_n : ∀ n : ℕ, (∑' k : ℕ, a k * b (k + (n + 1))) = ((besselI (n + 1) z : ℝ) : ℂ) * w' ^ (n + 1) := by
    intro n; simp_rw [hneg n]; rw [tsum_mul_right, ← Complex.ofReal_tsum]; rfl
  have hI_sum := summable_abs_besselI_succ z
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hw'_norm : ‖w'‖ = 1 := by
    have : -(2 * Real.pi * u : ℝ) * Complex.I = ((-(2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show w' = Complex.exp ((-(2 * Real.pi * u) : ℝ) * Complex.I) by simp only [w', this]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsum_pos : Summable (fun n : ℕ => ((besselI (n + 1) z : ℝ) : ℂ) * w ^ (n + 1)) := by
    refine Summable.of_norm_bounded hI_sum fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hw_norm, one_pow, mul_one]
  have hsum_neg : Summable (fun n : ℕ => ((besselI (n + 1) z : ℝ) : ℂ) * w' ^ (n + 1)) := by
    refine Summable.of_norm_bounded hI_sum fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hw'_norm, one_pow, mul_one]
  have hC : ((Real.exp (z * Real.cos (2 * Real.pi * u)) : ℝ) : ℂ) =
      ((besselI 0 z : ℝ) : ℂ) +
      ∑' n : ℕ, ((besselI (n + 1) z : ℝ) : ℂ) * (w ^ (n + 1) + w' ^ (n + 1)) := by
    rw [complex_exp_mul_exp_inv z u, hmul, hsplit, htsum_diag]
    simp_rw [htsum_pos_n, htsum_neg_n]
    rw [add_assoc, ← hsum_pos.tsum_add hsum_neg]
    congr 1; refine tsum_congr fun n => by ring
  have hw_add : ∀ n : ℕ, w ^ (n + 1) + w' ^ (n + 1) =
      ((2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) := by
    intro n
    rw [complex_exp_pow_nat u (n + 1), complex_exp_neg_pow_nat u (n + 1)]
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast
    have h1 : (((n : ℂ) + 1) * (2 * (Real.pi : ℂ) * (u : ℂ))) * Complex.I =
        (2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (u : ℂ)) * Complex.I := by ring
    have h2 : -(((n : ℂ) + 1) * (2 * (Real.pi : ℂ) * (u : ℂ))) * Complex.I =
        -((2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (u : ℂ)) * Complex.I) := by ring
    rw [h1, h2]; ring
  have hC' : ((Real.exp (z * Real.cos (2 * Real.pi * u)) : ℝ) : ℂ) =
      ((besselI 0 z + 2 * ∑' n : ℕ, besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) := by
    rw [hC]
    simp_rw [hw_add]
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1; refine tsum_congr fun n => by push_cast; ring
  exact Complex.ofReal_injective hC'

/-! ## 3. Exact Fourier–Bessel Formula for `psiVM` and Exact Identification of `D3_vm`, `A_vm` -/

private lemma integral_cos_symm (c a : ℝ) (hc : c ≠ 0) :
    ∫ x in (-a / 2)..(a / 2), Real.cos (c * x) = 2 * Real.sin (c * a / 2) / c := by
  have hderiv : ∀ x ∈ Set.uIcc (-a / 2) (a / 2),
      HasDerivAt (fun t => Real.sin (c * t) / c) (Real.cos (c * x)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id x).const_mul c)
    simpa [hc] using h1.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h1 : c * (-a / 2) = -(c * a / 2) := by ring
  have h2 : c * (a / 2) = c * a / 2 := by ring
  rw [h1, h2, Real.sin_neg]
  ring

private lemma integral_sin_symm (c a : ℝ) :
    ∫ x in (-a / 2)..(a / 2), Real.sin (c * x) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a / 2) (b := a / 2) (fun x => Real.sin (c * x))
  have h1 : -(-a / 2) = a / 2 := by ring
  have h2 : -(a / 2) = -a / 2 := by ring
  rw [h1, h2] at h
  have h3 : (∫ x in (-a / 2)..(a / 2), Real.sin (c * -x)) =
      -(∫ x in (-a / 2)..(a / 2), Real.sin (c * x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [mul_neg, Real.sin_neg]
  linarith

private lemma double_integral_cos_sub (n : ℕ) (a b : ℝ) :
    ∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2),
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y))
      = Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * a) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * b)
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  set c : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
  have hc : c ≠ 0 := by positivity
  have hinner : ∀ x : ℝ, ∫ y in (-b / 2)..(b / 2), Real.cos (c * (x - y)) =
      Real.cos (c * x) * (2 * Real.sin (c * b / 2) / c) := by
    intro x
    have hexp : ∀ y : ℝ, Real.cos (c * (x - y)) =
        Real.cos (c * x) * Real.cos (c * y) + Real.sin (c * x) * Real.sin (c * y) := by
      intro y
      rw [show c * (x - y) = c * x - c * y by ring, Real.cos_sub]
    simp_rw [hexp]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_symm c b hc, integral_sin_symm c b, mul_zero, add_zero]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_cos_symm c a hc]
  have hca : c * a / 2 = Real.pi * ((n + 1 : ℕ) : ℝ) * a := by simp only [c]; ring
  have hcb : c * b / 2 = Real.pi * ((n + 1 : ℕ) : ℝ) * b := by simp only [c]; ring
  rw [hca, hcb]
  simp only [c]
  field_simp [Real.pi_ne_zero]

/-- **Exact Fourier–Bessel Series for `psiVM z a b`** (for ALL `z, a, b : ℝ`):
`ψ_z(a, b) = a b I₀(z) + 2 ∑_{n=1}^∞ I_n(z) sin(π n a) sin(π n b) / (π n)²`. -/
theorem psiVM_eq_fourier_bessel (z a b : ℝ) :
    psiVM z a b = a * b * besselI 0 z +
      2 * ∑' n : ℕ, besselI (n + 1) z *
        (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * a) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * b)
          / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  unfold psiVM
  have hsumI := summable_abs_besselI_succ z
  have hinner : ∀ x : ℝ,
      ∫ y in (-b / 2)..(b / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y))) =
        b * besselI 0 z + 2 * ∑' n : ℕ,
          ∫ y in (-b / 2)..(b / 2), besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y)) := by
    intro x
    simp_rw [exp_mul_cos_eq_tsum_besselI z]
    have hcont_tsum : Continuous (fun y : ℝ =>
        ∑' n : ℕ, besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y))) :=
      continuous_tsum (fun n => by fun_prop) hsumI fun n y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hcont_tsum.intervalIntegrable _ _).const_mul 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    congr 1
    · rw [smul_eq_mul]; ring
    · congr 1
      have hhas : ∀ y, HasSum (fun n : ℕ => besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y)))
          (∑' n : ℕ, besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y))) := fun y =>
        (Summable.of_norm_bounded hsumI fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).hasSum
      exact (intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => |besselI (n + 1) z|)
        (fun n => (by fun_prop : Continuous fun y : ℝ => besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y))).aestronglyMeasurable)
        (fun n => Filter.Eventually.of_forall fun y _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (Filter.Eventually.of_forall fun _ _ => hsumI)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun y _ => hhas y)).tsum_eq.symm
  simp_rw [hinner]
  have hbound_outer : ∀ n : ℕ, ∀ x : ℝ,
      ‖∫ y in (-b / 2)..(b / 2), besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y))‖ ≤
        |besselI (n + 1) z| * |b| := by
    intro n x
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -b / 2) (b := b / 2)
      (f := fun y : ℝ => besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y)))
      (C := |besselI (n + 1) z|) fun y _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsub : |b / 2 - -b / 2| = |b| := by congr 1; ring
    rwa [hsub] at h1
  have hcont_outer : ∀ n : ℕ, Continuous (fun x : ℝ =>
      ∫ y in (-b / 2)..(b / 2), besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y))) := by
    intro n
    have heq : (fun x : ℝ => ∫ y in (-b / 2)..(b / 2), besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y)))
        = (fun x : ℝ => besselI (n + 1) z * (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x) *
            (2 * Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * b / 2) / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))))) := by
      funext x
      rw [intervalIntegral.integral_const_mul]
      congr 1
      set c : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
      have hc : c ≠ 0 := by positivity
      have hexp : ∀ y : ℝ, Real.cos (c * (x - y)) =
          Real.cos (c * x) * Real.cos (c * y) + Real.sin (c * x) * Real.sin (c * y) := fun y => by
        rw [show c * (x - y) = c * x - c * y by ring, Real.cos_sub]
      simp_rw [hexp]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_symm c b hc, integral_sin_symm c b, mul_zero, add_zero]
    rw [heq]; fun_prop
  have hcont_sum_outer : Continuous (fun x : ℝ => ∑' n : ℕ,
      ∫ y in (-b / 2)..(b / 2), besselI (n + 1) z * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - y))) :=
    continuous_tsum hcont_outer (hsumI.mul_right |b|) hbound_outer
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hcont_sum_outer.intervalIntegrable _ _).const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  congr 1
  · rw [smul_eq_mul]; ring
  · congr 1
    have hswap := (intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := -a / 2) (b := a / 2) (μ := volume)
      (fun n _ => |besselI (n + 1) z| * |b|)
      (fun n => (hcont_outer n).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun x _ => hbound_outer n x)
      (Filter.Eventually.of_forall fun _ _ => hsumI.mul_right |b|)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun x _ =>
        (Summable.of_norm_bounded (hsumI.mul_right |b|) (fun n => hbound_outer n x)).hasSum)).tsum_eq.symm
    rw [hswap]
    refine tsum_congr fun n => ?_
    simp_rw [intervalIntegral.integral_const_mul]
    rw [double_integral_cos_sub n a b]

private lemma sin_sq_pi_half (n : ℕ) :
    Real.sin (Real.pi * (n : ℝ) * (1 / 2)) ^ 2 = if ¬ (2 ∣ n) then 1 else 0 := by
  have harg : Real.pi * (n : ℝ) * (1 / 2) = (n : ℝ) * (Real.pi / 2) := by ring
  rw [harg]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : 2 ∣ k + k := ⟨k, by omega⟩
    simp only [h2, not_true_eq_false, ite_false]
    have : ((k + k : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]; norm_num
  · have h2 : ¬ (2 ∣ 2 * k + 1) := by omega
    simp only [h2, not_false_eq_true, ite_true]
    have : ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (k : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    have : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith

private lemma sin_sq_pi_third (n : ℕ) :
    Real.sin (Real.pi * (n : ℝ) * (1 / 3)) ^ 2 = if ¬ (3 ∣ n) then 3 / 4 else 0 := by
  have harg : Real.pi * (n : ℝ) * (1 / 3) = (n : ℝ) * (Real.pi / 3) := by ring
  rw [harg]
  have hmod := Nat.div_add_mod n 3
  set q := n / 3
  set r := n % 3
  have hr : r < 3 := Nat.mod_lt n (by norm_num)
  have hcast : (n : ℝ) * (Real.pi / 3) = (r : ℝ) * (Real.pi / 3) + (q : ℝ) * Real.pi := by
    have : (n : ℝ) = 3 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hmod.symm
    rw [this]; ring
  rw [hcast, Real.sin_add_nat_mul_pi]
  have hsq1 : ((-1 : ℝ) ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  interval_cases hrm : r
  · have h3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero hrm
    simp [h3]
  · have h3 : ¬ (3 ∣ n) := by omega
    simp only [h3, not_false_eq_true, ite_true, Nat.cast_one, one_mul, Real.sin_pi_div_three]
    rw [mul_pow, hsq1, one_mul, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · have h3 : ¬ (3 ∣ n) := by omega
    simp only [h3, not_false_eq_true, ite_true, Nat.cast_ofNat]
    have : (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three, mul_pow, hsq1, one_mul, div_pow,
        Real.sq_sqrt (by norm_num)]
    norm_num

private lemma summable_bessel_sin_sq (z a : ℝ) :
    Summable (fun n : ℕ => besselI (n + 1) z *
      (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * a) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * a)
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))) := by
  refine Summable.of_norm_bounded (summable_abs_besselI_succ z) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have h1 : |Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * a) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * a)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (Real.pi * ((n + 1 : ℕ) : ℝ) * a),
               abs_nonneg (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * a))]
  have h2 : (1 : ℝ) ≤ Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    nlinarith
  exact (div_le_one (by positivity)).mpr (le_trans h1 h2)

/-- **Exact Identification of `D3_vm`**:
`D3_vm z = (9/2) * psiVM z (1/3) (1/3) - 2 * psiVM z (1/2) (1/2)` for ALL `z : ℝ`. -/
theorem D3_vm_eq_psiVM (z : ℝ) :
    D3_vm z = (9 / 2 : ℝ) * psiVM z (1 / 3) (1 / 3) - 2 * psiVM z (1 / 2) (1 / 2) := by
  rw [psiVM_eq_fourier_bessel, psiVM_eq_fourier_bessel]
  unfold D3_vm
  have hsum13 := summable_bessel_sin_sq z (1 / 3)
  have hsum12 := summable_bessel_sin_sq z (1 / 2)
  have hlin : (9 / 2 : ℝ) * (1 / 3 * (1 / 3) * besselI 0 z + 2 * ∑' n : ℕ, besselI (n + 1) z *
      (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3))
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)))
    - 2 * (1 / 2 * (1 / 2) * besselI 0 z + 2 * ∑' n : ℕ, besselI (n + 1) z *
      (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2))
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)))
    = (∑' n : ℕ, (9 : ℝ) * (besselI (n + 1) z *
      (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3))
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))))
    - (∑' n : ℕ, (4 : ℝ) * (besselI (n + 1) z *
      (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2))
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)))) := by
    rw [tsum_mul_left, tsum_mul_left]; ring
  rw [hlin, ← (hsum13.mul_left 9).tsum_sub (hsum12.mul_left 4)]
  refine tsum_congr fun n => ?_
  have h13 : Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) =
      if ¬ (3 ∣ n + 1) then 3 / 4 else 0 := by rw [← sq]; exact sin_sq_pi_third (n + 1)
  have h12 : Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) =
      if ¬ (2 ∣ n + 1) then 1 else 0 := by rw [← sq]; exact sin_sq_pi_half (n + 1)
  rw [h13, h12]
  unfold dCoeff
  split_ifs <;> ring

/-- **Exact Identification of `A_vm`**:
`A_vm z = 8 * psiVM z (1/2) (1/2) - 9 * psiVM z (1/3) (1/3)` for ALL `z : ℝ`. -/
theorem A_vm_eq_psiVM (z : ℝ) :
    A_vm z = 8 * psiVM z (1 / 2) (1 / 2) - 9 * psiVM z (1 / 3) (1 / 3) := by
  rw [psiVM_eq_fourier_bessel, psiVM_eq_fourier_bessel]
  unfold A_vm
  have hsum13 := summable_bessel_sin_sq z (1 / 3)
  have hsum12 := summable_bessel_sin_sq z (1 / 2)
  have hlin : 8 * (1 / 2 * (1 / 2) * besselI 0 z + 2 * ∑' n : ℕ, besselI (n + 1) z *
      (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2))
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)))
    - 9 * (1 / 3 * (1 / 3) * besselI 0 z + 2 * ∑' n : ℕ, besselI (n + 1) z *
      (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3))
        / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)))
    = besselI 0 z +
      ((∑' n : ℕ, (16 : ℝ) * (besselI (n + 1) z *
        (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2))
          / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))))
      - (∑' n : ℕ, (18 : ℝ) * (besselI (n + 1) z *
        (Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3))
          / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))))) := by
    rw [tsum_mul_left, tsum_mul_left]; ring
  rw [hlin, ← (hsum12.mul_left 16).tsum_sub (hsum13.mul_left 18)]
  congr 1
  refine tsum_congr fun n => ?_
  have h13 : Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 3)) =
      if ¬ (3 ∣ n + 1) then 3 / 4 else 0 := by rw [← sq]; exact sin_sq_pi_third (n + 1)
  have h12 : Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) =
      if ¬ (2 ∣ n + 1) then 1 else 0 := by rw [← sq]; exact sin_sq_pi_half (n + 1)
  rw [h13, h12]
  unfold aCoeff
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  simp only [hne, ite_false]
  split_ifs <;> ring

/-! ## 4. Exact Indicator Convolution & Layer-Cake Identity for `psiVM` -/

private lemma intervalIntegrable_indicator_of_le {a b : ℝ} (hab : a ≤ b) {s : Set ℝ}
    (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (s.indicator f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((hf.intervalIntegrable a b).1).indicator hs

private lemma integral_max_add_zero (c a b : ℝ) :
    ∫ x in a..b, max (x + c) 0 = (max (b + c) 0 ^ 2 - max (a + c) 0 ^ 2) / 2 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t => max (t + c) 0 ^ 2 / 2) (max (x + c) 0) x := by
    intro x
    by_cases hx : 0 < x + c
    · have h1 : HasDerivAt (fun t => (t + c) ^ 2 / 2) (x + c) x := by
        have hlin : HasDerivAt (fun t => t + c) 1 x := (hasDerivAt_id x).add_const c
        have hsq : HasDerivAt (fun t => (t + c) * (t + c)) (1 * (x + c) + (x + c) * 1) x := hlin.mul hlin
        have hsq' : HasDerivAt (fun t => (t + c) ^ 2) (2 * (x + c)) x := by
          refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)).congr_deriv (by ring)
        exact (hsq'.div_const (2 : ℝ)).congr_deriv (by ring)
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by rw [max_eq_left (le_of_lt hx)])
      have hopen : IsOpen {t : ℝ | 0 < t + c} := isOpen_lt continuous_const (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hx] with t ht
      rw [max_eq_left (le_of_lt ht)]
    · by_cases hx' : x + c < 0
      · have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
        refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by rw [max_eq_right (le_of_lt hx')])
        have hopen : IsOpen {t : ℝ | t + c < 0} := isOpen_lt (continuous_id.add continuous_const) continuous_const
        filter_upwards [hopen.mem_nhds hx'] with t ht
        rw [max_eq_right (le_of_lt ht)]; norm_num
      · have hx0 : x + c = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hx')
        rw [hx0, max_self, hasDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < 2 * ε by linarith)] with h hh
        have hxc : x + h + c = h := by linarith
        have hh' : |h| ≤ 2 * ε := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh
        simp only [hxc, hx0, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, sub_zero, smul_zero, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : |max h 0| ≤ |h| := by
          rcases le_total h 0 with hle | hge
          · rw [max_eq_right hle, abs_zero]; exact abs_nonneg _
          · rw [max_eq_left hge]
        have hsq : |max h 0 ^ 2| ≤ |h| * |h| := by
          rw [abs_pow, sq]; exact mul_le_mul hm hm (abs_nonneg _) (abs_nonneg _)
        nlinarith [abs_nonneg h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  ring

private lemma indicator_interval_length {p q r s : ℝ} (hrs : r ≤ s) :
    ∫ y in r..s, (Set.Icc p q).indicator (fun _ => (1 : ℝ)) y =
      max (min q s - max p r) 0 := by
  rw [intervalIntegral.integral_of_le hrs, ← integral_Icc_eq_integral_Ioc]
  have hcongr : ∫ y in Set.Icc r s, (Set.Icc p q).indicator (fun _ => (1 : ℝ)) y =
      ∫ y in Set.Icc r s, (Set.Icc (max p r) (min q s)).indicator (fun _ => (1 : ℝ)) y := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    by_cases h1 : y ∈ Set.Icc p q
    · have h2 : y ∈ Set.Icc (max p r) (min q s) := ⟨max_le h1.1 hy.1, le_min h1.2 hy.2⟩
      simp [h1, h2]
    · have h2 : y ∉ Set.Icc (max p r) (min q s) := fun h => h1 ⟨le_trans (le_max_left _ _) h.1, le_trans h.2 (min_le_left _ _)⟩
      simp [h1, h2]
  rw [hcongr, setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Icc r s ∩ Set.Icc (max p r) (min q s) = Set.Icc (max p r) (min q s) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_right_iff_imp]
    intro hy; exact ⟨le_trans (le_max_right _ _) hy.1, le_trans hy.2 (min_le_right _ _)⟩
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]

private lemma trapezoid_eq_four_max {s b x : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) :
    max (min (x + s / 2) (b / 2) - max (x - s / 2) (-b / 2)) 0 =
      max (x + (b + s) / 2) 0 - max (x + |b - s| / 2) 0
      - max (x - |b - s| / 2) 0 + max (x - (b + s) / 2) 0 := by
  have hd : |b - s| ≤ b + s := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdn : 0 ≤ |b - s| := abs_nonneg _
  have hbs_le : b - s ≤ |b - s| := le_abs_self _
  have hsb_le : s - b ≤ |b - s| := by linarith [neg_le_abs (b - s)]
  by_cases h1 : x ≤ -(b + s) / 2
  · have hm1 : max (x + (b + s) / 2) 0 = 0 := max_eq_right (by linarith)
    have hm2 : max (x + |b - s| / 2) 0 = 0 := max_eq_right (by linarith)
    have hm3 : max (x - |b - s| / 2) 0 = 0 := max_eq_right (by linarith)
    have hm4 : max (x - (b + s) / 2) 0 = 0 := max_eq_right (by linarith)
    rw [hm1, hm2, hm3, hm4]
    have hL : min (x + s / 2) (b / 2) - max (x - s / 2) (-b / 2) ≤ 0 := by
      have := min_le_left (x + s / 2) (b / 2)
      have := le_max_right (x - s / 2) (-b / 2)
      linarith
    rw [max_eq_right hL]; ring
  · push Not at h1
    by_cases h2 : x ≤ -|b - s| / 2
    · have hm1 : max (x + (b + s) / 2) 0 = x + (b + s) / 2 := max_eq_left (by linarith)
      have hm2 : max (x + |b - s| / 2) 0 = 0 := max_eq_right (by linarith)
      have hm3 : max (x - |b - s| / 2) 0 = 0 := max_eq_right (by linarith)
      have hm4 : max (x - (b + s) / 2) 0 = 0 := max_eq_right (by linarith)
      have hmin1 : min (x + s / 2) (b / 2) = x + s / 2 := min_eq_left (by linarith)
      have hmax1 : max (x - s / 2) (-b / 2) = -b / 2 := max_eq_right (by linarith)
      rw [hm1, hm2, hm3, hm4, hmin1, hmax1, max_eq_left (by linarith)]; ring
    · push Not at h2
      by_cases h3 : x ≤ |b - s| / 2
      · have hm1 : max (x + (b + s) / 2) 0 = x + (b + s) / 2 := max_eq_left (by linarith)
        have hm2 : max (x + |b - s| / 2) 0 = x + |b - s| / 2 := max_eq_left (by linarith)
        have hm3 : max (x - |b - s| / 2) 0 = 0 := max_eq_right (by linarith)
        have hm4 : max (x - (b + s) / 2) 0 = 0 := max_eq_right (by linarith)
        rw [hm1, hm2, hm3, hm4]
        rcases le_total b s with hbs | hsb
        · rw [abs_of_nonpos (by linarith)] at h2 h3 ⊢
          have hmin1 : min (x + s / 2) (b / 2) = b / 2 := min_eq_right (by linarith)
          have hmax1 : max (x - s / 2) (-b / 2) = -b / 2 := max_eq_right (by linarith)
          rw [hmin1, hmax1, max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg (by linarith)] at h2 h3 ⊢
          have hmin1 : min (x + s / 2) (b / 2) = x + s / 2 := min_eq_left (by linarith)
          have hmax1 : max (x - s / 2) (-b / 2) = x - s / 2 := max_eq_left (by linarith)
          rw [hmin1, hmax1, max_eq_left (by linarith)]; ring
      · push Not at h3
        by_cases h4 : x ≤ (b + s) / 2
        · have hm1 : max (x + (b + s) / 2) 0 = x + (b + s) / 2 := max_eq_left (by linarith)
          have hm2 : max (x + |b - s| / 2) 0 = x + |b - s| / 2 := max_eq_left (by linarith)
          have hm3 : max (x - |b - s| / 2) 0 = x - |b - s| / 2 := max_eq_left (by linarith)
          have hm4 : max (x - (b + s) / 2) 0 = 0 := max_eq_right (by linarith)
          have hmin1 : min (x + s / 2) (b / 2) = b / 2 := min_eq_right (by linarith)
          have hmax1 : max (x - s / 2) (-b / 2) = x - s / 2 := max_eq_left (by linarith)
          rw [hm1, hm2, hm3, hm4, hmin1, hmax1, max_eq_left (by linarith)]; ring
        · push Not at h4
          have hm1 : max (x + (b + s) / 2) 0 = x + (b + s) / 2 := max_eq_left (by linarith)
          have hm2 : max (x + |b - s| / 2) 0 = x + |b - s| / 2 := max_eq_left (by linarith)
          have hm3 : max (x - |b - s| / 2) 0 = x - |b - s| / 2 := max_eq_left (by linarith)
          have hm4 : max (x - (b + s) / 2) 0 = x - (b + s) / 2 := max_eq_left (by linarith)
          rw [hm1, hm2, hm3, hm4]
          have hL : min (x + s / 2) (b / 2) - max (x - s / 2) (-b / 2) ≤ 0 := by
            have := min_le_right (x + s / 2) (b / 2)
            have := le_max_left (x - s / 2) (-b / 2)
            linarith
          rw [max_eq_right hL]; ring

private lemma cos_ge_cos_iff_dist {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : |u| ≤ 1) :
    Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * u) ↔ |u| ≤ s / 2 ∨ 1 - s / 2 ≤ |u| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_abs : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * |u|) := by
    rcases le_total u 0 with h | h
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
    · rw [abs_of_nonneg h]
  rw [hcos_abs]
  set t := |u|
  have ht0 : 0 ≤ t := abs_nonneg u
  have ht1 : t ≤ 1 := hu
  rcases le_total t (1 / 2) with ht | ht
  · have hiff : Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * t) ↔ 2 * Real.pi * t ≤ Real.pi * s :=
      Real.strictAntiOn_cos.le_iff_ge ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    rw [hiff]
    constructor
    · intro h; left; nlinarith
    · rintro (h | h)
      · nlinarith
      · have hs1' : s = 1 := by linarith
        have ht' : t = 1 / 2 := by linarith
        rw [hs1', ht']; nlinarith
  · have hcos_sym : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (1 - t)) := by
      have : 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t := by ring
      rw [this, Real.cos_two_pi_sub]
    rw [hcos_sym]
    have hiff : Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (1 - t)) ↔ 2 * Real.pi * (1 - t) ≤ Real.pi * s :=
      Real.strictAntiOn_cos.le_iff_ge ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    rw [hiff]
    constructor
    · intro h; right; nlinarith
    · rintro (h | h)
      · have hs1' : s = 1 := by linarith
        have ht' : t = 1 / 2 := by linarith
        rw [hs1', ht']; nlinarith
      · nlinarith

private lemma main_trapezoid_alg {s a b : ℝ} (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    (max (a / 2 + (b + s) / 2) 0 ^ 2 - max (-a / 2 + (b + s) / 2) 0 ^ 2) / 2
    - (max (a / 2 + |b - s| / 2) 0 ^ 2 - max (-a / 2 + |b - s| / 2) 0 ^ 2) / 2
    - (max (a / 2 - |b - s| / 2) 0 ^ 2 - max (-a / 2 - |b - s| / 2) 0 ^ 2) / 2
    + (max (a / 2 - (b + s) / 2) 0 ^ 2 - max (-a / 2 - (b + s) / 2) 0 ^ 2) / 2
    = a * b - (1 / 4) * max (a + b - s) 0 ^ 2 + (1 / 4) * max (|a - b| - s) 0 ^ 2 := by
  have h1 : max (a / 2 + (b + s) / 2) 0 = (a + b + s) / 2 := by
    rw [max_eq_left (by linarith)]; ring
  have h2 : max (a / 2 + |b - s| / 2) 0 = (a + |b - s|) / 2 := by
    rw [max_eq_left (by linarith [abs_nonneg (b - s)])]; ring
  have h3 : max (-a / 2 - |b - s| / 2) 0 = 0 := max_eq_right (by linarith [abs_nonneg (b - s)])
  have h4 : max (-a / 2 - (b + s) / 2) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, h3, h4]
  -- 4 clean regions matching `R1`, `R2`, `R3`, `R5`!
  by_cases hR1 : a + b ≤ s
  · have hbs : b ≤ s := by linarith
    have hab : |a - b| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos (by linarith : b - s ≤ 0)]
    rw [max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · push Not at hR1
    by_cases hR2 : s ≤ a - b
    · have hab : 0 ≤ a - b := by linarith
      rw [abs_of_nonneg hab]
      rcases le_total b s with hbs | hsb
      · rw [abs_of_nonpos (by linarith : b - s ≤ 0)]
        rw [max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ b - s)]
        rw [max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
    · push Not at hR2
      by_cases hR3 : s ≤ b - a
      · have hab : a - b ≤ 0 := by linarith
        have hsb : 0 ≤ b - s := by linarith
        rw [abs_of_nonpos hab, abs_of_nonneg hsb]
        rw [max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · push Not at hR3
        have hab_le : |a - b| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_left (by linarith : 0 ≤ a + b - s), max_eq_right (by linarith : |a - b| - s ≤ 0)]
        rcases le_total b s with hbs | hsb
        · rw [abs_of_nonpos (by linarith : b - s ≤ 0)]
          rw [max_eq_left (by linarith), max_eq_right (by linarith),
              max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        · rw [abs_of_nonneg (by linarith : 0 ≤ b - s)]
          rw [max_eq_left (by linarith), max_eq_right (by linarith),
              max_eq_left (by linarith), max_eq_right (by linarith)]
          ring

private lemma main_trapezoid_integral {s a b : ℝ} (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ∫ x in (-a / 2)..(a / 2),
      max (min (x + s / 2) (b / 2) - max (x - s / 2) (-b / 2)) 0
      = a * b - (1 / 4) * max (a + b - s) 0 ^ 2 + (1 / 4) * max (|a - b| - s) 0 ^ 2 := by
  simp_rw [trapezoid_eq_four_max hs0 hb0]
  have hj1 : IntervalIntegrable (fun x : ℝ => max (x + (b + s) / 2) 0) volume (-a / 2) (a / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hj2 : IntervalIntegrable (fun x : ℝ => max (x + |b - s| / 2) 0) volume (-a / 2) (a / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hj3 : IntervalIntegrable (fun x : ℝ => max (x - |b - s| / 2) 0) volume (-a / 2) (a / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hj4 : IntervalIntegrable (fun x : ℝ => max (x - (b + s) / 2) 0) volume (-a / 2) (a / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hj1.sub hj2).sub hj3) hj4,
      intervalIntegral.integral_sub (hj1.sub hj2) hj3,
      intervalIntegral.integral_sub hj1 hj2]
  have hi1 := integral_max_add_zero ((b + s) / 2) (-a / 2) (a / 2)
  have hi2 := integral_max_add_zero (|b - s| / 2) (-a / 2) (a / 2)
  have hi3 := integral_max_add_zero (-(|b - s| / 2)) (-a / 2) (a / 2)
  have hi4 := integral_max_add_zero (-((b + s) / 2)) (-a / 2) (a / 2)
  have hr3 : (fun x : ℝ => max (x - |b - s| / 2) 0) = (fun x : ℝ => max (x + -(|b - s| / 2)) 0) := by
    funext x; ring_nf
  have hr4 : (fun x : ℝ => max (x - (b + s) / 2) 0) = (fun x : ℝ => max (x + -((b + s) / 2)) 0) := by
    funext x; ring_nf
  rw [hr3, hr4, hi1, hi2, hi3, hi4]
  have halg := main_trapezoid_alg hs0 ha0 hb0
  convert halg using 2

/-- **Exact Circular Convolution Formula for `psiInd`**:
For ALL `s, a, b ∈ [0, 1]`, `psiInd s a b` equals the literal circular indicator convolution
`∫_{-a/2}^{a/2} ∫_{-b/2}^{b/2} 1_{cos(π s) ≤ cos(2π(x - y))} dy dx`. -/
theorem psiInd_eq_conv {s a b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    psiInd s a b =
      ∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2),
        if Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0 := by
  have ha_le : -a / 2 ≤ a / 2 := by linarith
  have hb_le : -b / 2 ≤ b / 2 := by linarith
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
  · have hcos : ∀ x y : ℝ, Real.cos (Real.pi * 1) ≤ Real.cos (2 * Real.pi * (x - y)) := fun x y => by
      rw [mul_one, Real.cos_pi]; exact Real.neg_one_le_cos _
    have hrhs : (∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2),
        if Real.cos (Real.pi * 1) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) = a * b := by
      have h1 : ∀ x : ℝ, (∫ y in (-b / 2)..(b / 2),
          if Real.cos (Real.pi * 1) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) = b := fun x => by
        have hcongr : (∫ y in (-b / 2)..(b / 2),
            if Real.cos (Real.pi * 1) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) =
            ∫ _ in (-b / 2)..(b / 2), (1 : ℝ) :=
          intervalIntegral.integral_congr fun y _ => by rw [ite_eq_left_iff]; intro hn; exact absurd (hcos x y) hn
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
      simp_rw [h1, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hrhs]
    unfold psiInd
    have h1 : max (a + b - 1) 0 = max (a + b - 2 + 1) 0 := by congr 1; ring
    have h2 : max (|a - b| - 1) 0 = 0 := max_eq_right (by
      have : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith)
    rw [h1, h2]; ring
  · have hinner : ∀ x ∈ Set.Icc (-a / 2) (a / 2),
        (∫ y in (-b / 2)..(b / 2),
          if Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) =
        max (min (x + s / 2) (b / 2) - max (x - s / 2) (-b / 2)) 0
        + max (x + b / 2 - 1 + s / 2) 0
        + max (-x + b / 2 - 1 + s / 2) 0 := by
      intro x hx
      have hx1 : -a / 2 ≤ x := hx.1
      have hx2 : x ≤ a / 2 := hx.2
      have hdecomp : ∀ y ∈ Set.Icc (-b / 2) (b / 2),
          (if Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) =
          (Set.Icc (x - s / 2) (x + s / 2)).indicator (fun _ => (1 : ℝ)) y
          + (Set.Icc (x - 1) (x - 1 + s / 2)).indicator (fun _ => (1 : ℝ)) y
          + (Set.Icc (x + 1 - s / 2) (x + 1)).indicator (fun _ => (1 : ℝ)) y := by
        intro y hy
        have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
        simp_rw [cos_ge_cos_iff_dist hs0 hs1 hxy]
        by_cases h0 : |x - y| ≤ s / 2
        · have hm0 : y ∈ Set.Icc (x - s / 2) (x + s / 2) := by
            have := abs_le.mp h0; exact ⟨by linarith, by linarith⟩
          have hm1 : y ∉ Set.Icc (x - 1) (x - 1 + s / 2) := fun h => by linarith [h.2, hm0.1]
          have hm2 : y ∉ Set.Icc (x + 1 - s / 2) (x + 1) := fun h => by linarith [h.1, hm0.2]
          simp [h0, hm0, hm1, hm2]
        · by_cases h1 : 1 - s / 2 ≤ x - y
          · have hm0 : y ∉ Set.Icc (x - s / 2) (x + s / 2) := fun h => by linarith [h.1]
            have hm1 : y ∈ Set.Icc (x - 1) (x - 1 + s / 2) := ⟨by linarith [(abs_le.mp hxy).2], by linarith⟩
            have hm2 : y ∉ Set.Icc (x + 1 - s / 2) (x + 1) := fun h => by linarith [h.1]
            have hge : 1 - s / 2 ≤ |x - y| := le_trans h1 (le_abs_self _)
            simp [h0, hge, hm0, hm1, hm2]
          · by_cases h2 : 1 - s / 2 ≤ y - x
            · have hm0 : y ∉ Set.Icc (x - s / 2) (x + s / 2) := fun h => by linarith [h.2]
              have hm1 : y ∉ Set.Icc (x - 1) (x - 1 + s / 2) := fun h => by linarith [h.2]
              have hm2 : y ∈ Set.Icc (x + 1 - s / 2) (x + 1) := ⟨by linarith, by linarith [(abs_le.mp hxy).1]⟩
              have hge : 1 - s / 2 ≤ |x - y| := by
                rw [abs_sub_comm]; exact le_trans h2 (le_abs_self _)
              simp [h0, hge, hm0, hm1, hm2]
            · have hge : ¬ (1 - s / 2 ≤ |x - y|) := by
                intro h; rcases le_abs.mp h with ha | ha <;> linarith
              have hm0 : y ∉ Set.Icc (x - s / 2) (x + s / 2) := fun h => h0 (abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩)
              have hm1 : y ∉ Set.Icc (x - 1) (x - 1 + s / 2) := fun h => h1 (by linarith [h.2])
              have hm2 : y ∉ Set.Icc (x + 1 - s / 2) (x + 1) := fun h => h2 (by linarith [h.1])
              simp [h0, hge, hm0, hm1, hm2]
      have hcongr : (∫ y in (-b / 2)..(b / 2),
            if Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) =
          ∫ y in (-b / 2)..(b / 2),
            ((Set.Icc (x - s / 2) (x + s / 2)).indicator (fun _ => (1 : ℝ)) y
            + (Set.Icc (x - 1) (x - 1 + s / 2)).indicator (fun _ => (1 : ℝ)) y
            + (Set.Icc (x + 1 - s / 2) (x + 1)).indicator (fun _ => (1 : ℝ)) y) := by
        refine intervalIntegral.integral_congr fun y hy => hdecomp y ?_
        rwa [Set.uIcc_of_le hb_le] at hy
      rw [hcongr]
      have hi0 := intervalIntegrable_indicator_of_le hb_le (s := Set.Icc (x - s / 2) (x + s / 2)) (f := fun _ => (1 : ℝ)) measurableSet_Icc continuous_const
      have hi1 := intervalIntegrable_indicator_of_le hb_le (s := Set.Icc (x - 1) (x - 1 + s / 2)) (f := fun _ => (1 : ℝ)) measurableSet_Icc continuous_const
      have hi2 := intervalIntegrable_indicator_of_le hb_le (s := Set.Icc (x + 1 - s / 2) (x + 1)) (f := fun _ => (1 : ℝ)) measurableSet_Icc continuous_const
      rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
          intervalIntegral.integral_add hi0 hi1,
          indicator_interval_length hb_le,
          indicator_interval_length hb_le,
          indicator_interval_length hb_le]
      have hw1 : min (x - 1 + s / 2) (b / 2) = x - 1 + s / 2 := min_eq_left (by linarith)
      have hw2 : max (x - 1) (-b / 2) = -b / 2 := max_eq_right (by linarith)
      have hw3 : min (x + 1) (b / 2) = b / 2 := min_eq_right (by linarith)
      have hw4 : max (x + 1 - s / 2) (-b / 2) = x + 1 - s / 2 := max_eq_left (by linarith)
      rw [hw1, hw2, hw3, hw4]
      congr 1; congr 1
      · congr 1; ring
      · congr 1; ring
    have hcongr_x : (∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2),
          if Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) =
        ∫ x in (-a / 2)..(a / 2),
          (max (min (x + s / 2) (b / 2) - max (x - s / 2) (-b / 2)) 0
          + max (x + (b / 2 - 1 + s / 2)) 0
          + max (-x + (b / 2 - 1 + s / 2)) 0) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le ha_le] at hx
      rw [hinner x hx]
      have ha1' : x + b / 2 - 1 + s / 2 = x + (b / 2 - 1 + s / 2) := by ring
      have ha2' : -x + b / 2 - 1 + s / 2 = -x + (b / 2 - 1 + s / 2) := by ring
      rw [ha1', ha2']
    rw [hcongr_x]
    have hi0 : IntervalIntegrable (fun x : ℝ => max (min (x + s / 2) (b / 2) - max (x - s / 2) (-b / 2)) 0) volume (-a / 2) (a / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun x : ℝ => max (x + (b / 2 - 1 + s / 2)) 0) volume (-a / 2) (a / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => max (-x + (b / 2 - 1 + s / 2)) 0) volume (-a / 2) (a / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
        intervalIntegral.integral_add hi0 hi1]
    rw [main_trapezoid_integral hs0 ha0 hb0]
    have hwrap1 := integral_max_add_zero (b / 2 - 1 + s / 2) (-a / 2) (a / 2)
    have hwrap2 : ∫ x in (-a / 2)..(a / 2), max (-x + (b / 2 - 1 + s / 2)) 0 =
        ∫ x in (-a / 2)..(a / 2), max (x + (b / 2 - 1 + s / 2)) 0 := by
      have h := intervalIntegral.integral_comp_neg (a := -a / 2) (b := a / 2) (fun x => max (x + (b / 2 - 1 + s / 2)) 0)
      have h1 : -(-a / 2) = a / 2 := by ring
      have h2 : -(a / 2) = -a / 2 := by ring
      rw [h1, h2] at h
      exact h
    rw [hwrap2, hwrap1]
    have hneg_zero : max (-a / 2 + (b / 2 - 1 + s / 2)) 0 = 0 := max_eq_right (by linarith)
    have hpos_eq : max (a / 2 + (b / 2 - 1 + s / 2)) 0 = (1 / 2) * max (a + b - 2 + s) 0 := by
      conv_rhs => rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]
      congr 1; ring
    rw [hneg_zero, hpos_eq]
    unfold psiInd; ring

/-- **Pointwise Layer-Cake Identity for `exp(z cos α)`** (`z ≥ 0`):
`exp(z cos α) = e^{-z} + ∫_0^1 layerCakeDensity z s * 1_{cos(π s) ≤ cos α} ds`. -/
theorem exp_cos_eq_layerCake {z : ℝ} (_hz : 0 ≤ z) (α : ℝ) :
    Real.exp (z * Real.cos α) =
      Real.exp (-z) + ∫ s in (0 : ℝ)..(1 : ℝ),
        layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0) := by
  set s0 : ℝ := Real.arccos (Real.cos α) / Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0_nn : 0 ≤ s0 := div_nonneg (Real.arccos_nonneg _) (le_of_lt hpi)
  have hs0_le1 : s0 ≤ 1 := (div_le_one hpi).mpr (Real.arccos_le_pi _)
  have hcos_s0 : Real.cos (Real.pi * s0) = Real.cos α := by
    simp only [s0]; rw [mul_div_cancel₀ _ (ne_of_gt hpi), Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
  have hiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Real.cos (Real.pi * s) ≤ Real.cos α) ↔ s0 ≤ s := by
    intro s hs
    rw [← hcos_s0]
    have h := Real.strictAntiOn_cos.le_iff_ge
      (⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ : Real.pi * s ∈ Set.Icc 0 Real.pi)
      (⟨by nlinarith [hs0_nn], by nlinarith [hs0_le1]⟩ : Real.pi * s0 ∈ Set.Icc 0 Real.pi)
    rw [h]
    constructor <;> intro h' <;> nlinarith
  have hg_cont : Continuous (layerCakeDensity z) := by unfold layerCakeDensity; fun_prop
  have hmeas : MeasurableSet {s : ℝ | Real.cos (Real.pi * s) ≤ Real.cos α} :=
    measurableSet_le (by fun_prop) measurable_const
  have hint : ∀ u v : ℝ, u ≤ v → IntervalIntegrable
      (fun s => layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0))
      volume u v := by
    intro u v huv
    have heq : (fun s => layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0))
        = {s : ℝ | Real.cos (Real.pi * s) ≤ Real.cos α}.indicator (layerCakeDensity z) := by
      funext s; by_cases h : Real.cos (Real.pi * s) ≤ Real.cos α <;> simp [h]
    rw [heq]
    exact intervalIntegrable_indicator_of_le huv hmeas hg_cont
  have hsplit : (∫ s in (0 : ℝ)..(1 : ℝ),
        layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0)) =
      (∫ s in (0 : ℝ)..s0,
        layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0))
      + (∫ s in s0..(1 : ℝ),
        layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 s0 hs0_nn) (hint s0 1 hs0_le1)).symm
  rw [hsplit]
  have hleft : ∫ s in (0 : ℝ)..s0,
      layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hs0_nn, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have hnot : ¬ (Real.cos (Real.pi * s) ≤ Real.cos α) := by
      rw [hiff s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) hs0_le1⟩]; linarith [hs.2]
    simp [hnot]
  have hright : ∫ s in s0..(1 : ℝ),
      layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0) =
      Real.exp (z * Real.cos α) - Real.exp (-z) := by
    have hcongr : ∫ s in s0..(1 : ℝ),
        layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos α then (1 : ℝ) else 0) =
        ∫ s in s0..(1 : ℝ), layerCakeDensity z s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hs0_le1] at hs
      have hyes : Real.cos (Real.pi * s) ≤ Real.cos α :=
        (hiff s ⟨le_trans hs0_nn hs.1, hs.2⟩).mpr hs.1
      simp [hyes]
    rw [hcongr]
    have hderiv : ∀ s ∈ Set.uIcc s0 1,
        HasDerivAt (fun t => -Real.exp (z * Real.cos (Real.pi * t))) (layerCakeDensity z s) s := by
      intro s _
      have h1 : HasDerivAt (fun t => Real.pi * t) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      have h2 : HasDerivAt (fun t => Real.cos (Real.pi * t)) (-Real.sin (Real.pi * s) * Real.pi) s :=
        (Real.hasDerivAt_cos (Real.pi * s)).comp s h1
      have h3 : HasDerivAt (fun t => z * Real.cos (Real.pi * t)) (z * (-Real.sin (Real.pi * s) * Real.pi)) s :=
        h2.const_mul z
      have h4 : HasDerivAt (fun t => Real.exp (z * Real.cos (Real.pi * t)))
          (Real.exp (z * Real.cos (Real.pi * s)) * (z * (-Real.sin (Real.pi * s) * Real.pi))) s :=
        h3.exp
      exact h4.neg.congr_deriv (by unfold layerCakeDensity; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable s0 1)]
    rw [mul_one, Real.cos_pi, hcos_s0]
    ring_nf
  linarith

/-- Fast, clean Fubini swap on the bounded box `[-a/2, a/2] × [-b/2, b/2] × [0, 1]` for any
bounded measurable kernel `K : ℝ → ℝ → ℝ → ℝ`. -/
private lemma fubini_box_swap {a b C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (K : ℝ → ℝ → ℝ → ℝ)
    (hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2))
    (hbound : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 → ‖K x y s‖ ≤ C) :
    ∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2), ∫ s in (0 : ℝ)..(1 : ℝ), K x y s =
      ∫ s in (0 : ℝ)..(1 : ℝ), ∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2), K x y s := by
  have ha_le : -a / 2 ≤ a / 2 := by linarith
  have hb_le : -b / 2 ≤ b / 2 := by linarith
  have haux : ∀ (μA μB μS : Measure ℝ) [IsFiniteMeasure μA] [IsFiniteMeasure μB] [IsFiniteMeasure μS],
      (∀ᵐ s ∂μS, s ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x, ∫ y, ∫ s, K x y s ∂μS ∂μB ∂μA) = ∫ s, ∫ x, ∫ y, K x y s ∂μB ∂μA ∂μS := by
    intro μA μB μS _ _ _ hS
    have hint_prod : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) ((μA.prod μB).prod μS) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS] with p hp
      exact hbound p.1.1 p.1.2 p.2 hp
    have hL : (∫ x, ∫ y, ∫ s, K x y s ∂μS ∂μB ∂μA) =
        ∫ p : (ℝ × ℝ) × ℝ, K p.1.1 p.1.2 p.2 ∂((μA.prod μB).prod μS) := by
      rw [integral_prod _ hint_prod, integral_prod _ hint_prod.integral_prod_left]
    rw [hL, integral_prod_symm _ hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [hS] with s hs
    have hint_xy : Integrable (fun q : ℝ × ℝ => K q.1 q.2 s) (μA.prod μB) :=
      Integrable.of_bound
        (hmeas.comp (Measurable.prodMk measurable_id measurable_const)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun q => hbound q.1 q.2 s hs)
    exact integral_prod (fun q : ℝ × ℝ => K q.1 q.2 s) hint_xy
  have h1 := haux (volume.restrict (Set.Ioc (-a / 2) (a / 2)))
    (volume.restrict (Set.Ioc (-b / 2) (b / 2)))
    (volume.restrict (Set.Ioc (0 : ℝ) 1))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ⟨le_of_lt hs.1, hs.2⟩)
  simpa only [intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le hb_le,
              intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h1

private lemma layerCakeDensity_bound {z s : ℝ} (hz : 0 ≤ z) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ layerCakeDensity z s ∧ layerCakeDensity z s ≤ Real.pi * z * Real.exp z := by
  unfold layerCakeDensity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpz : 0 ≤ Real.pi * z := mul_nonneg (le_of_lt hpi) hz
  have hsin_nn : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1]) (by nlinarith [hs.2])
  have hsin_le : Real.sin (Real.pi * s) ≤ 1 := Real.sin_le_one _
  have hexp_le : Real.exp (z * Real.cos (Real.pi * s)) ≤ Real.exp z :=
    Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (Real.pi * s)])
  refine ⟨by positivity, ?_⟩
  have h1 : Real.pi * z * Real.sin (Real.pi * s) ≤ Real.pi * z := mul_le_of_le_one_right hpz hsin_le
  exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _)))
    (mul_le_mul_of_nonneg_left hexp_le hpz)

private lemma intervalIntegrable_inner_box {a b C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (K : ℝ → ℝ → ℝ → ℝ)
    (hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2))
    (hbound : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 → ‖K x y s‖ ≤ C) :
    (∀ x, IntervalIntegrable (fun y => ∫ s in (0 : ℝ)..(1 : ℝ), K x y s) volume (-b / 2) (b / 2)) ∧
    IntervalIntegrable (fun x => ∫ y in (-b / 2)..(b / 2), ∫ s in (0 : ℝ)..(1 : ℝ), K x y s) volume (-a / 2) (a / 2) := by
  have ha_le : -a / 2 ≤ a / 2 := by linarith
  have hb_le : -b / 2 ≤ b / 2 := by linarith
  have haux : ∀ (μA μB μS : Measure ℝ) [IsFiniteMeasure μA] [IsFiniteMeasure μB] [IsFiniteMeasure μS],
      (∀ᵐ s ∂μS, s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x, Integrable (fun y => ∫ s, K x y s ∂μS) μB) ∧
      Integrable (fun x => ∫ y, ∫ s, K x y s ∂μS ∂μB) μA := by
    intro μA μB μS _ _ _ hS
    have h1 : ∀ x, Integrable (fun y => ∫ s, K x y s ∂μS) μB := fun x => by
      have hsub : Integrable (fun p : ℝ × ℝ => K x p.1 p.2) (μB.prod μS) := by
        refine Integrable.of_bound
          (hmeas.comp (Measurable.prodMk (Measurable.prodMk measurable_const measurable_fst) measurable_snd)).aestronglyMeasurable
          C ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS] with p hp
        exact hbound x p.1 p.2 hp
      exact hsub.integral_prod_left
    have h2 : Integrable (fun x => ∫ y, ∫ s, K x y s ∂μS ∂μB) μA := by
      have hint_prod : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) ((μA.prod μB).prod μS) := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS] with p hp
        exact hbound p.1.1 p.1.2 p.2 hp
      exact hint_prod.integral_prod_left.integral_prod_left
    exact ⟨h1, h2⟩
  have h := haux (volume.restrict (Set.Ioc (-a / 2) (a / 2)))
    (volume.restrict (Set.Ioc (-b / 2) (b / 2)))
    (volume.restrict (Set.Ioc (0 : ℝ) 1))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ⟨le_of_lt hs.1, hs.2⟩)
  refine ⟨fun x => ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_le]
    exact (h.1 x).congr (Filter.Eventually.of_forall fun y => (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le]
    refine h.2.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hb_le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm

/-- **Exact Layer-Cake Integral for `psiVM z a b`** (`z ≥ 0`, `a, b ∈ [0, 1]`):
`psiVM z a b = e^{-z} a b + ∫_0^1 layerCakeDensity z s * psiInd s a b ds`. -/
theorem psiVM_eq_layerCake {z a b : ℝ} (hz : 0 ≤ z)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    psiVM z a b = Real.exp (-z) * (a * b) +
      ∫ s in (0 : ℝ)..(1 : ℝ), layerCakeDensity z s * psiInd s a b := by
  unfold psiVM
  simp_rw [exp_cos_eq_layerCake hz]
  let K : ℝ → ℝ → ℝ → ℝ := fun x y s =>
    layerCakeDensity z s * (if Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0)
  have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | Real.cos (Real.pi * p.2) ≤ Real.cos (2 * Real.pi * (p.1.1 - p.1.2))} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have heq : (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) =
        fun p => layerCakeDensity z p.2 *
          ({q : (ℝ × ℝ) × ℝ | Real.cos (Real.pi * q.2) ≤ Real.cos (2 * Real.pi * (q.1.1 - q.1.2))}.indicator (fun _ => (1 : ℝ)) p) := by
      funext p; dsimp only [K]
      by_cases h : Real.cos (Real.pi * p.2) ≤ Real.cos (2 * Real.pi * (p.1.1 - p.1.2)) <;> simp [h]
    rw [heq]
    exact ((by unfold layerCakeDensity; fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => layerCakeDensity z p.2).measurable).mul
      (measurable_const.indicator hset)
  have hbound : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 → ‖K x y s‖ ≤ Real.pi * z * Real.exp z := by
    intro x y s hs
    have hgd := layerCakeDensity_bound hz hs
    dsimp only [K]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgd.1]
    have h1 : |(if Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h1 hgd.1) (by linarith [hgd.2])
  have hint := intervalIntegrable_inner_box ha0 hb0 K hmeas hbound
  have hstep1 : ∀ x : ℝ, (∫ y in (-b / 2)..(b / 2), (Real.exp (-z) + ∫ s in (0 : ℝ)..(1 : ℝ), K x y s)) =
      Real.exp (-z) * b + ∫ y in (-b / 2)..(b / 2), ∫ s in (0 : ℝ)..(1 : ℝ), K x y s := fun x => by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint.1 x), intervalIntegral.integral_const, smul_eq_mul]; ring
  change (∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2), (Real.exp (-z) + ∫ s in (0 : ℝ)..(1 : ℝ), K x y s)) = _
  simp_rw [hstep1]
  rw [intervalIntegral.integral_add intervalIntegrable_const hint.2, intervalIntegral.integral_const, smul_eq_mul]
  have hconst : (a / 2 - -a / 2) * (Real.exp (-z) * b) = Real.exp (-z) * (a * b) := by ring
  rw [hconst]; congr 1
  rw [fubini_box_swap ha0 hb0 K hmeas hbound]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hs
  dsimp only [K]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [psiInd_eq_conv hs.1 hs.2 ha0 ha1 hb0 hb1]

/-- **Exact Negative-Correlation Layer-Cake Identity for `psiVM (-z) a b`** (`z ≥ 0`, `a, b ∈ [0, 1]`):
`psiVM (-z) a b = e^{-z} a b + ∫_0^1 layerCakeDensity z s * (a b - psiInd (1 - s) a b) ds`. -/
theorem psiVM_neg_eq_layerCake {z a b : ℝ} (hz : 0 ≤ z)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    psiVM (-z) a b = Real.exp (-z) * (a * b) +
      ∫ s in (0 : ℝ)..(1 : ℝ), layerCakeDensity z s * (a * b - psiInd (1 - s) a b) := by
  have ha_le : -a / 2 ≤ a / 2 := by linarith
  have hb_le : -b / 2 ≤ b / 2 := by linarith
  have hpt : ∀ x y : ℝ, Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y))) =
      Real.exp (-z) + ∫ s in (0 : ℝ)..(1 : ℝ),
        layerCakeDensity z s * (1 - if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) := by
    intro x y
    have hcos_neg : (-z) * Real.cos (2 * Real.pi * (x - y)) = z * Real.cos (2 * Real.pi * (x - y) + Real.pi) := by
      rw [Real.cos_add_pi]; ring
    rw [hcos_neg, exp_cos_eq_layerCake hz (2 * Real.pi * (x - y) + Real.pi)]
    congr 1
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    set s1 : ℝ := 1 - Real.arccos (Real.cos (2 * Real.pi * (x - y))) / Real.pi
    have hne : ∀ᵐ s ∂volume, s ≠ s1 := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs_ne hs_mem
    have hcos_sub : Real.cos (Real.pi * (1 - s)) = -Real.cos (Real.pi * s) := by
      rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.cos_pi_sub]
    rw [Real.cos_add_pi, hcos_sub]
    have hneq_cos : -Real.cos (Real.pi * s) ≠ Real.cos (2 * Real.pi * (x - y)) := by
      intro heq
      have h1 : Real.cos (Real.pi * (1 - s)) = Real.cos (2 * Real.pi * (x - y)) := by linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      have h2 : Real.pi * (1 - s) = Real.arccos (Real.cos (2 * Real.pi * (x - y))) := by
        rw [← h1, Real.arccos_cos (by nlinarith [hs_mem.2]) (by nlinarith [hs_mem.1])]
      apply hs_ne
      simp only [s1]
      field_simp [ne_of_gt hpi] at h2 ⊢
      linarith
    by_cases h : Real.cos (Real.pi * s) ≤ -Real.cos (2 * Real.pi * (x - y))
    · have h' : ¬ (-Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y))) := fun hle => hneq_cos (by linarith)
      simp [h, h']
    · have h' : -Real.cos (Real.pi * s) ≤ Real.cos (2 * Real.pi * (x - y)) := by linarith
      simp [h, h']
  unfold psiVM
  simp_rw [hpt]
  let J : ℝ → ℝ → ℝ → ℝ := fun x y s =>
    layerCakeDensity z s * (1 - if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0)
  have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ => J p.1.1 p.1.2 p.2) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | Real.cos (Real.pi * (1 - p.2)) ≤ Real.cos (2 * Real.pi * (p.1.1 - p.1.2))} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have heq : (fun p : (ℝ × ℝ) × ℝ => J p.1.1 p.1.2 p.2) =
        fun p => layerCakeDensity z p.2 *
          (1 - {q : (ℝ × ℝ) × ℝ | Real.cos (Real.pi * (1 - q.2)) ≤ Real.cos (2 * Real.pi * (q.1.1 - q.1.2))}.indicator (fun _ => (1 : ℝ)) p) := by
      funext p; dsimp only [J]
      by_cases h : Real.cos (Real.pi * (1 - p.2)) ≤ Real.cos (2 * Real.pi * (p.1.1 - p.1.2)) <;> simp [h]
    rw [heq]
    exact ((by unfold layerCakeDensity; fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => layerCakeDensity z p.2).measurable).mul
      (measurable_const.sub (measurable_const.indicator hset))
  have hbound : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 → ‖J x y s‖ ≤ Real.pi * z * Real.exp z := by
    intro x y s hs
    have hgd := layerCakeDensity_bound hz hs
    dsimp only [J]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgd.1]
    have h1 : |1 - if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h1 hgd.1) (by linarith [hgd.2])
  have hint := intervalIntegrable_inner_box ha0 hb0 J hmeas hbound
  have hstep1 : ∀ x : ℝ, (∫ y in (-b / 2)..(b / 2), (Real.exp (-z) + ∫ s in (0 : ℝ)..(1 : ℝ), J x y s)) =
      Real.exp (-z) * b + ∫ y in (-b / 2)..(b / 2), ∫ s in (0 : ℝ)..(1 : ℝ), J x y s := fun x => by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint.1 x), intervalIntegral.integral_const, smul_eq_mul]; ring
  change (∫ x in (-a / 2)..(a / 2), ∫ y in (-b / 2)..(b / 2), (Real.exp (-z) + ∫ s in (0 : ℝ)..(1 : ℝ), J x y s)) = _
  simp_rw [hstep1]
  rw [intervalIntegral.integral_add intervalIntegrable_const hint.2, intervalIntegral.integral_const, smul_eq_mul]
  have hconst : (a / 2 - -a / 2) * (Real.exp (-z) * b) = Real.exp (-z) * (a * b) := by ring
  rw [hconst]; congr 1
  rw [fubini_box_swap ha0 hb0 J hmeas hbound]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hs
  dsimp only [J]
  simp_rw [intervalIntegral.integral_const_mul]
  congr 1
  have h1 : ∀ x : ℝ, (∫ y in (-b / 2)..(b / 2),
      (1 - if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0)) =
      b - ∫ y in (-b / 2)..(b / 2),
        if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0 := by
    intro x
    have hm : MeasurableSet {y : ℝ | Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y))} :=
      measurableSet_le measurable_const (by fun_prop)
    have hint_if : IntervalIntegrable (fun y => if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0)
        volume (-b / 2) (b / 2) := by
      have heq : (fun y => if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0) =
          {y : ℝ | Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y))}.indicator (fun _ => (1 : ℝ)) := by
        funext y; by_cases h : Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) <;> simp [h]
      rw [heq]; exact intervalIntegrable_indicator_of_le hb_le hm continuous_const
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_if, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [h1]
  have hint_outer : IntervalIntegrable (fun x => ∫ y in (-b / 2)..(b / 2),
      if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0)
      volume (-a / 2) (a / 2) := by
    let F2 : ℝ → ℝ → ℝ → ℝ := fun x y _ =>
      if Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (x - y)) then (1 : ℝ) else 0
    have hm2 : Measurable (fun p : (ℝ × ℝ) × ℝ => F2 p.1.1 p.1.2 p.2) := by
      have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (p.1.1 - p.1.2))} :=
        measurableSet_le measurable_const (by fun_prop)
      have heq : (fun p : (ℝ × ℝ) × ℝ => F2 p.1.1 p.1.2 p.2) =
          {q : (ℝ × ℝ) × ℝ | Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (q.1.1 - q.1.2))}.indicator (fun _ => (1 : ℝ)) := by
        funext p; dsimp only [F2]
        by_cases h : Real.cos (Real.pi * (1 - s)) ≤ Real.cos (2 * Real.pi * (p.1.1 - p.1.2)) <;> simp [h]
      rw [heq]; exact measurable_const.indicator hset
    have hb2 : ∀ x y t, t ∈ Set.Icc (0 : ℝ) 1 → ‖F2 x y t‖ ≤ 1 := fun x y _ _ => by
      dsimp only [F2]; split_ifs <;> norm_num
    have hbox := (intervalIntegrable_inner_box ha0 hb0 F2 hm2 hb2).2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le] at hbox ⊢
    refine hbox.congr (Filter.Eventually.of_forall fun x => ?_)
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [F2, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_outer, intervalIntegral.integral_const, smul_eq_mul,
      ← psiInd_eq_conv (by linarith [hs.2]) (by linarith [hs.1]) ha0 ha1 hb0 hb1]
  ring

/-! ## 5. End-to-End Positive Von Mises Simplex Majorant (`z ≥ 0`) -/

/-- Exact 3-interval mirror-layer-cake collapse for any continuous function `F : ℝ → ℝ`. -/
lemma mirror_layer_cake_collapse (z : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * F s)
    + (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * F s)
    + (∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * (F (2 / 3 + r) + F (2 / 3 - r)))
    = ∫ s in (0 : ℝ)..(1 : ℝ), layerCakeDensity z s * F s := by
  have hg : Continuous (layerCakeDensity z) := by unfold layerCakeDensity; fun_prop
  have hsub1 : ∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * F (2 / 3 + r) =
      ∫ s in (2 / 3 : ℝ)..(1 : ℝ), layerCakeDensity z s * F s := by
    have h := intervalIntegral.integral_comp_add_left (fun s => layerCakeDensity z s * F s) (2 / 3 : ℝ) (a := 0) (b := 1 / 3)
    norm_num at h; exact h
  have hsub2 : ∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * F (2 / 3 - r) =
      ∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z (4 / 3 - s) * F s := by
    have h := intervalIntegral.integral_comp_sub_left (fun s => layerCakeDensity z (4 / 3 - s) * F s) (2 / 3 : ℝ) (a := 0) (b := 1 / 3)
    norm_num at h
    convert h using 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    congr 2; ring
  have hsplit3 : ∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * (F (2 / 3 + r) + F (2 / 3 - r)) =
      (∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * F (2 / 3 + r))
      + (∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * F (2 / 3 - r)) := by
    have heq : (fun r => layerCakeDensity z (2 / 3 + r) * (F (2 / 3 + r) + F (2 / 3 - r))) =
        fun r => layerCakeDensity z (2 / 3 + r) * F (2 / 3 + r) + layerCakeDensity z (2 / 3 + r) * F (2 / 3 - r) := by
      funext r; ring
    rw [heq]
    exact intervalIntegral.integral_add
      ((hg.comp (continuous_const.add continuous_id)).mul (hF.comp (continuous_const.add continuous_id)) |>.intervalIntegrable _ _)
      ((hg.comp (continuous_const.add continuous_id)).mul (hF.comp (continuous_const.sub continuous_id)) |>.intervalIntegrable _ _)
  have hsplit2 : ∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * F s =
      (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z s * F s)
      - (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z (4 / 3 - s) * F s) := by
    have heq : (fun s => (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * F s) =
        fun s => layerCakeDensity z s * F s - layerCakeDensity z (4 / 3 - s) * F s := by
      funext s; ring
    rw [heq]
    exact intervalIntegral.integral_sub
      ((hg.mul hF).intervalIntegrable _ _)
      (((hg.comp (continuous_const.sub continuous_id)).mul hF).intervalIntegrable _ _)
  rw [hsplit3, hsub1, hsub2, hsplit2]
  have hmerge12 := intervalIntegral.integral_add_adjacent_intervals
    ((hg.mul hF).intervalIntegrable (μ := volume) (0 : ℝ) (1 / 3))
    ((hg.mul hF).intervalIntegrable (μ := volume) (1 / 3 : ℝ) (2 / 3))
  have hmerge123 := intervalIntegral.integral_add_adjacent_intervals
    ((hg.mul hF).intervalIntegrable (μ := volume) (0 : ℝ) (2 / 3))
    ((hg.mul hF).intervalIntegrable (μ := volume) (2 / 3 : ℝ) 1)
  change ((∫ s in (0 : ℝ)..(1 / 3 : ℝ), (layerCakeDensity z * F) s) + _) + _ = _
  change (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * F s) +
      (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z s * F s) =
      ∫ s in (0 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z s * F s at hmerge12
  change (∫ s in (0 : ℝ)..(2 / 3 : ℝ), layerCakeDensity z s * F s) +
      (∫ s in (2 / 3 : ℝ)..(1 : ℝ), layerCakeDensity z s * F s) =
      ∫ s in (0 : ℝ)..(1 : ℝ), layerCakeDensity z s * F s at hmerge123
  dsimp only [Pi.mul_apply]
  linarith

/-- **End-to-End Positive Von Mises Simplex Majorant (All `z ≥ 0`, All `u, v ∈ Δ₃`, All `|phi| ≤ 1`)**:
Bridges `mirror_layer_cake_integral_nonneg` (`simplex_kernel.lean`) directly to the literal circular
Von Mises overlap `phiVM` and the Fourier–Bessel kernels `A_vm`, `D3_vm` (`bessel_potential.lean`)! -/
theorem pos_von_mises_simplex_majorant {z phi : ℝ} (hz : 0 ≤ z) (hphi : |phi| ≤ 1)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    phiVM z u v - phiVM z m0Simplex m0Simplex ≤
      (A_vm z - 2 * D3_vm z) * gInner u v
      - D3_vm z * gDiffSq u v
      - phi * deltaAlg z * (gNormSq u - gNormSq v) := by
  let F : ℝ → ℝ := fun s =>
    3 * psiInd s (1 / 3) (1 / 3)
    + 6 * (2 * psiInd s (1 / 2) (1 / 2) - 3 * psiInd s (1 / 3) (1 / 3)) * gInner u v
    - ((9 / 2) * psiInd s (1 / 3) (1 / 3) - 2 * psiInd s (1 / 2) (1 / 2)) * gDiffSq u v
    - phiInd s u v
  have hpsi_cont : ∀ a b : ℝ, Continuous (fun s => psiInd s a b) := fun a b => by
    unfold psiInd; fun_prop
  have hF_cont : Continuous F := by
    unfold F phiInd psiInd; fun_prop
  have hA_eq : ∀ s : ℝ, 0 ≤ s → s ≤ 2 / 3 →
      slackA_with s (phi * deltaStar_A s) u v = F s - phi * deltaStar_A s * (gNormSq u - gNormSq v) := by
    intro s hs0 hs23
    have hca := constants_A_eq hs0 hs23
    unfold slackA_with F
    rw [hca.1, hca.2.1, hca.2.2.1]; ring
  have hB_eq : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 3 →
      slackB r u v = F (2 / 3 + r) + F (2 / 3 - r) := by
    intro r hr0 hr13
    have hcb := constants_B_eq hr0 hr13
    unfold slackB F
    rw [hcb.1, hcb.2.1, hcb.2.2]
    ring
  have hmir := mirror_layer_cake_integral_nonneg hz hphi hu hv
  have hg_cont : Continuous (layerCakeDensity z) := by unfold layerCakeDensity; fun_prop
  have hd_cont : Continuous deltaStar_A := by unfold deltaStar_A; fun_prop
  have hI1_eq : (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * slackA_with s (phi * deltaStar_A s) u v) =
      (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * F s)
      - phi * (∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * deltaStar_A s) * (gNormSq u - gNormSq v) := by
    have hcongr : ∫ s in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z s * slackA_with s (phi * deltaStar_A s) u v =
        ∫ s in (0 : ℝ)..(1 / 3 : ℝ), (layerCakeDensity z s * F s -
          phi * (gNormSq u - gNormSq v) * (layerCakeDensity z s * deltaStar_A s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [hA_eq s hs.1 (by linarith [hs.2])]; ring
    rw [hcongr,
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun s => layerCakeDensity z s * F s).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun s => phi * (gNormSq u - gNormSq v) * (layerCakeDensity z s * deltaStar_A s)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    ring
  have hI2_eq : (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ),
        (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * slackA_with s (phi * deltaStar_A s) u v) =
      (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * F s)
      - phi * (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ),
          (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * deltaStar_A s) * (gNormSq u - gNormSq v) := by
    have hwm_cont : Continuous (fun s => layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) :=
      hg_cont.sub (hg_cont.comp (continuous_const.sub continuous_id))
    have hcongr : ∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ),
          (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * slackA_with s (phi * deltaStar_A s) u v =
        ∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ), ((layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * F s -
          phi * (gNormSq u - gNormSq v) * ((layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * deltaStar_A s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [hA_eq s (by linarith [hs.1]) hs.2]; ring
    rw [hcongr,
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun s => (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * F s).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun s => phi * (gNormSq u - gNormSq v) * ((layerCakeDensity z s - layerCakeDensity z (4 / 3 - s)) * deltaStar_A s)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    ring
  have hI3_eq : (∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * slackB r u v) =
      ∫ r in (0 : ℝ)..(1 / 3 : ℝ), layerCakeDensity z (2 / 3 + r) * (F (2 / 3 + r) + F (2 / 3 - r)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hr
    rw [hB_eq r hr.1 hr.2]
  rw [hI1_eq, hI2_eq, hI3_eq] at hmir
  have hcol := mirror_layer_cake_collapse z hF_cont
  have hF_nn : 0 ≤ (∫ s in (0 : ℝ)..(1 : ℝ), layerCakeDensity z s * F s) - phi * deltaAlg z * (gNormSq u - gNormSq v) := by
    unfold deltaAlg; linarith
  have hconst_zero :
      3 * ((1 / 3 : ℝ) * (1 / 3))
      + 6 * (2 * ((1 / 2 : ℝ) * (1 / 2)) - 3 * ((1 / 3 : ℝ) * (1 / 3))) * gInner u v
      - ((9 / 2) * ((1 / 3 : ℝ) * (1 / 3)) - 2 * ((1 / 2 : ℝ) * (1 / 2))) * gDiffSq u v
      - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) = 0 := by
    unfold gInner gDiffSq
    have hu_sum := hu.2; have hv_sum := hv.2
    nlinarith
  have hF_eval : ∫ s in (0 : ℝ)..(1 : ℝ), layerCakeDensity z s * F s =
      3 * psiVM z (1 / 3) (1 / 3)
      + 6 * (2 * psiVM z (1 / 2) (1 / 2) - 3 * psiVM z (1 / 3) (1 / 3)) * gInner u v
      - ((9 / 2) * psiVM z (1 / 3) (1 / 3) - 2 * psiVM z (1 / 2) (1 / 2)) * gDiffSq u v
      - phiVM z u v := by
    have h13 := psiVM_eq_layerCake hz (a := 1 / 3) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h12 := psiVM_eq_layerCake hz (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hu0 := psiVM_eq_layerCake hz (hu.1 0) (isSimplex3_le_one hu 0) (hv.1 0) (isSimplex3_le_one hv 0)
    have hu1 := psiVM_eq_layerCake hz (hu.1 1) (isSimplex3_le_one hu 1) (hv.1 1) (isSimplex3_le_one hv 1)
    have hu2 := psiVM_eq_layerCake hz (hu.1 2) (isSimplex3_le_one hu 2) (hv.1 2) (isSimplex3_le_one hv 2)
    have hint_g : ∀ a b : ℝ, IntervalIntegrable (fun s => layerCakeDensity z s * psiInd s a b) volume 0 1 :=
      fun a b => (hg_cont.mul (hpsi_cont a b)).intervalIntegrable 0 1
    have hexp : (fun s => layerCakeDensity z s * F s) =
        fun s =>
          (3 - 18 * gInner u v - (9 / 2) * gDiffSq u v) * (layerCakeDensity z s * psiInd s (1 / 3) (1 / 3))
          + (12 * gInner u v + 2 * gDiffSq u v) * (layerCakeDensity z s * psiInd s (1 / 2) (1 / 2))
          - layerCakeDensity z s * psiInd s (u 0) (v 0)
          - layerCakeDensity z s * psiInd s (u 1) (v 1)
          - layerCakeDensity z s * psiInd s (u 2) (v 2) := by
      funext s; unfold F phiInd; ring
    rw [hexp]
    rw [intervalIntegral.integral_sub ((((hint_g _ _).const_mul _).add ((hint_g _ _).const_mul _)).sub (hint_g _ _) |>.sub (hint_g _ _)) (hint_g _ _),
        intervalIntegral.integral_sub ((((hint_g _ _).const_mul _).add ((hint_g _ _).const_mul _)).sub (hint_g _ _)) (hint_g _ _),
        intervalIntegral.integral_sub (((hint_g _ _).const_mul _).add ((hint_g _ _).const_mul _)) (hint_g _ _),
        intervalIntegral.integral_add ((hint_g _ _).const_mul _) ((hint_g _ _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    unfold phiVM
    rw [h13, h12, hu0, hu1, hu2]
    have hc0 : Real.exp (-z) * (3 * ((1 / 3 : ℝ) * (1 / 3))
        + 6 * (2 * ((1 / 2 : ℝ) * (1 / 2)) - 3 * ((1 / 3 : ℝ) * (1 / 3))) * gInner u v
        - ((9 / 2) * ((1 / 3 : ℝ) * (1 / 3)) - 2 * ((1 / 2 : ℝ) * (1 / 2))) * gDiffSq u v
        - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)) = 0 := by rw [hconst_zero, mul_zero]
    linarith [hc0]
  rw [hF_eval] at hF_nn
  rw [phiVM_m0, D3_vm_eq_psiVM, A_vm_eq_psiVM]
  linarith

end PluralityStablest
