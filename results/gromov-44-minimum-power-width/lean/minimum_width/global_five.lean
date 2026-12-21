module

public import minimum_width.statement
public import minimum_width.ck_solution
public import higher_order_pde.waring.cone.line
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Global Smooth 5-Component Solution on `ℝ²` (`l = 5`)

This file closes Gromov's conjecture 44 at `p = 3`:
there exists a globally smooth (`ContDiff ℝ ∞`) map `H : ℝ × ℝ → (Fin 5 → ℝ)` such that
`∑ i : Fin 5, (fderiv ℝ H (x, y) (u, v) i) ^ 3 = y * u ^ 3` for all `(x, y), (u, v) ∈ ℝ²`.

Combined with the strip lower bound `HigherOrderPDE.Waring.Cone.lower` (`p + 2 ≤ q`),
this determines the exact minimum power width on the whole plane `ℝ²` at `p = 3`: `l = 5`.

## Construction (3 stages)
1. **Uncompactification (`s = y / √(1 + y²)`)**: Pull back the analytic CK solution `(Â, B̂)` from
   `exists_ck_solution` on `(-ε, ε) × (-11/8, 11/8)` to the full vertical strip `(-ε, ε) × ℝ`:
   `A(x, y) = (1 + y²)^(1/6) Â(x, s(y))`, `B(x, y) = (1 + y²)^(-1/3) B̂(x, s(y))`.
   Then `A, B` are `C^∞` on `(-ε, ε) × ℝ`, satisfy the four cubic equations
   `∑ A_i³ = y`, `∑ A_i² B_i = ∑ A_i B_i² = ∑ B_i³ = 0`, and satisfy `∂_y A = ∂_x B`.
2. **Poincaré primitive on the strip**: Define
   `Hstrip(x, y) = x ∫_0^1 A(x t, 0) dt + y ∫_0^1 B(x, y t) dt`.
   Fixed integration limits give instant `C^∞` smoothness on `(-ε, ε) × ℝ`, while change of
   variables turns `Hstrip(x, y)` into `∫_0^x A(t, 0) dt + ∫_0^y B(x, r) dr`, whose partials are
   exactly `(A, B)` by the fundamental theorem of calculus and `∂_y A = ∂_x B`.
3. **Global pullback to `ℝ²`**: Compose with the smooth diffeomorphism
   `Φ(x, y) = ((ε / 2) tanh x, (ε / 2)⁻³ (cosh x)⁶ y) : ℝ² → (-ε, ε) × ℝ`.
   Since `∂_x Φ₁ = (ε / 2) / cosh² x`, we have `(∂_x Φ₁)³ Φ₂ = y`, and all mixed terms vanish
   by `∑ A_i² B_i = ∑ A_i B_i² = ∑ B_i³ = 0`, yielding `∑ (dH_i(u, v))³ = y u³` on all of `ℝ²`.
-/

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.GlobalFive

open Finset Filter Topology MeasureTheory Set
open scoped ContDiff Interval
open Wave3.Width.CK

/-! ### Stage 1: Compactification map `sOfY` and uncompactified fields `(A, B)` -/

def sOfY (y : ℝ) : ℝ := y * (1 + y ^ 2) ^ (-(1 / 2 : ℝ))

lemma one_add_sq_pos (y : ℝ) : 0 < 1 + y ^ 2 := by positivity

lemma one_add_sq_ne_zero (y : ℝ) : (1 + y ^ 2 : ℝ) ≠ 0 := (one_add_sq_pos y).ne'

lemma sOfY_sq (y : ℝ) : (sOfY y) ^ 2 = y ^ 2 * (1 + y ^ 2)⁻¹ := by
  unfold sOfY
  rw [mul_pow, ← Real.rpow_natCast ((1 + y ^ 2) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (one_add_sq_pos y).le]
  have h2 : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by norm_num
  rw [h2, Real.rpow_neg_one]

lemma one_sub_sOfY_sq (y : ℝ) : 1 - (sOfY y) ^ 2 = (1 + y ^ 2)⁻¹ := by
  rw [sOfY_sq]
  have hne : (1 + y ^ 2 : ℝ) ≠ 0 := one_add_sq_ne_zero y
  field_simp [hne]
  ring

lemma abs_sOfY_lt_one (y : ℝ) : |sOfY y| < 1 := by
  have hsq : (sOfY y) ^ 2 < 1 := by
    have hpos : (0 : ℝ) < (1 + y ^ 2)⁻¹ := inv_pos.mpr (one_add_sq_pos y)
    linarith [one_sub_sOfY_sq y]
  have habs : |sOfY y| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (sOfY y)]

lemma abs_sOfY_lt_radius (y : ℝ) : |sOfY y| < 11 / 8 :=
  (abs_sOfY_lt_one y).trans (by norm_num)

lemma contDiff_sOfY : ContDiff ℝ ∞ sOfY := by
  unfold sOfY
  exact contDiff_id.mul
    ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne one_add_sq_ne_zero)

lemma hasDerivAt_sOfY (y : ℝ) :
    HasDerivAt sOfY ((1 + y ^ 2) ^ (-(3 / 2 : ℝ))) y := by
  unfold sOfY
  have hw : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_id' y).pow 2).const_add (1 : ℝ)
  have hrp : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ (-(1 / 2 : ℝ)))
      ((2 * y) * (-(1 / 2 : ℝ)) * (1 + y ^ 2) ^ (-(1 / 2 : ℝ) - 1)) y :=
    hw.rpow_const (Or.inl (one_add_sq_ne_zero y))
  have hprod := (hasDerivAt_id' y).fun_mul hrp
  refine hprod.congr_deriv ?_
  have hw_pos : 0 < 1 + y ^ 2 := one_add_sq_pos y
  have hexp1 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  have hsplit : (1 + y ^ 2) ^ (-(1 / 2 : ℝ)) = (1 + y ^ 2) * (1 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
    calc (1 + y ^ 2) ^ (-(1 / 2 : ℝ))
        = (1 + y ^ 2) ^ ((1 : ℝ) + (-(3 / 2 : ℝ))) := by norm_num
      _ = (1 + y ^ 2) ^ (1 : ℝ) * (1 + y ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_add hw_pos _ _
      _ = (1 + y ^ 2) * (1 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
  rw [hexp1, hsplit]
  ring

def uncompA (Ah : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) : ℝ :=
  (1 + p.2 ^ 2) ^ (1 / 6 : ℝ) * Ah (p.1, sOfY p.2) i

def uncompB (Bh : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) : ℝ :=
  (1 + p.2 ^ 2) ^ (-(1 / 3 : ℝ)) * Bh (p.1, sOfY p.2) i

lemma contDiffAt_uncompA {ε : ℝ} {Ah : ℝ × ℝ → Fin 5 → ℝ}
    (hAh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Ah w i) z)
    {p : ℝ × ℝ} (hp : |p.1| < ε) (i : Fin 5) :
    ContDiffAt ℝ ∞ (fun q => uncompA Ah q i) p := by
  unfold uncompA
  have hfac : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (1 + q.2 ^ 2) ^ (1 / 6 : ℝ)) p :=
    ((contDiff_const.add (contDiff_snd.pow 2)).rpow_const_of_ne
      (fun q => one_add_sq_ne_zero q.2)).contDiffAt
  have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, sOfY q.2)) p :=
    contDiff_fst.contDiffAt.prodMk (contDiff_sOfY.comp contDiff_snd).contDiffAt
  have hcomp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Ah (q.1, sOfY q.2) i) p := by
    change ContDiffAt ℝ ∞ ((fun w => Ah w i) ∘ fun q : ℝ × ℝ => (q.1, sOfY q.2)) p
    exact (hAh i (p.1, sOfY p.2) hp (abs_sOfY_lt_radius p.2)).comp p hmap
  exact hfac.mul hcomp

lemma contDiffAt_uncompB {ε : ℝ} {Bh : ℝ × ℝ → Fin 5 → ℝ}
    (hBh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Bh w i) z)
    {p : ℝ × ℝ} (hp : |p.1| < ε) (i : Fin 5) :
    ContDiffAt ℝ ∞ (fun q => uncompB Bh q i) p := by
  unfold uncompB
  have hfac : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (1 + q.2 ^ 2) ^ (-(1 / 3 : ℝ))) p :=
    ((contDiff_const.add (contDiff_snd.pow 2)).rpow_const_of_ne
      (fun q => one_add_sq_ne_zero q.2)).contDiffAt
  have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, sOfY q.2)) p :=
    contDiff_fst.contDiffAt.prodMk (contDiff_sOfY.comp contDiff_snd).contDiffAt
  have hcomp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Bh (q.1, sOfY q.2) i) p := by
    change ContDiffAt ℝ ∞ ((fun w => Bh w i) ∘ fun q : ℝ × ℝ => (q.1, sOfY q.2)) p
    exact (hBh i (p.1, sOfY p.2) hp (abs_sOfY_lt_radius p.2)).comp p hmap
  exact hfac.mul hcomp

lemma uncomp_alg {ε : ℝ} {Ah Bh : ℝ × ℝ → Fin 5 → ℝ}
    (halg : ∀ z, |z.1| < ε → |z.2| < 11 / 8 →
      (∑ i : Fin 5, (Ah z i) ^ 3 = z.2) ∧
      (∑ i : Fin 5, (Ah z i) ^ 2 * Bh z i = 0) ∧
      (∑ i : Fin 5, Ah z i * (Bh z i) ^ 2 = 0) ∧
      (∑ i : Fin 5, (Bh z i) ^ 3 = 0))
    {p : ℝ × ℝ} (hp : |p.1| < ε) :
    (∑ i : Fin 5, (uncompA Ah p i) ^ 3 = p.2) ∧
    (∑ i : Fin 5, (uncompA Ah p i) ^ 2 * uncompB Bh p i = 0) ∧
    (∑ i : Fin 5, uncompA Ah p i * (uncompB Bh p i) ^ 2 = 0) ∧
    (∑ i : Fin 5, (uncompB Bh p i) ^ 3 = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := halg (p.1, sOfY p.2) hp (abs_sOfY_lt_radius p.2)
  have hw : 0 < 1 + p.2 ^ 2 := one_add_sq_pos p.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : ∑ i : Fin 5, (uncompA Ah p i) ^ 3 =
        ((1 + p.2 ^ 2) ^ (1 / 6 : ℝ)) ^ 3 * ∑ i : Fin 5, (Ah (p.1, sOfY p.2) i) ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [uncompA, mul_pow]
    rw [hsum, h1, sOfY, ← Real.rpow_natCast ((1 + p.2 ^ 2) ^ (1 / 6 : ℝ)) 3,
        ← Real.rpow_mul hw.le]
    have hmul : (1 + p.2 ^ 2) ^ ((1 / 6 : ℝ) * (3 : ℕ)) * (p.2 * (1 + p.2 ^ 2) ^ (-(1 / 2 : ℝ))) =
        p.2 * ((1 + p.2 ^ 2) ^ (1 / 2 : ℝ) * (1 + p.2 ^ 2) ^ (-(1 / 2 : ℝ))) := by
      have : (1 / 6 : ℝ) * (3 : ℕ) = (1 / 2 : ℝ) := by norm_num
      rw [this]; ring
    rw [hmul, ← Real.rpow_add hw]
    norm_num
  · have hsum : ∑ i : Fin 5, (uncompA Ah p i) ^ 2 * uncompB Bh p i =
        ((1 + p.2 ^ 2) ^ (1 / 6 : ℝ)) ^ 2 * (1 + p.2 ^ 2) ^ (-(1 / 3 : ℝ)) *
        ∑ i : Fin 5, (Ah (p.1, sOfY p.2) i) ^ 2 * Bh (p.1, sOfY p.2) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [uncompA, uncompB]; ring
    rw [hsum, h2, mul_zero]
  · have hsum : ∑ i : Fin 5, uncompA Ah p i * (uncompB Bh p i) ^ 2 =
        (1 + p.2 ^ 2) ^ (1 / 6 : ℝ) * ((1 + p.2 ^ 2) ^ (-(1 / 3 : ℝ))) ^ 2 *
        ∑ i : Fin 5, Ah (p.1, sOfY p.2) i * (Bh (p.1, sOfY p.2) i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [uncompA, uncompB]; ring
    rw [hsum, h3, mul_zero]
  · have hsum : ∑ i : Fin 5, (uncompB Bh p i) ^ 3 =
        ((1 + p.2 ^ 2) ^ (-(1 / 3 : ℝ))) ^ 3 * ∑ i : Fin 5, (Bh (p.1, sOfY p.2) i) ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [uncompB, mul_pow]
    rw [hsum, h4, mul_zero]

lemma uncomp_cross_partial {ε : ℝ} {Ah Bh : ℝ × ℝ → Fin 5 → ℝ}
    (hAh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Ah w i) z)
    (hBh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Bh w i) z)
    (hpde : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 →
      fderiv ℝ (fun w => Bh w i) z (1, 0) =
        (1 - z.2 ^ 2) * fderiv ℝ (fun w => Ah w i) z (0, 1) + (1 / 3 : ℝ) * z.2 * Ah z i)
    {x y : ℝ} (hx : |x| < ε) (i : Fin 5) :
    HasDerivAt (fun r => uncompA Ah (x, r) i) (deriv (fun t => uncompB Bh (t, y) i) x) y := by
  have hs : |sOfY y| < 11 / 8 := abs_sOfY_lt_radius y
  have hw : 0 < 1 + y ^ 2 := one_add_sq_pos y
  -- Compute `deriv (fun t => uncompB Bh (t, y) i) x`
  have hBh_diff : DifferentiableAt ℝ (fun w => Bh w i) (x, sOfY y) :=
    (hBh i (x, sOfY y) hx hs).differentiableAt (by simp)
  have hB_deriv : HasDerivAt (fun t => uncompB Bh (t, y) i)
      ((1 + y ^ 2) ^ (-(1 / 3 : ℝ)) * fderiv ℝ (fun w => Bh w i) (x, sOfY y) (1, 0)) x := by
    unfold uncompB
    have hcurve : HasDerivAt (fun t : ℝ => (t, sOfY y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (sOfY y))
    have hcomp := hBh_diff.hasFDerivAt.comp_hasDerivAt x hcurve
    exact hcomp.const_mul ((1 + y ^ 2) ^ (-(1 / 3 : ℝ)))
  rw [hB_deriv.deriv]
  -- Compute `HasDerivAt (fun r => uncompA Ah (x, r) i) _ y`
  have hAh_diff : DifferentiableAt ℝ (fun w => Ah w i) (x, sOfY y) :=
    (hAh i (x, sOfY y) hx hs).differentiableAt (by simp)
  have hfac_deriv : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ (1 / 6 : ℝ))
      ((2 * y) * (1 / 6 : ℝ) * (1 + y ^ 2) ^ ((1 / 6 : ℝ) - 1)) y := by
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id' y).pow 2).const_add (1 : ℝ)
    exact h1.rpow_const (Or.inl (one_add_sq_ne_zero y))
  have hcurve_y : HasDerivAt (fun r : ℝ => (x, sOfY r)) (0, (1 + y ^ 2) ^ (-(3 / 2 : ℝ))) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_sOfY y)
  have hAh_y : HasDerivAt (fun r : ℝ => Ah (x, sOfY r) i)
      ((1 + y ^ 2) ^ (-(3 / 2 : ℝ)) * fderiv ℝ (fun w => Ah w i) (x, sOfY y) (0, 1)) y := by
    have hcomp := hAh_diff.hasFDerivAt.comp_hasDerivAt y hcurve_y
    refine hcomp.congr_deriv ?_
    have hsm : ((0 : ℝ), (1 + y ^ 2) ^ (-(3 / 2 : ℝ))) = (1 + y ^ 2) ^ (-(3 / 2 : ℝ)) • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
  have hprod := hfac_deriv.fun_mul hAh_y
  refine hprod.congr_deriv ?_
  rw [hpde i (x, sOfY y) hx hs, one_sub_sOfY_sq y]
  have hexpA : (1 + y ^ 2) ^ (-(1 / 3 : ℝ)) * (1 + y ^ 2)⁻¹ =
      (1 + y ^ 2) ^ (1 / 6 : ℝ) * (1 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (1 + y ^ 2), ← Real.rpow_add hw, ← Real.rpow_add hw]
    congr 1; norm_num
  have hexpB : (1 + y ^ 2) ^ (-(1 / 3 : ℝ)) * sOfY y =
      y * (1 + y ^ 2) ^ ((1 / 6 : ℝ) - 1) := by
    unfold sOfY
    calc (1 + y ^ 2) ^ (-(1 / 3 : ℝ)) * (y * (1 + y ^ 2) ^ (-(1 / 2 : ℝ)))
        = y * ((1 + y ^ 2) ^ (-(1 / 3 : ℝ)) * (1 + y ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
      _ = y * (1 + y ^ 2) ^ (-(1 / 3 : ℝ) + (-(1 / 2 : ℝ))) := by rw [← Real.rpow_add hw]
      _ = y * (1 + y ^ 2) ^ ((1 / 6 : ℝ) - 1) := by congr 2; norm_num
  calc 2 * y * (1 / 6) * (1 + y ^ 2) ^ ((1 / 6 : ℝ) - 1) * Ah (x, sOfY y) i +
        (1 + y ^ 2) ^ (1 / 6 : ℝ) *
          ((1 + y ^ 2) ^ (-(3 / 2 : ℝ)) * fderiv ℝ (fun w => Ah w i) (x, sOfY y) (0, 1))
      = ((1 + y ^ 2) ^ (1 / 6 : ℝ) * (1 + y ^ 2) ^ (-(3 / 2 : ℝ))) *
          fderiv ℝ (fun w => Ah w i) (x, sOfY y) (0, 1) +
        (1 / 3 : ℝ) * (y * (1 + y ^ 2) ^ ((1 / 6 : ℝ) - 1)) * Ah (x, sOfY y) i := by ring
    _ = ((1 + y ^ 2) ^ (-(1 / 3 : ℝ)) * (1 + y ^ 2)⁻¹) *
          fderiv ℝ (fun w => Ah w i) (x, sOfY y) (0, 1) +
        (1 / 3 : ℝ) * ((1 + y ^ 2) ^ (-(1 / 3 : ℝ)) * sOfY y) * Ah (x, sOfY y) i := by
        rw [hexpA, hexpB]
    _ = (1 + y ^ 2) ^ (-(1 / 3 : ℝ)) *
        ((1 + y ^ 2)⁻¹ * fderiv ℝ (fun w => Ah w i) (x, sOfY y) (0, 1) +
          1 / 3 * sOfY y * Ah (x, sOfY y) i) := by ring

/-! ### Stage 2: Poincaré primitive on the open strip `(-ε, ε) × ℝ` -/

def Hstrip (Ah Bh : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) : ℝ :=
  p.1 * (∫ t in (0 : ℝ)..1, uncompA Ah (p.1 * t, 0) i) +
  p.2 * (∫ t in (0 : ℝ)..1, uncompB Bh (p.1, p.2 * t) i)

lemma mul_integral_comp_mul_left (g : ℝ → ℝ) (c : ℝ) :
    c * (∫ t in (0 : ℝ)..1, g (c * t)) = ∫ r in (0 : ℝ)..c, g r := by
  simpa [smul_eq_mul, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 1) c

lemma Hstrip_eq_integrals (Ah Bh : ℝ × ℝ → Fin 5 → ℝ) (x y : ℝ) (i : Fin 5) :
    Hstrip Ah Bh (x, y) i =
      (∫ t in (0 : ℝ)..x, uncompA Ah (t, 0) i) + (∫ r in (0 : ℝ)..y, uncompB Bh (x, r) i) := by
  unfold Hstrip
  rw [mul_integral_comp_mul_left (fun t => uncompA Ah (t, 0) i) x,
      mul_integral_comp_mul_left (fun r => uncompB Bh (x, r) i) y]

lemma contDiffOn_Hstrip {ε : ℝ} {Ah Bh : ℝ × ℝ → Fin 5 → ℝ}
    (hAh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Ah w i) z)
    (hBh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Bh w i) z)
    (i : Fin 5) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Hstrip Ah Bh p i) {p : ℝ × ℝ | |p.1| < ε} := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < ε}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hterm1 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, uncompA Ah (p.1 * t, 0) i) U := by
    have hker : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) => uncompA Ah (p.1 * t, 0) i)
        (U ×ˢ [[(0 : ℝ), 1]]) := by
      intro ⟨p, t⟩ hpt
      have hp : |p.1| < ε := hpt.1
      have ht : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hpt.2
      have hpt_bd : |p.1 * t| < ε := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc |p.1| * t ≤ |p.1| * 1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
          _ = |p.1| := mul_one _
          _ < ε := hp
      have hmap : ContDiffAt ℝ ∞
          (fun q : (ℝ × ℝ) × ℝ => (q.1.1 * q.2, (0 : ℝ))) (p, t) :=
        ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).contDiffAt.prodMk contDiffAt_const
      exact ((contDiffAt_uncompA hAh hpt_bd i).comp (p, t) hmap).contDiffWithinAt
    exact hker.parametric_intervalIntegral hU_open
  have hterm2 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, uncompB Bh (p.1, p.2 * t) i) U := by
    have hker : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) => uncompB Bh (p.1, p.2 * t) i)
        (U ×ˢ [[(0 : ℝ), 1]]) := by
      intro ⟨p, t⟩ hpt
      have hp : |p.1| < ε := hpt.1
      have hmap : ContDiffAt ℝ ∞
          (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 * q.2)) (p, t) :=
        (contDiff_fst.comp contDiff_fst).contDiffAt.prodMk
          ((contDiff_snd.comp contDiff_fst).mul contDiff_snd).contDiffAt
      exact ((contDiffAt_uncompB hBh (p := (p.1, p.2 * t)) hp i).comp (p, t) hmap).contDiffWithinAt
    exact hker.parametric_intervalIntegral hU_open
  unfold Hstrip
  exact (contDiffOn_fst.mul hterm1).add (contDiffOn_snd.mul hterm2)

lemma hasFDerivAt_Hstrip {ε : ℝ} {Ah Bh : ℝ × ℝ → Fin 5 → ℝ}
    (hAh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Ah w i) z)
    (hBh : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Bh w i) z)
    (hpde : ∀ i z, |z.1| < ε → |z.2| < 11 / 8 →
      fderiv ℝ (fun w => Bh w i) z (1, 0) =
        (1 - z.2 ^ 2) * fderiv ℝ (fun w => Ah w i) z (0, 1) + (1 / 3 : ℝ) * z.2 * Ah z i)
    {p : ℝ × ℝ} (hp : |p.1| < ε) (i : Fin 5) :
    HasFDerivAt (fun q => Hstrip Ah Bh q i)
      (uncompA Ah p i • ContinuousLinearMap.fst ℝ ℝ ℝ +
       uncompB Bh p i • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases p with ⟨x, y⟩
  have hx : |x| < ε := hp
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg x) hx
  -- Smoothness gives differentiability at `(x, y)`
  have hU_open : IsOpen {q : ℝ × ℝ | |q.1| < ε} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hdiff : DifferentiableAt ℝ (fun q => Hstrip Ah Bh q i) (x, y) :=
    ((contDiffOn_Hstrip hAh hBh i).contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
  -- Partial derivative in `y` equals `uncompB Bh (x, y) i`
  have hB_cont : Continuous (fun r : ℝ => uncompB Bh (x, r) i) :=
    continuous_iff_continuousAt.mpr fun r =>
      ((contDiffAt_uncompB hBh hx i).comp r
        (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  have hy_deriv : HasDerivAt (fun r => Hstrip Ah Bh (x, r) i) (uncompB Bh (x, y) i) y := by
    have heq : (fun r => Hstrip Ah Bh (x, r) i) =
        fun r => (∫ t in (0 : ℝ)..x, uncompA Ah (t, 0) i) + (∫ u in (0 : ℝ)..r, uncompB Bh (x, u) i) :=
      funext fun r => Hstrip_eq_integrals Ah Bh x r i
    rw [heq]
    have h2 : HasDerivAt (fun r => ∫ u in (0 : ℝ)..r, uncompB Bh (x, u) i) (uncompB Bh (x, y) i) y :=
      intervalIntegral.integral_hasDerivAt_right
        (hB_cont.intervalIntegrable 0 y)
        (hB_cont.stronglyMeasurableAtFilter volume (𝓝 y))
        hB_cont.continuousAt
    exact h2.const_add (∫ t in (0 : ℝ)..x, uncompA Ah (t, 0) i)
  -- Partial derivative in `x` equals `uncompA Ah (x, y) i`
  have hA0_contOn : ContinuousOn (fun t : ℝ => uncompA Ah (t, 0) i) (Ioo (-ε) ε) := fun t ht => by
    have hc : ContDiffAt ℝ ∞ ((fun q => uncompA Ah q i) ∘ fun r : ℝ => (r, (0 : ℝ))) t :=
      (contDiffAt_uncompA hAh (p := (t, 0)) (abs_lt.mpr ht) i).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    exact hc.continuousAt.continuousWithinAt
  have h0x_sub : [[(0 : ℝ), x]] ⊆ Ioo (-ε) ε := by
    intro t ht
    have hx' : -ε < x ∧ x < ε := abs_lt.mp hx
    rcases le_total (0 : ℝ) x with h | h
    · rw [uIcc_of_le h] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [uIcc_of_ge h] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hx1_deriv : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, uncompA Ah (u, 0) i)
      (uncompA Ah (x, 0) i) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hA0_contOn.mono h0x_sub).intervalIntegrable)
      (hA0_contOn.stronglyMeasurableAtFilter isOpen_Ioo x (abs_lt.mp hx))
      (hA0_contOn.continuousAt (Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2))
  have hB_cd1 : ContDiffOn ℝ 1
      (Function.uncurry fun t r : ℝ => uncompB Bh (t, r) i) (Ioo (-ε) ε ×ˢ [[(0 : ℝ), y]]) := by
    intro ⟨t, r⟩ htr
    exact ((contDiffAt_uncompB hBh (p := (t, r)) (abs_lt.mpr htr.1) i).of_le (by simp)).contDiffWithinAt
  have hx2_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2) hB_cd1
  have hB_dx_cont : Continuous (fun r : ℝ => fderiv ℝ (fun t : ℝ => uncompB Bh (t, r) i) x) := by
    have hcd : ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ => fderiv ℝ (fun w : ℝ × ℝ => uncompB Bh w i) q)
        {q : ℝ × ℝ | |q.1| < ε} := by
      have hcdB : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => uncompB Bh w i) {q : ℝ × ℝ | |q.1| < ε} :=
        fun q hq => (contDiffAt_uncompB hBh hq i).contDiffWithinAt
      exact hcdB.fderiv_of_isOpen hU_open le_rfl
    have heq_fd : ∀ r : ℝ, fderiv ℝ (fun t : ℝ => uncompB Bh (t, r) i) x =
        (fderiv ℝ (fun w : ℝ × ℝ => uncompB Bh w i) (x, r)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ) := fun r => by
      have h1 : HasFDerivAt (fun t : ℝ => (t, r)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
      have h2 : DifferentiableAt ℝ (fun w : ℝ × ℝ => uncompB Bh w i) (x, r) :=
        (contDiffAt_uncompB hBh hx i).differentiableAt (by simp)
      exact (h2.hasFDerivAt.comp x h1).fderiv
    simp_rw [heq_fd]
    have hcont_fd : Continuous (fun r : ℝ => fderiv ℝ (fun w : ℝ × ℝ => uncompB Bh w i) (x, r)) :=
      continuous_iff_continuousAt.mpr fun r =>
        (hcd.contDiffAt (hU_open.mem_nhds hx)).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp hcont_fd
  have hx2_val : (∫ r in (0 : ℝ)..y, fderiv ℝ (fun t : ℝ => uncompB Bh (t, r) i) x) 1 =
      uncompA Ah (x, y) i - uncompA Ah (x, 0) i := by
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      (hB_dx_cont.intervalIntegrable (μ := volume) 0 y)
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ r in (0 : ℝ)..y, fderiv ℝ (fun t : ℝ => uncompB Bh (t, r) i) x) = _
    rw [← hcomm]
    simp only [ContinuousLinearMap.apply_apply]
    have hpt : ∀ r : ℝ, fderiv ℝ (fun t : ℝ => uncompB Bh (t, r) i) x 1 =
        deriv (fun t : ℝ => uncompB Bh (t, r) i) x := fun _ => rfl
    simp_rw [hpt]
    have hftc_int : IntervalIntegrable (fun r : ℝ => deriv (fun t : ℝ => uncompB Bh (t, r) i) x)
        volume 0 y := by
      have hcont_d : Continuous (fun r : ℝ => deriv (fun t : ℝ => uncompB Bh (t, r) i) x) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hB_dx_cont
      exact hcont_d.intervalIntegrable 0 y
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => uncomp_cross_partial hAh hBh hpde hx i) hftc_int
  have hx_deriv : HasDerivAt (fun t => Hstrip Ah Bh (t, y) i) (uncompA Ah (x, y) i) x := by
    have heq : (fun t => Hstrip Ah Bh (t, y) i) =
        fun t => (∫ u in (0 : ℝ)..t, uncompA Ah (u, 0) i) + (∫ r in (0 : ℝ)..y, uncompB Bh (t, r) i) :=
      funext fun t => Hstrip_eq_integrals Ah Bh t y i
    rw [heq]
    have h2 : HasDerivAt (fun t => ∫ r in (0 : ℝ)..y, uncompB Bh (t, r) i)
        (uncompA Ah (x, y) i - uncompA Ah (x, 0) i) x := by
      rw [← hx2_val]
      exact hx2_fderiv.hasDerivAt
    convert hx1_deriv.add h2 using 1
    ring
  -- Assemble the full Fréchet derivative from `hdiff` and the two partial derivatives
  have h10 : fderiv ℝ (fun q => Hstrip Ah Bh q i) (x, y) (1, 0) = uncompA Ah (x, y) i := by
    have hcx : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt x hcx
    exact hcomp.unique hx_deriv
  have h01 : fderiv ℝ (fun q => Hstrip Ah Bh q i) (x, y) (0, 1) = uncompB Bh (x, y) i := by
    have hcy : HasDerivAt (fun r : ℝ => (x, r)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt y hcy
    exact hcomp.unique hy_deriv
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  have hdecomp : (u, v) = u • ((1 : ℝ), 0) + v • ((0 : ℝ), 1) := by ext <;> simp
  conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, h10, h01]
  simp [smul_eq_mul]
  ring

/-! ### Stage 3: Global diffeomorphism `Φ : ℝ² → (-ε, ε) × ℝ` and main theorems -/

def stripMap (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((ε / 2) * Real.tanh p.1, (ε / 2)⁻¹ ^ 3 * (Real.cosh p.1) ^ 6 * p.2)

lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
      div_lt_one (Real.cosh_pos x), Real.abs_sinh]
  simpa [Real.cosh_abs] using Real.sinh_lt_cosh |x|

lemma abs_stripMap_fst_lt {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) : |(stripMap ε p).1| < ε := by
  simp only [stripMap]
  rw [abs_mul, abs_of_pos (by linarith : 0 < ε / 2)]
  calc (ε / 2) * |Real.tanh p.1| < (ε / 2) * 1 :=
        mul_lt_mul_of_pos_left (abs_tanh_lt_one p.1) (by linarith)
    _ < ε := by linarith

lemma contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have heq : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hq := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hq using 1
  have hcs : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x
    linarith [sq (Real.cosh x), sq (Real.sinh x)]
  rw [hcs]

lemma contDiff_stripMap (ε : ℝ) : ContDiff ℝ ∞ (stripMap ε) := by
  unfold stripMap
  exact (contDiff_const.mul (contDiff_tanh.comp contDiff_fst)).prodMk
    ((contDiff_const.mul ((Real.contDiff_cosh.comp contDiff_fst).pow 6)).mul contDiff_snd)

end Wave3.Width.GlobalFive

namespace Wave3.Width

open Finset
open scoped ContDiff
open Wave3.Width.CK Wave3.Width.GlobalFive

/-- **Gromov 44 (`p = 3`) resolved: `l = 5` is achievable globally on `ℝ²`.** -/
theorem five : Five := by
  obtain ⟨ε, Ah, Bh, hε, hAh, hBh, halg, hpde⟩ := exists_ck_solution
  let H : (ℝ × ℝ) → V := fun p i => Hstrip Ah Bh (stripMap ε p) i
  have hU_open : IsOpen {q : ℝ × ℝ | |q.1| < ε} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hH_smooth : ContDiff ℝ ∞ H := by
    rw [contDiff_pi]
    intro i
    exact (contDiffOn_Hstrip hAh hBh i).comp_contDiff (contDiff_stripMap ε)
      (fun p => abs_stripMap_fst_lt hε p)
  refine ⟨H, hH_smooth, fun x y u v => ?_⟩
  let p : ℝ × ℝ := (x, y)
  let q : ℝ × ℝ := stripMap ε p
  have hq : |q.1| < ε := abs_stripMap_fst_lt hε p
  have hPhi_diff : DifferentiableAt ℝ (stripMap ε) p :=
    (contDiff_stripMap ε).contDiffAt.differentiableAt (by simp)
  let dPhi : ℝ × ℝ := fderiv ℝ (stripMap ε) p (u, v)
  have hdPhi_fst : dPhi.1 = u * ((ε / 2) / (Real.cosh x) ^ 2) := by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => (stripMap ε w).1)
        (((ε / 2) / (Real.cosh x) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have ht : HasDerivAt (fun t : ℝ => (ε / 2) * Real.tanh t)
          ((ε / 2) / (Real.cosh x) ^ 2) x :=
        ((hasDerivAt_tanh x).const_mul (ε / 2)).congr_deriv (by ring)
      have hcomp := ht.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      change HasFDerivAt ((fun t : ℝ => (ε / 2) * Real.tanh t) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) _ p
      refine hcomp.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
      simp [mul_comm]
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => (stripMap ε w).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (stripMap ε) p)) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hPhi_diff.hasFDerivAt
    have heq := congrArg (fun L => L (u, v)) (h2.unique h1)
    simpa [dPhi, mul_comm] using heq
  have hHi_deriv : ∀ i : Fin 5,
      fderiv ℝ H p (u, v) i = dPhi.1 * uncompA Ah q i + dPhi.2 * uncompB Bh q i := by
    intro i
    have hcomp := (hasFDerivAt_Hstrip hAh hBh hpde hq i).comp p hPhi_diff.hasFDerivAt
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt.comp p
      (hH_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have heq := congrArg (fun L => L (u, v)) (hproj.unique hcomp)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at heq
    rw [heq]
    simp [dPhi]
    ring
  change ∑ i : Fin 5, (fderiv ℝ H p (u, v) i) ^ 3 = y * u ^ 3
  simp_rw [hHi_deriv]
  obtain ⟨hA3, hA2B, hAB2, hB3⟩ := uncomp_alg halg hq
  have hexpand : ∑ i : Fin 5, (dPhi.1 * uncompA Ah q i + dPhi.2 * uncompB Bh q i) ^ 3 =
      dPhi.1 ^ 3 * (∑ i : Fin 5, (uncompA Ah q i) ^ 3) +
      3 * dPhi.1 ^ 2 * dPhi.2 * (∑ i : Fin 5, (uncompA Ah q i) ^ 2 * uncompB Bh q i) +
      3 * dPhi.1 * dPhi.2 ^ 2 * (∑ i : Fin 5, uncompA Ah q i * (uncompB Bh q i) ^ 2) +
      dPhi.2 ^ 3 * (∑ i : Fin 5, (uncompB Bh q i) ^ 3) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [hexpand, hA3, hA2B, hAB2, hB3]
  simp only [mul_zero, add_zero]
  rw [hdPhi_fst]
  have hq2 : q.2 = (ε / 2)⁻¹ ^ 3 * (Real.cosh x) ^ 6 * y := rfl
  rw [hq2]
  have hε2 : (ε / 2 : ℝ) ≠ 0 := by linarith
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hε2, hch]

/-- **Exact minimum power width of `y (dx)³` globally on `ℝ²` is `5`.** -/
theorem minimum_whole_plane :
    IsLeast {q : ℕ | ∃ H : (ℝ × ℝ) → (Fin q → ℝ), ContDiff ℝ ∞ H ∧
      ∀ x y u v : ℝ, ∑ i, (fderiv ℝ H (x, y) (u, v) i) ^ 3 = y * u ^ 3} 5 := by
  refine ⟨five, ?_⟩
  rintro q ⟨H, hH, hid⟩
  have hstrip : HigherOrderPDE.Waring.Cone.Strip 3 H := fun x c _ =>
    ⟨hH.contDiffAt, fun b => by
      simpa [HigherOrderPDE.Waring.Exact.Lower.powerSum] using hid x c 1 b⟩
  exact HigherOrderPDE.Waring.Cone.lower hstrip (by norm_num)

end Wave3.Width
