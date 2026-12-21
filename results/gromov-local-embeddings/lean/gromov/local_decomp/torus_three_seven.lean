module

public import gromov.local_decomp.flat_germ_three
public import gromov.local_decomp.torus_obstruct
public import gromov.local_decomp.torus_perturb
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
Gromov's `T³ → ℝ⁷` Flat Torus Perturbation Problem (Item 4, p. 5) — Symmetry Threshold,
Global `S¹`-Equivariant Flat Torus with Zero Adjoint Kernel, and Sharp Obstructions:

1. **Global smooth real-analytic non-planar `S¹`-equivariant flat torus `coneTorus37 : Torus 3 → R 7`**:
   - Descends directly from `FlatGermThree.coneTorus37Coord` to `Torus 3`.
   - `coneTorus37_smooth : SmoothMap 3 coneTorus37`
   - `coneTorus37_flat : same (metric coneTorus37) (Torus.flatTorusMetric 3)`
   - `coneTorus37_nonplanar`: image lies in no affine hyperplane of `ℝ⁷`.
2. **General Multiplier → Adjoint-Kernel Vanishing Bridge (`multiplier_annihilates_adjointKernel`)**:
   - For ANY smooth `f : ℝⁿ → ℝ^q`, ANY multiplier `w ∈ coeffs n q k ∩ ideal n q`, and ANY
     `AdjointKernel f E`, `∀ x i j, denom w k (jet k f x) * E x i j = 0`.
3. **Vanishing of Adjoint Kernels & Dense-Open Universal Regularity on `coneTorus37`**:
   - Using real-analyticity of `x ↦ denom multiplier37 8 (jet 8 coneTorus37Coord x)` and its
     nonvanishing at `0`, `{x | denom ≠ 0}` is open and dense in `ℝ³`.
   - `coneTorus37_no_adjoint_kernel : ¬ ∃ E, AdjointKernel coneTorus37Coord E`
   - `coneTorus37_no_periodic_adjoint_kernel : ¬ ∃ E, PeriodicAdjointKernel coneTorus37Coord E`
   - `coneTorus37_universal_regular_dense_open`: the universal regularity locus on `Torus 3`
     is open, dense, and contains `Torus.expMap 3 0`.
4. **Sharp Symmetry Obstructions for Flat Tori in `ℝ⁷`**:
   - `product_flat_torus_obstructed`: every smooth split/product map `ℝ³ → ℝ^q`
     (splitting target coordinates between `(x₀, x₁)` and `x₂`, e.g., `T² × S¹ → ℝ^a × ℝ^b`)
     admits a nontrivial `PeriodicAdjointKernel`.
   - `t2_equivariant_flat_torus_obstructed` & `t2_equivariant_flat_torus_periodic_obstructed`:
     EVERY smooth flat `T²`-equivariant immersion `ℝ³ → ℝ⁷` admits a nontrivial `AdjointKernel`
     (and a `PeriodicAdjointKernel` whenever it is `2π`-periodic in `x₀`).
   Together with `coneTorus37`, this pinpoints the exact symmetry threshold for adjoint-kernel
   obstructions on flat 3-tori in `ℝ⁷`: `T²`-equivariance always forces a nontrivial adjoint kernel,
   while breaking down to `S¹`-equivariance eliminates all smooth adjoint kernels.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix BigOperators
open Filter Metric Set Topology MvPolynomial
open Gromov Gromov.Jets Gromov.Universal Gromov.Targets Gromov.Nash
open Gromov.LocalDecomp.Multiplier37 Gromov.LocalDecomp.FlatGermThree

namespace Gromov.LocalDecomp.TorusThreeSeven

-- ============================================================================
-- Section 1: Global Smooth Flat Non-Planar Torus `coneTorus37 : Torus 3 → R 7`
-- ============================================================================

def zrTorus (p : Torus 3) : Fin 3 → ℝ
  | 0 => (p.coord 0 : ℂ).re
  | 1 => -(p.coord 1 : ℂ).im
  | 2 => (-3 / 5 : ℝ) * (p.coord 2 : ℂ).re + (4 / 5 : ℝ) * (p.coord 2 : ℂ).im

def ziTorus (p : Torus 3) : Fin 3 → ℝ
  | 0 => (p.coord 0 : ℂ).im
  | 1 => (p.coord 1 : ℂ).re
  | 2 => (-4 / 5 : ℝ) * (p.coord 2 : ℂ).re + (-3 / 5 : ℝ) * (p.coord 2 : ℂ).im

def wrTorus (p : Torus 3) : Fin 3 → ℝ
  | 0 => (6 / 7 : ℝ) * zrTorus p 0 + (3 / 7 : ℝ) * zrTorus p 1 + (2 / 7 : ℝ) * zrTorus p 2
  | 1 => (-3 / 7 : ℝ) * zrTorus p 0 + (2 / 7 : ℝ) * zrTorus p 1 + (6 / 7 : ℝ) * zrTorus p 2
  | 2 => (2 / 7 : ℝ) * zrTorus p 0 + (-6 / 7 : ℝ) * zrTorus p 1 + (3 / 7 : ℝ) * zrTorus p 2

def wiTorus (p : Torus 3) : Fin 3 → ℝ
  | 0 => (6 / 7 : ℝ) * ziTorus p 0 + (3 / 7 : ℝ) * ziTorus p 1 + (2 / 7 : ℝ) * ziTorus p 2
  | 1 => (-3 / 7 : ℝ) * ziTorus p 0 + (2 / 7 : ℝ) * ziTorus p 1 + (6 / 7 : ℝ) * ziTorus p 2
  | 2 => (2 / 7 : ℝ) * ziTorus p 0 + (-6 / 7 : ℝ) * ziTorus p 1 + (3 / 7 : ℝ) * ziTorus p 2

def u0Torus (p : Torus 3) : ℝ := wrTorus p 0
def u1Torus (p : Torus 3) : ℝ := wiTorus p 0
def rhoTorus (p : Torus 3) : ℝ := Real.sqrt (u0Torus p * u0Torus p + u1Torus p * u1Torus p)

/-- Global smooth, real-analytic, non-planar flat isometric immersion `T³ → ℝ⁷`. -/
def coneTorus37 (p : Torus 3) : R 7
  | 0 => (1 / 2 : ℝ) * (u0Torus p * u0Torus p - u1Torus p * u1Torus p) * (rhoTorus p)⁻¹
  | 1 => (u0Torus p * u1Torus p) * (rhoTorus p)⁻¹
  | 2 => (Real.sqrt 3 / 2 : ℝ) * rhoTorus p
  | 3 => wrTorus p 1
  | 4 => wiTorus p 1
  | 5 => wrTorus p 2
  | 6 => wiTorus p 2

lemma zrTorus_expMap (x : R 3) (k : Fin 3) : zrTorus (Torus.expMap 3 x) k = zrReal x k := by
  fin_cases k <;>
    simp [zrTorus, zrReal, Torus.expMap, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma ziTorus_expMap (x : R 3) (k : Fin 3) : ziTorus (Torus.expMap 3 x) k = ziReal x k := by
  fin_cases k <;>
    simp [ziTorus, ziReal, Torus.expMap, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma wrTorus_expMap (x : R 3) (k : Fin 3) : wrTorus (Torus.expMap 3 x) k = wrReal x k := by
  fin_cases k <;> simp [wrTorus, wrReal, zrTorus_expMap]

lemma wiTorus_expMap (x : R 3) (k : Fin 3) : wiTorus (Torus.expMap 3 x) k = wiReal x k := by
  fin_cases k <;> simp [wiTorus, wiReal, ziTorus_expMap]

theorem coneTorus37_expMap_eq (x : R 3) :
    coneTorus37 (Torus.expMap 3 x) = coneTorus37Coord x := by
  funext r
  fin_cases r <;>
    simp [coneTorus37, coneTorus37Coord, u0Torus, u1Torus, rhoTorus,
      u0Real, u1Real, rho2Real, rhoReal, invRhoReal, wrTorus_expMap, wiTorus_expMap]

theorem coneTorus37_localMap_eq (c : Chart 3 (Torus 3)) :
    localMap coneTorus37 c = coneTorus37Coord := by
  obtain ⟨a, ha⟩ := c.property
  funext x
  change coneTorus37 (c.val.symm x) = coneTorus37Coord x
  rw [← ha]
  exact coneTorus37_expMap_eq x

theorem coneTorus37_smooth : SmoothMap 3 coneTorus37 := by
  intro c
  rw [coneTorus37_localMap_eq c]
  exact coneTorus37Coord_smooth.contDiffOn

theorem coneTorus37_flat : same (metric coneTorus37) (Torus.flatTorusMetric 3) := by
  intro c x _
  rw [TorusPerturb.flatTorusMetric_eq_flatMetric c x]
  change phi (localMap coneTorus37 c) x = Torus.flatMetric 3
  rw [coneTorus37_localMap_eq c]
  exact coneTorus37Coord_flat x

lemma coneTorus37Coord_periodic : Torus.Periodic coneTorus37Coord := by
  intro x i
  rw [← coneTorus37_expMap_eq, ← coneTorus37_expMap_eq]
  congr 1
  refine Torus.ext (funext fun j => ?_)
  change Circle.exp (x j + (2 * Real.pi) * basisVector i j) = Circle.exp (x j)
  by_cases hij : j = i
  · subst hij
    have h2pi : Circle.exp (2 * Real.pi) = 1 := by
      ext
      simp [Circle.coe_exp, Complex.exp_two_pi_mul_I]
    simp only [basisVector, Pi.single_eq_same, mul_one, Circle.exp_add, h2pi]
  · simp [basisVector, Pi.single_eq_of_ne hij]

/-- Diagonal `S¹`-equivariance of `coneTorus37Coord` under `x ↦ x + (t, t, t)`:
`(f₀, f₁)` rotates by `2t`, `f₂` is invariant, and `(f₃, f₄), (f₅, f₆)` rotate by `t`. -/
lemma coneTorus37Coord_diag_shift (x : R 3) (t : ℝ) :
    let y : R 3 := fun i => x i + t
    coneTorus37Coord y 0 = Real.cos (2 * t) * coneTorus37Coord x 0 - Real.sin (2 * t) * coneTorus37Coord x 1 ∧
    coneTorus37Coord y 1 = Real.sin (2 * t) * coneTorus37Coord x 0 + Real.cos (2 * t) * coneTorus37Coord x 1 ∧
    coneTorus37Coord y 2 = coneTorus37Coord x 2 ∧
    coneTorus37Coord y 3 = Real.cos t * coneTorus37Coord x 3 - Real.sin t * coneTorus37Coord x 4 ∧
    coneTorus37Coord y 4 = Real.sin t * coneTorus37Coord x 3 + Real.cos t * coneTorus37Coord x 4 ∧
    coneTorus37Coord y 5 = Real.cos t * coneTorus37Coord x 5 - Real.sin t * coneTorus37Coord x 6 ∧
    coneTorus37Coord y 6 = Real.sin t * coneTorus37Coord x 5 + Real.cos t * coneTorus37Coord x 6 := by
  intro y
  have hz (k : Fin 3) :
      zrReal y k = Real.cos t * zrReal x k - Real.sin t * ziReal x k ∧
      ziReal y k = Real.sin t * zrReal x k + Real.cos t * ziReal x k := by
    fin_cases k
    · simp only [zrReal, ziReal, y, Real.cos_add, Real.sin_add]; constructor <;> ring
    · simp only [zrReal, ziReal, y, Real.cos_add, Real.sin_add]; constructor <;> ring
    · simp only [zrReal, ziReal, y, Real.cos_add, Real.sin_add]; constructor <;> ring
  have hw (k : Fin 3) :
      wrReal y k = Real.cos t * wrReal x k - Real.sin t * wiReal x k ∧
      wiReal y k = Real.sin t * wrReal x k + Real.cos t * wiReal x k := by
    fin_cases k <;>
      simp only [wrReal, wiReal, (hz 0).1, (hz 0).2, (hz 1).1, (hz 1).2, (hz 2).1, (hz 2).2] <;>
      constructor <;> ring
  have hrho2 : rho2Real y = rho2Real x := by
    unfold rho2Real u0Real u1Real
    rw [(hw 0).1, (hw 0).2]
    have hsc := Real.sin_sq_add_cos_sq t
    calc
      (Real.cos t * wrReal x 0 - Real.sin t * wiReal x 0) *
          (Real.cos t * wrReal x 0 - Real.sin t * wiReal x 0) +
        (Real.sin t * wrReal x 0 + Real.cos t * wiReal x 0) *
          (Real.sin t * wrReal x 0 + Real.cos t * wiReal x 0)
        = (wrReal x 0 * wrReal x 0 + wiReal x 0 * wiReal x 0) *
            (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = wrReal x 0 * wrReal x 0 + wiReal x 0 * wiReal x 0 := by rw [hsc, mul_one]
  have hrho : rhoReal y = rhoReal x := congrArg Real.sqrt hrho2
  have hinv : invRhoReal y = invRhoReal x := congrArg Inv.inv hrho
  refine ⟨?_, ?_, ?_, (hw 1).1, (hw 1).2, (hw 2).1, (hw 2).2⟩
  · change (1 / 2 : ℝ) * (u0Real y * u0Real y - u1Real y * u1Real y) * invRhoReal y = _
    rw [hinv, show u0Real y = Real.cos t * u0Real x - Real.sin t * u1Real x from (hw 0).1,
      show u1Real y = Real.sin t * u0Real x + Real.cos t * u1Real x from (hw 0).2,
      Real.cos_two_mul, Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq t
    have hcos2 : 2 * Real.cos t ^ 2 - 1 = Real.cos t ^ 2 - Real.sin t ^ 2 := by linarith
    rw [hcos2]
    change _ = _ * ((1 / 2 : ℝ) * (u0Real x * u0Real x - u1Real x * u1Real x) * invRhoReal x) -
      _ * (u0Real x * u1Real x * invRhoReal x)
    ring
  · change (u0Real y * u1Real y) * invRhoReal y = _
    rw [hinv, show u0Real y = Real.cos t * u0Real x - Real.sin t * u1Real x from (hw 0).1,
      show u1Real y = Real.sin t * u0Real x + Real.cos t * u1Real x from (hw 0).2,
      Real.cos_two_mul, Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq t
    have hcos2 : 2 * Real.cos t ^ 2 - 1 = Real.cos t ^ 2 - Real.sin t ^ 2 := by linarith
    rw [hcos2]
    change _ = _ * ((1 / 2 : ℝ) * (u0Real x * u0Real x - u1Real x * u1Real x) * invRhoReal x) +
      _ * (u0Real x * u1Real x * invRhoReal x)
    ring
  · change (Real.sqrt 3 / 2 : ℝ) * rhoReal y = (Real.sqrt 3 / 2 : ℝ) * rhoReal x
    rw [hrho]

/-- `coneTorus37 : T³ → ℝ⁷` is genuinely 7-dimensional (its image lies in no affine hyperplane). -/
theorem coneTorus37_nonplanar :
    ¬ ∃ (v : R 7) (c : ℝ), v ≠ 0 ∧ ∀ p : Torus 3, ∑ r : Fin 7, v r * coneTorus37 p r = c := by
  rintro ⟨v, c, hv_ne, hplane⟩
  have hcoord (x : R 3) : ∑ r : Fin 7, v r * coneTorus37Coord x r = c := by
    rw [← coneTorus37_expMap_eq x]
    exact hplane (Torus.expMap 3 x)
  have hshift (x : R 3) (t : ℝ) :
      v 0 * (Real.cos (2 * t) * coneTorus37Coord x 0 - Real.sin (2 * t) * coneTorus37Coord x 1) +
      v 1 * (Real.sin (2 * t) * coneTorus37Coord x 0 + Real.cos (2 * t) * coneTorus37Coord x 1) +
      v 2 * coneTorus37Coord x 2 +
      v 3 * (Real.cos t * coneTorus37Coord x 3 - Real.sin t * coneTorus37Coord x 4) +
      v 4 * (Real.sin t * coneTorus37Coord x 3 + Real.cos t * coneTorus37Coord x 4) +
      v 5 * (Real.cos t * coneTorus37Coord x 5 - Real.sin t * coneTorus37Coord x 6) +
      v 6 * (Real.sin t * coneTorus37Coord x 5 + Real.cos t * coneTorus37Coord x 6) = c := by
    have hs := coneTorus37Coord_diag_shift x t
    have hc := hcoord (fun i => x i + t)
    rw [Fin.sum_univ_seven] at hc
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2] at hc
    exact hc
  -- Step 1: Fourier extraction of frequency-2 component (`t = 0, π/2, π, 3π/2`) ⇒ `v 0 = v 1 = 0`!
  have hfreq2 (x : R 3) : v 0 * coneTorus37Coord x 0 + v 1 * coneTorus37Coord x 1 = 0 ∧
      v 2 * coneTorus37Coord x 2 = c := by
    have h0 := hshift x 0
    have hpi := hshift x Real.pi
    have hhalf := hshift x (Real.pi / 2)
    have h3half := hshift x (3 * Real.pi / 2)
    have h2half : 2 * (Real.pi / 2) = Real.pi := by ring
    have h23half : 2 * (3 * Real.pi / 2) = 3 * Real.pi := by ring
    have hcos3pi : Real.cos (3 * Real.pi) = -1 := by
      rw [show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    have hsin3pi : Real.sin (3 * Real.pi) = 0 := by
      rw [show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
    have hcos3h : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have hsin3h : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi,
      Real.cos_pi, Real.sin_pi, h2half, h23half, hcos3pi, hsin3pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hcos3h, hsin3h] at h0 hpi hhalf h3half
    constructor <;> linarith
  have hfreq2_rot : -v 0 * coneTorus37Coord 0 1 + v 1 * coneTorus37Coord 0 0 = 0 := by
    have hq := (hfreq2 (fun _ => Real.pi / 4)).1
    have hs := coneTorus37Coord_diag_shift 0 (Real.pi / 4)
    have h2q : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    have hy : (fun i : Fin 3 => (0 : R 3) i + Real.pi / 4) = fun _ => Real.pi / 4 := by
      funext i; simp
    rw [hy, h2q, Real.cos_pi_div_two, Real.sin_pi_div_two] at hs
    rw [hs.1, hs.2.1] at hq
    linarith
  have hv01 : v 0 = 0 ∧ v 1 = 0 := by
    have h00 := (hfreq2 0).1
    have h01 := hfreq2_rot
    have hsq_pos : 0 < coneTorus37Coord 0 0 ^ 2 + coneTorus37Coord 0 1 ^ 2 := by
      have hu0 : u0Real 0 = 24 / 35 := by simp [u0Real, wrReal, zrReal]; norm_num
      have hu1 : u1Real 0 = 1 / 5 := by simp [u1Real, wiReal, ziReal]; norm_num
      have hinv : invRhoReal 0 = 7 / 5 := by
        unfold invRhoReal; rw [rhoReal_zero_val]; norm_num
      have hc0 : coneTorus37Coord 0 0 = (1 / 2 : ℝ) * ((24 / 35) ^ 2 - (1 / 5) ^ 2) * (7 / 5) := by
        change (1 / 2 : ℝ) * (u0Real 0 * u0Real 0 - u1Real 0 * u1Real 0) * invRhoReal 0 = _
        rw [hu0, hu1, hinv]; ring
      have hc1 : coneTorus37Coord 0 1 = (24 / 35) * (1 / 5) * (7 / 5) := by
        change (u0Real 0 * u1Real 0) * invRhoReal 0 = _
        rw [hu0, hu1, hinv]
      rw [hc0, hc1]; norm_num
    have hsum : (v 0 ^ 2 + v 1 ^ 2) * (coneTorus37Coord 0 0 ^ 2 + coneTorus37Coord 0 1 ^ 2) = 0 := by
      nlinarith [sq_nonneg (v 0 * coneTorus37Coord 0 0 + v 1 * coneTorus37Coord 0 1),
        sq_nonneg (-v 0 * coneTorus37Coord 0 1 + v 1 * coneTorus37Coord 0 0)]
    have hvsq : v 0 ^ 2 + v 1 ^ 2 = 0 := (mul_eq_zero.mp hsum).resolve_right (ne_of_gt hsq_pos)
    exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
      by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
  -- Step 2: `v 2 * coneTorus37Coord x 2 = c` for all `x`, but `rhoReal 0 ≠ rhoReal (0, -π/2, 0)` ⇒ `v 2 = 0, c = 0`!
  have hv2c : v 2 = 0 ∧ c = 0 := by
    let x1 : R 3 := ![0, -Real.pi / 2, 0]
    have heq : v 2 * coneTorus37Coord 0 2 = v 2 * coneTorus37Coord x1 2 :=
      ((hfreq2 0).2).trans ((hfreq2 x1).2).symm
    have hne : coneTorus37Coord 0 2 ≠ coneTorus37Coord x1 2 := by
      intro h
      change (Real.sqrt 3 / 2 : ℝ) * rhoReal 0 = (Real.sqrt 3 / 2 : ℝ) * rhoReal x1 at h
      have hs3 : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
      have hr : rhoReal 0 = rhoReal x1 := mul_left_cancel₀ hs3 h
      have hr2 : rho2Real 0 = rho2Real x1 := by
        rw [← rhoReal_sq 0, ← rhoReal_sq x1, hr]
      have h0v : rho2Real 0 = 25 / 49 := by
        simp [rho2Real, u0Real, u1Real, wrReal, wiReal, zrReal, ziReal]; norm_num
      have h1v : rho2Real x1 = 1585 / 1225 := by
        have hsin : Real.sin (-Real.pi / 2) = -1 := by
          rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
        have hcos : Real.cos (-Real.pi / 2) = 0 := by
          rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
        simp [rho2Real, u0Real, u1Real, wrReal, wiReal, zrReal, ziReal, x1, hsin, hcos]
        norm_num
      rw [h0v, h1v] at hr2
      norm_num at hr2
    have hv2 : v 2 = 0 := by
      have : v 2 * (coneTorus37Coord 0 2 - coneTorus37Coord x1 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    have hc0 : c = 0 := by have := (hfreq2 0).2; rw [hv2, zero_mul] at this; exact this.symm
    exact ⟨hv2, hc0⟩
  -- Step 3: `v 3 * wr₁ + v 4 * wi₁ + v 5 * wr₂ + v 6 * wi₂ = 0` everywhere ⇒ `v 3 = v 4 = v 5 = v 6 = 0`!
  have hlin (x : R 3) :
      v 3 * wrReal x 1 + v 4 * wiReal x 1 + v 5 * wrReal x 2 + v 6 * wiReal x 2 = 0 := by
    have hc := hcoord x
    rw [Fin.sum_univ_seven, hv01.1, hv01.2, hv2c.1, hv2c.2] at hc
    simpa [coneTorus37Coord] using hc
  have ha1 : (-3 / 7 : ℝ) * v 3 + (2 / 7 : ℝ) * v 5 = 0 := by
    have h1 := hlin ![0, 0, 0]
    have h2 := hlin ![Real.pi, 0, 0]
    simp [wrReal, wiReal, zrReal, ziReal] at h1 h2
    linarith
  have ha2 : (-3 / 7 : ℝ) * v 4 + (2 / 7 : ℝ) * v 6 = 0 := by
    have h1 := hlin ![Real.pi / 2, 0, 0]
    have h2 := hlin ![-Real.pi / 2, 0, 0]
    have hsin : Real.sin (-Real.pi / 2) = -1 := by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hcos : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp [wrReal, wiReal, zrReal, ziReal, hsin, hcos] at h1 h2
    linarith
  have hb1 : (2 / 7 : ℝ) * v 3 + (-6 / 7 : ℝ) * v 5 = 0 := by
    have h1 := hlin ![0, Real.pi / 2, 0]
    have h2 := hlin ![0, -Real.pi / 2, 0]
    have hsin : Real.sin (-Real.pi / 2) = -1 := by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hcos : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp [wrReal, wiReal, zrReal, ziReal, hsin, hcos] at h1 h2
    linarith
  have hb2 : (2 / 7 : ℝ) * v 4 + (-6 / 7 : ℝ) * v 6 = 0 := by
    have h1 := hlin ![0, 0, 0]
    have h2 := hlin ![0, Real.pi, 0]
    simp [wrReal, wiReal, zrReal, ziReal] at h1 h2
    linarith
  have hv3 : v 3 = 0 := by linarith
  have hv4 : v 4 = 0 := by linarith
  have hv5 : v 5 = 0 := by linarith
  have hv6 : v 6 = 0 := by linarith
  apply hv_ne
  funext r
  fin_cases r
  · exact hv01.1
  · exact hv01.2
  · exact hv2c.1
  · exact hv3
  · exact hv4
  · exact hv5
  · exact hv6

-- ============================================================================
-- Section 2: General Bridge `multiplier_annihilates_adjointKernel`
-- ============================================================================

private lemma sum_symSlot_pair {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ p : SymSlot n,
      (if p.out.1 = p.out.2 then (1 / 2 : ℝ) else 1) * (g p.out.1 p.out.2 + g p.out.2 p.out.1)) =
    ∑ i : Fin n, ∑ j : Fin n, g i j := by
  have hprod : (∑ i : Fin n, ∑ j : Fin n, g i j) =
      ∑ x : Fin n × Fin n, g x.1 x.2 := (Fintype.sum_prod_type (fun x : Fin n × Fin n => g x.1 x.2)).symm
  rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (SymSlot n)))
    (g := fun x : Fin n × Fin n => Sym2.mk x.1 x.2) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp_out : s(p.out.1, p.out.2) = p := Quot.out_eq p
  by_cases hdiag : p.out.1 = p.out.2
  · simp only [hdiag, ↓reduceIte]
    have hp : s(p.out.2, p.out.2) = p := hdiag ▸ hp_out
    have hfib : Finset.univ.filter (fun x : Fin n × Fin n => Sym2.mk x.1 x.2 = p) =
        {(p.out.2, p.out.2)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      conv_lhs => rw [← hp]
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    rw [hfib, Finset.sum_singleton]
    ring
  · simp only [hdiag, ↓reduceIte, one_mul]
    have hne : (p.out.1, p.out.2) ≠ (p.out.2, p.out.1) := fun h => hdiag (Prod.mk.inj h).1
    have hfib : Finset.univ.filter (fun x : Fin n × Fin n => Sym2.mk x.1 x.2 = p) =
        {(p.out.1, p.out.2), (p.out.2, p.out.1)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      conv_lhs => rw [← hp_out]
      rw [Sym2.eq_iff]
    rw [hfib, Finset.sum_pair hne]

/-- **General Multiplier → Adjoint-Kernel Vanishing Bridge**:
for ANY smooth `f : ℝⁿ → ℝ^q`, ANY polynomial multiplier `w ∈ coeffs n q k ∩ ideal n q`,
and ANY smooth symmetric kernel `E` of the formal adjoint `L_f*`, `w(j^k f)` annihilates `E`
pointwise everywhere on `ℝⁿ`. -/
theorem multiplier_annihilates_adjointKernel {n q k : ℕ} {f : R n → R q} (hf : ContDiff ℝ ∞ f)
    {w : RingX n q} (hw_c : w ∈ coeffs n q k) (hw_i : w ∈ ideal n q)
    {E : R n → Mat n} (hE : AdjointKernel f E) :
    ∀ x : R n, ∀ i j : Fin n, denom w k (jet k f x) * E x i j = 0 := by
  let p0 : (Set.univ : Set (R n)) := ⟨0, trivial⟩
  let Z : RealChart.Fields p0 q := fields isOpen_univ p0 (fun _ => hf.contDiffAt)
  let M := Expr.fieldModel isOpen_univ Z
  let wgt (p : SymSlot n) : ℝ := if p.out.1 = p.out.2 then 1 / 2 else 1
  let eBase (p : SymSlot n) (y : (Set.univ : Set (R n))) : ℝ :=
    wgt p * E y.val p.out.1 p.out.2
  have heBase_sm (p : SymSlot n) : RealChart.Smooth p0 (eBase p) := by
    intro x
    have hfn : (fun y : R n => eBase p (RealChart.retract p0 y)) =
        fun y : R n => wgt p * E y p.out.1 p.out.2 := by
      funext y; simp [eBase, RealChart.retract]
    rw [hfn]
    have hE_ij : ContDiff ℝ ∞ (fun y : R n => E y p.out.1 p.out.2) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) p.out.2).comp
        ((contDiff_apply ℝ (fun _ : Fin n => R n) p.out.1).comp hE.1)
    exact (contDiff_const.mul hE_ij).contDiffAt
  let uSlot (s : Slot n) (x : (Set.univ : Set (R n))) : ℝ :=
    RealChart.lift p0 (eBase s.1) x s.2
  have huSlot_reg (p : SymSlot n) := RealChart.lift_regular (heBase_sm p) isOpen_univ
  have huSlot_sm (s : Slot n) : RealChart.Smooth p0 (uSlot s) := (huSlot_reg s.1).1 s.2
  have huSlot_deriv (i : Fin n) (s : Slot n) (x : (Set.univ : Set (R n))) :
      RealChart.partialD p0 i (uSlot s) x = uSlot (inc i s) x :=
    (huSlot_reg s.1).2 i s.2 x
  let evRow (row : Row n q) (x : (Set.univ : Set (R n))) : ℝ :=
    ∑ s ∈ row.support, (M.ev (row s)).val x * uSlot s x
  have hevRow_sm (row : Row n q) : RealChart.Smooth p0 (evRow row) := by
    have hsum : ∀ (S : Finset (Slot n)),
        RealChart.Smooth p0 (fun x => ∑ s ∈ S, (M.ev (row s)).val x * uSlot s x) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        intro x; simp only [Finset.sum_empty]; exact contDiffAt_const
      | insert a S ha ih =>
        have h1 : (fun x => ∑ s ∈ insert a S, (M.ev (row s)).val x * uSlot s x) =
            fun x => (M.ev (row a)).val x * uSlot a x + ∑ s ∈ S, (M.ev (row s)).val x * uSlot s x := by
          funext x; exact Finset.sum_insert ha
        rw [h1]
        exact (RealChart.frame isOpen_univ p0).good_add
          (fun x => (M.ev (row a)).val x * uSlot a x)
          (fun x => ∑ s ∈ S, (M.ev (row s)).val x * uSlot s x)
          ((RealChart.frame isOpen_univ p0).good_mul (M.ev (row a)).val (uSlot a)
            (M.ev (row a)).property (huSlot_sm a)) ih
    exact hsum row.support
  have hevRow_zero (x : (Set.univ : Set (R n))) : evRow 0 x = 0 := by simp [evRow]
  have hevRow_single (s : Slot n) (a : RingX n q) (x : (Set.univ : Set (R n))) :
      evRow (Finsupp.single s a) x = (M.ev a).val x * uSlot s x := by
    by_cases ha : a = 0
    · subst ha; simp [evRow, map_zero]
    · unfold evRow
      rw [Finset.sum_eq_single s]
      · rw [Finsupp.single_eq_same]
      · intro t _ hts
        simp only [Finsupp.single_apply, hts, ↓reduceIte, map_zero]
        change (0 : ℝ) * _ = 0; ring
      · intro hs
        exfalso
        exact hs (Finsupp.mem_support_iff.mpr (by simp [ha]))
  have hevRow_add (row₁ row₂ : Row n q) (x : (Set.univ : Set (R n))) :
      evRow (row₁ + row₂) x = evRow row₁ x + evRow row₂ x := by
    classical
    unfold evRow
    have hsub1 : row₁.support ⊆ row₁.support ∪ row₂.support := Finset.subset_union_left
    have hsub2 : row₂.support ⊆ row₁.support ∪ row₂.support := Finset.subset_union_right
    have hsub12 : (row₁ + row₂).support ⊆ row₁.support ∪ row₂.support := Finsupp.support_add
    rw [Finset.sum_subset hsub12 (fun s _ hs => by
          have hz : (row₁ + row₂) s = 0 := Finsupp.notMem_support_iff.mp hs
          rw [hz, map_zero]; change (0 : ℝ) * _ = 0; ring),
        Finset.sum_subset hsub1 (fun s _ hs => by
          have hz : row₁ s = 0 := Finsupp.notMem_support_iff.mp hs
          rw [hz, map_zero]; change (0 : ℝ) * _ = 0; ring),
        Finset.sum_subset hsub2 (fun s _ hs => by
          have hz : row₂ s = 0 := Finsupp.notMem_support_iff.mp hs
          rw [hz, map_zero]; change (0 : ℝ) * _ = 0; ring),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [add_apply, map_add]
    change ((M.ev (row₁ s)).val x + (M.ev (row₂ s)).val x) * uSlot s x = _
    ring
  have hevRow_smul (a : RingX n q) (row : Row n q) (x : (Set.univ : Set (R n))) :
      evRow (a • row) x = (M.ev a).val x * evRow row x := by
    classical
    unfold evRow
    rw [Finset.mul_sum]
    have hsub : (a • row).support ⊆ row.support := Finsupp.support_smul
    rw [Finset.sum_subset hsub (fun s _ hs => by
      have hz : (a • row) s = 0 := Finsupp.notMem_support_iff.mp hs
      rw [hz, map_zero]; change (0 : ℝ) * _ = 0; ring)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [smul_apply, smul_eq_mul, map_mul]
    change ((M.ev a).val x * (M.ev (row s)).val x) * uSlot s x = _
    ring
  have hevRow_sum {ι : Type} (S : Finset ι) (g : ι → Row n q) (x : (Set.univ : Set (R n))) :
      evRow (∑ t ∈ S, g t) x = ∑ t ∈ S, evRow (g t) x := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [hevRow_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hevRow_add, ih]
  have hevRow_next (i : Fin n) (row : Row n q) :
      ∀ x, evRow (next q i row) x = RealChart.partialD p0 i (evRow row) x := by
    induction row using Finsupp.induction_linear with
    | zero =>
      intro x
      rw [map_zero, hevRow_zero]
      have hz : evRow 0 = fun _ => (0 : ℝ) := funext hevRow_zero
      rw [hz]
      exact (congrFun ((RealChart.calculus p0).d_const i 0) x).symm
    | add row₁ row₂ h₁ h₂ =>
      intro x
      rw [map_add, hevRow_add, h₁ x, h₂ x]
      have hfn : evRow (row₁ + row₂) = fun y => evRow row₁ y + evRow row₂ y := funext (hevRow_add row₁ row₂)
      rw [hfn]
      exact ((RealChart.frame isOpen_univ p0).sum i (evRow row₁) (evRow row₂)
        (hevRow_sm row₁) (hevRow_sm row₂) x).symm
    | single s a =>
      intro x
      rw [next_single, hevRow_add, hevRow_single, hevRow_single]
      have hfn : evRow (Finsupp.single s a) = fun y => (M.ev a).val y * uSlot s y :=
        funext (hevRow_single s a)
      rw [hfn]
      change _ = (RealChart.calculus p0).d i (fun y => (M.ev a).val y * uSlot s y) x
      rw [(RealChart.frame isOpen_univ p0).product i (M.ev a).val (uSlot s)
        (M.ev a).property (huSlot_sm s) x]
      have hd_u : (RealChart.calculus p0).d i (uSlot s) x = uSlot (inc i s) x := huSlot_deriv i s x
      have hd_a : (RealChart.calculus p0).d i (M.ev a).val x = (M.ev (total q i a)).val x :=
        congrFun (congrArg Subtype.val (M.chain i a)) x
      rw [hd_u, hd_a]
  -- Step 2: `evRow (F n q r) x = adjointOp f E x.val r = 0`!
  have hev_U (r : Fin q) (j : Fin n) (y : (Set.univ : Set (R n))) :
      (M.ev (X (r, unitMI j))).val y = fderiv ℝ f y.val (basisVector j) r := by
    have hm := RealChart.model_U isOpen_univ (RealChart.underlying Z)
      (fun s => (Z s).property) r j y
    change ((RealChart.model isOpen_univ (RealChart.underlying Z) (fun s => (Z s).property)).ev
      (U r j)).val y = _
    rw [hm]
    unfold RealChart.partialD
    have hfn : (fun w : R n => RealChart.underlying Z r (RealChart.retract p0 w)) =
        fun w : R n => f w r := by
      funext w; simp [RealChart.underlying, Z, fields, RealChart.retract]
    rw [hfn]
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp
      y.val (hf.differentiable (by simp) y.val).hasFDerivAt).fderiv
    exact congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector j)) hproj
  have hevRow_F (r : Fin q) (x : (Set.univ : Set (R n))) : evRow (F n q r) x = 0 := by
    unfold F
    rw [hevRow_sum Finset.univ]
    have hterm (p : SymSlot n) (i j : Fin n) :
        evRow (summand r p i j) x =
          wgt p * fderiv ℝ (fun y => E y p.out.1 p.out.2 * fderiv ℝ f y (basisVector j) r)
            x.val (basisVector i) := by
      unfold summand
      rw [hevRow_next]
      have hfn : (fun y : R n => evRow (Finsupp.single (p, 0) (X (r, unitMI j))) (RealChart.retract p0 y)) =
          fun y : R n => wgt p * (E y p.out.1 p.out.2 * fderiv ℝ f y (basisVector j) r) := by
        funext y
        rw [hevRow_single, hev_U]
        dsimp only [uSlot]
        rw [RealChart.lift_zero (heBase_sm p) isOpen_univ]
        simp only [eBase, RealChart.retract, mem_univ, ↓reduceDIte]
        ring
      unfold RealChart.partialD
      rw [hfn]
      have hdiff : DifferentiableAt ℝ
          (fun y : R n => E y p.out.1 p.out.2 * fderiv ℝ f y (basisVector j) r) x.val := by
        have hE_sm : ContDiff ℝ ∞ (fun y : R n => E y p.out.1 p.out.2) :=
          (contDiff_apply ℝ (fun _ : Fin n => ℝ) p.out.2).comp
            ((contDiff_apply ℝ (fun _ : Fin n => R n) p.out.1).comp hE.1)
        have hf_sm : ContDiff ℝ ∞ (fun y : R n => fderiv ℝ f y (basisVector j) r) :=
          (contDiff_apply ℝ (fun _ : Fin q => ℝ) r).comp
            ((ContinuousLinearMap.apply ℝ (R q) (basisVector j)).contDiff.comp (hf.fderiv_right (by simp)))
        exact (hE_sm.mul hf_sm).differentiable (by simp) x.val
      rw [(hdiff.hasFDerivAt.const_mul (wgt p)).fderiv]
      rfl
    have hsum_eq :
        (∑ p : SymSlot n, evRow (summand r p p.out.1 p.out.2 + summand r p p.out.2 p.out.1) x) =
        adjointOp f E x.val r := by
      simp_rw [hevRow_add, hterm, ← mul_add]
      have hsym (p : SymSlot n) :
          fderiv ℝ (fun y => E y p.out.1 p.out.2 * fderiv ℝ f y (basisVector p.out.1) r)
            x.val (basisVector p.out.2) =
          fderiv ℝ (fun y => E y p.out.2 p.out.1 * fderiv ℝ f y (basisVector p.out.1) r)
            x.val (basisVector p.out.2) := by
        congr 2; funext y; rw [hE.2.1 y p.out.1 p.out.2]
      simp_rw [hsym]
      exact sum_symSlot_pair (fun i j =>
        fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) r) x.val (basisVector i))
    rw [hsum_eq]
    exact hE.2.2.2 x.val r
  -- Step 3: `evRow R x = 0` for ALL `R ∈ equations (F n q)`!
  have hevRow_wordD (r : Fin q) (l : List (Fin n)) : ∀ x, evRow (wordD q l (F n q r)) x = 0 := by
    induction l with
    | nil => exact hevRow_F r
    | cons i l ih =>
      -- Note `wordD q (i :: l) w = wordD q l (next q i w)`; let's prove for arbitrary `R` with `evRow R = 0`!
      have hgen : ∀ (m : List (Fin n)) (R : Row n q), (∀ x, evRow R x = 0) →
          ∀ x, evRow (wordD q m R) x = 0 := by
        intro m
        induction m with
        | nil => intro R hR x; exact hR x
        | cons a m ihm =>
          intro R hR x
          exact ihm (next q a R) (fun y => by
            rw [hevRow_next]
            have hz : evRow R = fun _ => (0 : ℝ) := funext hR
            rw [hz]
            exact congrFun ((RealChart.calculus p0).d_const a 0) y) x
      exact hgen (i :: l) (F n q r) (hevRow_F r)
  have hevRow_eqs (R : Row n q) (hR : R ∈ equations (F n q)) : ∀ x, evRow R x = 0 := by
    unfold equations at hR
    induction hR using Submodule.span_induction with
    | mem R h =>
      obtain ⟨r, l, rfl⟩ := h
      exact hevRow_wordD r l
    | zero => exact hevRow_zero
    | add R₁ R₂ _ _ h₁ h₂ =>
      intro x; rw [hevRow_add, h₁ x, h₂ x, add_zero]
    | smul a R _ hR =>
      intro x; rw [hevRow_smul, hR x, mul_zero]
  -- Step 4: Specialize to `w • valueRow q (Sym2.mk i j) ∈ equations (F n q)`!
  intro x i j
  let p : SymSlot n := Sym2.mk i j
  have hw_eqs : w • valueRow q p ∈ equations (F n q) := hw_i p
  have hz := hevRow_eqs (w • valueRow q p) hw_eqs ⟨x, trivial⟩
  rw [hevRow_smul, valueRow, hevRow_single, map_one] at hz
  change (M.ev w).val ⟨x, trivial⟩ * ((1 : ℝ) * uSlot (p, 0) ⟨x, trivial⟩) = 0 at hz
  rw [one_mul] at hz
  have hu0 : uSlot (p, 0) ⟨x, trivial⟩ = wgt p * E x p.out.1 p.out.2 :=
    RealChart.lift_zero (heBase_sm p) isOpen_univ ⟨x, trivial⟩
  rw [hu0] at hz
  have hE_eq : E x p.out.1 p.out.2 = E x i j := by
    have hp : Sym2.mk p.out.1 p.out.2 = Sym2.mk i j := Quot.out_eq p
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hE.2.1]
  have hdenom : denom w k (jet k f x) = (M.ev w).val ⟨x, trivial⟩ :=
    (Expr.read_weight (gather_reads isOpen_univ p0 ⟨x, trivial⟩ (fun _ => hf.contDiffAt) k)
      (weight_le_of_mem_coeffs hw_c)).trans (Expr.field_eval isOpen_univ Z w ⟨x, trivial⟩).symm
  rw [hE_eq, ← hdenom] at hz
  have hwgt_ne : wgt p ≠ 0 := by
    unfold wgt; split_ifs <;> norm_num
  have hre : (denom w k (jet k f x) * E x i j) * wgt p = 0 := by linarith
  exact (mul_eq_zero.mp hre).resolve_right hwgt_ne

-- ============================================================================
-- Section 3: Zero Adjoint Kernels & Dense-Open Universal Regularity on `coneTorus37`
-- ============================================================================

lemma denom_analytic {n q k : ℕ} {f : R n → R q} (hf : ContDiff ℝ ω f) (b : RingX n q) :
    ContDiff ℝ ω (fun x => denom b k (jet k f x)) := by
  have hjet : ContDiff ℝ ω (jet k f) :=
    contDiff_pi.mpr fun i => hf.iteratedFDeriv_right (i := i.val) (by simp)
  have hgather (t : Index n q) : ContDiff ℝ ω (fun x => gather k (jet k f x) t) :=
    ((ContinuousLinearMap.proj t.1 : R q →L[ℝ] ℝ).contDiff.comp
      (probe (F := R q) k (word_exists t.2).choose).contDiff).comp hjet
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hfn : (fun x => denom (C a) k (jet k f x)) = fun _ => a := by
      funext x; simp [denom]
    rw [hfn]; exact contDiff_const
  | add p₁ p₂ h₁ h₂ =>
    have hfn : (fun x => denom (p₁ + p₂) k (jet k f x)) =
        fun x => denom p₁ k (jet k f x) + denom p₂ k (jet k f x) := by
      funext x; exact map_add _ p₁ p₂
    rw [hfn]; exact h₁.add h₂
  | mul_X p t hp =>
    have hfn : (fun x => denom (p * X t) k (jet k f x)) =
        fun x => denom p k (jet k f x) * gather k (jet k f x) t := by
      funext x; simp [denom]
    rw [hfn]; exact hp.mul (hgather t)

theorem coneTorus37Coord_multiplier_dense_open :
    IsOpen {x : R 3 | denom multiplier37 8 (jet 8 coneTorus37Coord x) ≠ 0} ∧
    Dense {x : R 3 | denom multiplier37 8 (jet 8 coneTorus37Coord x) ≠ 0} := by
  let g : R 3 → ℝ := fun x => denom multiplier37 8 (jet 8 coneTorus37Coord x)
  have hg_an : ContDiff ℝ ω g := denom_analytic coneTorus37Coord_analytic multiplier37
  refine ⟨isOpen_ne_fun hg_an.continuous continuous_const, ?_⟩
  rw [Metric.dense_iff]
  intro x r hr
  by_contra hnone
  push Not at hnone
  have hzero : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hmem : y ∉ {z : R 3 | g z ≠ 0} := fun hz =>
      Set.eq_empty_iff_forall_notMem.mp hnone y ⟨hy, hz⟩
    simpa using hmem
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hg_an.analyticOnNhd isPreconnected_univ (mem_univ x) hzero
  exact coneTorus37Coord_multiplier_ne_zero (hall (mem_univ 0))

/-- **`coneTorus37Coord` admits NO smooth symmetric kernel of the formal adjoint `L_{f₀}*`**! -/
theorem coneTorus37_no_adjoint_kernel :
    ¬ ∃ E : R 3 → Mat 3, AdjointKernel coneTorus37Coord E := by
  rintro ⟨E, hE⟩
  have hann := multiplier_annihilates_adjointKernel coneTorus37Coord_smooth
    multiplier37_mem_coeffs multiplier37_mem_ideal_uncond hE
  obtain ⟨_, hdense⟩ := coneTorus37Coord_multiplier_dense_open
  obtain ⟨x₀, hx₀⟩ := hE.2.2.1
  apply hx₀
  funext i j
  have hE_cont : Continuous (fun x : R 3 => E x i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hE.1.continuous))
  have hclosed : IsClosed {x : R 3 | E x i j = 0} := isClosed_eq hE_cont continuous_const
  have hsub : {x : R 3 | denom multiplier37 8 (jet 8 coneTorus37Coord x) ≠ 0} ⊆
      {x : R 3 | E x i j = 0} := fun x hx =>
    (mul_eq_zero.mp (hann x i j)).resolve_left hx
  have huniv : {x : R 3 | E x i j = 0} = Set.univ := by
    rw [← hclosed.closure_eq]
    exact Set.eq_univ_of_subset (closure_mono hsub) hdense.closure_eq
  have : x₀ ∈ {x : R 3 | E x i j = 0} := by rw [huniv]; trivial
  exact this

/-- **`coneTorus37Coord` admits NO `2π`-periodic smooth symmetric adjoint kernel**! -/
theorem coneTorus37_no_periodic_adjoint_kernel :
    ¬ ∃ E : R 3 → Mat 3, PeriodicAdjointKernel coneTorus37Coord E :=
  fun ⟨E, hE, _⟩ => coneTorus37_no_adjoint_kernel ⟨E, hE⟩

lemma jet_periodic_shift {n k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} (hper : Torus.Periodic f) (m : Fin n → ℤ) (x : R n) :
    jet k f (fun i => x i + (m i : ℝ) * (2 * Real.pi)) = jet k f x := by
  let shift : R n := fun i => (m i : ℝ) * (2 * Real.pi)
  have hshift_eq : ∀ y : R n, f (y + shift) = f y := by
    have h1 (i : Fin n) (z : ℤ) : ∀ y : R n, f (y + ((z : ℝ) * (2 * Real.pi)) • basisVector i) = f y := by
      intro y
      induction z using Int.induction_on generalizing y with
      | zero => simp
      | succ k ih =>
        have hstep : y + ((((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) • basisVector i =
            (y + (((k : ℤ) : ℝ) * (2 * Real.pi)) • basisVector i) + (2 * Real.pi) • basisVector i := by
          funext j; simp [basisVector, Pi.single_apply]; split_ifs <;> ring
        rw [hstep, hper, ih]
      | pred k ih =>
        have hstep : (y + (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) • basisVector i) +
            (2 * Real.pi) • basisVector i =
            y + (((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) • basisVector i := by
          funext j; simp [basisVector, Pi.single_apply]; split_ifs <;> ring
        have hp := hper (y + (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) • basisVector i) i
        rw [hstep, ih] at hp
        exact hp.symm
    have hfold : ∀ (s : Finset (Fin n)) (y : R n),
        f (y + ∑ i ∈ s, ((m i : ℝ) * (2 * Real.pi)) • basisVector i) = f y := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro y; simp
      | insert a s ha ih =>
        intro y
        rw [Finset.sum_insert ha, add_left_comm,
          add_comm (((m a : ℝ) * (2 * Real.pi)) • basisVector a) _, h1 a (m a), ih]
    intro y
    have hs : shift = ∑ i : Fin n, ((m i : ℝ) * (2 * Real.pi)) • basisVector i := by
      funext j
      simp only [shift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVector, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    rw [hs]
    exact hfold Finset.univ y
  have hcomp : f = fun y => f (y + shift) := funext fun y => (hshift_eq y).symm
  funext j
  change iteratedFDeriv ℝ j.val f (x + shift) = iteratedFDeriv ℝ j.val f x
  conv_rhs => rw [hcomp]
  exact (iteratedFDeriv_comp_add_right (f := f) j.val shift x).symm

/-- **Open Dense Universal Regularity on `Torus 3`**:
the universal denominator `b` from `Gromov.Universal.denominator 3 7 (limit 3)` is nonvanishing
along `coneTorus37 : T³ → ℝ⁷` on an open dense subset of `Torus 3` containing `Torus.expMap 3 0`. -/
theorem coneTorus37_universal_regular_dense_open :
    ∃ b ∈ coeffs 3 7 (limit 3), b ∈ ideal 3 7 ∧
      (∀ p : Point 3 7 ℝ, 0 ≤ p b ∧ (p b = 0 ↔ Bad p (limit 3))) ∧
      let U : Set (Torus 3) :=
        {p | ∀ c : Chart 3 (Torus 3), ∀ x ∈ c.val.target, c.val.symm x = p →
          denom b (limit 3) (jet (limit 3) (localMap coneTorus37 c) x) ≠ 0}
      IsOpen U ∧ Dense U ∧ Torus.expMap 3 0 ∈ U := by
  obtain ⟨b, hb_c, hb_i, hb_p⟩ := denominator 3 7 (limit 3)
  refine ⟨b, hb_c, hb_i, hb_p, ?_⟩
  let V : Set (R 3) := {x : R 3 | denom b (limit 3) (jet (limit 3) coneTorus37Coord x) ≠ 0}
  have hV_open : IsOpen V :=
    isOpen_ne_fun ((denom_smooth b (limit 3)).continuous.comp
      (contDiff_iff_contDiffAt.mpr fun _ =>
        jet_smooth coneTorus37Coord_smooth.contDiffAt (limit 3)).continuous) continuous_const
  have hV_sub : {x : R 3 | denom multiplier37 8 (jet 8 coneTorus37Coord x) ≠ 0} ⊆ V :=
    fun x hx => universal_denom_ne_zero limit_three_ge_eight multiplier37_mem_coeffs
      multiplier37_mem_ideal_uncond hb_p coneTorus37Coord x hx
  have hV_dense : Dense V := coneTorus37Coord_multiplier_dense_open.2.mono hV_sub
  -- Any two lifts `x, y` of the same torus point have the exact same jet!
  have hjet_eq_of_exp {x y : R 3} (hxy : Torus.expMap 3 x = Torus.expMap 3 y) :
      jet (limit 3) coneTorus37Coord x = jet (limit 3) coneTorus37Coord y := by
    have hcoord (i : Fin 3) : ∃ m : ℤ, x i = y i + (m : ℝ) * (2 * Real.pi) := by
      have hi : Circle.exp (x i) = Circle.exp (y i) := congrFun (congrArg Torus.coord hxy) i
      have hsub : Circle.exp (x i - y i) = 1 := by rw [Circle.exp_sub, hi, div_self']
      have hce : Complex.exp ((x i - y i : ℝ) * Complex.I) = 1 := by
        rw [← Circle.coe_exp, hsub, Circle.coe_one]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hce
      refine ⟨m, ?_⟩
      have h2 : ((x i - y i : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hm
      have h3 : x i - y i = (m : ℝ) * (2 * Real.pi) := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
      linarith
    choose m hm using hcoord
    have hx : x = fun i => y i + (m i : ℝ) * (2 * Real.pi) := funext hm
    rw [hx]
    exact jet_periodic_shift coneTorus37Coord_periodic m y
  let U : Set (Torus 3) :=
    {p | ∀ c : Chart 3 (Torus 3), ∀ x ∈ c.val.target, c.val.symm x = p →
      denom b (limit 3) (jet (limit 3) (localMap coneTorus37 c) x) ≠ 0}
  have hU_iff (x : R 3) : Torus.expMap 3 x ∈ U ↔ x ∈ V := by
    constructor
    · intro hp
      let c := Torus.stdChart x
      have hx_tgt : x ∈ c.val.target := fun i => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h := hp c x hx_tgt rfl
      rwa [coneTorus37_localMap_eq c] at h
    · intro hx c y _ hcy
      rw [coneTorus37_localMap_eq c]
      obtain ⟨a, ha⟩ := c.property
      have hy_exp : Torus.expMap 3 y = Torus.expMap 3 x := by
        rw [← hcy, ← ha]; rfl
      rw [hjet_eq_of_exp hy_exp]
      exact hx
  refine ⟨?_, ?_, (hU_iff 0).mpr (hV_sub coneTorus37Coord_multiplier_ne_zero)⟩
  · -- Openness of `U` in `Torus 3`: around any `p ∈ U`, use `chartAt (R 3) p = angularChart (centerOf p)`!
    rw [isOpen_iff_mem_nhds]
    intro p hp
    let c := Torus.stdChart (Torus.centerOf p)
    have hp_src : p ∈ c.val.source := Torus.mem_angularChart_centerOf p
    have hW_open : IsOpen (c.val.source ∩ c.val ⁻¹' V) :=
      c.val.continuousOn_toFun.isOpen_inter_preimage c.val.open_source hV_open
    have hp_W : p ∈ c.val.source ∩ c.val ⁻¹' V := by
      refine ⟨hp_src, ?_⟩
      have hleft : Torus.expMap 3 (c.val p) = p := c.val.left_inv hp_src
      exact (hU_iff (c.val p)).mp (hleft.symm ▸ hp)
    refine Filter.mem_of_superset (hW_open.mem_nhds hp_W) fun q hq => ?_
    have hleft : Torus.expMap 3 (c.val q) = q := c.val.left_inv hq.1
    rw [← hleft]
    exact (hU_iff (c.val q)).mpr hq.2
  · -- Density of `U` in `Torus 3`: `Torus.expMap 3` is continuous and surjective!
    have hsurj : Function.Surjective (Torus.expMap 3) := fun p =>
      ⟨Torus.centerOf p, Torus.ext (funext fun i => Torus.circle_exp_arg (p.coord i))⟩
    have himg : Torus.expMap 3 '' V ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩; exact (hU_iff x).mpr hx
    intro p
    exact closure_mono himg ((Torus.continuous_expMap 3).range_subset_closure_image_dense hV_dense (hsurj p))

-- ============================================================================
-- Section 4: Sharp Symmetry Obstructions for Flat Tori in `ℝ⁷`
-- ============================================================================

/-- **Obstruction 1 — All Product / Split Flat Tori `T² × S¹ → ℝ^a × ℝ^b`**:
any smooth map `f : ℝ³ → ℝ^q` whose target coordinates split between `(x₀, x₁)` and `x₂`
(for arbitrary `q`, including all `T² × S¹ → ℝ⁴ × ℝ³ = ℝ⁷` and `T² × S¹ → ℝ⁵ × ℝ² = ℝ⁷`)
admits a nontrivial `2π`-periodic smooth symmetric kernel of `L_f*` (`offDiagConst 0 2`). -/
theorem product_flat_torus_obstructed {q : ℕ} (f : R 3 → R q) (hf : ContDiff ℝ ∞ f)
    (hsplit : ∀ r : Fin q,
      (∀ x y : R 3, x 0 = y 0 → x 1 = y 1 → f x r = f y r) ∨
      (∀ x y : R 3, x 2 = y 2 → f x r = f y r)) :
    ∃ E : R 3 → Mat 3, PeriodicAdjointKernel f E := by
  let E : R 3 → Mat 3 := TorusObstruct.offDiagConst 0 2
  have hcoord_proj (x : R 3) (j : Fin 3) (r : Fin q) :
      fderiv ℝ f x (basisVector j) r = fderiv ℝ (fun y => f y r) x (basisVector j) := by
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp
      x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector j)) hd).symm
  -- Helper: if `g : R 3 → ℝ` is constant along direction `k`, then `∂_k g = 0`!
  have hderiv_const_dir {g : R 3 → ℝ} (k : Fin 3)
      (hconst : ∀ x (t : ℝ), g (x + t • basisVector k) = g x) (x : R 3) :
      fderiv ℝ g x (basisVector k) = 0 := by
    by_cases hdiff : DifferentiableAt ℝ g x
    · have hline : HasDerivAt (fun t : ℝ => g (x + t • basisVector k))
          (fderiv ℝ g x (basisVector k)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x + t • basisVector k) (basisVector k) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basisVector k) |>.const_add x
        have hdiff' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • basisVector k) := by
          simpa using hdiff.hasFDerivAt
        exact hdiff'.comp_hasDerivAt 0 h1
      have h0 : HasDerivAt (fun t : ℝ => g (x + t • basisVector k)) 0 0 := by
        have hfn : (fun t : ℝ => g (x + t • basisVector k)) = fun _ => g x := funext (hconst x)
        rw [hfn]; exact hasDerivAt_const 0 (g x)
      exact hline.unique h0
    · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl
  refine ⟨E, ⟨contDiff_const, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro _ i j; simp only [E, TorusObstruct.offDiagConst]; congr 1; exact propext (by tauto)
  · refine ⟨0, fun h0 => ?_⟩
    have h1 := congrFun (congrFun h0 0) 2
    simp [E, TorusObstruct.offDiagConst] at h1
  · intro x r
    unfold adjointOp
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
    · have hE1 : ∀ y, E y i j = 1 := fun _ => by simp [E, TorusObstruct.offDiagConst, hij]
      have hfn : (fun y => E y i j * fderiv ℝ f y (basisVector j) r) =
          fun y => fderiv ℝ (fun w => f w r) y (basisVector j) := by
        funext y; rw [hE1 y, one_mul, hcoord_proj]
      rw [hfn]
      rcases hsplit r with h01 | h2
      · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hz : (fun y => fderiv ℝ (fun w => f w r) y (basisVector 2)) = fun _ => 0 :=
            funext fun y => hderiv_const_dir 2 (fun w t => h01 _ _ (by simp [basisVector]) (by simp [basisVector])) y
          rw [hz, fderiv_const_apply]; rfl
        · refine hderiv_const_dir 2 (fun w t => ?_) x
          have hshift : (fun z => f z r) = fun z => f (z + t • basisVector 2) r :=
            funext fun z => (h01 _ _ (by simp [basisVector]) (by simp [basisVector])).symm
          have hd : fderiv ℝ (fun z => f z r) (w + t • basisVector 2) =
              fderiv ℝ (fun z => f (z + t • basisVector 2) r) w :=
            (fderiv_comp_add_right (f := fun z => f z r) (x := w) (t • basisVector 2)).symm
          rw [hd, ← hshift]
      · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine hderiv_const_dir 0 (fun w t => ?_) x
          have hshift : (fun z => f z r) = fun z => f (z + t • basisVector 0) r :=
            funext fun z => (h2 _ _ (by simp [basisVector])).symm
          have hd : fderiv ℝ (fun z => f z r) (w + t • basisVector 0) =
              fderiv ℝ (fun z => f (z + t • basisVector 0) r) w :=
            (fderiv_comp_add_right (f := fun z => f z r) (x := w) (t • basisVector 0)).symm
          rw [hd, ← hshift]
        · have hz : (fun y => fderiv ℝ (fun w => f w r) y (basisVector 0)) = fun _ => 0 :=
            funext fun y => hderiv_const_dir 0 (fun w t => h2 _ _ (by simp [basisVector])) y
          rw [hz, fderiv_const_apply]; rfl
    · have hE0 : ∀ y, E y i j = 0 := fun _ => by simp [E, TorusObstruct.offDiagConst, hij]
      have hfn : (fun y => E y i j * fderiv ℝ f y (basisVector j) r) = fun _ => 0 := by
        funext y; rw [hE0 y, zero_mul]
      rw [hfn, fderiv_const_apply]; rfl

/-- Data of a general smooth `T²`-equivariant immersion `ℝ³ → ℝ⁷`:
under an orthogonal change of coordinates `Q ∈ O(7)`, the `T²`-action on `(x₁, x₂)` acts
by rotations on three orthogonal 2-planes with arbitrary frequency vectors `(a_k, b_k) ∈ ℝ²`,
arbitrary smooth radius/phase profiles `r_k(x₀), α_k(x₀)`, and an arbitrary 7th coordinate `h(x₀)`. -/
structure T2EquivariantData where
  Q : Matrix (Fin 7) (Fin 7) ℝ
  ortho : Qᵀ * Q = 1
  r : Fin 3 → ℝ → ℝ
  α : Fin 3 → ℝ → ℝ
  h : ℝ → ℝ
  a : Fin 3 → ℝ
  b : Fin 3 → ℝ
  r_smooth : ∀ k, ContDiff ℝ ∞ (r k)
  α_smooth : ∀ k, ContDiff ℝ ∞ (α k)
  h_smooth : ContDiff ℝ ∞ h

def t2EquivRaw (D : T2EquivariantData) (x : R 3) : R 7
  | 0 => D.r 0 (x 0) * Real.cos (D.α 0 (x 0) + D.a 0 * x 1 + D.b 0 * x 2)
  | 1 => D.r 0 (x 0) * Real.sin (D.α 0 (x 0) + D.a 0 * x 1 + D.b 0 * x 2)
  | 2 => D.r 1 (x 0) * Real.cos (D.α 1 (x 0) + D.a 1 * x 1 + D.b 1 * x 2)
  | 3 => D.r 1 (x 0) * Real.sin (D.α 1 (x 0) + D.a 1 * x 1 + D.b 1 * x 2)
  | 4 => D.r 2 (x 0) * Real.cos (D.α 2 (x 0) + D.a 2 * x 1 + D.b 2 * x 2)
  | 5 => D.r 2 (x 0) * Real.sin (D.α 2 (x 0) + D.a 2 * x 1 + D.b 2 * x 2)
  | 6 => D.h (x 0)

def t2EquivMap (D : T2EquivariantData) (x : R 3) : R 7 :=
  D.Q *ᵥ t2EquivRaw D x

private lemma t2EquivRaw_smooth (D : T2EquivariantData) : ContDiff ℝ ∞ (t2EquivRaw D) := by
  have hp (i : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => x i) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
  have hθ (k : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => D.α k (x 0) + D.a k * x 1 + D.b k * x 2) :=
    (((D.α_smooth k).comp (hp 0)).add (contDiff_const.mul (hp 1))).add (contDiff_const.mul (hp 2))
  refine contDiff_pi.mpr fun idx => ?_
  fin_cases idx
  · exact ((D.r_smooth 0).comp (hp 0)).mul (Real.contDiff_cos.comp (hθ 0))
  · exact ((D.r_smooth 0).comp (hp 0)).mul (Real.contDiff_sin.comp (hθ 0))
  · exact ((D.r_smooth 1).comp (hp 0)).mul (Real.contDiff_cos.comp (hθ 1))
  · exact ((D.r_smooth 1).comp (hp 0)).mul (Real.contDiff_sin.comp (hθ 1))
  · exact ((D.r_smooth 2).comp (hp 0)).mul (Real.contDiff_cos.comp (hθ 2))
  · exact ((D.r_smooth 2).comp (hp 0)).mul (Real.contDiff_sin.comp (hθ 2))
  · exact D.h_smooth.comp (hp 0)

private lemma phi_ortho_mulVec {n q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {f : R n → R q} (hf : ContDiff ℝ ∞ f) (x : R n) :
    phi (fun y => Q *ᵥ f y) x = phi f x := by
  let L : R q →L[ℝ] R q := LinearMap.toContinuousLinearMap Q.mulVecLin
  have hfd (i : Fin n) : fderiv ℝ (fun y => Q *ᵥ f y) x (basisVector i) =
      Q *ᵥ fderiv ℝ f x (basisVector i) := by
    have h := (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (fun M : R n →L[ℝ] R q => M (basisVector i)) h
  funext i j
  change dotProduct (fderiv ℝ (fun y => Q *ᵥ f y) x (basisVector i))
      (fderiv ℝ (fun y => Q *ᵥ f y) x (basisVector j)) =
    dotProduct (fderiv ℝ f x (basisVector i)) (fderiv ℝ f x (basisVector j))
  rw [hfd i, hfd j, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.mulVec_transpose, hQ, Matrix.transpose_one, Matrix.one_mulVec]

private lemma adjointOp_mulVec {n q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ)
    {f : R n → R q} (hf : ContDiff ℝ ∞ f) {E : R n → Mat n} (hE : ContDiff ℝ ∞ E)
    (x : R n) (r : Fin q) :
    adjointOp (fun y => Q *ᵥ f y) E x r = ∑ s : Fin q, Q r s * adjointOp f E x s := by
  let L : R q →L[ℝ] R q := LinearMap.toContinuousLinearMap Q.mulVecLin
  have hfd (y : R n) (j : Fin n) :
      fderiv ℝ (fun z => Q *ᵥ f z) y (basisVector j) r =
        ∑ s : Fin q, Q r s * fderiv ℝ f y (basisVector j) s := by
    have h := (L.hasFDerivAt.comp y (hf.differentiable (by simp) y).hasFDerivAt).fderiv
    have h1 : fderiv ℝ (fun z => Q *ᵥ f z) y (basisVector j) r =
        (L.comp (fderiv ℝ f y)) (basisVector j) r :=
      congrFun (congrArg (fun M : R n →L[ℝ] R q => M (basisVector j)) h) r
    simpa [L, Matrix.mulVec, dotProduct] using h1
  unfold adjointOp
  have hterm (i j : Fin n) :
      fderiv ℝ (fun y => E y i j * fderiv ℝ (fun z => Q *ᵥ f z) y (basisVector j) r) x (basisVector i) =
        ∑ s : Fin q, Q r s *
          fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) s) x (basisVector i) := by
    have hfn : (fun y => E y i j * fderiv ℝ (fun z => Q *ᵥ f z) y (basisVector j) r) =
        fun y => ∑ s : Fin q, Q r s * (E y i j * fderiv ℝ f y (basisVector j) s) := by
      funext y
      rw [hfd y j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hfn]
    have hsm (s : Fin q) : ContDiff ℝ ∞ (fun y => E y i j * fderiv ℝ f y (basisVector j) s) :=
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) j).comp
        ((contDiff_apply ℝ (fun _ : Fin n => R n) i).comp hE)).mul
        ((contDiff_apply ℝ (fun _ : Fin q => ℝ) s).comp
          ((ContinuousLinearMap.apply ℝ (R q) (basisVector j)).contDiff.comp (hf.fderiv_right (by simp))))
    have hd : HasFDerivAt (fun y => ∑ s : Fin q, Q r s * (E y i j * fderiv ℝ f y (basisVector j) s))
        (∑ s : Fin q, Q r s • fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) s) x) x :=
      HasFDerivAt.fun_sum fun s _ =>
        ((hsm s).differentiable (by simp) x).hasFDerivAt.const_mul (Q r s)
    rw [hd.fderiv]
    simp [smul_eq_mul]
  simp_rw [hterm]
  trans ∑ i : Fin n, ∑ s : Fin q, ∑ j : Fin n,
      Q r s * fderiv ℝ (fun y => E y i j * fderiv ℝ f y (basisVector j) s) x (basisVector i)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Shared core construction for `T²`-equivariant obstructions (gives both smooth and `2π`-periodic
versions simultaneously!). -/
private lemma t2_equivariant_core (D : T2EquivariantData)
    (hflat : ∀ x : R 3, phi (t2EquivMap D) x = Torus.flatMetric 3) :
    ∃ E : R 3 → Mat 3,
      AdjointKernel (t2EquivMap D) E ∧
      ((∀ x : R 3, t2EquivMap D (x + (2 * Real.pi) • basisVector 0) = t2EquivMap D x) →
        Torus.Periodic E) := by
  have hflat_raw : ∀ x : R 3, phi (t2EquivRaw D) x = Torus.flatMetric 3 := fun x => by
    rw [← phi_ortho_mulVec D.ortho (t2EquivRaw_smooth D) x]
    exact hflat x
  have hp_sm (i : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => x i) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
  have hα_sm (k : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => D.α k (x 0)) :=
    (D.α_smooth k).comp (hp_sm 0)
  have hr_sm (k : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => D.r k (x 0)) :=
    (D.r_smooth k).comp (hp_sm 0)
  have hθ_sm (k : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => D.α k (x 0) + D.a k * x 1 + D.b k * x 2) :=
    ((hα_sm k).add (contDiff_const.mul (hp_sm 1))).add (contDiff_const.mul (hp_sm 2))
  have hcos_sm (k : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)) :=
    Real.contDiff_cos.comp (hθ_sm k)
  have hsin_sm (k : Fin 3) : ContDiff ℝ ∞ (fun x : R 3 => Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)) :=
    Real.contDiff_sin.comp (hθ_sm k)
  -- Helper: compute `∂_1` and `∂_2` of `r_k(x₀) cos θ_k` and `r_k(x₀) sin θ_k`
  have hθ_deriv (k : Fin 3) (x : R 3) (j : Fin 3) :
      partial3 j (fun y => D.α k (y 0) + D.a k * y 1 + D.b k * y 2) x =
        match j with
        | 0 => deriv (D.α k) (x 0)
        | 1 => D.a k
        | 2 => D.b k := by
    have hd0 : partial3 j (fun y : R 3 => D.α k (y 0)) x = if j = 0 then deriv (D.α k) (x 0) else 0 :=
      partial3_coord_comp (D.α_smooth k) 0 j x
    have hd1 : partial3 j (fun y : R 3 => y 1) x = if j = 1 then 1 else 0 := by
      simpa using partial3_coord_comp contDiff_id 1 j x
    have hd2 : partial3 j (fun y : R 3 => y 2) x = if j = 2 then 1 else 0 := by
      simpa using partial3_coord_comp contDiff_id 2 j x
    simp only [partial3_add ((hα_sm k).add (contDiff_const.mul (hp_sm 1))) (contDiff_const.mul (hp_sm 2)),
      partial3_add (hα_sm k) (contDiff_const.mul (hp_sm 1)),
      partial3_const_mul _ (hp_sm 1), partial3_const_mul _ (hp_sm 2), hd0, hd1, hd2]
    fin_cases j <;> simp
  have hcos_deriv (k : Fin 3) (x : R 3) (j : Fin 3) :
      partial3 j (fun y => Real.cos (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x =
        -Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) *
          (match j with | 0 => deriv (D.α k) (x 0) | 1 => D.a k | 2 => D.b k) := by
    have hd := ((Real.hasDerivAt_cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)).comp_hasFDerivAt x
      ((hθ_sm k).differentiable (by simp) x).hasFDerivAt).fderiv
    have h1 : fderiv ℝ (fun y => Real.cos (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x (basisVector j) =
        (-Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) •
          fderiv ℝ (fun y => D.α k (y 0) + D.a k * y 1 + D.b k * y 2) x) (basisVector j) :=
      congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector j)) hd
    change fderiv ℝ (fun y => Real.cos (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x (basisVector j) = _
    rw [h1]
    change -Real.sin _ * partial3 j _ x = _
    rw [hθ_deriv]
  have hsin_deriv (k : Fin 3) (x : R 3) (j : Fin 3) :
      partial3 j (fun y => Real.sin (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x =
        Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) *
          (match j with | 0 => deriv (D.α k) (x 0) | 1 => D.a k | 2 => D.b k) := by
    have hd := ((Real.hasDerivAt_sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)).comp_hasFDerivAt x
      ((hθ_sm k).differentiable (by simp) x).hasFDerivAt).fderiv
    have h1 : fderiv ℝ (fun y => Real.sin (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x (basisVector j) =
        (Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) •
          fderiv ℝ (fun y => D.α k (y 0) + D.a k * y 1 + D.b k * y 2) x) (basisVector j) :=
      congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector j)) hd
    change fderiv ℝ (fun y => Real.sin (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x (basisVector j) = _
    rw [h1]
    change Real.cos _ * partial3 j _ x = _
    rw [hθ_deriv]
  have hraw_fderiv (x : R 3) (j : Fin 3) (idx : Fin 7) :
      fderiv ℝ (t2EquivRaw D) x (basisVector j) idx =
        partial3 j (fun y => t2EquivRaw D y idx) x := by
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) idx).hasFDerivAt.comp
      x ((t2EquivRaw_smooth D).differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector j)) hd).symm
  -- First derivatives along `j = 1, 2` for each block `k`
  have hraw_d12 (k : Fin 3) (j : Fin 3) (hj : j = 1 ∨ j = 2) (x : R 3) :
      let freq := if j = 1 then D.a k else D.b k
      partial3 j (fun y => D.r k (y 0) * Real.cos (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x =
        -freq * D.r k (x 0) * Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) ∧
      partial3 j (fun y => D.r k (y 0) * Real.sin (D.α k (y 0) + D.a k * y 1 + D.b k * y 2)) x =
        freq * D.r k (x 0) * Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) := by
    have hr0 : partial3 j (fun y : R 3 => D.r k (y 0)) x = 0 := by
      rw [partial3_coord_comp (D.r_smooth k) 0 j x]
      rcases hj with rfl | rfl <;> simp
    constructor
    · rw [partial3_mul (hr_sm k) (hcos_sm k)]
      dsimp only
      rw [hr0, zero_mul, zero_add, hcos_deriv]
      rcases hj with rfl | rfl <;> simp <;> ring
    · rw [partial3_mul (hr_sm k) (hsin_sm k)]
      dsimp only
      rw [hr0, zero_mul, zero_add, hsin_deriv]
      rcases hj with rfl | rfl <;> simp <;> ring
  have hraw_h_d12 (j : Fin 3) (hj : j = 1 ∨ j = 2) (x : R 3) :
      partial3 j (fun y => D.h (y 0)) x = 0 := by
    rw [partial3_coord_comp D.h_smooth 0 j x]
    rcases hj with rfl | rfl <;> simp
  -- Frequency `3 × 3` matrix `M`
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k =>
    match i with
    | 0 => D.a k ^ 2
    | 1 => D.b k ^ 2
    | 2 => D.a k * D.b k
  -- Flatness on `(1, 1), (2, 2), (1, 2)` yields `M *ᵥ (fun k => D.r k s ^ 2) = ![1, 1, 0]`!
  have hM_mul (s : ℝ) : M *ᵥ (fun k => D.r k s ^ 2) = ![1, 1, 0] := by
    let x : R 3 := ![s, 0, 0]
    have hx0 : x 0 = s := rfl
    have hphi_ij (i j : Fin 3) (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
        phi (t2EquivRaw D) x i j =
          ∑ k : Fin 3, (if i = 1 then D.a k else D.b k) * (if j = 1 then D.a k else D.b k) * D.r k s ^ 2 := by
      change (∑ idx : Fin 7, fderiv ℝ (t2EquivRaw D) x (basisVector i) idx *
        fderiv ℝ (t2EquivRaw D) x (basisVector j) idx) = _
      simp_rw [hraw_fderiv]
      rw [Fin.sum_univ_seven, Fin.sum_univ_three]
      change partial3 i (fun y => D.r 0 (y 0) * Real.cos _) x * partial3 j (fun y => D.r 0 (y 0) * Real.cos _) x +
        partial3 i (fun y => D.r 0 (y 0) * Real.sin _) x * partial3 j (fun y => D.r 0 (y 0) * Real.sin _) x +
        partial3 i (fun y => D.r 1 (y 0) * Real.cos _) x * partial3 j (fun y => D.r 1 (y 0) * Real.cos _) x +
        partial3 i (fun y => D.r 1 (y 0) * Real.sin _) x * partial3 j (fun y => D.r 1 (y 0) * Real.sin _) x +
        partial3 i (fun y => D.r 2 (y 0) * Real.cos _) x * partial3 j (fun y => D.r 2 (y 0) * Real.cos _) x +
        partial3 i (fun y => D.r 2 (y 0) * Real.sin _) x * partial3 j (fun y => D.r 2 (y 0) * Real.sin _) x +
        partial3 i (fun y => D.h (y 0)) x * partial3 j (fun y => D.h (y 0)) x = _
      rw [(hraw_d12 0 i hi x).1, (hraw_d12 0 j hj x).1, (hraw_d12 0 i hi x).2, (hraw_d12 0 j hj x).2,
        (hraw_d12 1 i hi x).1, (hraw_d12 1 j hj x).1, (hraw_d12 1 i hi x).2, (hraw_d12 1 j hj x).2,
        (hraw_d12 2 i hi x).1, (hraw_d12 2 j hj x).1, (hraw_d12 2 i hi x).2, (hraw_d12 2 j hj x).2,
        hraw_h_d12 i hi x, hraw_h_d12 j hj x, hx0]
      have hsc (k : Fin 3) := Real.sin_sq_add_cos_sq (D.α k s + D.a k * x 1 + D.b k * x 2)
      calc
        _ = (if i = 1 then D.a 0 else D.b 0) * (if j = 1 then D.a 0 else D.b 0) * D.r 0 s ^ 2 *
              (Real.sin (D.α 0 s + D.a 0 * x 1 + D.b 0 * x 2) ^ 2 +
               Real.cos (D.α 0 s + D.a 0 * x 1 + D.b 0 * x 2) ^ 2) +
            (if i = 1 then D.a 1 else D.b 1) * (if j = 1 then D.a 1 else D.b 1) * D.r 1 s ^ 2 *
              (Real.sin (D.α 1 s + D.a 1 * x 1 + D.b 1 * x 2) ^ 2 +
               Real.cos (D.α 1 s + D.a 1 * x 1 + D.b 1 * x 2) ^ 2) +
            (if i = 1 then D.a 2 else D.b 2) * (if j = 1 then D.a 2 else D.b 2) * D.r 2 s ^ 2 *
              (Real.sin (D.α 2 s + D.a 2 * x 1 + D.b 2 * x 2) ^ 2 +
               Real.cos (D.α 2 s + D.a 2 * x 1 + D.b 2 * x 2) ^ 2) := by ring
        _ = _ := by rw [hsc 0, hsc 1, hsc 2]; ring
    funext row
    fin_cases row
    · have h11 := congrFun (congrFun (hflat_raw x) 1) 1
      rw [hphi_ij 1 1 (Or.inl rfl) (Or.inl rfl)] at h11
      simpa [M, Matrix.mulVec, dotProduct, Torus.flatMetric, sq] using h11
    · have h22 := congrFun (congrFun (hflat_raw x) 2) 2
      rw [hphi_ij 2 2 (Or.inr rfl) (Or.inr rfl)] at h22
      simpa [M, Matrix.mulVec, dotProduct, Torus.flatMetric, sq] using h22
    · have h12 := congrFun (congrFun (hflat_raw x) 1) 2
      rw [hphi_ij 1 2 (Or.inl rfl) (Or.inr rfl)] at h12
      simpa [M, Matrix.mulVec, dotProduct, Torus.flatMetric] using h12
  -- Split on `M.det = 0` vs `M.det ≠ 0`!
  by_cases hdet : M.det = 0
  · -- Case 1: `M.det = 0` ⇒ constant symmetric `(1,2)`-plane kernel `E`!
    have hdetT : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hv_eq (k : Fin 3) : v 0 * D.a k ^ 2 + v 1 * D.b k ^ 2 + v 2 * (D.a k * D.b k) = 0 := by
      have hk := congrFun hv_zero k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.sum_univ_three, Pi.zero_apply] at hk
      linarith
    let E : R 3 → Mat 3 := fun _ i j =>
      match i, j with
      | 1, 1 => v 0 | 2, 2 => v 1 | 1, 2 => v 2 / 2 | 2, 1 => v 2 / 2 | _, _ => 0
    refine ⟨E, ⟨contDiff_const, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩
    · intro _ i j; fin_cases i <;> fin_cases j <;> rfl
    · refine ⟨0, fun h0 => hv_ne ?_⟩
      funext m
      have h11 := congrFun (congrFun h0 1) 1
      have h22 := congrFun (congrFun h0 2) 2
      have h12 := congrFun (congrFun h0 1) 2
      simp only [E, Pi.zero_apply] at h11 h22 h12
      have hv2 : v 2 = 0 := by linarith
      fin_cases m
      · exact h11
      · exact h22
      · exact hv2
    · intro x r
      unfold t2EquivMap
      rw [adjointOp_mulVec D.Q (t2EquivRaw_smooth D) contDiff_const]
      refine Finset.sum_eq_zero fun s _ => ?_
      suffices hraw0 : adjointOp (t2EquivRaw D) E x s = 0 by rw [hraw0, mul_zero]
      unfold adjointOp
      have hterm_const (i j : Fin 3) :
          fderiv ℝ (fun y => E y i j * fderiv ℝ (t2EquivRaw D) y (basisVector j) s) x (basisVector i) =
            E 0 i j * partial3 i (fun y => partial3 j (fun w => t2EquivRaw D w s) y) x := by
        have hfn : (fun y => E y i j * fderiv ℝ (t2EquivRaw D) y (basisVector j) s) =
            fun y => E 0 i j * partial3 j (fun w => t2EquivRaw D w s) y := by
          funext y; rw [hraw_fderiv]
        rw [hfn]
        exact congrFun (partial3_const_mul (E 0 i j)
          (partial3_smooth ((contDiff_apply ℝ (fun _ : Fin 7 => ℝ) s).comp (t2EquivRaw_smooth D)) j) i) x
      simp_rw [hterm_const]
      rw [Fin.sum_univ_three]
      simp_rw [Fin.sum_univ_three]
      simp only [E, zero_mul, zero_add, add_zero]
      have hblock (k : Fin 3) :
          (v 0 * partial3 1 (partial3 1 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
           v 2 / 2 * partial3 1 (partial3 2 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
           (v 2 / 2 * partial3 2 (partial3 1 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            v 1 * partial3 2 (partial3 2 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x) = 0) ∧
          (v 0 * partial3 1 (partial3 1 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
           v 2 / 2 * partial3 1 (partial3 2 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
           (v 2 / 2 * partial3 2 (partial3 1 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            v 1 * partial3 2 (partial3 2 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x) = 0) := by
        have hd2_cos (i j : Fin 3) (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
            partial3 i (partial3 j (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x =
              -(if i = 1 then D.a k else D.b k) * (if j = 1 then D.a k else D.b k) *
                D.r k (x 0) * Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) := by
          have hfn : partial3 j (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) =
              fun w => -(if j = 1 then D.a k else D.b k) * (D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) := by
            funext w; rw [(hraw_d12 k j hj w).1]; ring
          rw [hfn, partial3_const_mul _ ((hr_sm k).mul (hsin_sm k))]
          dsimp only
          rw [(hraw_d12 k i hi x).2]
          ring
        have hd2_sin (i j : Fin 3) (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
            partial3 i (partial3 j (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x =
              -(if i = 1 then D.a k else D.b k) * (if j = 1 then D.a k else D.b k) *
                D.r k (x 0) * Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) := by
          have hfn : partial3 j (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) =
              fun w => (if j = 1 then D.a k else D.b k) * (D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) := by
            funext w; rw [(hraw_d12 k j hj w).2]; ring
          rw [hfn, partial3_const_mul _ ((hr_sm k).mul (hcos_sm k))]
          dsimp only
          rw [(hraw_d12 k i hi x).1]
          ring
        constructor
        · rw [hd2_cos 1 1 (Or.inl rfl) (Or.inl rfl), hd2_cos 1 2 (Or.inl rfl) (Or.inr rfl),
            hd2_cos 2 1 (Or.inr rfl) (Or.inl rfl), hd2_cos 2 2 (Or.inr rfl) (Or.inr rfl)]
          simp only [↓reduceIte, show (2 : Fin 3) ≠ 1 by decide]
          linear_combination -(D.r k (x 0) * Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)) * hv_eq k
        · rw [hd2_sin 1 1 (Or.inl rfl) (Or.inl rfl), hd2_sin 1 2 (Or.inl rfl) (Or.inr rfl),
            hd2_sin 2 1 (Or.inr rfl) (Or.inl rfl), hd2_sin 2 2 (Or.inr rfl) (Or.inr rfl)]
          simp only [↓reduceIte, show (2 : Fin 3) ≠ 1 by decide]
          linear_combination -(D.r k (x 0) * Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)) * hv_eq k
      fin_cases s
      · exact (hblock 0).1
      · exact (hblock 0).2
      · exact (hblock 1).1
      · exact (hblock 1).2
      · exact (hblock 2).1
      · exact (hblock 2).2
      · change v 0 * partial3 1 (partial3 1 (fun w => D.h (w 0))) x +
          v 2 / 2 * partial3 1 (partial3 2 (fun w => D.h (w 0))) x +
          (v 2 / 2 * partial3 2 (partial3 1 (fun w => D.h (w 0))) x +
           v 1 * partial3 2 (partial3 2 (fun w => D.h (w 0))) x) = 0
        have h1 : partial3 1 (fun w => D.h (w 0)) = fun _ => 0 := funext (hraw_h_d12 1 (Or.inl rfl))
        have h2 : partial3 2 (fun w => D.h (w 0)) = fun _ => 0 := funext (hraw_h_d12 2 (Or.inr rfl))
        rw [h1, h2, partial3_const, partial3_const]; ring
  · -- Case 2: `M.det ≠ 0` ⇒ all radii `D.r k` are CONSTANT ⇒ explicit `(0, 1)`-coupled kernel `E`!
    have hr_sq_const (k : Fin 3) (s : ℝ) : D.r k s ^ 2 = D.r k 0 ^ 2 := by
      have hinv (t : ℝ) : (fun k => D.r k t ^ 2) = M⁻¹ *ᵥ ![1, 1, 0] := by
        rw [← hM_mul t, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
      exact congrFun ((hinv s).trans (hinv 0).symm) k
    have hr_const (k : Fin 3) (s : ℝ) : D.r k s = D.r k 0 := by
      by_cases h0 : D.r k 0 = 0
      · have hsq := hr_sq_const k s
        rw [h0, zero_pow (by decide)] at hsq
        rw [h0]; exact sq_eq_zero_iff.mp hsq
      · have hcont : Continuous (D.r k) := (D.r_smooth k).continuous
        have hpm : ∀ t, D.r k t = D.r k 0 ∨ D.r k t = -D.r k 0 := fun t =>
          sq_eq_sq_iff_eq_or_eq_neg.mp (hr_sq_const k t)
        by_contra hne
        have hneg : D.r k s = -D.r k 0 := (hpm s).resolve_left hne
        have hconn : IsConnected (Set.range (D.r k)) :=
          Set.image_univ (f := D.r k) ▸ isConnected_univ.image _ hcont.continuousOn
        have h0_mem : (0 : ℝ) ∈ Set.range (D.r k) := by
          rcases lt_or_gt_of_ne h0 with hlt | hgt
          · exact hconn.Icc_subset ⟨0, rfl⟩ ⟨s, hneg⟩ ⟨le_of_lt hlt, by linarith⟩
          · exact hconn.Icc_subset ⟨s, hneg⟩ ⟨0, rfl⟩ ⟨by linarith, le_of_lt hgt⟩
        obtain ⟨t, ht⟩ := h0_mem
        rcases hpm t with h1 | h2
        · exact h0 (ht.symm.trans h1).symm
        · exact h0 (by linarith)
    -- Define `om k s := if D.r k 0 = 0 then 0 else deriv (D.α k) s`
    let om : Fin 3 → ℝ → ℝ := fun k s => if D.r k 0 = 0 then 0 else deriv (D.α k) s
    have hom_sm (k : Fin 3) : ContDiff ℝ ∞ (om k) := by
      dsimp only [om]
      split_ifs
      · exact contDiff_const
      · exact (contDiff_infty_iff_deriv.mp (D.α_smooth k)).2
    have hdetT : Mᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
    let u : ℝ → Fin 3 → ℝ := fun s => Mᵀ⁻¹ *ᵥ (fun k => -2 * om k s * D.a k)
    have hu_sm (m : Fin 3) : ContDiff ℝ ∞ (fun s => u s m) := by
      have hfn : (fun s => u s m) = fun s => ∑ k : Fin 3, Mᵀ⁻¹ m k * (-2 * om k s * D.a k) := rfl
      rw [hfn]
      exact ContDiff.sum fun k _ => contDiff_const.mul ((contDiff_const.mul (hom_sm k)).mul contDiff_const)
    have hu_eq (s : ℝ) (k : Fin 3) :
        u s 0 * D.a k ^ 2 + u s 1 * D.b k ^ 2 + u s 2 * (D.a k * D.b k) = -2 * om k s * D.a k := by
      have h1 : Mᵀ *ᵥ u s = fun k => -2 * om k s * D.a k := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ (isUnit_iff_ne_zero.mpr hdetT),
          Matrix.one_mulVec]
      have hk := congrFun h1 k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.sum_univ_three] at hk
      linarith
    let E : R 3 → Mat 3 := fun x i j =>
      match i, j with
      | 0, 1 => 1 | 1, 0 => 1
      | 1, 1 => u (x 0) 0 | 2, 2 => u (x 0) 1
      | 1, 2 => u (x 0) 2 / 2 | 2, 1 => u (x 0) 2 / 2
      | _, _ => 0
    have hE_sm : ContDiff ℝ ∞ E := by
      refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
      fin_cases i <;> fin_cases j <;> dsimp only [E]
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact (hu_sm 0).comp (hp_sm 0)
      · exact ((hu_sm 2).comp (hp_sm 0)).div_const 2
      · exact contDiff_const
      · exact ((hu_sm 2).comp (hp_sm 0)).div_const 2
      · exact (hu_sm 1).comp (hp_sm 0)
    -- Every `E · i j` has `∂_i (E · i j) = 0`!
    have fin3_split {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (m : Fin 3) : P m := by
      fin_cases m
      · exact h0
      · exact h1
      · exact h2
    have hE_div_zero (i j : Fin 3) (x : R 3) : partial3 i (fun y => E y i j) x = 0 := by
      revert i j
      refine fin3_split ?_ ?_ ?_ <;> refine fin3_split ?_ ?_ ?_ <;> dsimp only [E]
      · exact congrFun (partial3_const 0 0) x
      · exact congrFun (partial3_const 1 0) x
      · exact congrFun (partial3_const 0 0) x
      · exact congrFun (partial3_const 1 1) x
      · change partial3 1 (fun y => u (y 0) 0) x = 0
        rw [partial3_coord_comp (hu_sm 0) 0 1 x]; simp
      · change partial3 1 (fun y => u (y 0) 2 / 2) x = 0
        rw [partial3_coord_comp ((hu_sm 2).div_const 2) 0 1 x]; simp
      · exact congrFun (partial3_const 0 2) x
      · change partial3 2 (fun y => u (y 0) 2 / 2) x = 0
        rw [partial3_coord_comp ((hu_sm 2).div_const 2) 0 2 x]; simp
      · change partial3 2 (fun y => u (y 0) 1) x = 0
        rw [partial3_coord_comp (hu_sm 1) 0 2 x]; simp
    refine ⟨E, ⟨hE_sm, ?_, ?_, ?_⟩, ?_⟩
    · intro x i j; fin_cases i <;> fin_cases j <;> rfl
    · refine ⟨0, fun h0 => ?_⟩
      have h1 := congrFun (congrFun h0 0) 1
      simp [E] at h1
    · intro x r
      unfold t2EquivMap
      rw [adjointOp_mulVec D.Q (t2EquivRaw_smooth D) hE_sm]
      refine Finset.sum_eq_zero fun s _ => ?_
      suffices hraw0 : adjointOp (t2EquivRaw D) E x s = 0 by rw [hraw0, mul_zero]
      unfold adjointOp
      have hterm (i j : Fin 3) :
          fderiv ℝ (fun y => E y i j * fderiv ℝ (t2EquivRaw D) y (basisVector j) s) x (basisVector i) =
            E x i j * partial3 i (fun y => partial3 j (fun w => t2EquivRaw D w s) y) x := by
        have hfn : (fun y => E y i j * fderiv ℝ (t2EquivRaw D) y (basisVector j) s) =
            fun y => E y i j * partial3 j (fun w => t2EquivRaw D w s) y := by
          funext y; rw [hraw_fderiv]
        rw [hfn]
        have hEij : ContDiff ℝ ∞ (fun y => E y i j) :=
          (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp ((contDiff_apply ℝ (fun _ : Fin 3 => R 3) i).comp hE_sm)
        have hf_j : ContDiff ℝ ∞ (fun y => partial3 j (fun w => t2EquivRaw D w s) y) :=
          partial3_smooth ((contDiff_apply ℝ (fun _ : Fin 7 => ℝ) s).comp (t2EquivRaw_smooth D)) j
        change partial3 i (fun y => E y i j * partial3 j (fun w => t2EquivRaw D w s) y) x = _
        rw [partial3_mul hEij hf_j]
        dsimp only
        rw [hE_div_zero i j x, zero_mul, zero_add]
      simp_rw [hterm]
      rw [Fin.sum_univ_three]
      simp_rw [Fin.sum_univ_three]
      simp only [E, zero_mul, one_mul, zero_add, add_zero]
      -- Helper for block `k`: since `D.r k` is constant, `∂_0∂_1`, `∂_1∂_0`, `∂_1²`, `∂_2²`, `∂_1∂_2` all scale `cos/sin θ_k`!
      have hblock (k : Fin 3) :
          (partial3 0 (partial3 1 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
           (partial3 1 (partial3 0 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            u (x 0) 0 * partial3 1 (partial3 1 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            u (x 0) 2 / 2 * partial3 1 (partial3 2 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x) +
           (u (x 0) 2 / 2 * partial3 2 (partial3 1 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            u (x 0) 1 * partial3 2 (partial3 2 (fun w => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x) = 0) ∧
          (partial3 0 (partial3 1 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
           (partial3 1 (partial3 0 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            u (x 0) 0 * partial3 1 (partial3 1 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            u (x 0) 2 / 2 * partial3 1 (partial3 2 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x) +
           (u (x 0) 2 / 2 * partial3 2 (partial3 1 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x +
            u (x 0) 1 * partial3 2 (partial3 2 (fun w => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x) = 0) := by
        have hrc : (fun w : R 3 => D.r k (w 0) * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) =
            fun w => D.r k 0 * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2) :=
          funext fun w => by rw [hr_const k (w 0)]
        have hrs : (fun w : R 3 => D.r k (w 0) * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) =
            fun w => D.r k 0 * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2) :=
          funext fun w => by rw [hr_const k (w 0)]
        rw [hrc, hrs]
        by_cases hr0 : D.r k 0 = 0
        · simp [hr0, partial3_const]
        · have hom_eq : om k (x 0) = deriv (D.α k) (x 0) := by simp [om, hr0]
          have hd_cos (j : Fin 3) :
              partial3 j (fun w => D.r k 0 * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) =
                fun w => -(D.r k 0 * (match j with | 0 => deriv (D.α k) (w 0) | 1 => D.a k | 2 => D.b k)) *
                  Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2) := by
            funext w
            rw [partial3_const_mul _ (hcos_sm k)]
            dsimp only
            rw [hcos_deriv]; ring
          have hd_sin (j : Fin 3) :
              partial3 j (fun w => D.r k 0 * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2)) =
                fun w => (D.r k 0 * (match j with | 0 => deriv (D.α k) (w 0) | 1 => D.a k | 2 => D.b k)) *
                  Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2) := by
            funext w
            rw [partial3_const_mul _ (hsin_sm k)]
            dsimp only
            rw [hsin_deriv]; ring
          have hcos_10 : partial3 1 (partial3 0 (fun w => D.r k 0 * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x =
              partial3 0 (partial3 1 (fun w => D.r k 0 * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x :=
            congrFun (partial3_comm (contDiff_const.mul (hcos_sm k)) 1 0) x
          have hsin_10 : partial3 1 (partial3 0 (fun w => D.r k 0 * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x =
              partial3 0 (partial3 1 (fun w => D.r k 0 * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x :=
            congrFun (partial3_comm (contDiff_const.mul (hsin_sm k)) 1 0) x
          have hcos_ij (i j : Fin 3) (hj : j = 1 ∨ j = 2) :
              partial3 i (partial3 j (fun w => D.r k 0 * Real.cos (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x =
                -D.r k 0 * (match i with | 0 => deriv (D.α k) (x 0) | 1 => D.a k | 2 => D.b k) *
                  (match j with | 0 => deriv (D.α k) (x 0) | 1 => D.a k | 2 => D.b k) *
                  Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) := by
            rw [hd_cos j]
            rcases hj with rfl | rfl <;>
              (dsimp only; rw [partial3_const_mul _ (hsin_sm k)]; dsimp only; rw [hsin_deriv]; ring)
          have hsin_ij (i j : Fin 3) (hj : j = 1 ∨ j = 2) :
              partial3 i (partial3 j (fun w => D.r k 0 * Real.sin (D.α k (w 0) + D.a k * w 1 + D.b k * w 2))) x =
                -D.r k 0 * (match i with | 0 => deriv (D.α k) (x 0) | 1 => D.a k | 2 => D.b k) *
                  (match j with | 0 => deriv (D.α k) (x 0) | 1 => D.a k | 2 => D.b k) *
                  Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2) := by
            rw [hd_sin j]
            rcases hj with rfl | rfl <;>
              (dsimp only; rw [partial3_const_mul _ (hcos_sm k)]; dsimp only; rw [hcos_deriv]; ring)
          have hu_k := hu_eq (x 0) k
          rw [hom_eq] at hu_k
          constructor
          · rw [hcos_10, hcos_ij 0 1 (Or.inl rfl), hcos_ij 1 1 (Or.inl rfl),
              hcos_ij 1 2 (Or.inr rfl), hcos_ij 2 1 (Or.inl rfl), hcos_ij 2 2 (Or.inr rfl)]
            linear_combination -(D.r k 0 * Real.cos (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)) * hu_k
          · rw [hsin_10, hsin_ij 0 1 (Or.inl rfl), hsin_ij 1 1 (Or.inl rfl),
              hsin_ij 1 2 (Or.inr rfl), hsin_ij 2 1 (Or.inl rfl), hsin_ij 2 2 (Or.inr rfl)]
            linear_combination -(D.r k 0 * Real.sin (D.α k (x 0) + D.a k * x 1 + D.b k * x 2)) * hu_k
      fin_cases s
      · exact (hblock 0).1
      · exact (hblock 0).2
      · exact (hblock 1).1
      · exact (hblock 1).2
      · exact (hblock 2).1
      · exact (hblock 2).2
      · change partial3 0 (partial3 1 (fun w => D.h (w 0))) x +
          (partial3 1 (partial3 0 (fun w => D.h (w 0))) x +
           u (x 0) 0 * partial3 1 (partial3 1 (fun w => D.h (w 0))) x +
           u (x 0) 2 / 2 * partial3 1 (partial3 2 (fun w => D.h (w 0))) x) +
          (u (x 0) 2 / 2 * partial3 2 (partial3 1 (fun w => D.h (w 0))) x +
           u (x 0) 1 * partial3 2 (partial3 2 (fun w => D.h (w 0))) x) = 0
        have h1 : partial3 1 (fun w => D.h (w 0)) = fun _ => 0 := funext (hraw_h_d12 1 (Or.inl rfl))
        have h2 : partial3 2 (fun w => D.h (w 0)) = fun _ => 0 := funext (hraw_h_d12 2 (Or.inr rfl))
        have h0h : partial3 0 (fun w => D.h (w 0)) = fun w => deriv D.h (w 0) :=
          funext fun w => by rw [partial3_coord_comp D.h_smooth 0 0 w]; simp
        have h10 : partial3 1 (partial3 0 (fun w => D.h (w 0))) x = 0 := by
          rw [h0h, partial3_coord_comp (contDiff_infty_iff_deriv.mp D.h_smooth).2 0 1 x]; simp
        rw [h1, h2, h10, partial3_const, partial3_const, partial3_const]; ring
    · -- Periodicity of `E` when `t2EquivMap D` is `2π`-periodic in `x 0`!
      intro hper
      have hper_raw (x : R 3) : t2EquivRaw D (x + (2 * Real.pi) • basisVector 0) = t2EquivRaw D x := by
        have h := congrArg (D.Qᵀ *ᵥ ·) (hper x)
        dsimp only [t2EquivMap] at h
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, D.ortho, Matrix.one_mulVec, Matrix.one_mulVec] at h
      have hom_per (k : Fin 3) (s : ℝ) : om k (s + 2 * Real.pi) = om k s := by
        dsimp only [om]
        by_cases hr0 : D.r k 0 = 0
        · simp [hr0]
        · simp only [hr0, ↓reduceIte]
          let c_k : ℝ → ℝ := fun t => D.r k 0 * Real.cos (D.α k t)
          let s_k : ℝ → ℝ := fun t => D.r k 0 * Real.sin (D.α k t)
          have hck_per (t : ℝ) : c_k (t + 2 * Real.pi) = c_k t := by
            have h := hper_raw ![t, 0, 0]
            have hidx : (![t, 0, 0] + (2 * Real.pi) • basisVector 0 : R 3) = ![t + 2 * Real.pi, 0, 0] := by
              funext i; fin_cases i <;> simp [basisVector]
            rw [hidx] at h
            fin_cases k
            · have h0 := congrFun h 0; simpa [t2EquivRaw, c_k, hr_const 0] using h0
            · have h2 := congrFun h 2; simpa [t2EquivRaw, c_k, hr_const 1] using h2
            · have h4 := congrFun h 4; simpa [t2EquivRaw, c_k, hr_const 2] using h4
          have hsk_per (t : ℝ) : s_k (t + 2 * Real.pi) = s_k t := by
            have h := hper_raw ![t, 0, 0]
            have hidx : (![t, 0, 0] + (2 * Real.pi) • basisVector 0 : R 3) = ![t + 2 * Real.pi, 0, 0] := by
              funext i; fin_cases i <;> simp [basisVector]
            rw [hidx] at h
            fin_cases k
            · have h1 := congrFun h 1; simpa [t2EquivRaw, s_k, hr_const 0] using h1
            · have h3 := congrFun h 3; simpa [t2EquivRaw, s_k, hr_const 1] using h3
            · have h5 := congrFun h 5; simpa [t2EquivRaw, s_k, hr_const 2] using h5
          have hck_d (t : ℝ) : deriv c_k t = -D.r k 0 * Real.sin (D.α k t) * deriv (D.α k) t := by
            have hd := ((Real.hasDerivAt_cos (D.α k t)).comp t
              ((D.α_smooth k).differentiable (by simp) t).hasDerivAt).const_mul (D.r k 0)
            have hder : deriv c_k t = D.r k 0 * (-Real.sin (D.α k t) * deriv (D.α k) t) := hd.deriv
            rw [hder]; ring
          have hsk_d (t : ℝ) : deriv s_k t = D.r k 0 * Real.cos (D.α k t) * deriv (D.α k) t := by
            have hd := ((Real.hasDerivAt_sin (D.α k t)).comp t
              ((D.α_smooth k).differentiable (by simp) t).hasDerivAt).const_mul (D.r k 0)
            have hder : deriv s_k t = D.r k 0 * (Real.cos (D.α k t) * deriv (D.α k) t) := hd.deriv
            rw [hder]; ring
          have hck_d_per : deriv c_k (s + 2 * Real.pi) = deriv c_k s := by
            have h1 : deriv (fun t => c_k (t + 2 * Real.pi)) s = deriv c_k (s + 2 * Real.pi) :=
              deriv_comp_add_const c_k (2 * Real.pi) s
            rw [← h1]; congr 1; exact funext hck_per
          have hsk_d_per : deriv s_k (s + 2 * Real.pi) = deriv s_k s := by
            have h1 : deriv (fun t => s_k (t + 2 * Real.pi)) s = deriv s_k (s + 2 * Real.pi) :=
              deriv_comp_add_const s_k (2 * Real.pi) s
            rw [← h1]; congr 1; exact funext hsk_per
          have hwronsk (t : ℝ) : c_k t * deriv s_k t - s_k t * deriv c_k t = D.r k 0 ^ 2 * deriv (D.α k) t := by
            rw [hck_d, hsk_d]
            dsimp only [c_k, s_k]
            have hsc := Real.sin_sq_add_cos_sq (D.α k t)
            calc
              D.r k 0 * Real.cos (D.α k t) * (D.r k 0 * Real.cos (D.α k t) * deriv (D.α k) t) -
                D.r k 0 * Real.sin (D.α k t) * (-D.r k 0 * Real.sin (D.α k t) * deriv (D.α k) t)
                = D.r k 0 ^ 2 * deriv (D.α k) t * (Real.sin (D.α k t) ^ 2 + Real.cos (D.α k t) ^ 2) := by ring
              _ = D.r k 0 ^ 2 * deriv (D.α k) t := by rw [hsc, mul_one]
          have heq : D.r k 0 ^ 2 * deriv (D.α k) (s + 2 * Real.pi) = D.r k 0 ^ 2 * deriv (D.α k) s := by
            rw [← hwronsk, ← hwronsk, hck_per, hsk_per, hck_d_per, hsk_d_per]
          exact mul_left_cancel₀ (pow_ne_zero 2 hr0) heq
      have hu_per (s : ℝ) : u (s + 2 * Real.pi) = u s := by
        dsimp only [u]; congr 1; funext k; rw [hom_per]
      intro x i
      funext a b
      have hu_shift : u ((x + (2 * Real.pi) • basisVector i : R 3) 0) = u (x 0) := by
        have h0 : ((x + (2 * Real.pi) • basisVector i : R 3) 0) =
            if i = 0 then x 0 + 2 * Real.pi else x 0 := by
          fin_cases i <;> simp [basisVector]
        rw [h0]
        split_ifs
        · exact hu_per (x 0)
        · rfl
      fin_cases a <;> fin_cases b <;> dsimp only [E] <;> first | rfl | rw [hu_shift]

/-- **Obstruction 2 — ALL Smooth Flat `T²`-Equivariant Immersions `ℝ³ → ℝ⁷`**:
every smooth flat `T²`-equivariant immersion `ℝ³ → ℝ⁷` admits a nontrivial smooth symmetric
kernel of the formal adjoint `L_f*`! -/
theorem t2_equivariant_flat_torus_obstructed (D : T2EquivariantData)
    (hflat : ∀ x : R 3, phi (t2EquivMap D) x = Torus.flatMetric 3) :
    ∃ E : R 3 → Mat 3, AdjointKernel (t2EquivMap D) E :=
  let ⟨E, hE, _⟩ := t2_equivariant_core D hflat
  ⟨E, hE⟩

/-- **Obstruction 2 (Periodic Version) — ALL Closed Flat `T²`-Equivariant Tori `T³ → ℝ⁷`**:
every smooth flat `T²`-equivariant immersion `ℝ³ → ℝ⁷` that is `2π`-periodic in `x₀`
admits a nontrivial smooth `2π`-periodic symmetric kernel of `L_f*`! -/
theorem t2_equivariant_flat_torus_periodic_obstructed (D : T2EquivariantData)
    (hflat : ∀ x : R 3, phi (t2EquivMap D) x = Torus.flatMetric 3)
    (hper : ∀ x : R 3, t2EquivMap D (x + (2 * Real.pi) • basisVector 0) = t2EquivMap D x) :
    ∃ E : R 3 → Mat 3, PeriodicAdjointKernel (t2EquivMap D) E :=
  let ⟨E, hE, hE_per⟩ := t2_equivariant_core D hflat
  ⟨E, hE, hE_per hper⟩

end Gromov.LocalDecomp.TorusThreeSeven
end
