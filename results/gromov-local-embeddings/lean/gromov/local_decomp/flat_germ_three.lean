module

public import gromov.local_decomp.flat_germ_three_cert
public import gromov.local_decomp.flat_germ_one
public import gromov.local_decomp.local_embed
public import gromov.local_decomp.decomp75
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
Explicit smooth real-analytic regular flat germ `coneTorus37Coord : ℝ³ → ℝ⁷`
(`n = 3, q = s₃ + 1 = 7`), solving Gromov's 3D regular flat germ problem unconditionally:

1. Construct the globally smooth, real-analytic, `2π`-periodic flat immersion
   `coneTorus37Coord : R 3 → R 7` by applying an orthogonal rotation `R ∈ SO(3)` to
   3 phase-shifted unit circles `(z₀, z₁, z₂) ∈ (S¹)³ ⊂ ℂ³` and folding the first
   complex coordinate `(u₀, u₁)` along the flat double-cover cone
   `((u₀² - u₁²)/(2ρ), u₀ u₁ / ρ, (√3/2) ρ)` (with `ρ² ≥ 1/49 > 0` globally!).
2. Bridge real coordinate partial derivatives to `FlatGermThreeCert.FPS ℝ` and identify
   the Taylor series of `coneTorus37Coord` up to degree 8 with `f0FPS rdReal`.
3. Use exact flatness (`detG = 1`, `Γ = 0` via Koszul identity) and `denom_total` to
   evaluate `detA37`, `discSymbol37`, and `QNum37.det` at `jet 8 coneTorus37Coord 0`,
   matching `detAVal rdReal`, `discSymbolVal rdReal`, and `(QNumVal rdReal).det` — all
   certified nonzero in `flat_germ_three_cert.lean`!
4. Discharge `Multiplier37.multiplier37_mem_ideal` unconditionally and deduce:
   - `universalRegularFlatGerm_three : UniversalRegularFlatGerm 3 7`
   - `regularFlatGerm_three : RegularFlatGerm 3 7`
   - `local_isometric_embedding_three`: every smooth 3D Riemannian metric germ embeds
     locally and isometrically (`C^∞`) into `ℝ⁷` (with NO curvature assumptions!)
   - `decomp75_three`: every smooth Riemannian metric on any smooth 3-manifold admits a
     global 4-term Gromov 75 weighted pullback decomposition into `ℝ⁷`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix BigOperators
open Filter Metric Set Topology MvPolynomial
open Gromov Gromov.Jets Gromov.Universal Gromov.Targets Gromov.Nash
open Gromov.LocalDecomp.Multiplier37 Gromov.LocalDecomp.FlatGermThreeCert

namespace Gromov.LocalDecomp.FlatGermThree

-- ============================================================================
-- Section 1: Explicit Globally Flat Real-Analytic Map `coneTorus37Coord : R 3 → R 7`
-- ============================================================================

def zrReal (x : R 3) : Fin 3 → ℝ
  | 0 => Real.cos (x 0)
  | 1 => -Real.sin (x 1)
  | 2 => (-3 / 5 : ℝ) * Real.cos (x 2) + (4 / 5 : ℝ) * Real.sin (x 2)

def ziReal (x : R 3) : Fin 3 → ℝ
  | 0 => Real.sin (x 0)
  | 1 => Real.cos (x 1)
  | 2 => (-4 / 5 : ℝ) * Real.cos (x 2) + (-3 / 5 : ℝ) * Real.sin (x 2)

def wrReal (x : R 3) : Fin 3 → ℝ
  | 0 => (6 / 7 : ℝ) * zrReal x 0 + (3 / 7 : ℝ) * zrReal x 1 + (2 / 7 : ℝ) * zrReal x 2
  | 1 => (-3 / 7 : ℝ) * zrReal x 0 + (2 / 7 : ℝ) * zrReal x 1 + (6 / 7 : ℝ) * zrReal x 2
  | 2 => (2 / 7 : ℝ) * zrReal x 0 + (-6 / 7 : ℝ) * zrReal x 1 + (3 / 7 : ℝ) * zrReal x 2

def wiReal (x : R 3) : Fin 3 → ℝ
  | 0 => (6 / 7 : ℝ) * ziReal x 0 + (3 / 7 : ℝ) * ziReal x 1 + (2 / 7 : ℝ) * ziReal x 2
  | 1 => (-3 / 7 : ℝ) * ziReal x 0 + (2 / 7 : ℝ) * ziReal x 1 + (6 / 7 : ℝ) * ziReal x 2
  | 2 => (2 / 7 : ℝ) * ziReal x 0 + (-6 / 7 : ℝ) * ziReal x 1 + (3 / 7 : ℝ) * ziReal x 2

def u0Real (x : R 3) : ℝ := wrReal x 0
def u1Real (x : R 3) : ℝ := wiReal x 0
def rho2Real (x : R 3) : ℝ := u0Real x * u0Real x + u1Real x * u1Real x
def rhoReal (x : R 3) : ℝ := Real.sqrt (rho2Real x)
def invRhoReal (x : R 3) : ℝ := (rhoReal x)⁻¹

/-- Globally smooth, real-analytic, `2π`-periodic flat immersion `ℝ³ → ℝ⁷`
obtained by orthogonally mixing 3 unit circles and folding one complex plane
onto the flat 2-sheeted cone in `ℝ³`. -/
def coneTorus37Coord (x : R 3) : R 7
  | 0 => (1 / 2 : ℝ) * (u0Real x * u0Real x - u1Real x * u1Real x) * invRhoReal x
  | 1 => (u0Real x * u1Real x) * invRhoReal x
  | 2 => (Real.sqrt 3 / 2 : ℝ) * rhoReal x
  | 3 => wrReal x 1
  | 4 => wiReal x 1
  | 5 => wrReal x 2
  | 6 => wiReal x 2

-- ============================================================================
-- Section 2: Global Strict Positivity of `rho2Real`, Real-Analyticity, Smoothness
-- ============================================================================

lemma z_unit_sq (x : R 3) (k : Fin 3) :
    zrReal x k ^ 2 + ziReal x k ^ 2 = 1 := by
  fin_cases k
  · simp only [zrReal, ziReal]
    linarith [Real.sin_sq_add_cos_sq (x 0)]
  · simp only [zrReal, ziReal]
    have h := Real.sin_sq_add_cos_sq (x 1)
    nlinarith
  · simp only [zrReal, ziReal]
    have h := Real.sin_sq_add_cos_sq (x 2)
    nlinarith

/-- Global lower bound `ρ(x)² ≥ 1/49` everywhere on `ℝ³` (by Cauchy-Schwarz against `z₀`). -/
theorem rho2Real_ge (x : R 3) : (1 / 49 : ℝ) ≤ rho2Real x := by
  have h0 := z_unit_sq x 0
  have h1 := z_unit_sq x 1
  have h2 := z_unit_sq x 2
  set d1 : ℝ := zrReal x 1 * zrReal x 0 + ziReal x 1 * ziReal x 0
  set d2 : ℝ := zrReal x 2 * zrReal x 0 + ziReal x 2 * ziReal x 0
  have hd1_sq : d1 ^ 2 ≤ 1 := by
    have hcs : d1 ^ 2 + (zrReal x 1 * ziReal x 0 - ziReal x 1 * zrReal x 0) ^ 2 =
        (zrReal x 1 ^ 2 + ziReal x 1 ^ 2) * (zrReal x 0 ^ 2 + ziReal x 0 ^ 2) := by
      dsimp only [d1]; ring
    rw [h1, h0, mul_one] at hcs
    nlinarith [sq_nonneg (zrReal x 1 * ziReal x 0 - ziReal x 1 * zrReal x 0)]
  have hd2_sq : d2 ^ 2 ≤ 1 := by
    have hcs : d2 ^ 2 + (zrReal x 2 * ziReal x 0 - ziReal x 2 * zrReal x 0) ^ 2 =
        (zrReal x 2 ^ 2 + ziReal x 2 ^ 2) * (zrReal x 0 ^ 2 + ziReal x 0 ^ 2) := by
      dsimp only [d2]; ring
    rw [h2, h0, mul_one] at hcs
    nlinarith [sq_nonneg (zrReal x 2 * ziReal x 0 - ziReal x 2 * zrReal x 0)]
  have hd1_ge : -1 ≤ d1 := by nlinarith
  have hd2_ge : -1 ≤ d2 := by nlinarith
  set proj : ℝ := u0Real x * zrReal x 0 + u1Real x * ziReal x 0
  have hproj_eq : proj = 6 / 7 * (zrReal x 0 ^ 2 + ziReal x 0 ^ 2) + 3 / 7 * d1 + 2 / 7 * d2 := by
    dsimp only [proj, d1, d2, u0Real, u1Real, wrReal, wiReal]; ring
  rw [h0, mul_one] at hproj_eq
  have hproj_ge : (1 / 7 : ℝ) ≤ proj := by linarith
  have hcs_u : proj ^ 2 + (u0Real x * ziReal x 0 - u1Real x * zrReal x 0) ^ 2 =
      rho2Real x * (zrReal x 0 ^ 2 + ziReal x 0 ^ 2) := by
    dsimp only [proj, rho2Real]; ring
  rw [h0, mul_one] at hcs_u
  nlinarith [sq_nonneg (u0Real x * ziReal x 0 - u1Real x * zrReal x 0)]

lemma rho2Real_pos (x : R 3) : 0 < rho2Real x :=
  lt_of_lt_of_le (by norm_num) (rho2Real_ge x)

lemma rhoReal_pos (x : R 3) : 0 < rhoReal x :=
  Real.sqrt_pos.mpr (rho2Real_pos x)

lemma rhoReal_ne_zero (x : R 3) : rhoReal x ≠ 0 :=
  ne_of_gt (rhoReal_pos x)

lemma rhoReal_sq (x : R 3) : rhoReal x * rhoReal x = rho2Real x :=
  Real.mul_self_sqrt (le_of_lt (rho2Real_pos x))

lemma rhoReal_zero_val : rhoReal 0 = 5 / 7 := by
  have h2 : rho2Real 0 = (5 / 7 : ℝ) ^ 2 := by
    simp [rho2Real, u0Real, u1Real, wrReal, wiReal, zrReal, ziReal]
    norm_num
  unfold rhoReal
  rw [h2, Real.sqrt_sq (by norm_num)]

lemma zrReal_analytic (k : Fin 3) : ContDiff ℝ ω (fun x : R 3 => zrReal x k) := by
  fin_cases k
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
  · exact (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)).neg
  · exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)))

lemma ziReal_analytic (k : Fin 3) : ContDiff ℝ ω (fun x : R 3 => ziReal x k) := by
  fin_cases k
  · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
  · exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)))

lemma wrReal_analytic (k : Fin 3) : ContDiff ℝ ω (fun x : R 3 => wrReal x k) := by
  fin_cases k <;>
    exact ((contDiff_const.mul (zrReal_analytic 0)).add
      (contDiff_const.mul (zrReal_analytic 1))).add
      (contDiff_const.mul (zrReal_analytic 2))

lemma wiReal_analytic (k : Fin 3) : ContDiff ℝ ω (fun x : R 3 => wiReal x k) := by
  fin_cases k <;>
    exact ((contDiff_const.mul (ziReal_analytic 0)).add
      (contDiff_const.mul (ziReal_analytic 1))).add
      (contDiff_const.mul (ziReal_analytic 2))

lemma u0Real_analytic : ContDiff ℝ ω u0Real := wrReal_analytic 0
lemma u1Real_analytic : ContDiff ℝ ω u1Real := wiReal_analytic 0

lemma rho2Real_analytic : ContDiff ℝ ω rho2Real :=
  (u0Real_analytic.mul u0Real_analytic).add (u1Real_analytic.mul u1Real_analytic)

lemma rhoReal_analytic : ContDiff ℝ ω rhoReal := by
  have heq : rhoReal = fun x => (rho2Real x) ^ (1 / 2 : ℝ) := by
    funext x; exact Real.sqrt_eq_rpow (rho2Real x)
  rw [heq]
  exact rho2Real_analytic.rpow_const_of_ne fun x => ne_of_gt (rho2Real_pos x)

lemma invRhoReal_analytic : ContDiff ℝ ω invRhoReal :=
  rhoReal_analytic.inv rhoReal_ne_zero

theorem coneTorus37Coord_analytic : ContDiff ℝ ω coneTorus37Coord := by
  refine contDiff_pi.mpr fun r => ?_
  fin_cases r
  · exact ((contDiff_const.mul ((u0Real_analytic.mul u0Real_analytic).sub
      (u1Real_analytic.mul u1Real_analytic))).mul invRhoReal_analytic)
  · exact (u0Real_analytic.mul u1Real_analytic).mul invRhoReal_analytic
  · exact contDiff_const.mul rhoReal_analytic
  · exact wrReal_analytic 1
  · exact wiReal_analytic 1
  · exact wrReal_analytic 2
  · exact wiReal_analytic 2

theorem coneTorus37Coord_smooth : ContDiff ℝ ∞ coneTorus37Coord :=
  coneTorus37Coord_analytic.of_le (by simp)

-- ============================================================================
-- Section 3: Coordinate Partial Derivatives `partial3` and Exact Flatness
-- ============================================================================

/-- Coordinate partial derivative `∂_i g(x) = Df(x)(e_i)` for scalar functions `g : R 3 → ℝ`. -/
def partial3 (i : Fin 3) (g : R 3 → ℝ) (x : R 3) : ℝ :=
  fderiv ℝ g x (basisVector i)

lemma partial3_smooth {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ContDiff ℝ ∞ (partial3 i g) :=
  (ContinuousLinearMap.apply ℝ ℝ (basisVector i)).contDiff.comp (hg.fderiv_right (by simp))

lemma partial3_const (c : ℝ) (i : Fin 3) : partial3 i (fun _ => c) = fun _ => 0 := by
  funext x; simp [partial3]

lemma partial3_add {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    partial3 i (fun x => f x + g x) = fun x => partial3 i f x + partial3 i g x := by
  funext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.add
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector i)) h

lemma partial3_sub {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    partial3 i (fun x => f x - g x) = fun x => partial3 i f x - partial3 i g x := by
  funext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.sub
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector i)) h

lemma partial3_neg {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    partial3 i (fun x => -f x) = fun x => -partial3 i f x := by
  funext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.neg).fderiv
  exact congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector i)) h

lemma partial3_const_mul (c : ℝ) {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    partial3 i (fun x => c * f x) = fun x => c * partial3 i f x := by
  funext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv
  exact congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector i)) h

lemma partial3_mul {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    partial3 i (fun x => f x * g x) =
      fun x => partial3 i f x * g x + f x * partial3 i g x := by
  funext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.fun_mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  have h1 := congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector i)) h
  simpa [partial3, mul_comm, add_comm] using h1

lemma partial3_sum {ι : Type*} (s : Finset ι) {f : ι → R 3 → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) (i : Fin 3) :
    partial3 i (fun x => ∑ a ∈ s, f a x) = fun x => ∑ a ∈ s, partial3 i (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partial3_const]
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun x => ∑ b ∈ s, f b x) :=
      ContDiff.sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h1 : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, partial3_add hfa hfs, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]
    funext x; exact (Finset.sum_insert (f := fun b => partial3 i (f b) x) ha).symm

lemma partial3_coord_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (k i : Fin 3) (x : R 3) :
    partial3 i (fun y : R 3 => φ (y k)) x = if i = k then deriv φ (x k) else 0 := by
  let p : R 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k
  have hfn : (fun y : R 3 => φ (y k)) = φ ∘ p := rfl
  unfold partial3
  rw [hfn, ((hφ.differentiable (by simp) (x k)).hasDerivAt.comp_hasFDerivAt x p.hasFDerivAt).fderiv]
  change deriv φ (x k) * basisVector i k = _
  simp only [basisVector, Pi.single_apply]
  by_cases h : k = i
  · subst h; simp
  · have h' : i ≠ k := Ne.symm h; simp [h, h']

lemma partial3_cos (k i : Fin 3) :
    partial3 i (fun y : R 3 => Real.cos (y k)) =
      fun y => if i = k then -Real.sin (y k) else 0 := by
  funext x
  rw [partial3_coord_comp Real.contDiff_cos k i x, Real.deriv_cos]

lemma partial3_sin (k i : Fin 3) :
    partial3 i (fun y : R 3 => Real.sin (y k)) =
      fun y => if i = k then Real.cos (y k) else 0 := by
  funext x
  rw [partial3_coord_comp Real.contDiff_sin k i x, Real.deriv_sin]

/-- Symmetry of mixed second partial derivatives for smooth scalar functions on `ℝ³`. -/
lemma partial3_comm {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin 3) :
    partial3 i (partial3 j g) = partial3 j (partial3 i g) := by
  funext x
  have hstep (a b : Fin 3) :
      partial3 a (partial3 b g) x =
        fderiv ℝ (fderiv ℝ g) x (basisVector a) (basisVector b) := by
    let ev : (R 3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVector b)
    have hfn : partial3 b g = ev ∘ fderiv ℝ g := rfl
    have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    change fderiv ℝ (partial3 b g) x (basisVector a) = _
    rw [hfn, (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  rw [hstep i j, hstep j i]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (basisVector i) (basisVector j)

lemma fderiv_coneTorus37Coord_apply (x : R 3) (i : Fin 3) (r : Fin 7) :
    fderiv ℝ coneTorus37Coord x (basisVector i) r =
      partial3 i (fun y => coneTorus37Coord y r) x := by
  have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) r).hasFDerivAt.comp
    x (coneTorus37Coord_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun L : R 3 →L[ℝ] ℝ => L (basisVector i)) hd).symm

lemma partial3_rhoReal (i : Fin 3) (x : R 3) :
    partial3 i rhoReal x = (u0Real x * partial3 i u0Real x + u1Real x * partial3 i u1Real x) / rhoReal x := by
  have hrho_sm : ContDiff ℝ ∞ rhoReal := rhoReal_analytic.of_le (by simp)
  have hu0_sm : ContDiff ℝ ∞ u0Real := u0Real_analytic.of_le (by simp)
  have hu1_sm : ContDiff ℝ ∞ u1Real := u1Real_analytic.of_le (by simp)
  have hsq : (fun y => rhoReal y * rhoReal y) = fun y => u0Real y * u0Real y + u1Real y * u1Real y := by
    funext y; exact rhoReal_sq y
  have hd := congrFun (congrArg (partial3 i) hsq) x
  rw [partial3_mul hrho_sm hrho_sm, partial3_add (hu0_sm.mul hu0_sm) (hu1_sm.mul hu1_sm),
    partial3_mul hu0_sm hu0_sm, partial3_mul hu1_sm hu1_sm] at hd
  have hne := rhoReal_ne_zero x
  field_simp
  linarith

lemma partial3_invRhoReal (i : Fin 3) (x : R 3) :
    partial3 i invRhoReal x = -partial3 i rhoReal x / (rhoReal x * rhoReal x) := by
  have hrho_sm : ContDiff ℝ ∞ rhoReal := rhoReal_analytic.of_le (by simp)
  have hinv_sm : ContDiff ℝ ∞ invRhoReal := invRhoReal_analytic.of_le (by simp)
  have hone : (fun y => rhoReal y * invRhoReal y) = fun _ => (1 : ℝ) := by
    funext y; exact mul_inv_cancel₀ (rhoReal_ne_zero y)
  have hd := congrFun (congrArg (partial3 i) hone) x
  rw [partial3_mul hrho_sm hinv_sm, partial3_const] at hd
  have hne := rhoReal_ne_zero x
  have hinv_eq : invRhoReal x = (rhoReal x)⁻¹ := rfl
  dsimp only at hd
  rw [hinv_eq] at hd
  field_simp at hd ⊢
  linarith

lemma partial3_cone_isometry (i j : Fin 3) (x : R 3) :
    partial3 i (fun y => coneTorus37Coord y 0) x * partial3 j (fun y => coneTorus37Coord y 0) x +
    partial3 i (fun y => coneTorus37Coord y 1) x * partial3 j (fun y => coneTorus37Coord y 1) x +
    partial3 i (fun y => coneTorus37Coord y 2) x * partial3 j (fun y => coneTorus37Coord y 2) x =
      partial3 i u0Real x * partial3 j u0Real x + partial3 i u1Real x * partial3 j u1Real x := by
  have hu0_sm : ContDiff ℝ ∞ u0Real := u0Real_analytic.of_le (by simp)
  have hu1_sm : ContDiff ℝ ∞ u1Real := u1Real_analytic.of_le (by simp)
  have hrho_sm : ContDiff ℝ ∞ rhoReal := rhoReal_analytic.of_le (by simp)
  have hinv_sm : ContDiff ℝ ∞ invRhoReal := invRhoReal_analytic.of_le (by simp)
  have hd0 (k : Fin 3) :
      partial3 k (fun y => coneTorus37Coord y 0) x =
        (1 / 2 : ℝ) * ((2 * u0Real x * partial3 k u0Real x - 2 * u1Real x * partial3 k u1Real x) * invRhoReal x +
          (u0Real x * u0Real x - u1Real x * u1Real x) * partial3 k invRhoReal x) := by
    change partial3 k (fun y => ((1 / 2 : ℝ) * (u0Real y * u0Real y - u1Real y * u1Real y)) * invRhoReal y) x = _
    rw [partial3_mul (contDiff_const.mul ((hu0_sm.mul hu0_sm).sub (hu1_sm.mul hu1_sm))) hinv_sm,
      partial3_const_mul _ ((hu0_sm.mul hu0_sm).sub (hu1_sm.mul hu1_sm)),
      partial3_sub (hu0_sm.mul hu0_sm) (hu1_sm.mul hu1_sm),
      partial3_mul hu0_sm hu0_sm, partial3_mul hu1_sm hu1_sm]
    ring
  have hd1 (k : Fin 3) :
      partial3 k (fun y => coneTorus37Coord y 1) x =
        (partial3 k u0Real x * u1Real x + u0Real x * partial3 k u1Real x) * invRhoReal x +
          (u0Real x * u1Real x) * partial3 k invRhoReal x := by
    change partial3 k (fun y => (u0Real y * u1Real y) * invRhoReal y) x = _
    rw [partial3_mul (hu0_sm.mul hu1_sm) hinv_sm, partial3_mul hu0_sm hu1_sm]
  have hd2 (k : Fin 3) :
      partial3 k (fun y => coneTorus37Coord y 2) x =
        (Real.sqrt 3 / 2 : ℝ) * partial3 k rhoReal x := by
    change partial3 k (fun y => (Real.sqrt 3 / 2 : ℝ) * rhoReal y) x = _
    rw [partial3_const_mul _ hrho_sm]
  rw [hd0 i, hd0 j, hd1 i, hd1 j, hd2 i, hd2 j]
  simp only [partial3_invRhoReal, partial3_rhoReal]
  have hne : rhoReal x ≠ 0 := rhoReal_ne_zero x
  have hsq : rhoReal x * rhoReal x = u0Real x * u0Real x + u1Real x * u1Real x := rhoReal_sq x
  have hinv_def : invRhoReal x = (rhoReal x)⁻¹ := rfl
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hinv_def]
  field_simp
  -- Clear `(rhoReal x) ^ 6` using `hsq` and `hs3`!
  have h4 : rhoReal x ^ 4 = (u0Real x * u0Real x + u1Real x * u1Real x) ^ 2 := by
    calc rhoReal x ^ 4 = (rhoReal x * rhoReal x) ^ 2 := by ring
      _ = (u0Real x * u0Real x + u1Real x * u1Real x) ^ 2 := by rw [hsq]
  have h2 : rhoReal x ^ 2 = u0Real x * u0Real x + u1Real x * u1Real x := by
    rw [sq, hsq]
  have h6 : rhoReal x ^ 6 = (u0Real x * u0Real x + u1Real x * u1Real x) ^ 3 := by
    calc rhoReal x ^ 6 = (rhoReal x * rhoReal x) ^ 3 := by ring
      _ = (u0Real x * u0Real x + u1Real x * u1Real x) ^ 3 := by rw [hsq]
  have hs3' : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [h6, h4, h2]
  have hgoal :
      ((2 * (u0Real x * partial3 i u0Real x - u1Real x * partial3 i u1Real x) *
            (u0Real x * u0Real x + u1Real x * u1Real x) +
          -((u0Real x ^ 2 - u1Real x ^ 2) * (u0Real x * partial3 i u0Real x + u1Real x * partial3 i u1Real x))) *
        (2 * (u0Real x * u0Real x + u1Real x * u1Real x) *
            (u0Real x * partial3 j u0Real x - u1Real x * partial3 j u1Real x) +
          -((u0Real x ^ 2 - u1Real x ^ 2) * (u0Real x * partial3 j u0Real x + u1Real x * partial3 j u1Real x))) +
      2 ^ 2 *
        ((u0Real x * u0Real x + u1Real x * u1Real x) *
            (partial3 i u0Real x * u1Real x + u0Real x * partial3 i u1Real x) +
          -(u0Real x * u1Real x * (u0Real x * partial3 i u0Real x + u1Real x * partial3 i u1Real x))) *
        ((u0Real x * u0Real x + u1Real x * u1Real x) *
            (u1Real x * partial3 j u0Real x + u0Real x * partial3 j u1Real x) +
          -(u0Real x * u1Real x * (u0Real x * partial3 j u0Real x + u1Real x * partial3 j u1Real x))) +
      (u0Real x * u0Real x + u1Real x * u1Real x) ^ 2 *
        (u0Real x * partial3 i u0Real x + u1Real x * partial3 i u1Real x) *
        (u0Real x * partial3 j u0Real x + u1Real x * partial3 j u1Real x) *
        Real.sqrt 3 ^ 2 =
      (u0Real x * u0Real x + u1Real x * u1Real x) ^ 3 * 2 ^ 2 *
        (partial3 i u0Real x * partial3 j u0Real x + partial3 i u1Real x * partial3 j u1Real x)) := by
    rw [hs3]; ring
  linarith [hgoal, hs3, hs3']

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma partial3_zrReal (k i : Fin 3) (x : R 3) :
    partial3 i (fun y => zrReal y k) x =
      if i = k then
        match k with
        | 0 => -Real.sin (x 0)
        | 1 => -Real.cos (x 1)
        | 2 => (3 / 5 : ℝ) * Real.sin (x 2) + (4 / 5 : ℝ) * Real.cos (x 2)
      else 0 := by
  have hc (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.cos (y m)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  have hs (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.sin (y m)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  revert k
  refine fin3_cases ?_ ?_ ?_
  · simp only [zrReal, partial3_cos]
  · simp only [zrReal, partial3_neg (hs 1), partial3_sin]; split_ifs <;> ring
  · simp only [zrReal, partial3_add (contDiff_const.mul (hc 2)) (contDiff_const.mul (hs 2)),
      partial3_const_mul _ (hc 2), partial3_const_mul _ (hs 2), partial3_cos, partial3_sin]
    split_ifs <;> ring

lemma partial3_ziReal (k i : Fin 3) (x : R 3) :
    partial3 i (fun y => ziReal y k) x =
      if i = k then
        match k with
        | 0 => Real.cos (x 0)
        | 1 => -Real.sin (x 1)
        | 2 => (4 / 5 : ℝ) * Real.sin (x 2) - (3 / 5 : ℝ) * Real.cos (x 2)
      else 0 := by
  have hc (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.cos (y m)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  have hs (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.sin (y m)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  revert k
  refine fin3_cases ?_ ?_ ?_
  · simp only [ziReal, partial3_sin]
  · simp only [ziReal, partial3_cos]
  · simp only [ziReal, partial3_add (contDiff_const.mul (hc 2)) (contDiff_const.mul (hs 2)),
      partial3_const_mul _ (hc 2), partial3_const_mul _ (hs 2), partial3_cos, partial3_sin]
    split_ifs <;> ring

/-- Exact global flatness of `coneTorus37Coord : ℝ³ → ℝ⁷` at every point `x ∈ ℝ³`! -/
theorem coneTorus37Coord_flat (x : R 3) : phi coneTorus37Coord x = Torus.flatMetric 3 := by
  funext i j
  change (∑ r : Fin 7, fderiv ℝ coneTorus37Coord x (basisVector i) r *
    fderiv ℝ coneTorus37Coord x (basisVector j) r) = if i = j then 1 else 0
  simp_rw [fderiv_coneTorus37Coord_apply]
  rw [Fin.sum_univ_seven]
  have hcone := partial3_cone_isometry i j x
  have hsum_w :
      partial3 i (fun y => coneTorus37Coord y 0) x * partial3 j (fun y => coneTorus37Coord y 0) x +
      partial3 i (fun y => coneTorus37Coord y 1) x * partial3 j (fun y => coneTorus37Coord y 1) x +
      partial3 i (fun y => coneTorus37Coord y 2) x * partial3 j (fun y => coneTorus37Coord y 2) x +
      partial3 i (fun y => coneTorus37Coord y 3) x * partial3 j (fun y => coneTorus37Coord y 3) x +
      partial3 i (fun y => coneTorus37Coord y 4) x * partial3 j (fun y => coneTorus37Coord y 4) x +
      partial3 i (fun y => coneTorus37Coord y 5) x * partial3 j (fun y => coneTorus37Coord y 5) x +
      partial3 i (fun y => coneTorus37Coord y 6) x * partial3 j (fun y => coneTorus37Coord y 6) x =
      (partial3 i (fun y => wrReal y 0) x * partial3 j (fun y => wrReal y 0) x +
       partial3 i (fun y => wrReal y 1) x * partial3 j (fun y => wrReal y 1) x +
       partial3 i (fun y => wrReal y 2) x * partial3 j (fun y => wrReal y 2) x) +
      (partial3 i (fun y => wiReal y 0) x * partial3 j (fun y => wiReal y 0) x +
       partial3 i (fun y => wiReal y 1) x * partial3 j (fun y => wiReal y 1) x +
       partial3 i (fun y => wiReal y 2) x * partial3 j (fun y => wiReal y 2) x) := by
    change _ + _ + _ + partial3 i (fun y => wrReal y 1) x * partial3 j (fun y => wrReal y 1) x +
      partial3 i (fun y => wiReal y 1) x * partial3 j (fun y => wiReal y 1) x +
      partial3 i (fun y => wrReal y 2) x * partial3 j (fun y => wrReal y 2) x +
      partial3 i (fun y => wiReal y 2) x * partial3 j (fun y => wiReal y 2) x = _
    have hcone' :
        partial3 i (fun y => coneTorus37Coord y 0) x * partial3 j (fun y => coneTorus37Coord y 0) x +
        partial3 i (fun y => coneTorus37Coord y 1) x * partial3 j (fun y => coneTorus37Coord y 1) x +
        partial3 i (fun y => coneTorus37Coord y 2) x * partial3 j (fun y => coneTorus37Coord y 2) x =
        partial3 i (fun y => wrReal y 0) x * partial3 j (fun y => wrReal y 0) x +
        partial3 i (fun y => wiReal y 0) x * partial3 j (fun y => wiReal y 0) x := hcone
    linarith
  rw [hsum_w]
  have hz_sm (k : Fin 3) : ContDiff ℝ ∞ (fun y => zrReal y k) := (zrReal_analytic k).of_le (by simp)
  have hzi_sm (k : Fin 3) : ContDiff ℝ ∞ (fun y => ziReal y k) := (ziReal_analytic k).of_le (by simp)
  have hwr (m : Fin 3) :
      partial3 m (fun y => wrReal y 0) x =
        (6 / 7 : ℝ) * partial3 m (fun y => zrReal y 0) x +
        (3 / 7 : ℝ) * partial3 m (fun y => zrReal y 1) x +
        (2 / 7 : ℝ) * partial3 m (fun y => zrReal y 2) x ∧
      partial3 m (fun y => wrReal y 1) x =
        (-3 / 7 : ℝ) * partial3 m (fun y => zrReal y 0) x +
        (2 / 7 : ℝ) * partial3 m (fun y => zrReal y 1) x +
        (6 / 7 : ℝ) * partial3 m (fun y => zrReal y 2) x ∧
      partial3 m (fun y => wrReal y 2) x =
        (2 / 7 : ℝ) * partial3 m (fun y => zrReal y 0) x +
        (-6 / 7 : ℝ) * partial3 m (fun y => zrReal y 1) x +
        (3 / 7 : ℝ) * partial3 m (fun y => zrReal y 2) x := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [wrReal,
        partial3_add ((contDiff_const.mul (hz_sm 0)).add (contDiff_const.mul (hz_sm 1)))
          (contDiff_const.mul (hz_sm 2)),
        partial3_add (contDiff_const.mul (hz_sm 0)) (contDiff_const.mul (hz_sm 1)),
        partial3_const_mul _ (hz_sm 0), partial3_const_mul _ (hz_sm 1),
        partial3_const_mul _ (hz_sm 2)]
  have hwi (m : Fin 3) :
      partial3 m (fun y => wiReal y 0) x =
        (6 / 7 : ℝ) * partial3 m (fun y => ziReal y 0) x +
        (3 / 7 : ℝ) * partial3 m (fun y => ziReal y 1) x +
        (2 / 7 : ℝ) * partial3 m (fun y => ziReal y 2) x ∧
      partial3 m (fun y => wiReal y 1) x =
        (-3 / 7 : ℝ) * partial3 m (fun y => ziReal y 0) x +
        (2 / 7 : ℝ) * partial3 m (fun y => ziReal y 1) x +
        (6 / 7 : ℝ) * partial3 m (fun y => ziReal y 2) x ∧
      partial3 m (fun y => wiReal y 2) x =
        (2 / 7 : ℝ) * partial3 m (fun y => ziReal y 0) x +
        (-6 / 7 : ℝ) * partial3 m (fun y => ziReal y 1) x +
        (3 / 7 : ℝ) * partial3 m (fun y => ziReal y 2) x := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [wiReal,
        partial3_add ((contDiff_const.mul (hzi_sm 0)).add (contDiff_const.mul (hzi_sm 1)))
          (contDiff_const.mul (hzi_sm 2)),
        partial3_add (contDiff_const.mul (hzi_sm 0)) (contDiff_const.mul (hzi_sm 1)),
        partial3_const_mul _ (hzi_sm 0), partial3_const_mul _ (hzi_sm 1),
        partial3_const_mul _ (hzi_sm 2)]
  have horth :
      (partial3 i (fun y => wrReal y 0) x * partial3 j (fun y => wrReal y 0) x +
       partial3 i (fun y => wrReal y 1) x * partial3 j (fun y => wrReal y 1) x +
       partial3 i (fun y => wrReal y 2) x * partial3 j (fun y => wrReal y 2) x) +
      (partial3 i (fun y => wiReal y 0) x * partial3 j (fun y => wiReal y 0) x +
       partial3 i (fun y => wiReal y 1) x * partial3 j (fun y => wiReal y 1) x +
       partial3 i (fun y => wiReal y 2) x * partial3 j (fun y => wiReal y 2) x) =
      (partial3 i (fun y => zrReal y 0) x * partial3 j (fun y => zrReal y 0) x +
       partial3 i (fun y => ziReal y 0) x * partial3 j (fun y => ziReal y 0) x) +
      (partial3 i (fun y => zrReal y 1) x * partial3 j (fun y => zrReal y 1) x +
       partial3 i (fun y => ziReal y 1) x * partial3 j (fun y => ziReal y 1) x) +
      (partial3 i (fun y => zrReal y 2) x * partial3 j (fun y => zrReal y 2) x +
       partial3 i (fun y => ziReal y 2) x * partial3 j (fun y => ziReal y 2) x) := by
    rw [(hwr i).1, (hwr i).2.1, (hwr i).2.2, (hwr j).1, (hwr j).2.1, (hwr j).2.2,
      (hwi i).1, (hwi i).2.1, (hwi i).2.2, (hwi j).1, (hwi j).2.1, (hwi j).2.2]
    ring
  rw [horth]
  clear hcone hsum_w horth
  revert i j
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]
    nlinarith [Real.sin_sq_add_cos_sq (x 0)]
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    ring
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide]
    ring
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    ring
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]
    nlinarith [Real.sin_sq_add_cos_sq (x 1)]
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
    ring
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide]
    ring
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
    ring
  · simp only [partial3_zrReal, partial3_ziReal, ↓reduceIte,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    nlinarith [Real.sin_sq_add_cos_sq (x 2)]

-- ============================================================================
-- Section 4: Taylor Formal Power Series Bridge `realFPS : (R 3 → ℝ) → FPS ℝ`
-- ============================================================================

/-- Iterated partial derivative `∂_i^m g`. -/
def iterPartial3 (i : Fin 3) : ℕ → (R 3 → ℝ) → (R 3 → ℝ)
  | 0, g => g
  | m + 1, g => partial3 i (iterPartial3 i m g)

/-- Multi-index partial derivative `∂^α g = ∂_2^{α_2} ∂_1^{α_1} ∂_0^{α_0} g`. -/
def wordPartial3 (α : MI3) (g : R 3 → ℝ) : R 3 → ℝ :=
  iterPartial3 2 α.2.2 (iterPartial3 1 α.2.1 (iterPartial3 0 α.1 g))

/-- Taylor formal power series of `g : R 3 → ℝ` at `0 ∈ ℝ³`. -/
def realFPS (g : R 3 → ℝ) : FPS ℝ :=
  ⟨fun α => ((α.fact : ℝ)⁻¹) * wordPartial3 α g 0⟩

lemma iterPartial3_smooth {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) (m : ℕ) :
    ContDiff ℝ ∞ (iterPartial3 i m g) := by
  induction m with
  | zero => exact hg
  | succ m ih => exact partial3_smooth ih i

lemma wordPartial3_smooth {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (α : MI3) :
    ContDiff ℝ ∞ (wordPartial3 α g) :=
  iterPartial3_smooth (iterPartial3_smooth (iterPartial3_smooth hg 0 _) 1 _) 2 _

lemma partial3_iterPartial3_comm {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin 3) (m : ℕ) :
    partial3 i (iterPartial3 j m g) = iterPartial3 j m (partial3 i g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterPartial3]
    rw [partial3_comm (iterPartial3_smooth hg j m) i j, ih]

lemma partial3_wordPartial3 {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) (α : MI3) :
    partial3 i (wordPartial3 α g) = wordPartial3 (α.add (MI3.unit i)) g := by
  rcases α with ⟨a, b, c⟩
  fin_cases i
  · change partial3 0 (iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a g))) =
      iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 (a + 1) g))
    rw [partial3_iterPartial3_comm (iterPartial3_smooth (iterPartial3_smooth hg 0 a) 1 b) 0 2 c,
      partial3_iterPartial3_comm (iterPartial3_smooth hg 0 a) 0 1 b]
    rfl
  · change partial3 1 (iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a g))) =
      iterPartial3 2 c (iterPartial3 1 (b + 1) (iterPartial3 0 a g))
    rw [partial3_iterPartial3_comm (iterPartial3_smooth (iterPartial3_smooth hg 0 a) 1 b) 1 2 c]
    rfl
  · rfl

lemma wordPartial3_partial3 {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) (α : MI3) :
    wordPartial3 α (partial3 i g) = wordPartial3 (α.add (MI3.unit i)) g := by
  rcases α with ⟨a, b, c⟩
  rw [← partial3_wordPartial3 hg i (a, b, c)]
  unfold wordPartial3
  rw [partial3_iterPartial3_comm (iterPartial3_smooth (iterPartial3_smooth hg 0 a) 1 b) i 2 c,
    partial3_iterPartial3_comm (iterPartial3_smooth hg 0 a) i 1 b,
    partial3_iterPartial3_comm hg i 0 a]

lemma iterPartial3_const (c : ℝ) (i : Fin 3) (m : ℕ) :
    iterPartial3 i m (fun _ => c) = if m = 0 then (fun _ => c) else (fun _ => 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterPartial3, ih, Nat.succ_ne_zero, ↓reduceIte]
    split_ifs <;> simp [partial3_const]

lemma iterPartial3_add {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (m : ℕ) :
    iterPartial3 i m (fun x => f x + g x) =
      fun x => iterPartial3 i m f x + iterPartial3 i m g x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterPartial3, ih]
    exact partial3_add (iterPartial3_smooth hf i m) (iterPartial3_smooth hg i m) i

lemma iterPartial3_sub {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (m : ℕ) :
    iterPartial3 i m (fun x => f x - g x) =
      fun x => iterPartial3 i m f x - iterPartial3 i m g x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterPartial3, ih]
    exact partial3_sub (iterPartial3_smooth hf i m) (iterPartial3_smooth hg i m) i

lemma iterPartial3_neg {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (m : ℕ) :
    iterPartial3 i m (fun x => -f x) = fun x => -iterPartial3 i m f x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterPartial3, ih]
    exact partial3_neg (iterPartial3_smooth hf i m) i

lemma iterPartial3_const_mul (c : ℝ) {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (m : ℕ) :
    iterPartial3 i m (fun x => c * f x) = fun x => c * iterPartial3 i m f x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterPartial3, ih]
    exact partial3_const_mul c (iterPartial3_smooth hf i m) i

lemma wordPartial3_add {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : MI3) :
    wordPartial3 α (fun x => f x + g x) =
      fun x => wordPartial3 α f x + wordPartial3 α g x := by
  unfold wordPartial3
  rw [iterPartial3_add hf hg,
    iterPartial3_add (iterPartial3_smooth hf 0 _) (iterPartial3_smooth hg 0 _),
    iterPartial3_add (iterPartial3_smooth (iterPartial3_smooth hf 0 _) 1 _)
      (iterPartial3_smooth (iterPartial3_smooth hg 0 _) 1 _)]

lemma wordPartial3_sub {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : MI3) :
    wordPartial3 α (fun x => f x - g x) =
      fun x => wordPartial3 α f x - wordPartial3 α g x := by
  unfold wordPartial3
  rw [iterPartial3_sub hf hg,
    iterPartial3_sub (iterPartial3_smooth hf 0 _) (iterPartial3_smooth hg 0 _),
    iterPartial3_sub (iterPartial3_smooth (iterPartial3_smooth hf 0 _) 1 _)
      (iterPartial3_smooth (iterPartial3_smooth hg 0 _) 1 _)]

lemma wordPartial3_neg {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (α : MI3) :
    wordPartial3 α (fun x => -f x) = fun x => -wordPartial3 α f x := by
  unfold wordPartial3
  rw [iterPartial3_neg hf,
    iterPartial3_neg (iterPartial3_smooth hf 0 _),
    iterPartial3_neg (iterPartial3_smooth (iterPartial3_smooth hf 0 _) 1 _)]

lemma wordPartial3_const_mul (c : ℝ) {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (α : MI3) :
    wordPartial3 α (fun x => c * f x) = fun x => c * wordPartial3 α f x := by
  unfold wordPartial3
  rw [iterPartial3_const_mul c hf,
    iterPartial3_const_mul c (iterPartial3_smooth hf 0 _),
    iterPartial3_const_mul c (iterPartial3_smooth (iterPartial3_smooth hf 0 _) 1 _)]

lemma realFPS_zero_coeff (g : R 3 → ℝ) : (realFPS g).coeff MI3.zero = g 0 := by
  simp [realFPS, MI3.zero, MI3.fact, wordPartial3, iterPartial3]

lemma realFPS_coeff_mul_fact (g : R 3 → ℝ) (α : MI3) :
    (α.fact : ℝ) * (realFPS g).coeff α = wordPartial3 α g 0 := by
  have hne : (α.fact : ℝ) ≠ 0 := by
    have hp : 0 < α.fact := by
      unfold MI3.fact; exact mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    exact Nat.cast_ne_zero.mpr (ne_of_gt hp)
  simp only [realFPS]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

lemma realFPS_const (c : ℝ) : realFPS (fun _ => c) = FPS.C c := by
  ext ⟨a, b, d⟩
  simp only [realFPS, FPS.C_coeff, MI3.zero, wordPartial3]
  by_cases ha : a = 0
  · subst ha
    simp only [iterPartial3]
    by_cases hb : b = 0
    · subst hb
      simp only [iterPartial3]
      by_cases hd : d = 0
      · subst hd; simp [iterPartial3, MI3.fact]
      · simp [iterPartial3_const, hd]
    · rw [iterPartial3_const c 1 b]
      simp only [hb, ↓reduceIte]
      rw [iterPartial3_const 0 2 d]
      split_ifs <;> simp [hb]
  · rw [iterPartial3_const c 0 a]
    simp only [ha, ↓reduceIte]
    rw [iterPartial3_const 0 1 b]
    split_ifs <;> simp [iterPartial3_const, ha]

lemma realFPS_add {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    realFPS (fun x => f x + g x) = realFPS f + realFPS g := by
  ext α
  simp only [realFPS, FPS.add_coeff, wordPartial3_add hf hg, mul_add]

lemma realFPS_sub {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    realFPS (fun x => f x - g x) = realFPS f - realFPS g := by
  ext α
  simp only [realFPS, FPS.sub_coeff, wordPartial3_sub hf hg, mul_sub]

lemma realFPS_neg {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    realFPS (fun x => -f x) = -realFPS f := by
  ext α
  simp only [realFPS, FPS.neg_coeff, wordPartial3_neg hf, mul_neg]

lemma realFPS_const_mul (c : ℝ) {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    realFPS (fun x => c * f x) = FPS.C c * realFPS f := by
  ext α
  rw [FPS.C_mul_coeff]
  simp only [realFPS, wordPartial3_const_mul c hf]
  ring

lemma realFPS_sum {ι : Type*} (s : Finset ι) {f : ι → R 3 → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) :
    realFPS (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, realFPS (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realFPS_const, FPS.C_zero]
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun x => ∑ b ∈ s, f b x) :=
      ContDiff.sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h1 : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, realFPS_add hfa hfs, ih fun b hb => hf b (Finset.mem_insert_of_mem hb),
      Finset.sum_insert ha]

lemma realFPS_partial3 {g : R 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    realFPS (partial3 i g) = FPS.D i (realFPS g) := by
  ext ⟨a, b, c⟩
  revert i
  refine fin3_cases ?_ ?_ ?_
  · simp only [realFPS, FPS.D, wordPartial3_partial3 hg 0, MI3.add, MI3.unit, add_zero, MI3.fact,
      Nat.factorial_succ, Nat.cast_mul]
    have hpos : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    field_simp
  · simp only [realFPS, FPS.D, wordPartial3_partial3 hg 1, MI3.add, MI3.unit, add_zero, MI3.fact,
      Nat.factorial_succ, Nat.cast_mul]
    have hpos : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    field_simp
  · simp only [realFPS, FPS.D, wordPartial3_partial3 hg 2, MI3.add, MI3.unit, add_zero, MI3.fact,
      Nat.factorial_succ, Nat.cast_mul]
    have hpos : ((c + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
    field_simp

/-- Taylor series homomorphism on products (by degree induction via `realFPS_partial3` + `FPS.D_mul`). -/
theorem realFPS_mul {f g : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    realFPS (fun x => f x * g x) = realFPS f * realFPS g := by
  have hdeg : ∀ d : ℕ, ∀ (f g : R 3 → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∀ α : MI3, α.deg = d → (realFPS (fun x => f x * g x)).coeff α = (realFPS f * realFPS g).coeff α := by
    intro d
    induction d with
    | zero =>
      intro f g _ _ ⟨a, b, c⟩ hα
      simp only [MI3.deg] at hα
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha; subst hb; subst hc
      change (realFPS (fun x => f x * g x)).coeff MI3.zero = (realFPS f * realFPS g).coeff MI3.zero
      rw [realFPS_zero_coeff, show (realFPS f * realFPS g).coeff MI3.zero =
        (realFPS f).coeff MI3.zero * (realFPS g).coeff MI3.zero from FPS.constHom.map_mul _ _,
        realFPS_zero_coeff, realFPS_zero_coeff]
    | succ d ih =>
      intro f g hf hg ⟨a, b, c⟩ hα
      have step (i : Fin 3) (β : MI3) (m : ℕ) (hβ : β.deg = d)
          (hD_lhs : ((m + 1 : ℕ) : ℝ) * (realFPS (fun x => f x * g x)).coeff (a, b, c) =
            (FPS.D i (realFPS (fun x => f x * g x))).coeff β)
          (hD_rhs : ((m + 1 : ℕ) : ℝ) * (realFPS f * realFPS g).coeff (a, b, c) =
            (FPS.D i (realFPS f * realFPS g)).coeff β) :
          (realFPS (fun x => f x * g x)).coeff (a, b, c) = (realFPS f * realFPS g).coeff (a, b, c) := by
        have hEqD : (FPS.D i (realFPS (fun x => f x * g x))).coeff β =
            (FPS.D i (realFPS f * realFPS g)).coeff β := by
          rw [← realFPS_partial3 (hf.mul hg) i, partial3_mul hf hg i,
            realFPS_add ((partial3_smooth hf i).mul hg) (hf.mul (partial3_smooth hg i)),
            FPS.D_mul i, FPS.add_coeff, FPS.add_coeff,
            ih _ _ (partial3_smooth hf i) hg β hβ, ih _ _ hf (partial3_smooth hg i) β hβ,
            realFPS_partial3 hf i, realFPS_partial3 hg i]
        have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact mul_left_cancel₀ hpos (hD_lhs.trans (hEqD.trans hD_rhs.symm))
      rcases a with _ | a
      · rcases b with _ | b
        · rcases c with _ | c
          · simp [MI3.deg] at hα
          · exact step 2 (0, 0, c) c (by simp only [MI3.deg] at hα ⊢; omega)
              (by simp [FPS.D]) (by simp [FPS.D])
        · exact step 1 (0, b, c) b (by simp only [MI3.deg] at hα ⊢; omega)
            (by simp [FPS.D]) (by simp [FPS.D])
      · exact step 0 (a, b, c) a (by simp only [MI3.deg] at hα ⊢; omega)
          (by simp [FPS.D]) (by simp [FPS.D])
  ext α
  exact hdeg α.deg f g hf hg α rfl

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) {f : ι → R 3 → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) :
    ContDiff ℝ ∞ (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | insert a s ha ih =>
    have h1 : (fun x => ∏ b ∈ insert a s, f b x) = fun x => f a x * ∏ b ∈ s, f b x := by
      funext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma realFPS_prod {ι : Type*} (s : Finset ι) {f : ι → R 3 → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) :
    realFPS (fun x => ∏ a ∈ s, f a x) = ∏ a ∈ s, realFPS (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realFPS_const, FPS.C_one]
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun x => ∏ b ∈ s, f b x) :=
      contDiff_finset_prod s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h1 : (fun x => ∏ b ∈ insert a s, f b x) = fun x => f a x * ∏ b ∈ s, f b x := by
      funext x; exact Finset.prod_insert ha
    rw [h1, realFPS_mul hfa hfs, ih fun b hb => hf b (Finset.mem_insert_of_mem hb),
      Finset.prod_insert ha]

lemma realFPS_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (R 3 → ℝ)}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    realFPS (fun x => (Matrix.of fun i j => A i j x).det) =
      (Matrix.of fun i j => realFPS (A i j)).det := by
  have hfn : (fun x => (Matrix.of fun i j => A i j x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A (σ i) i x := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hfn, realFPS_sum _ fun σ _ => contDiff_const.mul (contDiff_finset_prod _ fun i _ => hA (σ i) i),
    Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [realFPS_const_mul _ (contDiff_finset_prod _ fun i _ => hA (σ i) i),
    realFPS_prod _ fun i _ => hA (σ i) i, Units.smul_def, zsmul_eq_mul]
  have hz : ((Equiv.Perm.sign σ : ℤ) : FPS ℝ) = FPS.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := rfl
  rw [hz]; rfl

-- ============================================================================
-- Section 5: Taylor Series of `cos`, `sin`, and `coneTorus37Coord` up to Degree 8
-- ============================================================================

private lemma invFact8_real_eq (k : ℕ) (hk : k ≤ 8) :
    invFact8 rdReal k = ((k.factorial : ℝ)⁻¹) := by
  have h := invFact8_mul rdReal k hk
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact eq_inv_of_mul_eq_one_right h

private lemma iterPartial3_trig_same (i : Fin 3) :
    ∀ m : ℕ,
      iterPartial3 i m (fun x : R 3 => Real.cos (x i)) =
        (fun x => (if (m / 2) % 2 = 0 then (1 : ℝ) else -1) *
          (if m % 2 = 0 then Real.cos (x i) else -Real.sin (x i))) ∧
      iterPartial3 i m (fun x : R 3 => Real.sin (x i)) =
        (fun x => (if (m / 2) % 2 = 0 then (1 : ℝ) else -1) *
          (if m % 2 = 0 then Real.sin (x i) else Real.cos (x i))) := by
  have hc : ContDiff ℝ ∞ (fun x : R 3 => Real.cos (x i)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)
  have hs : ContDiff ℝ ∞ (fun x : R 3 => Real.sin (x i)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)
  intro m
  induction m with
  | zero =>
    constructor <;> funext x <;> simp [iterPartial3]
  | succ m ih =>
    constructor
    · simp only [iterPartial3, ih.1]
      rw [partial3_const_mul]
      · funext x
        by_cases hp : m % 2 = 0
        · have hp1 : (m + 1) % 2 = 1 := by omega
          have hd1 : (m + 1) / 2 = m / 2 := by omega
          simp only [hp, ↓reduceIte, partial3_cos, hp1, show (1 : ℕ) ≠ 0 by decide, hd1]
        · have hp1 : (m + 1) % 2 = 0 := by omega
          have hd1 : (m + 1) / 2 = m / 2 + 1 := by omega
          simp only [hp, ↓reduceIte, partial3_neg hs, partial3_sin, hp1, hd1]
          by_cases hq : (m / 2) % 2 = 0
          · have hq1 : (m / 2 + 1) % 2 = 1 := by omega
            simp only [hq, hq1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; ring
          · have hq1 : (m / 2 + 1) % 2 = 0 := by omega
            simp only [hq, hq1, ↓reduceIte]; ring
      · split_ifs; exact hc; exact hs.neg
    · simp only [iterPartial3, ih.2]
      rw [partial3_const_mul]
      · funext x
        by_cases hp : m % 2 = 0
        · have hp1 : (m + 1) % 2 = 1 := by omega
          have hd1 : (m + 1) / 2 = m / 2 := by omega
          simp only [hp, ↓reduceIte, partial3_sin, hp1, show (1 : ℕ) ≠ 0 by decide, hd1]
        · have hp1 : (m + 1) % 2 = 0 := by omega
          have hd1 : (m + 1) / 2 = m / 2 + 1 := by omega
          simp only [hp, ↓reduceIte, partial3_cos, hp1, hd1]
          by_cases hq : (m / 2) % 2 = 0
          · have hq1 : (m / 2 + 1) % 2 = 1 := by omega
            simp only [hq, hq1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; ring
          · have hq1 : (m / 2 + 1) % 2 = 0 := by omega
            simp only [hq, hq1, ↓reduceIte]; ring
      · split_ifs; exact hs; exact hc

private lemma iterPartial3_trig_diff {i j : Fin 3} (hij : i ≠ j) {m : ℕ} (hm : 0 < m) :
    iterPartial3 i m (fun x : R 3 => Real.cos (x j)) = (fun _ => 0) ∧
    iterPartial3 i m (fun x : R 3 => Real.sin (x j)) = (fun _ => 0) := by
  rcases m with _ | m
  · omega
  · have step (f : R 3 → ℝ) (hf0 : partial3 i f = fun _ => 0) :
        iterPartial3 i (m + 1) f = fun _ => 0 := by
      have hcomm : iterPartial3 i (m + 1) f = iterPartial3 i m (partial3 i f) := by
        clear hf0 hm
        induction m with
        | zero => rfl
        | succ k ih =>
          change partial3 i (iterPartial3 i (k + 1) f) = partial3 i (iterPartial3 i k (partial3 i f))
          rw [ih]
      rw [hcomm, hf0, iterPartial3_const]
      split_ifs <;> rfl
    exact ⟨step _ (by rw [partial3_cos]; simp [hij]),
      step _ (by rw [partial3_sin]; simp [hij])⟩

lemma realFPS_cos (i : Fin 3) :
    FPS.EqUpTo 8 (realFPS (fun x : R 3 => Real.cos (x i))) (cosFPS rdReal i) := by
  intro ⟨a, b, c⟩ hdeg
  simp only [MI3.deg] at hdeg
  revert i
  refine fin3_cases ?_ ?_ ?_
  · simp only [realFPS, cosFPS, wordPartial3]
    by_cases hbc : b = 0 ∧ c = 0
    · rcases hbc with ⟨rfl, rfl⟩
      simp only [iterPartial3, true_and, (iterPartial3_trig_same 0 a).1, Pi.zero_apply,
        Real.cos_zero, Real.sin_zero, neg_zero, MI3.fact, Nat.factorial_zero, mul_one]
      by_cases hp : a % 2 = 0
      · simp only [hp, ↓reduceIte, mul_one, invFact8_real_eq a (by omega)]
        ring
      · simp only [hp, ↓reduceIte, mul_zero]
    · have hzero : iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a (fun x : R 3 => Real.cos (x 0)))) 0 = 0 := by
        rw [(iterPartial3_trig_same 0 a).1]
        set sgn : ℝ := if (a / 2) % 2 = 0 then 1 else -1
        have hne1 : (1 : Fin 3) ≠ 0 := by decide
        have hne2 : (2 : Fin 3) ≠ 0 := by decide
        have hsm : ContDiff ℝ ∞ (fun x : R 3 => if a % 2 = 0 then Real.cos (x 0) else -Real.sin (x 0)) := by
          split_ifs
          · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
          · exact (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).neg
        rw [iterPartial3_const_mul sgn hsm 1 b, iterPartial3_const_mul sgn (iterPartial3_smooth hsm 1 b) 2 c]
        by_cases hb : b = 0
        · subst hb
          have hc : 0 < c := by omega
          simp only [iterPartial3]
          by_cases ha2 : a % 2 = 0
          · simp only [ha2, ↓reduceIte, (iterPartial3_trig_diff hne2 hc).1, mul_zero]
          · simp only [ha2, ↓reduceIte]
            rw [iterPartial3_neg (f := fun x : R 3 => Real.sin (x 0))
                (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)) 2 c,
              (iterPartial3_trig_diff hne2 hc).2]
            simp
        · have hb' : 0 < b := by omega
          have h1 : iterPartial3 1 b (fun x : R 3 => if a % 2 = 0 then Real.cos (x 0) else -Real.sin (x 0)) =
              fun _ => 0 := by
            by_cases ha2 : a % 2 = 0
            · simp only [ha2, ↓reduceIte, (iterPartial3_trig_diff hne1 hb').1]
            · simp only [ha2, ↓reduceIte]
              rw [iterPartial3_neg (f := fun x : R 3 => Real.sin (x 0))
                (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)) 1 b,
                (iterPartial3_trig_diff hne1 hb').2]
              funext _; simp
          rw [h1, iterPartial3_const]
          split_ifs <;> ring
      rw [hzero, mul_zero]
      have hnot : ¬ (b = 0 ∧ c = 0 ∧ a % 2 = 0) := fun h => hbc ⟨h.1, h.2.1⟩
      simp [hnot]
  · simp only [realFPS, cosFPS, wordPartial3]
    by_cases hac : a = 0 ∧ c = 0
    · rcases hac with ⟨rfl, rfl⟩
      simp only [iterPartial3, true_and, (iterPartial3_trig_same 1 b).1, Pi.zero_apply,
        Real.cos_zero, Real.sin_zero, neg_zero, MI3.fact, Nat.factorial_zero, one_mul, mul_one]
      by_cases hp : b % 2 = 0
      · simp only [hp, ↓reduceIte, mul_one, invFact8_real_eq b (by omega)]
        ring
      · simp only [hp, ↓reduceIte, mul_zero]
    · have hzero : iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a (fun x : R 3 => Real.cos (x 1)))) 0 = 0 := by
        by_cases ha : a = 0
        · subst ha
          have hc : 0 < c := by omega
          simp only [iterPartial3]
          rw [(iterPartial3_trig_same 1 b).1]
          set sgn : ℝ := if (b / 2) % 2 = 0 then 1 else -1
          have hsm : ContDiff ℝ ∞ (fun x : R 3 => if b % 2 = 0 then Real.cos (x 1) else -Real.sin (x 1)) := by
            split_ifs
            · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
            · exact (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)).neg
          rw [iterPartial3_const_mul sgn hsm 2 c]
          have hne2 : (2 : Fin 3) ≠ 1 := by decide
          by_cases hb2 : b % 2 = 0
          · simp only [hb2, ↓reduceIte, (iterPartial3_trig_diff hne2 hc).1, mul_zero]
          · simp only [hb2, ↓reduceIte]
            rw [iterPartial3_neg (f := fun x : R 3 => Real.sin (x 1))
                (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)) 2 c,
              (iterPartial3_trig_diff hne2 hc).2]
            simp
        · have ha' : 0 < a := by omega
          rw [(iterPartial3_trig_diff (by decide : (0 : Fin 3) ≠ 1) ha').1, iterPartial3_const]
          split_ifs <;> simp [iterPartial3_const]
      rw [hzero, mul_zero]
      have hnot : ¬ (a = 0 ∧ c = 0 ∧ b % 2 = 0) := fun h => hac ⟨h.1, h.2.1⟩
      simp [hnot]
  · simp only [realFPS, cosFPS, wordPartial3]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp only [iterPartial3, true_and, (iterPartial3_trig_same 2 c).1, Pi.zero_apply,
        Real.cos_zero, Real.sin_zero, neg_zero, MI3.fact, Nat.factorial_zero, one_mul]
      by_cases hp : c % 2 = 0
      · simp only [hp, ↓reduceIte, mul_one, invFact8_real_eq c (by omega)]
        ring
      · simp only [hp, ↓reduceIte, mul_zero]
    · have hzero : iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a (fun x : R 3 => Real.cos (x 2)))) 0 = 0 := by
        by_cases ha : a = 0
        · subst ha
          have hb : 0 < b := by omega
          simp only [iterPartial3]
          rw [(iterPartial3_trig_diff (by decide : (1 : Fin 3) ≠ 2) hb).1, iterPartial3_const]
          split_ifs <;> rfl
        · have ha' : 0 < a := by omega
          rw [(iterPartial3_trig_diff (by decide : (0 : Fin 3) ≠ 2) ha').1, iterPartial3_const]
          split_ifs <;> simp [iterPartial3_const]
      rw [hzero, mul_zero]
      have hnot : ¬ (a = 0 ∧ b = 0 ∧ c % 2 = 0) := fun h => hab ⟨h.1, h.2.1⟩
      simp [hnot]

lemma realFPS_sin (i : Fin 3) :
    FPS.EqUpTo 8 (realFPS (fun x : R 3 => Real.sin (x i))) (sinFPS rdReal i) := by
  intro ⟨a, b, c⟩ hdeg
  simp only [MI3.deg] at hdeg
  revert i
  refine fin3_cases ?_ ?_ ?_
  · simp only [realFPS, sinFPS, wordPartial3]
    by_cases hbc : b = 0 ∧ c = 0
    · rcases hbc with ⟨rfl, rfl⟩
      simp only [iterPartial3, true_and, (iterPartial3_trig_same 0 a).2, Pi.zero_apply,
        Real.cos_zero, Real.sin_zero, MI3.fact, Nat.factorial_zero, mul_one]
      by_cases hp : a % 2 = 1
      · simp only [hp, Nat.one_ne_zero, ↓reduceIte, mul_one, invFact8_real_eq a (by omega)]
        ring
      · have hp0 : a % 2 = 0 := by omega
        simp only [hp, ↓reduceIte]
        simp [hp0]
    · have hzero : iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a (fun x : R 3 => Real.sin (x 0)))) 0 = 0 := by
        rw [(iterPartial3_trig_same 0 a).2]
        set sgn : ℝ := if (a / 2) % 2 = 0 then 1 else -1
        have hne1 : (1 : Fin 3) ≠ 0 := by decide
        have hne2 : (2 : Fin 3) ≠ 0 := by decide
        have hsm : ContDiff ℝ ∞ (fun x : R 3 => if a % 2 = 0 then Real.sin (x 0) else Real.cos (x 0)) := by
          split_ifs
          · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
          · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
        rw [iterPartial3_const_mul sgn hsm 1 b, iterPartial3_const_mul sgn (iterPartial3_smooth hsm 1 b) 2 c]
        by_cases hb : b = 0
        · subst hb
          have hc : 0 < c := by omega
          simp only [iterPartial3]
          by_cases ha2 : a % 2 = 0
          · simp only [ha2, ↓reduceIte, (iterPartial3_trig_diff hne2 hc).2, mul_zero]
          · simp only [ha2, ↓reduceIte, (iterPartial3_trig_diff hne2 hc).1, mul_zero]
        · have hb' : 0 < b := by omega
          have h1 : iterPartial3 1 b (fun x : R 3 => if a % 2 = 0 then Real.sin (x 0) else Real.cos (x 0)) =
              fun _ => 0 := by
            by_cases ha2 : a % 2 = 0
            · simp only [ha2, ↓reduceIte, (iterPartial3_trig_diff hne1 hb').2]
            · simp only [ha2, ↓reduceIte, (iterPartial3_trig_diff hne1 hb').1]
          rw [h1, iterPartial3_const]
          split_ifs <;> ring
      rw [hzero, mul_zero]
      have hnot : ¬ (b = 0 ∧ c = 0 ∧ a % 2 = 1) := fun h => hbc ⟨h.1, h.2.1⟩
      simp [hnot]
  · simp only [realFPS, sinFPS, wordPartial3]
    by_cases hac : a = 0 ∧ c = 0
    · rcases hac with ⟨rfl, rfl⟩
      simp only [iterPartial3, true_and, (iterPartial3_trig_same 1 b).2, Pi.zero_apply,
        Real.cos_zero, Real.sin_zero, MI3.fact, Nat.factorial_zero, one_mul, mul_one]
      by_cases hp : b % 2 = 1
      · simp only [hp, Nat.one_ne_zero, ↓reduceIte, mul_one, invFact8_real_eq b (by omega)]
        ring
      · have hp0 : b % 2 = 0 := by omega
        simp only [hp, ↓reduceIte]
        simp [hp0]
    · have hzero : iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a (fun x : R 3 => Real.sin (x 1)))) 0 = 0 := by
        by_cases ha : a = 0
        · subst ha
          have hc : 0 < c := by omega
          simp only [iterPartial3]
          rw [(iterPartial3_trig_same 1 b).2]
          set sgn : ℝ := if (b / 2) % 2 = 0 then 1 else -1
          have hsm : ContDiff ℝ ∞ (fun x : R 3 => if b % 2 = 0 then Real.sin (x 1) else Real.cos (x 1)) := by
            split_ifs
            · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
            · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
          rw [iterPartial3_const_mul sgn hsm 2 c]
          have hne2 : (2 : Fin 3) ≠ 1 := by decide
          by_cases hb2 : b % 2 = 0
          · simp only [hb2, ↓reduceIte, (iterPartial3_trig_diff hne2 hc).2, mul_zero]
          · simp only [hb2, ↓reduceIte, (iterPartial3_trig_diff hne2 hc).1, mul_zero]
        · have ha' : 0 < a := by omega
          rw [(iterPartial3_trig_diff (by decide : (0 : Fin 3) ≠ 1) ha').2, iterPartial3_const]
          split_ifs <;> simp [iterPartial3_const]
      rw [hzero, mul_zero]
      have hnot : ¬ (a = 0 ∧ c = 0 ∧ b % 2 = 1) := fun h => hac ⟨h.1, h.2.1⟩
      simp [hnot]
  · simp only [realFPS, sinFPS, wordPartial3]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp only [iterPartial3, true_and, (iterPartial3_trig_same 2 c).2, Pi.zero_apply,
        Real.cos_zero, Real.sin_zero, MI3.fact, Nat.factorial_zero, one_mul]
      by_cases hp : c % 2 = 1
      · simp only [hp, Nat.one_ne_zero, ↓reduceIte, mul_one, invFact8_real_eq c (by omega)]
        ring
      · have hp0 : c % 2 = 0 := by omega
        simp only [hp, ↓reduceIte]
        simp [hp0]
    · have hzero : iterPartial3 2 c (iterPartial3 1 b (iterPartial3 0 a (fun x : R 3 => Real.sin (x 2)))) 0 = 0 := by
        by_cases ha : a = 0
        · subst ha
          have hb : 0 < b := by omega
          simp only [iterPartial3]
          rw [(iterPartial3_trig_diff (by decide : (1 : Fin 3) ≠ 2) hb).2, iterPartial3_const]
          split_ifs <;> rfl
        · have ha' : 0 < a := by omega
          rw [(iterPartial3_trig_diff (by decide : (0 : Fin 3) ≠ 2) ha').2, iterPartial3_const]
          split_ifs <;> simp [iterPartial3_const]
      rw [hzero, mul_zero]
      have hnot : ¬ (a = 0 ∧ b = 0 ∧ c % 2 = 1) := fun h => hab ⟨h.1, h.2.1⟩
      simp [hnot]

lemma realFPS_zrReal (k : Fin 3) :
    FPS.EqUpTo 8 (realFPS (fun x => zrReal x k)) (zrFPS rdReal k) := by
  have hc (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.cos (y m)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  have hs (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.sin (y m)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  fin_cases k
  · exact realFPS_cos 0
  · change FPS.EqUpTo 8 (realFPS (fun x => -Real.sin (x 1))) (-sinFPS rdReal 1)
    rw [realFPS_neg (hs 1)]
    exact (realFPS_sin 1).neg
  · change FPS.EqUpTo 8
      (realFPS (fun x => (-3 / 5 : ℝ) * Real.cos (x 2) + (4 / 5 : ℝ) * Real.sin (x 2)))
      (FPS.C (-3 * rdReal.inv5) * cosFPS rdReal 2 + FPS.C (4 * rdReal.inv5) * sinFPS rdReal 2)
    rw [realFPS_add (contDiff_const.mul (hc 2)) (contDiff_const.mul (hs 2)),
      realFPS_const_mul _ (hc 2), realFPS_const_mul _ (hs 2)]
    have h1 : (-3 / 5 : ℝ) = -3 * rdReal.inv5 := by simp [rdReal]; ring
    have h2 : (4 / 5 : ℝ) = 4 * rdReal.inv5 := by simp [rdReal]; ring
    rw [h1, h2]
    exact ((FPS.EqUpTo.refl _).mul (realFPS_cos 2)).add ((FPS.EqUpTo.refl _).mul (realFPS_sin 2))

lemma realFPS_ziReal (k : Fin 3) :
    FPS.EqUpTo 8 (realFPS (fun x => ziReal x k)) (ziFPS rdReal k) := by
  have hc (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.cos (y m)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  have hs (m : Fin 3) : ContDiff ℝ ∞ (fun y : R 3 => Real.sin (y m)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)
  fin_cases k
  · exact realFPS_sin 0
  · exact realFPS_cos 1
  · change FPS.EqUpTo 8
      (realFPS (fun x => (-4 / 5 : ℝ) * Real.cos (x 2) + (-3 / 5 : ℝ) * Real.sin (x 2)))
      (FPS.C (-4 * rdReal.inv5) * cosFPS rdReal 2 + FPS.C (-3 * rdReal.inv5) * sinFPS rdReal 2)
    rw [realFPS_add (contDiff_const.mul (hc 2)) (contDiff_const.mul (hs 2)),
      realFPS_const_mul _ (hc 2), realFPS_const_mul _ (hs 2)]
    have h1 : (-4 / 5 : ℝ) = -4 * rdReal.inv5 := by simp [rdReal]; ring
    have h2 : (-3 / 5 : ℝ) = -3 * rdReal.inv5 := by simp [rdReal]; ring
    rw [h1, h2]
    exact ((FPS.EqUpTo.refl _).mul (realFPS_cos 2)).add ((FPS.EqUpTo.refl _).mul (realFPS_sin 2))

lemma realFPS_wrReal (k : Fin 3) :
    FPS.EqUpTo 8 (realFPS (fun x => wrReal x k)) (wrFPS rdReal k) := by
  have hz (m : Fin 3) : ContDiff ℝ ∞ (fun y => zrReal y m) := (zrReal_analytic m).of_le (by simp)
  have step (a b c : ℝ) :
      FPS.EqUpTo 8
        (realFPS (fun x => (a / 7 : ℝ) * zrReal x 0 + (b / 7 : ℝ) * zrReal x 1 + (c / 7 : ℝ) * zrReal x 2))
        (FPS.C (a * rdReal.inv7) * zrFPS rdReal 0 + FPS.C (b * rdReal.inv7) * zrFPS rdReal 1 +
          FPS.C (c * rdReal.inv7) * zrFPS rdReal 2) := by
    rw [realFPS_add ((contDiff_const.mul (hz 0)).add (contDiff_const.mul (hz 1))) (contDiff_const.mul (hz 2)),
      realFPS_add (contDiff_const.mul (hz 0)) (contDiff_const.mul (hz 1)),
      realFPS_const_mul _ (hz 0), realFPS_const_mul _ (hz 1), realFPS_const_mul _ (hz 2)]
    have ha : (a / 7 : ℝ) = a * rdReal.inv7 := by simp [rdReal]; ring
    have hb : (b / 7 : ℝ) = b * rdReal.inv7 := by simp [rdReal]; ring
    have hc : (c / 7 : ℝ) = c * rdReal.inv7 := by simp [rdReal]; ring
    rw [ha, hb, hc]
    exact (((FPS.EqUpTo.refl _).mul (realFPS_zrReal 0)).add
      ((FPS.EqUpTo.refl _).mul (realFPS_zrReal 1))).add
      ((FPS.EqUpTo.refl _).mul (realFPS_zrReal 2))
  fin_cases k
  · exact step 6 3 2
  · exact step (-3) 2 6
  · exact step 2 (-6) 3

lemma realFPS_wiReal (k : Fin 3) :
    FPS.EqUpTo 8 (realFPS (fun x => wiReal x k)) (wiFPS rdReal k) := by
  have hz (m : Fin 3) : ContDiff ℝ ∞ (fun y => ziReal y m) := (ziReal_analytic m).of_le (by simp)
  have step (a b c : ℝ) :
      FPS.EqUpTo 8
        (realFPS (fun x => (a / 7 : ℝ) * ziReal x 0 + (b / 7 : ℝ) * ziReal x 1 + (c / 7 : ℝ) * ziReal x 2))
        (FPS.C (a * rdReal.inv7) * ziFPS rdReal 0 + FPS.C (b * rdReal.inv7) * ziFPS rdReal 1 +
          FPS.C (c * rdReal.inv7) * ziFPS rdReal 2) := by
    rw [realFPS_add ((contDiff_const.mul (hz 0)).add (contDiff_const.mul (hz 1))) (contDiff_const.mul (hz 2)),
      realFPS_add (contDiff_const.mul (hz 0)) (contDiff_const.mul (hz 1)),
      realFPS_const_mul _ (hz 0), realFPS_const_mul _ (hz 1), realFPS_const_mul _ (hz 2)]
    have ha : (a / 7 : ℝ) = a * rdReal.inv7 := by simp [rdReal]; ring
    have hb : (b / 7 : ℝ) = b * rdReal.inv7 := by simp [rdReal]; ring
    have hc : (c / 7 : ℝ) = c * rdReal.inv7 := by simp [rdReal]; ring
    rw [ha, hb, hc]
    exact (((FPS.EqUpTo.refl _).mul (realFPS_ziReal 0)).add
      ((FPS.EqUpTo.refl _).mul (realFPS_ziReal 1))).add
      ((FPS.EqUpTo.refl _).mul (realFPS_ziReal 2))
  fin_cases k
  · exact step 6 3 2
  · exact step (-3) 2 6
  · exact step 2 (-6) 3

lemma realFPS_rhoReal : FPS.EqUpTo 8 (realFPS rhoReal) (rhoFPS rdReal) := by
  have hu0_sm : ContDiff ℝ ∞ u0Real := u0Real_analytic.of_le (by simp)
  have hu1_sm : ContDiff ℝ ∞ u1Real := u1Real_analytic.of_le (by simp)
  have hrho_sm : ContDiff ℝ ∞ rhoReal := rhoReal_analytic.of_le (by simp)
  have hrho2_eq : FPS.EqUpTo 8 (realFPS rho2Real) (rho2FPS rdReal) := by
    change FPS.EqUpTo 8 (realFPS (fun x => u0Real x * u0Real x + u1Real x * u1Real x))
      (u0FPS rdReal * u0FPS rdReal + u1FPS rdReal * u1FPS rdReal)
    rw [realFPS_add (hu0_sm.mul hu0_sm) (hu1_sm.mul hu1_sm),
      realFPS_mul hu0_sm hu0_sm, realFPS_mul hu1_sm hu1_sm]
    exact ((realFPS_wrReal 0).mul (realFPS_wrReal 0)).add
      ((realFPS_wiReal 0).mul (realFPS_wiReal 0))
  have hsq_real : realFPS rhoReal * realFPS rhoReal = realFPS rho2Real := by
    rw [← realFPS_mul hrho_sm hrho_sm]
    congr 1; funext x; exact rhoReal_sq x
  have hsq : FPS.EqUpTo 8 (realFPS rhoReal * realFPS rhoReal) (rhoFPS rdReal * rhoFPS rdReal) :=
    (hsq_real ▸ hrho2_eq).trans (rhoFPS_sq rdReal).symm
  have h0 : (realFPS rhoReal).coeff MI3.zero = (rhoFPS rdReal).coeff MI3.zero := by
    rw [realFPS_zero_coeff, rhoReal_zero_val, rhoFPS_zero rdReal]
    simp [rdReal]; ring
  have hu : IsUnit ((2 : ℝ) * (realFPS rhoReal).coeff MI3.zero) := by
    rw [realFPS_zero_coeff, rhoReal_zero_val]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact FPS.sq_unique_upTo h0 hu hsq

lemma realFPS_invRhoReal : FPS.EqUpTo 8 (realFPS invRhoReal) (invRhoFPS rdReal) := by
  have hrho_sm : ContDiff ℝ ∞ rhoReal := rhoReal_analytic.of_le (by simp)
  have hinv_sm : ContDiff ℝ ∞ invRhoReal := invRhoReal_analytic.of_le (by simp)
  have hm1 : realFPS rhoReal * realFPS invRhoReal = 1 := by
    rw [← realFPS_mul hrho_sm hinv_sm]
    have hone : (fun x => rhoReal x * invRhoReal x) = fun _ => (1 : ℝ) := by
      funext x; exact mul_inv_cancel₀ (rhoReal_ne_zero x)
    rw [hone, realFPS_const, FPS.C_one]
  have hv : FPS.EqUpTo 8 (rhoFPS rdReal * realFPS invRhoReal) 1 := by
    have h1 : FPS.EqUpTo 8 (rhoFPS rdReal * realFPS invRhoReal) (realFPS rhoReal * realFPS invRhoReal) :=
      realFPS_rhoReal.symm.mul (FPS.EqUpTo.refl _)
    rw [hm1] at h1
    exact h1
  exact FPS.inv_unique_upTo hv (invRhoFPS_mul rdReal)

theorem coneTorus37Coord_fps (r : Fin 7) :
    FPS.EqUpTo 8 (realFPS (fun x => coneTorus37Coord x r)) (f0FPS rdReal r) := by
  have hu0_sm : ContDiff ℝ ∞ u0Real := u0Real_analytic.of_le (by simp)
  have hu1_sm : ContDiff ℝ ∞ u1Real := u1Real_analytic.of_le (by simp)
  have hrho_sm : ContDiff ℝ ∞ rhoReal := rhoReal_analytic.of_le (by simp)
  have hinv_sm : ContDiff ℝ ∞ invRhoReal := invRhoReal_analytic.of_le (by simp)
  fin_cases r
  · change FPS.EqUpTo 8
      (realFPS (fun x => ((1 / 2 : ℝ) * (u0Real x * u0Real x - u1Real x * u1Real x)) * invRhoReal x))
      (FPS.C rdReal.inv2 * (u0FPS rdReal * u0FPS rdReal - u1FPS rdReal * u1FPS rdReal) * invRhoFPS rdReal)
    rw [realFPS_mul (contDiff_const.mul ((hu0_sm.mul hu0_sm).sub (hu1_sm.mul hu1_sm))) hinv_sm,
      realFPS_const_mul _ ((hu0_sm.mul hu0_sm).sub (hu1_sm.mul hu1_sm)),
      realFPS_sub (hu0_sm.mul hu0_sm) (hu1_sm.mul hu1_sm),
      realFPS_mul hu0_sm hu0_sm, realFPS_mul hu1_sm hu1_sm]
    have hhalf : (1 / 2 : ℝ) = rdReal.inv2 := rfl
    rw [hhalf]
    exact ((FPS.EqUpTo.refl _).mul
      (((realFPS_wrReal 0).mul (realFPS_wrReal 0)).sub
        ((realFPS_wiReal 0).mul (realFPS_wiReal 0)))).mul realFPS_invRhoReal
  · change FPS.EqUpTo 8
      (realFPS (fun x => (u0Real x * u1Real x) * invRhoReal x))
      (u0FPS rdReal * u1FPS rdReal * invRhoFPS rdReal)
    rw [realFPS_mul (hu0_sm.mul hu1_sm) hinv_sm, realFPS_mul hu0_sm hu1_sm]
    exact ((realFPS_wrReal 0).mul (realFPS_wiReal 0)).mul realFPS_invRhoReal
  · change FPS.EqUpTo 8
      (realFPS (fun x => (Real.sqrt 3 / 2 : ℝ) * rhoReal x))
      (FPS.C (rdReal.s3 * rdReal.inv2) * rhoFPS rdReal)
    rw [realFPS_const_mul _ hrho_sm]
    have hs : (Real.sqrt 3 / 2 : ℝ) = rdReal.s3 * rdReal.inv2 := by simp [rdReal]; ring
    rw [hs]
    exact (FPS.EqUpTo.refl _).mul realFPS_rhoReal
  · exact realFPS_wrReal 1
  · exact realFPS_wiReal 1
  · exact realFPS_wrReal 2
  · exact realFPS_wiReal 2

-- ============================================================================
-- Section 6: Bridge `RingX 3 7` Evaluation on `coneTorus37Coord` to `FPS ℝ`
-- ============================================================================

/-- Evaluate `p ∈ RingX 3 7` along the 8-jet of `coneTorus37Coord` at `x ∈ ℝ³`. -/
def evX (p : RingX 3 7) (x : R 3) : ℝ :=
  denom p 8 (jet 8 coneTorus37Coord x)

lemma evX_smooth (p : RingX 3 7) : ContDiff ℝ ∞ (evX p) :=
  (denom_smooth p 8).comp (contDiff_iff_contDiffAt.mpr fun _ =>
    jet_smooth coneTorus37Coord_smooth.contDiffAt 8)

lemma evX_zero (x : R 3) : evX 0 x = 0 := map_zero _
lemma evX_one (x : R 3) : evX 1 x = 1 := map_one _
lemma evX_C (c : ℝ) (x : R 3) : evX (C c) x = c := by simp [evX, denom]
lemma evX_natCast (n : ℕ) (x : R 3) : evX (n : RingX 3 7) x = (n : ℝ) := map_natCast _ n
lemma evX_add (p q : RingX 3 7) (x : R 3) : evX (p + q) x = evX p x + evX q x := map_add _ p q
lemma evX_sub (p q : RingX 3 7) (x : R 3) : evX (p - q) x = evX p x - evX q x := map_sub _ p q
lemma evX_neg (p : RingX 3 7) (x : R 3) : evX (-p) x = -evX p x := map_neg _ p
lemma evX_mul (p q : RingX 3 7) (x : R 3) : evX (p * q) x = evX p x * evX q x := map_mul _ p q

lemma evX_sum {ι : Type*} (s : Finset ι) (f : ι → RingX 3 7) (x : R 3) :
    evX (∑ i ∈ s, f i) x = ∑ i ∈ s, evX (f i) x := map_sum _ f s

lemma evX_det {m : ℕ} (A : Matrix (Fin m) (Fin m) (RingX 3 7)) (x : R 3) :
    evX A.det x = (Matrix.of fun i j => evX (A i j) x).det := by
  change (MvPolynomial.aeval (gather 8 (jet 8 coneTorus37Coord x))) A.det = _
  rw [AlgHom.map_det]
  rfl

lemma evX_adjugate {m : ℕ} (A : Matrix (Fin m) (Fin m) (RingX 3 7)) (i j : Fin m) (x : R 3) :
    evX (A.adjugate i j) x = (Matrix.of fun a b => evX (A a b) x).adjugate i j := by
  let φ : RingX 3 7 →+* ℝ := (MvPolynomial.aeval (gather 8 (jet 8 coneTorus37Coord x))).toRingHom
  have h := congrFun (congrFun (φ.map_adjugate A) i) j
  have hmat : φ.mapMatrix A = Matrix.of fun a b => evX (A a b) x := rfl
  rw [hmat] at h
  exact h

lemma evX_total {k : ℕ} {p : RingX 3 7} (hp : p ∈ coeffs 3 7 k) (hk : k + 1 ≤ 8) (i : Fin 3) :
    evX (total 7 i p) = partial3 i (evX p) := by
  funext x
  exact denom_total coneTorus37Coord_smooth hp hk i x

lemma evX_wordTotal_replicate {k : ℕ} {p : RingX 3 7} (hp : p ∈ coeffs 3 7 k)
    (i : Fin 3) (m : ℕ) (hm : k + m ≤ 8) :
    evX (wordTotal (List.replicate m i) p) = iterPartial3 i m (evX p) := by
  induction m generalizing k p with
  | zero => rfl
  | succ m ih =>
    have h1 : List.replicate (m + 1) i = i :: List.replicate m i := rfl
    rw [h1, wordTotal_cons]
    have hp1 : total 7 i p ∈ coeffs 3 7 (k + 1) := deriv_raises i hp
    rw [ih hp1 (by omega), evX_total hp (by omega) i]
    clear hp hp1 ih hm h1
    induction m with
    | zero => rfl
    | succ m ih2 =>
      simp only [iterPartial3] at ih2 ⊢
      rw [ih2]

lemma evX_wordTotal {k : ℕ} {p : RingX 3 7} (hp : p ∈ coeffs 3 7 k)
    (α : MI3) (hα : k + α.deg ≤ 8) :
    evX (wordTotal α.word p) = wordPartial3 α (evX p) := by
  rcases α with ⟨a, b, c⟩
  simp only [MI3.deg] at hα
  unfold MI3.word wordPartial3
  rw [wordTotal_append, wordTotal_append]
  have hpa : wordTotal (List.replicate a 0) p ∈ coeffs 3 7 (k + a) := by
    have h := wordTotal_miWord_mem_coeffs (a, 0, 0) hp
    simpa [MI3.word, MI3.deg] using h
  have hpab : wordTotal (List.replicate b 1) (wordTotal (List.replicate a 0) p) ∈ coeffs 3 7 (k + a + b) := by
    have h := wordTotal_miWord_mem_coeffs (0, b, 0) hpa
    simpa [MI3.word, MI3.deg] using h
  rw [evX_wordTotal_replicate hpab 2 c (by omega),
    evX_wordTotal_replicate hpa 1 b (by omega),
    evX_wordTotal_replicate hp 0 a (by omega)]

lemma evX_u37 (r : Fin 7) (i : Fin 3) :
    evX (u37 r i) = partial3 i (fun x => coneTorus37Coord x r) := by
  funext x
  simp only [evX, denom, u37, U, aeval_X]
  rw [gather_unitMI (by decide : 1 ≤ 8) coneTorus37Coord_smooth x r i,
    fderiv_coneTorus37Coord_apply]

lemma evX_h37 (r : Fin 7) (i j : Fin 3) :
    evX (h37 r i j) = partial3 i (partial3 j (fun x => coneTorus37Coord x r)) := by
  unfold h37
  rw [evX_total (u37_mem r j) (by decide : 1 + 1 ≤ 8) i, evX_u37]

-- Flat metric consequences: `evX G37 = I`, `evX detG37 = 1`, `evX adjG37 = I`, `evX GammaNum37 = 0`!
lemma evX_G37 (i j : Fin 3) (x : R 3) :
    evX (G37 i j) x = if i = j then 1 else 0 := by
  change evX (∑ r : Fin 7, u37 r i * u37 r j) x = _
  rw [evX_sum Finset.univ (fun r => u37 r i * u37 r j) x]
  have hflat : (∑ r : Fin 7, fderiv ℝ coneTorus37Coord x (basisVector i) r *
      fderiv ℝ coneTorus37Coord x (basisVector j) r) = if i = j then 1 else 0 :=
    congrFun (congrFun (coneTorus37Coord_flat x) i) j
  rw [← hflat]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [evX_mul, evX_u37, evX_u37, fderiv_coneTorus37Coord_apply, fderiv_coneTorus37Coord_apply]

lemma evX_detG37 (x : R 3) : evX detG37 x = 1 := by
  unfold detG37
  rw [evX_det]
  have h1 : (Matrix.of fun i j => evX (G37 i j) x) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; simp [evX_G37, Matrix.one_apply]
  rw [h1, Matrix.det_one]

lemma evX_adjG37 (i j : Fin 3) (x : R 3) : evX (adjG37 i j) x = if i = j then 1 else 0 := by
  unfold adjG37
  rw [evX_adjugate]
  have h1 : (Matrix.of fun a b => evX (G37 a b) x) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b; simp [evX_G37, Matrix.one_apply]
  rw [h1, Matrix.adjugate_one, Matrix.one_apply]

/-- Koszul vanishing of numerator Christoffel symbols along the flat map `coneTorus37Coord`. -/
lemma evX_GammaNum37 (i j k : Fin 3) (x : R 3) : evX (GammaNum37 i j k) x = 0 := by
  let T : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c =>
    ∑ r : Fin 7, evX (h37 r a b) x * evX (u37 r c) x
  have hT_symm (a b c : Fin 3) : T a b c = T b a c := by
    dsimp only [T]
    refine Finset.sum_congr rfl fun r _ => by rw [h37_symm r a b]
  have hT_add (c a b : Fin 3) : T c a b + T c b a = 0 := by
    have hconst : evX (G37 a b) = fun _ => (if a = b then (1 : ℝ) else 0) :=
      funext (evX_G37 a b)
    have hd : partial3 c (evX (G37 a b)) x = 0 := by
      rw [hconst, partial3_const]
    have hsum : evX (G37 a b) = fun y => ∑ r : Fin 7, evX (u37 r a) y * evX (u37 r b) y := by
      funext y
      change evX (∑ r : Fin 7, u37 r a * u37 r b) y = _
      rw [evX_sum]
      exact Finset.sum_congr rfl fun r _ => evX_mul _ _ y
    rw [hsum, partial3_sum _ fun r _ => (evX_smooth _).mul (evX_smooth _)] at hd
    have hterm (r : Fin 7) :
        partial3 c (fun y => evX (u37 r a) y * evX (u37 r b) y) x =
          evX (h37 r c a) x * evX (u37 r b) x + evX (h37 r c b) x * evX (u37 r a) x := by
      rw [partial3_mul (evX_smooth _) (evX_smooth _),
        ← evX_total (u37_mem r a) (by decide : 1 + 1 ≤ 8) c,
        ← evX_total (u37_mem r b) (by decide : 1 + 1 ≤ 8) c]
      change evX (h37 r c a) x * evX (u37 r b) x + evX (u37 r a) x * evX (h37 r c b) x = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib] at hd
    exact hd
  have hT_zero (a b c : Fin 3) : T a b c = 0 := by
    have h1 := hT_add a b c
    have h2 := hT_add b a c
    have h3 := hT_add c a b
    have hs1 := hT_symm a b c
    have hs2 := hT_symm a c b
    have hs3 := hT_symm b c a
    linarith
  unfold GammaNum37
  rw [evX_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [evX_mul, evX_sum]
  have hinner : (∑ r : Fin 7, evX (h37 r i j * u37 r l) x) = T i j l :=
    Finset.sum_congr rfl fun r _ => evX_mul _ _ x
  rw [hinner, hT_zero i j l, mul_zero]

lemma evX_IINum37 (r : Fin 7) (s : Fin 6) :
    evX (IINum37 r s) =
      fun x => (slotMult3 s : ℝ) *
        partial3 (slotPair3 s).1 (partial3 (slotPair3 s).2 (fun y => coneTorus37Coord y r)) x := by
  funext x
  unfold IINum37 IIRaw37
  rw [evX_mul, evX_natCast, evX_sub, evX_mul, evX_detG37, one_mul, evX_sum, evX_h37]
  have h0 : (∑ k : Fin 3, evX (GammaNum37 (slotPair3 s).1 (slotPair3 s).2 k * u37 r k) x) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [evX_mul, evX_GammaNum37, zero_mul]
  rw [h0, sub_zero]

-- Now match Taylor series of `IINum37`, `ANum37`, `FNum37`, `detA37`, `adjA37`, `BNum37`, `Pcoef37`, `Qcoef37`!

lemma realFPS_evX_IINum37 (r : Fin 4) (s : Fin 6) :
    FPS.EqUpTo 6 (realFPS (evX (IINum37 (pivRows4 r) s))) (IINumFPS rdReal r s) := by
  have hf_sm : ContDiff ℝ ∞ (fun y => coneTorus37Coord y (pivRows4 r)) :=
    (contDiff_apply ℝ (fun _ : Fin 7 => ℝ) (pivRows4 r)).comp coneTorus37Coord_smooth
  rw [evX_IINum37, realFPS_const_mul _ (partial3_smooth (partial3_smooth hf_sm _) _),
    realFPS_partial3 (partial3_smooth hf_sm _) _, realFPS_partial3 hf_sm _]
  exact (FPS.EqUpTo.refl _).mul
    (FPS.EqUpTo.D _ (FPS.EqUpTo.D _ (coneTorus37Coord_fps (pivRows4 r))))

lemma realFPS_evX_ANum37 (a b : Fin 4) :
    FPS.EqUpTo 6 (realFPS (evX (ANum37 a b))) (ANumFPS rdReal a b) :=
  realFPS_evX_IINum37 a (pivCols4 b)

lemma realFPS_evX_FNum37 (a : Fin 4) (c : Fin 2) :
    FPS.EqUpTo 6 (realFPS (evX (FNum37 a c))) (FNumFPS rdReal a c) :=
  realFPS_evX_IINum37 a (freeCols2 c)

lemma realFPS_evX_detA37 :
    FPS.EqUpTo 6 (realFPS (evX detA37)) (detAFPS rdReal) := by
  have hfn : evX detA37 = fun x => (Matrix.of fun a b => evX (ANum37 a b) x).det :=
    funext (evX_det ANum37)
  rw [hfn, realFPS_det fun a b => evX_smooth (ANum37 a b)]
  exact FPS.EqUpTo.det realFPS_evX_ANum37

lemma realFPS_evX_adjA37 (a b : Fin 4) :
    FPS.EqUpTo 6 (realFPS (evX (adjA37 a b))) (adjAFPS rdReal a b) := by
  let M : Matrix (Fin 4) (Fin 4) (R 3 → ℝ) := fun i j x =>
    if i = b then (if j = a then (1 : ℝ) else 0) else evX (ANum37 i j) x
  have hfn' : evX (adjA37 a b) = fun x => (Matrix.of fun i j => M i j x).det := by
    funext x
    unfold adjA37
    rw [evX_adjugate, Matrix.adjugate_apply]
    congr 1; ext i j
    by_cases hi : i = b
    · subst hi; simp [M, Matrix.updateRow_self, Pi.single_apply]
    · simp [M, hi]
  have hM_sm (i j : Fin 4) : ContDiff ℝ ∞ (M i j) := by
    dsimp only [M]
    split_ifs
    · exact contDiff_const
    · exact contDiff_const
    · exact evX_smooth (ANum37 i j)
  rw [hfn', realFPS_det hM_sm]
  unfold adjAFPS
  rw [Matrix.adjugate_apply]
  refine FPS.EqUpTo.det fun i j => ?_
  by_cases hi : i = b
  · subst hi
    simp only [M, Matrix.of_apply, ↓reduceIte, Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · rw [realFPS_const, FPS.C_one]; exact FPS.EqUpTo.refl _
    · rw [realFPS_const, FPS.C_zero]; exact FPS.EqUpTo.refl _
  · simp only [M, Matrix.of_apply, hi, ↓reduceIte, Matrix.updateRow_ne hi]
    exact realFPS_evX_ANum37 i j

lemma realFPS_evX_BNum37 (s : Fin 6) (c : Fin 2) :
    FPS.EqUpTo 6 (realFPS (evX (BNum37 s c))) (BNumFPS rdReal s c) := by
  have hpiv (a : Fin 4) :
      FPS.EqUpTo 6 (realFPS (evX (-(∑ b : Fin 4, adjA37 a b * FNum37 b c))))
        (-(∑ b : Fin 4, adjAFPS rdReal a b * FNumFPS rdReal b c)) := by
    have hfn : evX (-(∑ b : Fin 4, adjA37 a b * FNum37 b c)) =
        fun x => -(∑ b : Fin 4, evX (adjA37 a b) x * evX (FNum37 b c) x) := by
      funext x
      rw [evX_neg, evX_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => evX_mul _ _ x
    rw [hfn, realFPS_neg (ContDiff.sum fun b _ => (evX_smooth _).mul (evX_smooth _)),
      realFPS_sum _ fun b _ => (evX_smooth _).mul (evX_smooth _)]
    refine (FPS.EqUpTo.sum fun b _ => ?_).neg
    rw [realFPS_mul (evX_smooth _) (evX_smooth _)]
    exact (realFPS_evX_adjA37 a b).mul (realFPS_evX_FNum37 b c)
  have hzero : FPS.EqUpTo 6 (realFPS (evX 0)) 0 := by
    have h0 : evX 0 = fun _ => (0 : ℝ) := funext evX_zero
    rw [h0, realFPS_const, FPS.C_zero]; exact FPS.EqUpTo.refl _
  fin_cases s
  · exact hpiv 0
  · exact hpiv 1
  · fin_cases c
    · exact realFPS_evX_detA37
    · exact hzero
  · exact hpiv 2
  · fin_cases c
    · exact hzero
    · exact realFPS_evX_detA37
  · exact hpiv 3

lemma realFPS_evX_Pcoef37 (k i : Fin 3) (c : Fin 2) :
    FPS.EqUpTo 6 (realFPS (evX (Pcoef37 k i c))) (PcoefFPS rdReal k i c) := by
  have hfn : evX (Pcoef37 k i c) = fun x => evX detA37 x * evX (BNum37 (symId3 i k) c) x := by
    funext x
    unfold Pcoef37
    rw [evX_mul, evX_mul, evX_detG37, one_mul]
  rw [hfn, realFPS_mul (evX_smooth _) (evX_smooth _)]
  exact realFPS_evX_detA37.mul (realFPS_evX_BNum37 _ _)

lemma realFPS_evX_Qcoef37 (k : Fin 3) (c : Fin 2) :
    FPS.EqUpTo 5 (realFPS (evX (Qcoef37 k c))) (QcoefFPS rdReal k c) := by
  have hfn : evX (Qcoef37 k c) = fun x =>
      ∑ i : Fin 3, (evX detA37 x * partial3 i (evX (BNum37 (symId3 i k) c)) x -
        partial3 i (evX detA37) x * evX (BNum37 (symId3 i k) c) x) := by
    funext x
    unfold Qcoef37
    rw [evX_add, evX_sum, evX_sum]
    have hgam0 : (∑ i : Fin 3, evX (∑ j : Fin 3, detA37 * GammaNum37 i j k * BNum37 (symId3 i j) c) x) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [evX_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [evX_mul, evX_mul, evX_GammaNum37, mul_zero, zero_mul]
    rw [hgam0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evX_mul, evX_detG37, one_mul, evX_sub, evX_mul, evX_mul,
      evX_total (BNum37_mem _ _) (by decide : 2 + 1 ≤ 8) i,
      evX_total detA37_mem (by decide : 2 + 1 ≤ 8) i]
  rw [hfn, realFPS_sum _ fun i _ =>
    ((evX_smooth _).mul (partial3_smooth (evX_smooth _) i)).sub
      ((partial3_smooth (evX_smooth _) i).mul (evX_smooth _))]
  refine FPS.EqUpTo.sum fun i _ => ?_
  rw [realFPS_sub ((evX_smooth _).mul (partial3_smooth (evX_smooth _) i))
      ((partial3_smooth (evX_smooth _) i).mul (evX_smooth _)),
    realFPS_mul (evX_smooth _) (partial3_smooth (evX_smooth _) i),
    realFPS_mul (partial3_smooth (evX_smooth _) i) (evX_smooth _),
    realFPS_partial3 (evX_smooth _) i, realFPS_partial3 (evX_smooth _) i]
  exact ((realFPS_evX_detA37.mono (by omega)).mul (FPS.EqUpTo.D i (realFPS_evX_BNum37 _ _))).sub
    ((FPS.EqUpTo.D i realFPS_evX_detA37).mul ((realFPS_evX_BNum37 _ _).mono (by omega)))

-- ============================================================================
-- Section 7: Exact Point Evaluations at `x = 0` & Unconditional Multiplier
-- ============================================================================

lemma evX_detA37_zero : evX detA37 0 = detAVal rdReal := by
  have h := realFPS_evX_detA37 MI3.zero (Nat.zero_le 6)
  rw [realFPS_zero_coeff] at h
  exact h

lemma evX_discSymbol37_zero : evX discSymbol37 0 = discSymbolVal rdReal := by
  have hB (c : Fin 2) : (Matrix.of fun i j => evX (symMatB c i j) 0) = symMatBVal rdReal c := by
    ext i j
    have h := realFPS_evX_BNum37 (symId3 i j) c MI3.zero (Nat.zero_le 6)
    rw [realFPS_zero_coeff] at h
    exact h
  have hB2 : (Matrix.of fun i j => evX ((symMatB 0 + (2 : RingX 3 7) • symMatB 1) i j) 0) =
      symMatBVal rdReal 0 + (2 : ℝ) • symMatBVal rdReal 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, evX_add, evX_mul]
    have h2 : evX (2 : RingX 3 7) 0 = 2 := by
      have := evX_natCast 2 0; simpa using this
    rw [h2]
    have h0 := congrFun (congrFun (hB 0) i) j
    have h1 := congrFun (congrFun (hB 1) i) j
    simp only [Matrix.of_apply] at h0 h1
    rw [h0, h1]
  have hBadd : (Matrix.of fun i j => evX ((symMatB 0 + symMatB 1) i j) 0) =
      symMatBVal rdReal 0 + symMatBVal rdReal 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, evX_add]
    have h0 := congrFun (congrFun (hB 0) i) j
    have h1 := congrFun (congrFun (hB 1) i) j
    simp only [Matrix.of_apply] at h0 h1
    rw [h0, h1]
  have hBsub : (Matrix.of fun i j => evX ((symMatB 0 - symMatB 1) i j) 0) =
      symMatBVal rdReal 0 - symMatBVal rdReal 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, evX_sub]
    have h0 := congrFun (congrFun (hB 0) i) j
    have h1 := congrFun (congrFun (hB 1) i) j
    simp only [Matrix.of_apply] at h0 h1
    rw [h0, h1]
  unfold discSymbol37 discSymbolVal cubicDisc
  have h2 : evX (2 : RingX 3 7) 0 = 2 := map_ofNat _ 2
  have h4 : evX (4 : RingX 3 7) 0 = 4 := map_ofNat _ 4
  have h18 : evX (18 : RingX 3 7) 0 = 18 := map_ofNat _ 18
  have h27 : evX (27 : RingX 3 7) 0 = 27 := map_ofNat _ 27
  have hpow (p : RingX 3 7) (m : ℕ) : evX (p ^ m) 0 = (evX p 0) ^ m := map_pow _ p m
  simp only [evX_mul, evX_add, evX_sub, hpow, evX_det, hB, hB2, hBadd, hBsub, h2, h4, h18, h27]

lemma evX_MEntry37_zero (row : MI3 × Fin 3) (hrow : row.1.deg ≤ 5) (col : MI3 × Fin 2) :
    evX (MEntry37 row col) 0 = MEntryVal rdReal row col := by
  unfold MEntry37 MEntryVal
  rw [evX_add, evX_sum]
  congr 1
  · by_cases hle : MI3.le col.1 row.1 = true
    · simp only [hle, ↓reduceIte]
      have hsub_deg : (MI3.sub row.1 col.1).deg ≤ 5 := by
        simp only [MI3.deg, MI3.sub] at hrow ⊢; omega
      rw [evX_mul, evX_natCast,
        evX_wordTotal (Qcoef37_mem row.2 col.2) (MI3.sub row.1 col.1) (by omega),
        ← realFPS_coeff_mul_fact, realFPS_evX_Qcoef37 row.2 col.2 _ hsub_deg, mul_assoc]
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, evX_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    have hsub_deg (k : Fin 3) : (MI3.sub row.1 (MI3.sub col.1 (MI3.unit k))).deg ≤ 6 := by
      simp only [MI3.deg, MI3.sub] at hrow ⊢; omega
    have hsub_deg8 (k : Fin 3) : 2 + (MI3.sub row.1 (MI3.sub col.1 (MI3.unit k))).deg ≤ 8 := by
      have := hsub_deg k; omega
    fin_cases i <;>
    · dsimp only
      split_ifs with hcond
      · rw [evX_mul, evX_natCast,
          evX_wordTotal (Pcoef37_mem row.2 _ col.2) _ (hsub_deg8 _),
          ← realFPS_coeff_mul_fact, realFPS_evX_Pcoef37 row.2 _ col.2 _ (hsub_deg _), mul_assoc]
      · exact evX_zero 0

lemma evX_QNum37_det_zero : evX QNum37.det 0 = (QNumVal rdReal).det := by
  rw [evX_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, QNum37, QNumVal]
  split_ifs with hi hfree
  · exact evX_MEntry37_zero (keptRow ⟨i.val, hi⟩) (keptRow_deg_le _) (colOf j)
  · exact evX_one 0
  · exact evX_zero 0

theorem QNum37_det_ne_zero : QNum37.det ≠ 0 := by
  intro h0
  have hz : evX QNum37.det 0 = 0 := by rw [h0]; exact evX_zero 0
  rw [evX_QNum37_det_zero] at hz
  exact QNumVal_real_det_ne_zero hz

theorem discSymbol37_ne_zero : discSymbol37 ≠ 0 := by
  intro h0
  have hz : evX discSymbol37 0 = 0 := by rw [h0]; exact evX_zero 0
  rw [evX_discSymbol37_zero] at hz
  exact discSymbolVal_real_ne_zero hz

/-- **Unconditional `3 → 7` Polynomial Multiplier Theorem**:
`multiplier37 ∈ coeffs 3 7 8 ∩ ideal 3 7` with NO hypotheses! -/
theorem multiplier37_mem_ideal_uncond : multiplier37 ∈ ideal 3 7 :=
  multiplier37_mem_ideal QNum37_det_ne_zero discSymbol37_ne_zero

/-- Explicit nonvanishing of `multiplier37` on `jet 8 coneTorus37Coord 0`! -/
theorem coneTorus37Coord_multiplier_ne_zero :
    denom multiplier37 8 (jet 8 coneTorus37Coord 0) ≠ 0 := by
  change evX multiplier37 0 ≠ 0
  unfold multiplier37
  rw [evX_mul, evX_detA37_zero, evX_QNum37_det_zero]
  exact mul_ne_zero detAVal_real_ne_zero QNumVal_real_det_ne_zero

-- ============================================================================
-- Section 8: Unconditional Regular Flat Germ `3 → 7` and Corollaries
-- ============================================================================

/-- **Unconditional 3D Universal Regular Flat Germ into `ℝ⁷` (`q = s₃ + 1 = 7`)**! -/
theorem universalRegularFlatGerm_three : UniversalRegularFlatGerm 3 7 := by
  obtain ⟨b, hb_c, hb_i, hb_p⟩ := denominator 3 7 (limit 3)
  have hne0 : denom b (limit 3) (jet (limit 3) coneTorus37Coord 0) ≠ 0 :=
    universal_denom_ne_zero limit_three_ge_eight multiplier37_mem_coeffs
      multiplier37_mem_ideal_uncond hb_p coneTorus37Coord 0 coneTorus37Coord_multiplier_ne_zero
  let g : R 3 → ℝ := fun x => denom b (limit 3) (jet (limit 3) coneTorus37Coord x)
  have hg_cont : Continuous g :=
    (denom_smooth b (limit 3)).continuous.comp
      (contDiff_iff_contDiffAt.mpr fun _ =>
        jet_smooth coneTorus37Coord_smooth.contDiffAt (limit 3)).continuous
  have hopen : IsOpen {x : R 3 | g x ≠ 0} := isOpen_ne_fun hg_cont continuous_const
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 hne0
  refine ⟨b, hb_c, hb_i, hb_p, coneTorus37Coord, r / 2, by linarith, coneTorus37Coord_smooth,
    fun x _ => coneTorus37Coord_flat x, fun x hx => ?_⟩
  exact hr_sub (Metric.closedBall_subset_ball (by linarith) hx)

/-- **Unconditional 3D Regular Flat Germ into `ℝ⁷` (`q = s₃ + 1 = 7`)**! -/
theorem regularFlatGerm_three : RegularFlatGerm 3 7 :=
  regularFlatGerm_of_universal universalRegularFlatGerm_three

/-- **Unconditional 3D Local `C^∞` Isometric Embedding into `ℝ⁷` (`q = s₃ + 1 = 7`)**:
every smooth 3-dimensional Riemannian metric germ (with NO curvature nondegeneracy
assumption — including flat, degenerate, or sign-changing curvature) admits a local
`C^∞` isometric embedding into `ℝ⁷`! -/
theorem local_isometric_embedding_three {g : R 3 → Mat 3} (hg : RiemannianAt g 0) :
    LocalIsometricEmbedding g 7 :=
  LocalEmbed.local_isometric_embedding_of_flat_germ regularFlatGerm_three hg

/-- **Unconditional 3D Gromov 75 Weighted Pullback Metric Decomposition into `ℝ⁷`**:
every smooth Riemannian metric on any smooth 3-manifold `M` decomposes globally into
`4` weighted pullbacks `g = ∑_{ν=0}^3 ψ_ν² f_ν*δ` of smooth maps `f_ν : M → ℝ⁷`! -/
theorem decomp75_three {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R 3) M] [IsManifold 𝓘(ℝ, R 3) ∞ M]
    {g : Tensors 3 M} (hg : Decomp75.RiemannianTensor g) :
    WeightedPullbackDecomp M g 4 (fun _ => 7) :=
  Decomp75.decomp75_of_flat_germ regularFlatGerm_three hg

end Gromov.LocalDecomp.FlatGermThree
end
