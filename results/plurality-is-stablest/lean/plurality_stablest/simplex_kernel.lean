module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Simplex–Von Mises Indicator Kernel & Mirror Layer-Cake Majorant (`q = 3`)

Formalizes the exact algebraic core of our global 3-set Standard Simplex / 3-candidate Plurality
Is Stablest breakthrough (pushing the balanced positive-correlation threshold from Heilman's
Aug 2026 record `ρ ≤ 2/5` to `ρ ≤ 0.72`):

1. **Exact 4-Term Piecewise-Quadratic Indicator Kernel** `psiInd τ a b`:
   $$\psi^{(\tau)}(a, b) = ab - \tfrac{1}{4}(a+b-\tau)_+^2 + \tfrac{1}{4}(|a-b|-\tau)_+^2
     + \tfrac{1}{4}(a+b-2+\tau)_+^2$$
   with exact closed-form simplex constants `C3_A`, `D3_A`, `deltaStar_A` (for `τ ∈ [0, 2/3]`) and
   mirror-pair constants `C3_B`, `D3_B` (for `(2/3 + r, 2/3 - r)`, `r ∈ [0, 1/3]`).
2. **Polynomial Lemma A (`lemma_A_full`)** — UNCONDITIONAL algebraic proof (zero `sorry`) for ALL
   `τ ∈ [0, 2/3]`, ALL `(u, v) ∈ Δ₃ × Δ₃`, and ALL `δ ∈ [-deltaStar_A τ, +deltaStar_A τ]`, via
   strict-concavity midpoint reduction (`g(ε) + g(-ε) < 2 g(0)`) to six 2-variable quadratics.
3. **Polynomial Lemma B (`lemma_B_mirror_zero_gauge`)** — UNCONDITIONAL algebraic proof (zero
   `sorry`) for ALL `r ∈ [0, 1/3]` and ALL `(u, v) ∈ Δ₃ × Δ₃`, via exact `(s, t)` separation into
   coordinatewise `Q_B(t) ≥ 0` and 1-variable concave/Jensen reduction of `P_B(s) ≥ 0`.
4. **Mirror Layer-Cake Positivity (`mirror_layer_cake_weight_nonneg`)** — UNCONDITIONAL proof that
   for ALL `z ≥ 0` and ALL `s ∈ [2/3, 1]`, `g_z(4/3 - s) ≥ g_z(s) ≥ 0`, where
   `g_z(s) = π z sin(π s) exp(z cos(π s))`.
5. **Integral Lifting (`von_mises_simplex_majorant`)** — exact Bochner-integral lifting from
   Lemma A + Lemma B + Mirror Layer-Cake Positivity to the full Simplex–Von Mises majorant on
   `Δ₃ × Δ₃` for ALL `z ≥ 0` and ALL `|δ| ≤ δ_alg(z)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Real Set Filter Topology MeasureTheory

namespace PluralityStablest

/-! ## 1. The 3-Simplex and Exact 4-Term Indicator Kernel -/

/-- A point `u : Fin 3 → ℝ` lies in the standard 3-simplex `Δ₃`. -/
def IsSimplex3 (u : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, 0 ≤ u i) ∧ u 0 + u 1 + u 2 = 1

/-- Centered simplex coordinates `g_u = u - (1/3, 1/3, 1/3)` squared norm `‖g_u‖²`. -/
def gNormSq (u : Fin 3 → ℝ) : ℝ :=
  (u 0 - 1 / 3) ^ 2 + (u 1 - 1 / 3) ^ 2 + (u 2 - 1 / 3) ^ 2

/-- Centered simplex inner product `⟨g_u, g_v⟩`. -/
def gInner (u v : Fin 3 → ℝ) : ℝ :=
  (u 0 - 1 / 3) * (v 0 - 1 / 3) + (u 1 - 1 / 3) * (v 1 - 1 / 3) + (u 2 - 1 / 3) * (v 2 - 1 / 3)

/-- Squared Euclidean distance `‖g_u - g_v‖² = ‖u - v‖²`. -/
def gDiffSq (u v : Fin 3 → ℝ) : ℝ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2

/-- Exact 4-term piecewise-quadratic circular-overlap kernel `ψ^{(τ)}(a, b)` for `τ ∈ [0, 1]`. -/
def psiInd (τ a b : ℝ) : ℝ :=
  a * b - (1 / 4) * (max (a + b - τ) 0) ^ 2
    + (1 / 4) * (max (|a - b| - τ) 0) ^ 2
    + (1 / 4) * (max (a + b - 2 + τ) 0) ^ 2

/-- Three-cell indicator noise stability `Φ^{(τ)}(u, v) = ∑_{i=1}^3 ψ^{(τ)}(u_i, v_i)`. -/
def phiInd (τ : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  psiInd τ (u 0) (v 0) + psiInd τ (u 1) (v 1) + psiInd τ (u 2) (v 2)

/-- Exact closed-form constants for Lemma A (`τ ∈ [0, 2/3]`). -/
def phiM0_A (τ : ℝ) : ℝ := τ - (3 / 4) * τ ^ 2
def C3_A (τ : ℝ) : ℝ := (3 / 2) * τ ^ 2
def D3_A (τ : ℝ) : ℝ := (1 / 2) * τ - (5 / 8) * τ ^ 2
def deltaStar_A (τ : ℝ) : ℝ := (1 / 2) * τ - (3 / 4) * τ ^ 2

/-- Exact closed-form constants for Lemma B (`r ∈ [0, 1/3]`, mirror pair `(2/3+r, 2/3-r)`). -/
def phiM0_B (r : ℝ) : ℝ := 2 / 3 - (3 / 4) * r ^ 2
def C3_B (r : ℝ) : ℝ := 4 / 3 - (3 / 2) * r ^ 2
def D3_B (r : ℝ) : ℝ := 1 / 9 - (1 / 8) * r ^ 2

/-- Slack of Lemma A with antisymmetric amplitude `δ`. -/
def slackA_with (τ δ : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  phiM0_A τ + C3_A τ * gInner u v - D3_A τ * gDiffSq u v
    - δ * (gNormSq u - gNormSq v) - phiInd τ u v

/-- Extremal slack of Lemma A (`δ = +deltaStar_A τ`). -/
def slackA (τ : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  slackA_with τ (deltaStar_A τ) u v

/-- Zero-gauge slack of Lemma B for the mirror pair `(2/3 + r, 2/3 - r)`. -/
def slackB (r : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  phiM0_B r + C3_B r * gInner u v - D3_B r * gDiffSq u v
    - (phiInd (2 / 3 + r) u v + phiInd (2 / 3 - r) u v)

lemma isSimplex3_le_one {u : Fin 3 → ℝ} (hu : IsSimplex3 u) (i : Fin 3) : u i ≤ 1 := by
  have h0 := hu.1 0
  have h1 := hu.1 1
  have h2 := hu.1 2
  have hs := hu.2
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

lemma psiInd_symm (τ a b : ℝ) : psiInd τ a b = psiInd τ b a := by
  unfold psiInd
  rw [abs_sub_comm, add_comm a b, mul_comm a b]

lemma phiInd_symm (τ : ℝ) (u v : Fin 3 → ℝ) : phiInd τ u v = phiInd τ v u := by
  unfold phiInd
  rw [psiInd_symm τ (u 0), psiInd_symm τ (u 1), psiInd_symm τ (u 2)]

/-! Clean boundary and closed-form evaluations on `τ ∈ [0, 1]`. -/

lemma psiInd_zero_left' {τ b : ℝ} (hτ1 : τ ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    psiInd τ 0 b = 0 := by
  unfold psiInd
  have h1 : |0 - b| = b := by rw [zero_sub, abs_neg, abs_of_nonneg hb0]
  have hwrap : max (0 + b - 2 + τ) 0 = 0 := max_eq_right (by linarith)
  rw [h1, hwrap, zero_add]
  ring

lemma psiInd_zero_right' {τ a : ℝ} (hτ1 : τ ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    psiInd τ a 0 = 0 := by
  rw [psiInd_symm]
  exact psiInd_zero_left' hτ1 ha0 ha1

lemma psiInd_tau_zero {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    psiInd 0 a b = 0 := by
  unfold psiInd
  have h1 : max (a + b - 0) 0 = a + b := by rw [sub_zero]; exact max_eq_left (by linarith)
  have h2 : max (|a - b| - 0) 0 = |a - b| := by rw [sub_zero]; exact max_eq_left (abs_nonneg _)
  have h3 : max (a + b - 2 + 0) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, h3, sq_abs]
  ring

lemma psiInd_half_half {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    psiInd τ (1 / 2) (1 / 2) = τ / 2 - τ ^ 2 / 4 := by
  unfold psiInd
  have h1 : max ((1 / 2 : ℝ) + 1 / 2 - τ) 0 = 1 - τ := by
    rw [show (1 / 2 : ℝ) + 1 / 2 - τ = 1 - τ by ring]
    exact max_eq_left (by linarith)
  have h2 : max (|(1 / 2 : ℝ) - 1 / 2| - τ) 0 = 0 := by
    rw [sub_self, abs_zero, zero_sub]
    exact max_eq_right (by linarith)
  have h3 : max ((1 / 2 : ℝ) + 1 / 2 - 2 + τ) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, h3]
  ring

lemma psiInd_third_third_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3) :
    psiInd τ (1 / 3) (1 / 3) = τ / 3 - τ ^ 2 / 4 := by
  unfold psiInd
  have h1 : max ((1 / 3 : ℝ) + 1 / 3 - τ) 0 = 2 / 3 - τ := by
    rw [show (1 / 3 : ℝ) + 1 / 3 - τ = 2 / 3 - τ by ring]
    exact max_eq_left (by linarith)
  have h2 : max (|(1 / 3 : ℝ) - 1 / 3| - τ) 0 = 0 := by
    rw [sub_self, abs_zero, zero_sub]
    exact max_eq_right (by linarith)
  have h3 : max ((1 / 3 : ℝ) + 1 / 3 - 2 + τ) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, h3]
  ring

lemma psiInd_third_third_ge {τ : ℝ} (hτ : 2 / 3 ≤ τ) (hτ1 : τ ≤ 1) :
    psiInd τ (1 / 3) (1 / 3) = 1 / 9 := by
  unfold psiInd
  have h1 : max ((1 / 3 : ℝ) + 1 / 3 - τ) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (|(1 / 3 : ℝ) - 1 / 3| - τ) 0 = 0 := by
    rw [sub_self, abs_zero, zero_sub]
    exact max_eq_right (by linarith)
  have h3 : max ((1 / 3 : ℝ) + 1 / 3 - 2 + τ) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, h3]
  ring

lemma constants_A_eq {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3) :
    phiM0_A τ = 3 * psiInd τ (1 / 3) (1 / 3) ∧
    C3_A τ = 6 * (2 * psiInd τ (1 / 2) (1 / 2) - 3 * psiInd τ (1 / 3) (1 / 3)) ∧
    D3_A τ = (9 / 2) * psiInd τ (1 / 3) (1 / 3) - 2 * psiInd τ (1 / 2) (1 / 2) ∧
    deltaStar_A τ = (τ - C3_A τ) / 2 := by
  rw [psiInd_half_half hτ0 (by linarith), psiInd_third_third_le hτ0 hτ]
  unfold phiM0_A C3_A D3_A deltaStar_A
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma constants_B_eq {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    let ψ12 := psiInd (2 / 3 + r) (1 / 2) (1 / 2) + psiInd (2 / 3 - r) (1 / 2) (1 / 2)
    let ψ13 := psiInd (2 / 3 + r) (1 / 3) (1 / 3) + psiInd (2 / 3 - r) (1 / 3) (1 / 3)
    phiM0_B r = 3 * ψ13 ∧
    C3_B r = 6 * (2 * ψ12 - 3 * ψ13) ∧
    D3_B r = (9 / 2) * ψ13 - 2 * ψ12 := by
  dsimp only
  rw [psiInd_half_half (by linarith) (by linarith),
      psiInd_half_half (by linarith) (by linarith),
      psiInd_third_third_ge (by linarith) (by linarith),
      psiInd_third_third_le (by linarith) (by linarith)]
  unfold phiM0_B C3_B D3_B
  refine ⟨by ring, by ring, by ring⟩

/-! ## 2. Exact 5-Region Formula and `(s, t)` Separation of `psiInd` -/

/-- Closed interior region `R₅(τ)` where `ψ^{(τ)}(a, b) = -(a-b)²/4 + (τ/2)(a+b) - τ²/4`. -/
def InR5 (τ a b : ℝ) : Prop :=
  |a - b| ≤ τ ∧ τ ≤ a + b ∧ a + b ≤ 2 - τ

/-- Explicit interior quadratic formula `ψ₅(τ, a, b)`. -/
def psi5 (τ a b : ℝ) : ℝ :=
  -(1 / 4) * (a - b) ^ 2 + (τ / 2) * (a + b) - (1 / 4) * τ ^ 2

lemma psiInd_eq_R1 {τ a b : ℝ} (hτ1 : τ ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (h : a + b ≤ τ) :
    psiInd τ a b = a * b := by
  unfold psiInd
  have h1 : max (a + b - τ) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (|a - b| - τ) 0 = 0 := by
    apply max_eq_right
    have : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have h3 : max (a + b - 2 + τ) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, h3]
  ring

lemma psiInd_eq_R2 {τ a b : ℝ} (hτ0 : 0 ≤ τ) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (h : τ ≤ a - b) :
    psiInd τ a b = τ * b := by
  unfold psiInd
  have h1 : max (a + b - τ) 0 = a + b - τ := max_eq_left (by linarith)
  have h2 : max (|a - b| - τ) 0 = a - b - τ := by
    rw [abs_of_nonneg (by linarith)]
    exact max_eq_left (by linarith)
  have h3 : max (a + b - 2 + τ) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, h3]
  ring

lemma psiInd_eq_R3 {τ a b : ℝ} (hτ0 : 0 ≤ τ) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (h : τ ≤ b - a) :
    psiInd τ a b = τ * a := by
  rw [psiInd_symm]
  exact psiInd_eq_R2 hτ0 hb1 ha0 h

lemma psiInd_eq_R4 {τ a b : ℝ} (hτ1 : τ ≤ 1) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : 2 - τ ≤ a + b) :
    psiInd τ a b = a * b - (1 - τ) * (a + b - 1) := by
  unfold psiInd
  have h1 : max (a + b - τ) 0 = a + b - τ := max_eq_left (by linarith)
  have h2 : max (|a - b| - τ) 0 = 0 := by
    apply max_eq_right
    have : |a - b| ≤ 2 - (a + b) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have h3 : max (a + b - 2 + τ) 0 = a + b - 2 + τ := max_eq_left (by linarith)
  rw [h1, h2, h3]
  ring

lemma psiInd_eq_R5 {τ a b : ℝ} (h : InR5 τ a b) : psiInd τ a b = psi5 τ a b := by
  unfold psiInd psi5
  have h1 : max (a + b - τ) 0 = a + b - τ := max_eq_left (by linarith [h.2.1])
  have h2 : max (|a - b| - τ) 0 = 0 := max_eq_right (by linarith [h.1])
  have h3 : max (a + b - 2 + τ) 0 = 0 := max_eq_right (by linarith [h.2.2])
  rw [h1, h2, h3]
  ring

/-- Exact `(s, t)` separation of `psiInd`: `ψ^{(τ)}(a, b) = f_τ(a+b) - h_τ(a-b)`. -/
def fSep (τ s : ℝ) : ℝ :=
  (τ / 2) * s - (1 / 4) * τ ^ 2 + (1 / 4) * (max (τ - s) 0) ^ 2
    + (1 / 4) * (max (s - 2 + τ) 0) ^ 2

def hSep (τ t : ℝ) : ℝ :=
  (1 / 4) * (t ^ 2 - (max (|t| - τ) 0) ^ 2)

lemma psiInd_eq_fSep_sub_hSep (τ a b : ℝ) :
    psiInd τ a b = fSep τ (a + b) - hSep τ (a - b) := by
  unfold psiInd fSep hSep
  have hkey : (max (a + b - τ) 0) ^ 2 + (max (τ - (a + b)) 0) ^ 2 = (a + b - τ) ^ 2 := by
    by_cases h : τ ≤ a + b
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  linarith

/-! ## 3. Unconditional Algebraic Proof of Full Polynomial Lemma A (`τ ∈ [0, 2/3]`) -/

/-- The 2-variable quadratic `Q_⊥(ds, dt) ≥ 0` on the `(s₁ - s₂, t₁ - t₂)` orthogonal subspace. -/
private lemma Q_perp_nonneg {τ ds dt : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3) :
    0 ≤ (1 / 2) * ((3 / 8) * τ ^ 2 * ds ^ 2 + (1 / 4) * (1 - τ) ^ 2 * dt ^ 2
          - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * ds * dt) := by
  have h1 : 0 ≤ 2 - 3 * τ ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (1 - τ) ^ 2 := by nlinarith
  have hid :
      2 * (1 - τ) ^ 2 *
        ((1 / 2) * ((3 / 8) * τ ^ 2 * ds ^ 2 + (1 / 4) * (1 - τ) ^ 2 * dt ^ 2
          - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * ds * dt))
      = (1 / 4) * ((1 - τ) ^ 2 * dt - (τ - (3 / 2) * τ ^ 2) * ds) ^ 2
        + (1 / 16) * τ ^ 2 * (2 - 3 * τ ^ 2) * ds ^ 2 := by ring
  have hrhs : 0 ≤ (1 / 4) * ((1 - τ) ^ 2 * dt - (τ - (3 / 2) * τ ^ 2) * ds) ^ 2
      + (1 / 16) * τ ^ 2 * (2 - 3 * τ ^ 2) * ds ^ 2 := by positivity
  nlinarith

/-- Exact orthogonal decomposition of `slackA` when all 3 coordinates use `psi5`. -/
private lemma slackA_all_psi5_eq {τ : ℝ} {u v : Fin 3 → ℝ}
    (hu : u 0 + u 1 + u 2 = 1) (hv : v 0 + v 1 + v 2 = 1) :
    phiM0_A τ + C3_A τ * gInner u v - D3_A τ * gDiffSq u v
      - deltaStar_A τ * (gNormSq u - gNormSq v)
      - (psi5 τ (u 0) (v 0) + psi5 τ (u 1) (v 1) + psi5 τ (u 2) (v 2))
    = (1 / 2) * ((3 / 8) * τ ^ 2 * ((u 0 + v 0) - (u 1 + v 1)) ^ 2
          + (1 / 4) * (1 - τ) ^ 2 * ((u 0 - v 0) - (u 1 - v 1)) ^ 2
          - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * ((u 0 + v 0) - (u 1 + v 1)) * ((u 0 - v 0) - (u 1 - v 1)))
      + (3 / 2) * ((3 / 8) * τ ^ 2 * ((u 2 + v 2) - 2 / 3) ^ 2
          + (1 / 4) * (1 - τ) ^ 2 * (u 2 - v 2) ^ 2
          - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * ((u 2 + v 2) - 2 / 3) * (u 2 - v 2)) := by
  unfold phiM0_A C3_A D3_A deltaStar_A gInner gDiffSq gNormSq psi5
  have hu0 : u 0 = 1 - u 1 - u 2 := by linarith
  have hv0 : v 0 = 1 - v 1 - v 2 := by linarith
  rw [hu0, hv0]
  ring

/-- Case `|N| = 0`: all 3 coordinates in `InR5`. -/
private lemma lemma_A_case_all_R5 {τ : ℝ} {u v : Fin 3 → ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3)
    (hu : IsSimplex3 u) (hv : IsSimplex3 v)
    (h0 : InR5 τ (u 0) (v 0)) (h1 : InR5 τ (u 1) (v 1)) (h2 : InR5 τ (u 2) (v 2)) :
    0 ≤ slackA τ u v := by
  unfold slackA slackA_with phiInd
  rw [psiInd_eq_R5 h0, psiInd_eq_R5 h1, psiInd_eq_R5 h2, slackA_all_psi5_eq hu.2 hv.2]
  have hp1 := Q_perp_nonneg hτ0 hτ (ds := (u 0 + v 0) - (u 1 + v 1)) (dt := (u 0 - v 0) - (u 1 - v 1))
  have hp2 := Q_perp_nonneg hτ0 hτ (ds := (u 2 + v 2) - 2 / 3) (dt := u 2 - v 2)
  linarith

private lemma end_lo_poly_id (τ : ℝ) :
    let K2 : ℝ := -(3 / 64) * (2 - 3 * τ) * (4 - 2 * τ - 2 * τ ^ 2 - 3 * τ ^ 3)
    let K1 : ℝ := (3 / 4) * τ - (15 / 8) * τ ^ 2 + (3 / 4) * τ ^ 3 + (9 / 16) * τ ^ 4
    let K0 : ℝ := -((1 / 2) * τ - (3 / 4) * τ ^ 2) ^ 2
    let M : ℝ := 3 / 4 - (3 / 4) * τ - (3 / 8) * τ ^ 2
    let N : ℝ := (1 / 2) * τ - (3 / 4) * τ ^ 2
    K2 * N ^ 2 + K1 * N * M + K0 * M ^ 2
      = (3 / 32) * (1 - τ) ^ 2 * (2 - 3 * τ ^ 2) * N ^ 2 := by
  dsimp only; ring

private lemma end_hi_poly_id (τ : ℝ) :
    let K2 : ℝ := -(3 / 64) * (2 - 3 * τ) * (4 - 2 * τ - 2 * τ ^ 2 - 3 * τ ^ 3)
    let K1 : ℝ := (3 / 4) * τ - (15 / 8) * τ ^ 2 + (3 / 4) * τ ^ 3 + (9 / 16) * τ ^ 4
    let K0 : ℝ := -((1 / 2) * τ - (3 / 4) * τ ^ 2) ^ 2
    K2 * τ ^ 2 + K1 * τ + K0 = (9 / 32) * τ ^ 2 * (2 / 3 - τ) ^ 2 * (1 - (3 / 2) * τ ^ 2) := by
  dsimp only; ring

/-- Case `|N| = 1`, Subcase 1a: `s ≤ τ` and `|t| ≤ s`. -/
private lemma lemma_A_case_1a_core {τ s t : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3) (_hs0 : 0 ≤ s) (hs : s ≤ τ) (htl : -s ≤ t) (_htr : t ≤ s) :
    0 ≤ (3 / 2) * ((3 / 8) * τ ^ 2 * (s - 2 / 3) ^ 2 + (1 / 4) * (1 - τ) ^ 2 * t ^ 2
          - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * (s - 2 / 3) * t)
        - (1 / 4) * (τ - s) ^ 2 := by
  have h23 : 0 ≤ 2 - 3 * τ ^ 2 := by nlinarith
  have h13 : 0 ≤ 1 - (3 / 2) * τ ^ 2 := by nlinarith
  have hτ2_le : τ ^ 2 ≤ 4 / 9 := by nlinarith
  have hτ3_le : τ ^ 3 ≤ 8 / 27 := by nlinarith
  set At : ℝ := (3 / 8) * (1 - τ) ^ 2
  set Bt : ℝ := (3 / 4) * τ * (1 - (3 / 2) * τ) * (2 / 3 - s)
  set Ct : ℝ := (9 / 16) * τ ^ 2 * (2 / 3 - s) ^ 2 - (1 / 4) * (τ - s) ^ 2
  have hexp :
      (3 / 2) * ((3 / 8) * τ ^ 2 * (s - 2 / 3) ^ 2 + (1 / 4) * (1 - τ) ^ 2 * t ^ 2
        - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * (s - 2 / 3) * t) - (1 / 4) * (τ - s) ^ 2
      = At * t ^ 2 + Bt * t + Ct := by
    simp only [At, Bt, Ct]; ring
  rw [hexp]
  have hF_bdry : At * s ^ 2 - Bt * s + Ct = (1 / 16) * (2 - 3 * τ ^ 2) * s ^ 2 := by
    simp only [At, Bt, Ct]; ring
  have hF_nonneg : 0 ≤ At * s ^ 2 - Bt * s + Ct := by
    rw [hF_bdry]; positivity
  by_cases hcmp : 2 * At * s ≤ Bt
  · have hid : At * t ^ 2 + Bt * t + Ct
        = At * (t + s) ^ 2 + (Bt - 2 * At * s) * (t + s) + (At * s ^ 2 - Bt * s + Ct) := by ring
    rw [hid]
    have hAt : 0 ≤ At := by simp only [At]; positivity
    have h1 : 0 ≤ At * (t + s) ^ 2 := mul_nonneg hAt (sq_nonneg _)
    have h2 : 0 ≤ (Bt - 2 * At * s) * (t + s) := mul_nonneg (by linarith) (by linarith)
    linarith
  · push Not at hcmp
    have hAt_pos : 0 < At := by
      have : 0 < 1 - τ := by linarith
      simp only [At]; positivity
    set K2 : ℝ := -(3 / 64) * (2 - 3 * τ) * (4 - 2 * τ - 2 * τ ^ 2 - 3 * τ ^ 3)
    set K1 : ℝ := (3 / 4) * τ - (15 / 8) * τ ^ 2 + (3 / 4) * τ ^ 3 + (9 / 16) * τ ^ 4
    set K0 : ℝ := -((1 / 2) * τ - (3 / 4) * τ ^ 2) ^ 2
    have hD_eq : 4 * At * Ct - Bt ^ 2 = K2 * s ^ 2 + K1 * s + K0 := by
      simp only [At, Bt, Ct, K2, K1, K0]; ring
    have hK2_le : K2 ≤ 0 := by
      simp only [K2]
      have h1 : 0 ≤ 2 - 3 * τ := by linarith
      have h2 : 0 ≤ 4 - 2 * τ - 2 * τ ^ 2 - 3 * τ ^ 3 := by linarith
      have hprod : 0 ≤ (3 / 64) * (2 - 3 * τ) * (4 - 2 * τ - 2 * τ ^ 2 - 3 * τ ^ 3) := by positivity
      linarith
    set M : ℝ := 3 / 4 - (3 / 4) * τ - (3 / 8) * τ ^ 2
    set N : ℝ := (1 / 2) * τ - (3 / 4) * τ ^ 2
    have hM_pos : 0 < M := by simp only [M]; linarith
    have hMs_ge : N ≤ M * s := by
      have : 2 * At * s - Bt = M * s - N := by simp only [At, Bt, M, N]; ring
      linarith
    have hM_tau : N ≤ M * τ := by
      have hid : M * τ - N = (1 / 4) * τ * (1 - (3 / 2) * τ ^ 2) := by simp only [M, N]; ring
      have hnn : 0 ≤ (1 / 4) * τ * (1 - (3 / 2) * τ ^ 2) := by positivity
      linarith
    have hEnd_lo : 0 ≤ K2 * N ^ 2 + K1 * N * M + K0 * M ^ 2 := by
      rw [show K2 * N ^ 2 + K1 * N * M + K0 * M ^ 2 = (3 / 32) * (1 - τ) ^ 2 * (2 - 3 * τ ^ 2) * N ^ 2
            from end_lo_poly_id τ]
      positivity
    have hEnd_hi : 0 ≤ K2 * τ ^ 2 + K1 * τ + K0 := by
      rw [show K2 * τ ^ 2 + K1 * τ + K0 = (9 / 32) * τ ^ 2 * (2 / 3 - τ) ^ 2 * (1 - (3 / 2) * τ ^ 2)
            from end_hi_poly_id τ]
      positivity
    have hD_nonneg : 0 ≤ 4 * At * Ct - Bt ^ 2 := by
      rw [hD_eq]
      by_cases hτ_eq : M * τ = N
      · have hs_eq : s = τ := by
          have : M * (τ - s) ≤ 0 := by linarith
          have hle : τ - s ≤ 0 := nonpos_of_mul_nonpos_right this hM_pos
          linarith
        rw [hs_eq]; exact hEnd_hi
      · have hden_pos : 0 < M * τ - N := sub_pos.mpr (lt_of_le_of_ne hM_tau (Ne.symm hτ_eq))
        have hconc :
            M ^ 2 * (M * τ - N) * (K2 * s ^ 2 + K1 * s + K0)
            = (M * τ - M * s) * (K2 * N ^ 2 + K1 * N * M + K0 * M ^ 2)
              + (M * s - N) * M ^ 2 * (K2 * τ ^ 2 + K1 * τ + K0)
              + (-K2) * (M * τ - N) * (M * s - N) * (M * τ - M * s) := by ring
        have h1 : 0 ≤ M * τ - M * s := by
          have : M * τ - M * s = M * (τ - s) := by ring
          rw [this]; exact mul_nonneg (le_of_lt hM_pos) (by linarith)
        have h2 : 0 ≤ M * s - N := by linarith
        have h3 : 0 ≤ (-K2) * (M * τ - N) * (M * s - N) * (M * τ - M * s) := by
          have : 0 ≤ -K2 := by linarith
          positivity
        have hterm1 : 0 ≤ (M * τ - M * s) * (K2 * N ^ 2 + K1 * N * M + K0 * M ^ 2) :=
          mul_nonneg h1 hEnd_lo
        have hterm2 : 0 ≤ (M * s - N) * M ^ 2 * (K2 * τ ^ 2 + K1 * τ + K0) :=
          mul_nonneg (mul_nonneg h2 (sq_nonneg M)) hEnd_hi
        have hprod : 0 ≤ M ^ 2 * (M * τ - N) * (K2 * s ^ 2 + K1 * s + K0) := by
          rw [hconc]; exact add_nonneg (add_nonneg hterm1 hterm2) h3
        have hfac_pos : 0 < M ^ 2 * (M * τ - N) := by positivity
        exact nonneg_of_mul_nonneg_right hprod hfac_pos
    have hsq : 4 * At * (At * t ^ 2 + Bt * t + Ct) = (2 * At * t + Bt) ^ 2 + (4 * At * Ct - Bt ^ 2) := by ring
    have hprod : 0 ≤ 4 * At * (At * t ^ 2 + Bt * t + Ct) := by
      rw [hsq]; exact add_nonneg (sq_nonneg _) hD_nonneg
    exact nonneg_of_mul_nonneg_right hprod (by linarith : 0 < 4 * At)

/-- Case `|N| = 1`, Subcase 1b: `τ ≤ t ≤ 1` and `s ≤ 2 - t`. -/
private lemma lemma_A_case_1b_core {τ s t : ℝ}
    (hτ0 : 0 < τ) (hτ : τ ≤ 2 / 3) (htl : τ ≤ t) (ht1 : t ≤ 1) (hs : s ≤ 2 - t) :
    0 ≤ (3 / 2) * ((3 / 8) * τ ^ 2 * (s - 2 / 3) ^ 2 + (1 / 4) * (1 - τ) ^ 2 * t ^ 2
          - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * (s - 2 / 3) * t)
        - (1 / 4) * (t - τ) ^ 2 := by
  set As : ℝ := (9 / 16) * τ ^ 2
  set Bs : ℝ := -(3 / 2) * ((1 / 2) * τ - (3 / 4) * τ ^ 2) * t
  set Cs : ℝ := (3 / 8) * (1 - τ) ^ 2 * t ^ 2 - (1 / 4) * (t - τ) ^ 2
  have hexp :
      (3 / 2) * ((3 / 8) * τ ^ 2 * (s - 2 / 3) ^ 2 + (1 / 4) * (1 - τ) ^ 2 * t ^ 2
        - ((1 / 2) * τ - (3 / 4) * τ ^ 2) * (s - 2 / 3) * t) - (1 / 4) * (t - τ) ^ 2
      = As * (s - 2 / 3) ^ 2 + Bs * (s - 2 / 3) + Cs := by
    simp only [As, Bs, Cs]; ring
  rw [hexp]
  by_cases h2t : 2 * τ ≤ t
  · have hlin : 2 * As * (4 / 3 - t) + Bs ≤ 0 := by
      have hid : 2 * As * (4 / 3 - t) + Bs = (3 / 4) * τ * (2 * τ - t) := by
        simp only [As, Bs]; ring
      rw [hid]; nlinarith
    have hbdry : 0 ≤ As * (4 / 3 - t) ^ 2 + Bs * (4 / 3 - t) + Cs := by
      set p2 : ℝ := 1 / 8 - (3 / 16) * τ ^ 2
      set p1 : ℝ := -(1 / 2) * τ
      set p0 : ℝ := (3 / 4) * τ ^ 2
      have hpeq : As * (4 / 3 - t) ^ 2 + Bs * (4 / 3 - t) + Cs = p2 * t ^ 2 + p1 * t + p0 := by
        simp only [As, Bs, Cs, p2, p1, p0]; ring
      rw [hpeq]
      have hp2 : 0 < p2 := by simp only [p2]; nlinarith
      by_cases hv : 2 * p2 + p1 ≤ 0
      · have h1 : p2 * t ^ 2 + p1 * t + p0
            = p2 * (1 - t) ^ 2 + (-(2 * p2 + p1)) * (1 - t)
              + ((1 / 8) * (1 - 2 * τ) ^ 2 + (1 / 16) * τ ^ 2) := by
          simp only [p2, p1, p0]; ring
        rw [h1]
        have ht1' : 0 ≤ p2 * (1 - t) ^ 2 := mul_nonneg (le_of_lt hp2) (sq_nonneg _)
        have ht2' : 0 ≤ (-(2 * p2 + p1)) * (1 - t) := mul_nonneg (by linarith) (by linarith)
        have ht3' : 0 ≤ (1 / 8) * (1 - 2 * τ) ^ 2 + (1 / 16) * τ ^ 2 := by positivity
        linarith
      · push Not at hv
        have h4 : 0 < 2 - 4 * τ - 3 * τ ^ 2 := by
          have : 2 * p2 + p1 = (1 / 8) * (2 - 4 * τ - 3 * τ ^ 2) := by simp only [p2, p1]; ring
          linarith
        have hdisc : 0 ≤ 4 * p2 * p0 - p1 ^ 2 := by
          have hid : 4 * p2 * p0 - p1 ^ 2 = (1 / 16) * τ ^ 2 * (2 - 9 * τ ^ 2) := by
            simp only [p2, p1, p0]; ring
          rw [hid]
          have h29 : 0 ≤ 2 - 9 * τ ^ 2 := by
            have : 2 - 9 * τ ^ 2 = (2 - 4 * τ - 3 * τ ^ 2) + 2 * τ * (2 - 3 * τ) := by ring
            have : 0 ≤ 2 - 3 * τ := by linarith
            nlinarith
          positivity
        have hsq : 4 * p2 * (p2 * t ^ 2 + p1 * t + p0) = (2 * p2 * t + p1) ^ 2 + (4 * p2 * p0 - p1 ^ 2) := by ring
        have hprod : 0 ≤ 4 * p2 * (p2 * t ^ 2 + p1 * t + p0) := by
          have : 0 ≤ (2 * p2 * t + p1) ^ 2 := sq_nonneg _
          linarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith : 0 < 4 * p2)
    have hid : As * (s - 2 / 3) ^ 2 + Bs * (s - 2 / 3) + Cs
        = As * (s - (2 - t)) ^ 2 + (2 * As * (4 / 3 - t) + Bs) * (s - (2 - t))
          + (As * (4 / 3 - t) ^ 2 + Bs * (4 / 3 - t) + Cs) := by ring
    rw [hid]
    have hAs : 0 ≤ As := by simp only [As]; positivity
    have h1 : 0 ≤ As * (s - (2 - t)) ^ 2 := mul_nonneg hAs (sq_nonneg _)
    have h2 : 0 ≤ (2 * As * (4 / 3 - t) + Bs) * (s - (2 - t)) :=
      mul_nonneg_of_nonpos_of_nonpos hlin (by linarith)
    linarith
  · push Not at h2t
    have hAs_pos : 0 < As := by simp only [As]; positivity
    have hunc :
        4 * As * Cs - Bs ^ 2
        = 4 * As * (-(1 / 8 + (3 / 16) * τ ^ 2) * t ^ 2 + (1 / 2) * τ * t - (1 / 4) * τ ^ 2) := by
      simp only [As, Bs, Cs]; ring
    set aU : ℝ := 1 / 8 + (3 / 16) * τ ^ 2
    have haU : 0 < aU := by simp only [aU]; positivity
    have hU_tau : 0 ≤ -aU * τ ^ 2 + (1 / 2) * τ * τ - (1 / 4) * τ ^ 2 := by
      have hid : -aU * τ ^ 2 + (1 / 2) * τ * τ - (1 / 4) * τ ^ 2 = (1 / 16) * τ ^ 2 * (2 - 3 * τ ^ 2) := by
        simp only [aU]; ring
      rw [hid]
      have : 0 ≤ 2 - 3 * τ ^ 2 := by nlinarith
      positivity
    have hU_nonneg : 0 ≤ -aU * t ^ 2 + (1 / 2) * τ * t - (1 / 4) * τ ^ 2 := by
      by_cases hτ_half : τ ≤ 1 / 2
      · have hU_2tau : 0 ≤ -aU * (2 * τ) ^ 2 + (1 / 2) * τ * (2 * τ) - (1 / 4) * τ ^ 2 := by
          have hid : -aU * (2 * τ) ^ 2 + (1 / 2) * τ * (2 * τ) - (1 / 4) * τ ^ 2
              = (1 / 4) * τ ^ 2 * (1 - 3 * τ ^ 2) := by simp only [aU]; ring
          rw [hid]
          have : 0 ≤ 1 - 3 * τ ^ 2 := by nlinarith
          positivity
        have hconc :
            τ * (-aU * t ^ 2 + (1 / 2) * τ * t - (1 / 4) * τ ^ 2)
            = (2 * τ - t) * (-aU * τ ^ 2 + (1 / 2) * τ * τ - (1 / 4) * τ ^ 2)
              + (t - τ) * (-aU * (2 * τ) ^ 2 + (1 / 2) * τ * (2 * τ) - (1 / 4) * τ ^ 2)
              + aU * τ * (t - τ) * (2 * τ - t) := by ring
        have h1 : 0 ≤ (2 * τ - t) * (-aU * τ ^ 2 + (1 / 2) * τ * τ - (1 / 4) * τ ^ 2) :=
          mul_nonneg (by linarith) hU_tau
        have h2 : 0 ≤ (t - τ) * (-aU * (2 * τ) ^ 2 + (1 / 2) * τ * (2 * τ) - (1 / 4) * τ ^ 2) :=
          mul_nonneg (by linarith) hU_2tau
        have h3 : 0 ≤ aU * τ * (t - τ) * (2 * τ - t) := by
          have : 0 ≤ t - τ := by linarith
          have : 0 ≤ 2 * τ - t := by linarith
          positivity
        have hprod : 0 ≤ τ * (-aU * t ^ 2 + (1 / 2) * τ * t - (1 / 4) * τ ^ 2) := by
          rw [hconc]; exact add_nonneg (add_nonneg h1 h2) h3
        exact nonneg_of_mul_nonneg_right hprod hτ0
      · push Not at hτ_half
        have hU_1 : 0 ≤ -aU * 1 ^ 2 + (1 / 2) * τ * 1 - (1 / 4) * τ ^ 2 := by
          have hid2 : -aU * 1 ^ 2 + (1 / 2) * τ * 1 - (1 / 4) * τ ^ 2
              = (7 / 16) * (τ - 1 / 2) * (2 / 3 - τ) + (1 / 64) * (2 / 3 - τ) * 6
                + (1 / 72) * (τ - 1 / 2) * 6 := by
            change -(1 / 8 + (3 / 16) * τ ^ 2) * 1 ^ 2 + (1 / 2) * τ * 1 - (1 / 4) * τ ^ 2 = _
            ring
          rw [hid2]
          have ha : 0 ≤ τ - 1 / 2 := by linarith
          have hb : 0 ≤ 2 / 3 - τ := by linarith
          positivity
        have hconc :
            (1 - τ) * (-aU * t ^ 2 + (1 / 2) * τ * t - (1 / 4) * τ ^ 2)
            = (1 - t) * (-aU * τ ^ 2 + (1 / 2) * τ * τ - (1 / 4) * τ ^ 2)
              + (t - τ) * (-aU * 1 ^ 2 + (1 / 2) * τ * 1 - (1 / 4) * τ ^ 2)
              + aU * (1 - τ) * (t - τ) * (1 - t) := by ring
        have h1 : 0 ≤ (1 - t) * (-aU * τ ^ 2 + (1 / 2) * τ * τ - (1 / 4) * τ ^ 2) :=
          mul_nonneg (by linarith) hU_tau
        have h2 : 0 ≤ (t - τ) * (-aU * 1 ^ 2 + (1 / 2) * τ * 1 - (1 / 4) * τ ^ 2) :=
          mul_nonneg (by linarith) hU_1
        have h3 : 0 ≤ aU * (1 - τ) * (t - τ) * (1 - t) := by
          have : 0 ≤ 1 - τ := by linarith
          have : 0 ≤ t - τ := by linarith
          have : 0 ≤ 1 - t := by linarith
          positivity
        have hprod : 0 ≤ (1 - τ) * (-aU * t ^ 2 + (1 / 2) * τ * t - (1 / 4) * τ ^ 2) := by
          rw [hconc]; exact add_nonneg (add_nonneg h1 h2) h3
        exact nonneg_of_mul_nonneg_right hprod (by linarith : 0 < 1 - τ)
    have hsq : 4 * As * (As * (s - 2 / 3) ^ 2 + Bs * (s - 2 / 3) + Cs)
        = (2 * As * (s - 2 / 3) + Bs) ^ 2 + (4 * As * Cs - Bs ^ 2) := by ring
    have h4As_pos : 0 < 4 * As := mul_pos (by norm_num) hAs_pos
    have hdisc_nn : 0 ≤ 4 * As * Cs - Bs ^ 2 := by
      rw [hunc]
      exact mul_nonneg (le_of_lt h4As_pos) hU_nonneg
    have hprod : 0 ≤ 4 * As * (As * (s - 2 / 3) ^ 2 + Bs * (s - 2 / 3) + Cs) := by
      rw [hsq]; exact add_nonneg (sq_nonneg _) hdisc_nn
    exact nonneg_of_mul_nonneg_right hprod h4As_pos

/-- Case `|N| = 1`, Subcase 1c: `τ ≤ w = -t` and `w ≤ s` (ZERO sub-case split!). -/
private lemma lemma_A_case_1c_core {τ s w : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3) (hw : τ ≤ w) (hs : w ≤ s) :
    0 ≤ (3 / 2) * ((3 / 8) * τ ^ 2 * (s - 2 / 3) ^ 2 + (1 / 4) * (1 - τ) ^ 2 * w ^ 2
          + ((1 / 2) * τ - (3 / 4) * τ ^ 2) * (s - 2 / 3) * w)
        - (1 / 4) * (w - τ) ^ 2 := by
  have hid :
      (3 / 2) * ((3 / 8) * τ ^ 2 * (s - 2 / 3) ^ 2 + (1 / 4) * (1 - τ) ^ 2 * w ^ 2
        + ((1 / 2) * τ - (3 / 4) * τ ^ 2) * (s - 2 / 3) * w) - (1 / 4) * (w - τ) ^ 2
      = (9 / 16) * τ ^ 2 * (s - w) ^ 2
        + (3 / 4) * τ * (w - τ) * (s - w)
        + (1 / 16) * (2 - 3 * τ ^ 2) * w ^ 2 := by ring
  rw [hid]
  have h1 : 0 ≤ (9 / 16) * τ ^ 2 * (s - w) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 4) * τ * (w - τ) * (s - w) := by
    have : 0 ≤ w - τ := by linarith
    have : 0 ≤ s - w := by linarith
    positivity
  have h3 : 0 ≤ (1 / 16) * (2 - 3 * τ ^ 2) * w ^ 2 := by
    have : 0 ≤ 2 - 3 * τ ^ 2 := by nlinarith
    positivity
  linarith

/-- Case `|N| = 2`, Subcase 2b: `u = (a, 1-a, 0)`, `v = (b, 0, 1-b)`, `(a, b) ∈ R₅(τ)`. -/
private lemma lemma_A_case_2b_core {τ a b : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ slackA_with τ (deltaStar_A τ) ![a, 1 - a, 0] ![b, 0, 1 - b]
          + phiInd τ ![a, 1 - a, 0] ![b, 0, 1 - b] - psi5 τ a b := by
  set Ab : ℝ := (1 - τ ^ 2) / 4
  set Bb : ℝ := (τ + τ ^ 2 / 4 - 1 / 2) * a + (τ ^ 2 / 4 - τ / 2)
  set Cb : ℝ := (1 / 4 - 2 * τ + (11 / 4) * τ ^ 2) * a ^ 2 + ((3 / 2) * τ - (11 / 4) * τ ^ 2) * a + τ ^ 2 / 4
  have hexp :
      slackA_with τ (deltaStar_A τ) ![a, 1 - a, 0] ![b, 0, 1 - b]
        + phiInd τ ![a, 1 - a, 0] ![b, 0, 1 - b] - psi5 τ a b
      = Ab * b ^ 2 + Bb * b + Cb := by
    unfold slackA_with phiM0_A C3_A D3_A deltaStar_A gInner gDiffSq gNormSq psi5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Ab, Bb, Cb]; ring
  rw [hexp]
  have hAb : 0 < Ab := by simp only [Ab]; nlinarith
  set D2 : ℝ := -(τ / 16) * (2 - 3 * τ) ^ 2 * (4 + 5 * τ)
  set D1 : ℝ := τ - (3 / 2) * τ ^ 2 - (7 / 4) * τ ^ 3 + (21 / 8) * τ ^ 4
  set D0 : ℝ := (τ ^ 3 / 16) * (4 - 5 * τ)
  have hD_eq : 4 * Ab * Cb - Bb ^ 2 = D2 * a ^ 2 + D1 * a + D0 := by
    simp only [Ab, Bb, Cb, D2, D1, D0]; ring
  have hD2_le : D2 ≤ 0 := by
    simp only [D2]
    have : 0 ≤ (τ / 16) * (2 - 3 * τ) ^ 2 * (4 + 5 * τ) := by positivity
    linarith
  have hD0_ge : 0 ≤ D0 := by
    simp only [D0]
    have : 0 ≤ 4 - 5 * τ := by linarith
    positivity
  have hD1_ge : 0 ≤ D2 + D1 + D0 := by
    have hid : D2 + D1 + D0 = (τ ^ 2 / 4) * (1 - 2 * τ ^ 2) := by simp only [D2, D1, D0]; ring
    rw [hid]
    have : 0 ≤ 1 - 2 * τ ^ 2 := by nlinarith
    positivity
  have hD_nonneg : 0 ≤ D2 * a ^ 2 + D1 * a + D0 := by
    have hconc : D2 * a ^ 2 + D1 * a + D0
        = (1 - a) * D0 + a * (D2 + D1 + D0) + (-D2) * a * (1 - a) := by ring
    rw [hconc]
    have : 0 ≤ (-D2) * a * (1 - a) := by
      have : 0 ≤ -D2 := by linarith
      have : 0 ≤ 1 - a := by linarith
      positivity
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - a) hD0_ge, mul_nonneg ha0 hD1_ge]
  have hsq : 4 * Ab * (Ab * b ^ 2 + Bb * b + Cb) = (2 * Ab * b + Bb) ^ 2 + (4 * Ab * Cb - Bb ^ 2) := by ring
  nlinarith [sq_nonneg (2 * Ab * b + Bb)]

/-- Permutation invariance of `slackA` under `S₃`. -/
private lemma slackA_perm (τ : ℝ) (σ : Equiv.Perm (Fin 3)) (u v : Fin 3 → ℝ) :
    slackA τ (u ∘ σ) (v ∘ σ) = slackA τ u v := by
  have hsum : ∀ f : Fin 3 → ℝ, f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := by
    intro f
    have h1 : f (σ 0) + f (σ 1) + f (σ 2) = ∑ i : Fin 3, f (σ i) := by
      simp [Fin.sum_univ_three]
    have h2 : f 0 + f 1 + f 2 = ∑ i : Fin 3, f i := by
      simp [Fin.sum_univ_three]
    rw [h1, h2]
    exact Equiv.sum_comp σ f
  unfold slackA slackA_with gInner gDiffSq gNormSq phiInd
  simp only [Function.comp_apply]
  rw [hsum (fun i => (u i - 1 / 3) * (v i - 1 / 3)),
      hsum (fun i => (u i - v i) ^ 2),
      hsum (fun i => (u i - 1 / 3) ^ 2),
      hsum (fun i => (v i - 1 / 3) ^ 2),
      hsum (fun i => psiInd τ (u i) (v i))]

/-- `IsSimplex3` is preserved under permutations. -/
private lemma isSimplex3_perm {u : Fin 3 → ℝ} (hu : IsSimplex3 u) (σ : Equiv.Perm (Fin 3)) :
    IsSimplex3 (u ∘ σ) := by
  refine ⟨fun i => hu.1 (σ i), ?_⟩
  have h1 : u (σ 0) + u (σ 1) + u (σ 2) = ∑ i : Fin 3, u (σ i) := by simp [Fin.sum_univ_three]
  have h2 : u 0 + u 1 + u 2 = ∑ i : Fin 3, u i := by simp [Fin.sum_univ_three]
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, h1, Equiv.sum_comp σ u, ← h2]
  exact hu.2

/-- Local affineness of `x ↦ psiInd τ x b` on the open exterior of `InR5 τ`. -/
private lemma psiInd_affine_left_of_not_inR5 {τ a b : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hnot : ¬ InR5 τ a b) :
    ∃ ε₀ > 0, ∀ ε, |ε| ≤ ε₀ →
      psiInd τ (a + ε) b + psiInd τ (a - ε) b = 2 * psiInd τ a b := by
  unfold InR5 at hnot
  have hcases : a + b < τ ∨ τ < a - b ∨ τ < b - a ∨ 2 - τ < a + b := by
    by_contra h
    push Not at h
    exact hnot ⟨abs_le.mpr ⟨by linarith, by linarith⟩, h.1, h.2.2.2⟩
  rcases hcases with h1 | h2 | h3 | h4
  · refine ⟨min (min a (1 - a)) (τ - (a + b)) / 2, by positivity, fun ε hε => ?_⟩
    have hε1 : |ε| ≤ a / 2 := le_trans hε (by linarith [min_le_left (min a (1 - a)) (τ - (a + b)), min_le_left a (1 - a)])
    have hε2 : |ε| ≤ (τ - (a + b)) / 2 := le_trans hε (by linarith [min_le_right (min a (1 - a)) (τ - (a + b))])
    have he1 := (abs_le.mp hε1)
    have he2 := (abs_le.mp hε2)
    rw [psiInd_eq_R1 hτ1 (by linarith) hb0 (by linarith),
        psiInd_eq_R1 hτ1 (by linarith) hb0 (by linarith),
        psiInd_eq_R1 hτ1 (by linarith) hb0 (by linarith)]
    ring
  · refine ⟨min (min a (1 - a)) ((a - b) - τ) / 2, by positivity, fun ε hε => ?_⟩
    have hε1 : |ε| ≤ (1 - a) / 2 := le_trans hε (by linarith [min_le_left (min a (1 - a)) ((a - b) - τ), min_le_right a (1 - a)])
    have hε2 : |ε| ≤ ((a - b) - τ) / 2 := le_trans hε (by linarith [min_le_right (min a (1 - a)) ((a - b) - τ)])
    have he1 := abs_le.mp hε1
    have he2 := abs_le.mp hε2
    rw [psiInd_eq_R2 hτ0 (by linarith) hb0 (by linarith),
        psiInd_eq_R2 hτ0 (by linarith) hb0 (by linarith),
        psiInd_eq_R2 hτ0 (by linarith) hb0 (by linarith)]
    ring
  · refine ⟨min (min a (1 - a)) ((b - a) - τ) / 2, by positivity, fun ε hε => ?_⟩
    have hε1 : |ε| ≤ a / 2 := le_trans hε (by linarith [min_le_left (min a (1 - a)) ((b - a) - τ), min_le_left a (1 - a)])
    have hε2 : |ε| ≤ ((b - a) - τ) / 2 := le_trans hε (by linarith [min_le_right (min a (1 - a)) ((b - a) - τ)])
    have he1 := abs_le.mp hε1
    have he2 := abs_le.mp hε2
    rw [psiInd_eq_R3 hτ0 (by linarith) hb1 (by linarith),
        psiInd_eq_R3 hτ0 (by linarith) hb1 (by linarith),
        psiInd_eq_R3 hτ0 (by linarith) hb1 (by linarith)]
    ring
  · refine ⟨min (min a (1 - a)) ((a + b) - (2 - τ)) / 2, by positivity, fun ε hε => ?_⟩
    have hε1 : |ε| ≤ (1 - a) / 2 := le_trans hε (by linarith [min_le_left (min a (1 - a)) ((a + b) - (2 - τ)), min_le_right a (1 - a)])
    have hε2 : |ε| ≤ ((a + b) - (2 - τ)) / 2 := le_trans hε (by linarith [min_le_right (min a (1 - a)) ((a + b) - (2 - τ))])
    have he1 := abs_le.mp hε1
    have he2 := abs_le.mp hε2
    rw [psiInd_eq_R4 hτ1 (by linarith) hb1 (by linarith),
        psiInd_eq_R4 hτ1 (by linarith) hb1 (by linarith),
        psiInd_eq_R4 hτ1 (by linarith) hb1 (by linarith)]
    ring

/-- **Strict-Concavity Midpoint Reduction** (zero derivatives!): at any global minimizer `(u, v)`
of `slackA τ` (`0 < τ ≤ 2/3`), any two distinct indices `i ≠ j` outside `InR5 τ` must satisfy
`u i = 0 ∨ u j = 0` AND `v i = 0 ∨ v j = 0`. -/
private lemma min_slackA_not_inR5_zero {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 2 / 3)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v)
    (hmin : ∀ u' v', IsSimplex3 u' → IsSimplex3 v' → slackA τ u v ≤ slackA τ u' v')
    {i j : Fin 3} (hij : i ≠ j)
    (hi : ¬ InR5 τ (u i) (v i)) (hj : ¬ InR5 τ (u j) (v j)) :
    (u i = 0 ∨ u j = 0) ∧ (v i = 0 ∨ v j = 0) := by
  -- Helper: prove u 0 = 0 ∨ u 1 = 0 after permuting (i, j) to (0, 1)!
  have hperm_u : ∀ (u₀ v₀ : Fin 3 → ℝ), IsSimplex3 u₀ → IsSimplex3 v₀ →
      (∀ u' v', IsSimplex3 u' → IsSimplex3 v' → slackA τ u₀ v₀ ≤ slackA τ u' v') →
      ¬ InR5 τ (u₀ 0) (v₀ 0) → ¬ InR5 τ (u₀ 1) (v₀ 1) →
      u₀ 0 = 0 ∨ u₀ 1 = 0 := by
    intro u₀ v₀ hu₀ hv₀ hmin₀ h0 h1
    by_contra hpos
    push Not at hpos
    have hu0_pos : 0 < u₀ 0 := lt_of_le_of_ne (hu₀.1 0) (Ne.symm hpos.1)
    have hu1_pos : 0 < u₀ 1 := lt_of_le_of_ne (hu₀.1 1) (Ne.symm hpos.2)
    have hu0_lt1 : u₀ 0 < 1 := by linarith [hu₀.1 2, hu₀.2]
    have hu1_lt1 : u₀ 1 < 1 := by linarith [hu₀.1 2, hu₀.2]
    obtain ⟨ε₀, hε₀, haff0⟩ := psiInd_affine_left_of_not_inR5 (le_of_lt hτ0) (by linarith) hu0_pos hu0_lt1
      (hv₀.1 0) (isSimplex3_le_one hv₀ 0) h0
    obtain ⟨ε₁, hε₁, haff1⟩ := psiInd_affine_left_of_not_inR5 (le_of_lt hτ0) (by linarith) hu1_pos hu1_lt1
      (hv₀.1 1) (isSimplex3_le_one hv₀ 1) h1
    set ε : ℝ := min (min (u₀ 0) (u₀ 1)) (min ε₀ ε₁) / 2
    have hε_pos : 0 < ε := by positivity
    have hε_u0 : ε ≤ u₀ 0 := by
      have : ε ≤ min (u₀ 0) (u₀ 1) / 2 := by
        simp only [ε]; linarith [min_le_left (min (u₀ 0) (u₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_left (u₀ 0) (u₀ 1)]
    have hε_u1 : ε ≤ u₀ 1 := by
      have : ε ≤ min (u₀ 0) (u₀ 1) / 2 := by
        simp only [ε]; linarith [min_le_left (min (u₀ 0) (u₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_right (u₀ 0) (u₀ 1)]
    have hε_e0 : |ε| ≤ ε₀ := by
      rw [abs_of_pos hε_pos]
      have : ε ≤ min ε₀ ε₁ / 2 := by
        simp only [ε]; linarith [min_le_right (min (u₀ 0) (u₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_left ε₀ ε₁]
    have hε_e1 : |ε| ≤ ε₁ := by
      rw [abs_of_pos hε_pos]
      have : ε ≤ min ε₀ ε₁ / 2 := by
        simp only [ε]; linarith [min_le_right (min (u₀ 0) (u₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_right ε₀ ε₁]
    let uP : Fin 3 → ℝ := ![u₀ 0 + ε, u₀ 1 - ε, u₀ 2]
    let uM : Fin 3 → ℝ := ![u₀ 0 - ε, u₀ 1 + ε, u₀ 2]
    have huP : IsSimplex3 uP := by
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp [uP] <;> linarith [hu₀.1 2]
      · simp [uP]; linarith [hu₀.2]
    have huM : IsSimplex3 uM := by
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp [uM] <;> linarith [hu₀.1 2]
      · simp [uM]; linarith [hu₀.2]
    have hleP := hmin₀ uP v₀ huP hv₀
    have hleM := hmin₀ uM v₀ huM hv₀
    have hphi_sum : phiInd τ uP v₀ + phiInd τ uM v₀ = 2 * phiInd τ u₀ v₀ := by
      unfold phiInd
      simp only [uP, uM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have ha0 := haff0 ε hε_e0
      have ha1 := haff1 ε hε_e1
      linarith
    have hdiff : slackA τ uP v₀ + slackA τ uM v₀ - 2 * slackA τ u₀ v₀
        = 4 * (-τ + (11 / 8) * τ ^ 2) * ε ^ 2 := by
      unfold slackA slackA_with phiM0_A C3_A D3_A deltaStar_A gInner gDiffSq gNormSq
      have hsub : phiInd τ uP v₀ + phiInd τ uM v₀ - 2 * phiInd τ u₀ v₀ = 0 := by linarith
      simp only [uP, uM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have hneg : 4 * (-τ + (11 / 8) * τ ^ 2) * ε ^ 2 < 0 := by
      have : -τ + (11 / 8) * τ ^ 2 < 0 := by nlinarith
      nlinarith [sq_pos_of_pos hε_pos]
    linarith
  -- Same helper for v:
  have hperm_v : ∀ (u₀ v₀ : Fin 3 → ℝ), IsSimplex3 u₀ → IsSimplex3 v₀ →
      (∀ u' v', IsSimplex3 u' → IsSimplex3 v' → slackA τ u₀ v₀ ≤ slackA τ u' v') →
      ¬ InR5 τ (u₀ 0) (v₀ 0) → ¬ InR5 τ (u₀ 1) (v₀ 1) →
      v₀ 0 = 0 ∨ v₀ 1 = 0 := by
    intro u₀ v₀ hu₀ hv₀ hmin₀ h0 h1
    by_contra hpos
    push Not at hpos
    have hv0_pos : 0 < v₀ 0 := lt_of_le_of_ne (hv₀.1 0) (Ne.symm hpos.1)
    have hv1_pos : 0 < v₀ 1 := lt_of_le_of_ne (hv₀.1 1) (Ne.symm hpos.2)
    have hv0_lt1 : v₀ 0 < 1 := by linarith [hv₀.1 2, hv₀.2]
    have hv1_lt1 : v₀ 1 < 1 := by linarith [hv₀.1 2, hv₀.2]
    have h0' : ¬ InR5 τ (v₀ 0) (u₀ 0) := fun h => h0 ⟨by rw [abs_sub_comm]; exact h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    have h1' : ¬ InR5 τ (v₀ 1) (u₀ 1) := fun h => h1 ⟨by rw [abs_sub_comm]; exact h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    obtain ⟨ε₀, hε₀, haff0⟩ := psiInd_affine_left_of_not_inR5 (le_of_lt hτ0) (by linarith) hv0_pos hv0_lt1
      (hu₀.1 0) (isSimplex3_le_one hu₀ 0) h0'
    obtain ⟨ε₁, hε₁, haff1⟩ := psiInd_affine_left_of_not_inR5 (le_of_lt hτ0) (by linarith) hv1_pos hv1_lt1
      (hu₀.1 1) (isSimplex3_le_one hu₀ 1) h1'
    set ε : ℝ := min (min (v₀ 0) (v₀ 1)) (min ε₀ ε₁) / 2
    have hε_pos : 0 < ε := by positivity
    have hε_v0 : ε ≤ v₀ 0 := by
      have : ε ≤ min (v₀ 0) (v₀ 1) / 2 := by
        simp only [ε]; linarith [min_le_left (min (v₀ 0) (v₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_left (v₀ 0) (v₀ 1)]
    have hε_v1 : ε ≤ v₀ 1 := by
      have : ε ≤ min (v₀ 0) (v₀ 1) / 2 := by
        simp only [ε]; linarith [min_le_left (min (v₀ 0) (v₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_right (v₀ 0) (v₀ 1)]
    have hε_e0 : |ε| ≤ ε₀ := by
      rw [abs_of_pos hε_pos]
      have : ε ≤ min ε₀ ε₁ / 2 := by
        simp only [ε]; linarith [min_le_right (min (v₀ 0) (v₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_left ε₀ ε₁]
    have hε_e1 : |ε| ≤ ε₁ := by
      rw [abs_of_pos hε_pos]
      have : ε ≤ min ε₀ ε₁ / 2 := by
        simp only [ε]; linarith [min_le_right (min (v₀ 0) (v₀ 1)) (min ε₀ ε₁)]
      linarith [min_le_right ε₀ ε₁]
    let vP : Fin 3 → ℝ := ![v₀ 0 + ε, v₀ 1 - ε, v₀ 2]
    let vM : Fin 3 → ℝ := ![v₀ 0 - ε, v₀ 1 + ε, v₀ 2]
    have hvP : IsSimplex3 vP := by
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp [vP] <;> linarith [hv₀.1 2]
      · simp [vP]; linarith [hv₀.2]
    have hvM : IsSimplex3 vM := by
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp [vM] <;> linarith [hv₀.1 2]
      · simp [vM]; linarith [hv₀.2]
    have hleP := hmin₀ u₀ vP hu₀ hvP
    have hleM := hmin₀ u₀ vM hu₀ hvM
    have hphi_sum : phiInd τ u₀ vP + phiInd τ u₀ vM = 2 * phiInd τ u₀ v₀ := by
      unfold phiInd
      simp only [vP, vM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [psiInd_symm τ (u₀ 0), psiInd_symm τ (u₀ 0), psiInd_symm τ (u₀ 0),
          psiInd_symm τ (u₀ 1), psiInd_symm τ (u₀ 1), psiInd_symm τ (u₀ 1)]
      have ha0 := haff0 ε hε_e0
      have ha1 := haff1 ε hε_e1
      linarith
    have hdiff : slackA τ u₀ vP + slackA τ u₀ vM - 2 * slackA τ u₀ v₀
        = 4 * (-(1 / 8) * τ ^ 2) * ε ^ 2 := by
      unfold slackA slackA_with phiM0_A C3_A D3_A deltaStar_A gInner gDiffSq gNormSq
      have hsub : phiInd τ u₀ vP + phiInd τ u₀ vM - 2 * phiInd τ u₀ v₀ = 0 := by linarith
      simp only [vP, vM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have hneg : 4 * (-(1 / 8) * τ ^ 2) * ε ^ 2 < 0 := by nlinarith [sq_pos_of_pos hτ0, sq_pos_of_pos hε_pos]
    linarith
  -- Find a permutation σ sending 0 ↦ i and 1 ↦ j!
  have hex_perm : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨Equiv.refl _, rfl, rfl⟩
    · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    · exact (hij rfl).elim
    · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide⟩
    · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    · exact (hij rfl).elim
  obtain ⟨σ, hσ0, hσ1⟩ := hex_perm
  have hmin_σ : ∀ u' v', IsSimplex3 u' → IsSimplex3 v' → slackA τ (u ∘ σ) (v ∘ σ) ≤ slackA τ u' v' := by
    intro u' v' hu' hv'
    rw [slackA_perm]
    exact hmin u' v' hu' hv'
  have h0' : ¬ InR5 τ ((u ∘ σ) 0) ((v ∘ σ) 0) := by simpa [hσ0] using hi
  have h1' : ¬ InR5 τ ((u ∘ σ) 1) ((v ∘ σ) 1) := by simpa [hσ1] using hj
  have res_u := hperm_u (u ∘ σ) (v ∘ σ) (isSimplex3_perm hu σ) (isSimplex3_perm hv σ) hmin_σ h0' h1'
  have res_v := hperm_v (u ∘ σ) (v ∘ σ) (isSimplex3_perm hu σ) (isSimplex3_perm hv σ) hmin_σ h0' h1'
  simpa [hσ0, hσ1] using And.intro res_u res_v

/-- Case `|N| = 1` (assuming WLOG indices 0, 1 are in `InR5` and index 2 is not). -/
private lemma lemma_A_case_one_out {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 2 / 3)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v)
    (h0 : InR5 τ (u 0) (v 0)) (h1 : InR5 τ (u 1) (v 1)) (h2 : ¬ InR5 τ (u 2) (v 2)) :
    0 ≤ slackA τ u v := by
  have hsum_s : (u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2) = 2 := by linarith [hu.2, hv.2]
  have hu2_0 := hu.1 2
  have hu2_1 := isSimplex3_le_one hu 2
  have hv2_0 := hv.1 2
  have hv2_1 := isSimplex3_le_one hv 2
  have hnotR4 : u 2 + v 2 ≤ 2 - τ := by linarith [h0.2.1, h1.2.1]
  have hcases : u 2 + v 2 ≤ τ ∨ τ ≤ u 2 - v 2 ∨ τ ≤ v 2 - u 2 := by
    by_contra h
    push Not at h
    exact h2 ⟨abs_le.mpr ⟨by linarith, by linarith⟩, le_of_lt h.1, hnotR4⟩
  have hQp := Q_perp_nonneg (le_of_lt hτ0) hτ
    (ds := (u 0 + v 0) - (u 1 + v 1)) (dt := (u 0 - v 0) - (u 1 - v 1))
  have hdecomp : slackA τ u v =
      (phiM0_A τ + C3_A τ * gInner u v - D3_A τ * gDiffSq u v
        - deltaStar_A τ * (gNormSq u - gNormSq v)
        - (psi5 τ (u 0) (v 0) + psi5 τ (u 1) (v 1) + psi5 τ (u 2) (v 2)))
      - (psiInd τ (u 2) (v 2) - psi5 τ (u 2) (v 2)) := by
    unfold slackA slackA_with phiInd
    rw [psiInd_eq_R5 h0, psiInd_eq_R5 h1]
    ring
  rw [hdecomp, slackA_all_psi5_eq hu.2 hv.2]
  rcases hcases with hc1 | hc2 | hc3
  · have hdiff : psiInd τ (u 2) (v 2) - psi5 τ (u 2) (v 2) = (1 / 4) * (τ - (u 2 + v 2)) ^ 2 := by
      rw [psiInd_eq_R1 (by linarith) hu2_0 hv2_0 hc1]; unfold psi5; ring
    rw [hdiff]
    have h1a := lemma_A_case_1a_core (s := u 2 + v 2) (t := u 2 - v 2)
      (le_of_lt hτ0) hτ (by linarith) hc1 (by linarith) (by linarith)
    linarith
  · have hdiff : psiInd τ (u 2) (v 2) - psi5 τ (u 2) (v 2) = (1 / 4) * ((u 2 - v 2) - τ) ^ 2 := by
      rw [psiInd_eq_R2 (le_of_lt hτ0) hu2_1 hv2_0 hc2]; unfold psi5; ring
    rw [hdiff]
    have h1b := lemma_A_case_1b_core (s := u 2 + v 2) (t := u 2 - v 2)
      hτ0 hτ hc2 (by linarith) (by linarith)
    linarith
  · have hdiff : psiInd τ (u 2) (v 2) - psi5 τ (u 2) (v 2) = (1 / 4) * ((v 2 - u 2) - τ) ^ 2 := by
      rw [psiInd_eq_R3 (le_of_lt hτ0) hu2_0 hv2_1 hc3]; unfold psi5; ring
    rw [hdiff]
    have h1c := lemma_A_case_1c_core (s := u 2 + v 2) (w := v 2 - u 2)
      (le_of_lt hτ0) hτ hc3 (by linarith)
    have heq : (u 2 - v 2) = -(v 2 - u 2) := by ring
    have heq2 : (u 2 - v 2) ^ 2 = (v 2 - u 2) ^ 2 := by ring
    have heq3 : -((1 / 2) * τ - (3 / 4) * τ ^ 2) * (u 2 + v 2 - 2 / 3) * (u 2 - v 2)
        = ((1 / 2) * τ - (3 / 4) * τ ^ 2) * (u 2 + v 2 - 2 / 3) * (v 2 - u 2) := by ring
    linarith

/-- Vertex check for `|N| = 3`: `u = e_a, v = e_b`. -/
private lemma lemma_A_vertices {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3)
    {u v : Fin 3 → ℝ} (_hu : IsSimplex3 u) (_hv : IsSimplex3 v)
    (hu_vert : (u 0 = 1 ∧ u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1))
    (hv_vert : (v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)) :
    0 ≤ slackA τ u v := by
  have h11 : psiInd τ 1 1 = τ := by
    rw [psiInd_eq_R4 (by linarith) le_rfl le_rfl (by linarith)]; ring
  have h10 : psiInd τ 1 0 = 0 := psiInd_zero_right' (by linarith) (by norm_num) le_rfl
  have h01 : psiInd τ 0 1 = 0 := psiInd_zero_left' (by linarith) (by norm_num) le_rfl
  have h00 : psiInd τ 0 0 = 0 := psiInd_zero_left' (by linarith) le_rfl (by norm_num)
  unfold slackA slackA_with phiM0_A C3_A D3_A deltaStar_A gInner gDiffSq gNormSq phiInd
  rcases hu_vert with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
  rcases hv_vert with ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ <;>
  simp only [ha, hb, hc, hd, he, hf, h11, h10, h01, h00] <;>
  nlinarith [sq_nonneg τ]

/-- Compactness of `Δ₃ × Δ₃`. -/
private lemma isCompact_simplex3_prod :
    IsCompact { p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | IsSimplex3 p.1 ∧ IsSimplex3 p.2 } := by
  let S : Set (Fin 3 → ℝ) := { u | IsSimplex3 u }
  have hS_compact : IsCompact S := by
    have hcube : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : S ⊆ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
      intro u hu i _
      exact ⟨hu.1 i, isSimplex3_le_one hu i⟩
    have hclosed : IsClosed S := by
      have h1 : IsClosed { u : Fin 3 → ℝ | ∀ i : Fin 3, 0 ≤ u i } := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin 3 =>
          isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { u : Fin 3 → ℝ | u 0 + u 1 + u 2 = 1 } :=
        isClosed_eq (((continuous_apply (0 : Fin 3)).add (continuous_apply 1)).add (continuous_apply 2))
          continuous_const
      exact h1.inter h2
    exact hcube.of_isClosed_subset hclosed hsub
  convert hS_compact.prod hS_compact using 1
  ext ⟨a, b⟩
  simp [S]

private lemma continuous_psiInd (τ : ℝ) : Continuous (fun p : ℝ × ℝ => psiInd τ p.1 p.2) := by
  unfold psiInd
  fun_prop

private lemma continuous_slackA (τ : ℝ) :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => slackA τ p.1 p.2) := by
  have hcoord : ∀ i : Fin 3, Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 i) := fun i =>
    (continuous_apply i).comp continuous_fst
  have hcoord2 : ∀ i : Fin 3, Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.2 i) := fun i =>
    (continuous_apply i).comp continuous_snd
  have hpsi : ∀ i : Fin 3,
      Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => psiInd τ (p.1 i) (p.2 i)) := fun i =>
    (continuous_psiInd τ).comp ((hcoord i).prodMk (hcoord2 i))
  have hphi : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => phiInd τ p.1 p.2) :=
    ((hpsi 0).add (hpsi 1)).add (hpsi 2)
  have hgin : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => gInner p.1 p.2) := by
    unfold gInner; fun_prop
  have hgdf : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => gDiffSq p.1 p.2) := by
    unfold gDiffSq; fun_prop
  have hgn1 : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => gNormSq p.1) := by
    unfold gNormSq; fun_prop
  have hgn2 : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => gNormSq p.2) := by
    unfold gNormSq; fun_prop
  unfold slackA slackA_with
  exact ((((continuous_const.add (continuous_const.mul hgin)).sub
    (continuous_const.mul hgdf)).sub (continuous_const.mul (hgn1.sub hgn2))).sub hphi)

/-- Helper for Case `|N| = 2` (coord 0 in `InR5`, coords 1 and 2 outside `InR5`). -/
private lemma lemma_A_case_two_out {τ : ℝ} (hτ_pos : 0 < τ) (hτ : τ ≤ 2 / 3)
    {a b : Fin 3 → ℝ} (ha : IsSimplex3 a) (hb : IsSimplex3 b)
    (hmin_ab : ∀ u' v', IsSimplex3 u' → IsSimplex3 v' → slackA τ a b ≤ slackA τ u' v')
    (h0 : InR5 τ (a 0) (b 0)) (h1 : ¬ InR5 τ (a 1) (b 1)) (h2 : ¬ InR5 τ (a 2) (b 2)) :
    0 ≤ slackA τ a b := by
  obtain ⟨hu12, hv12⟩ := min_slackA_not_inR5_zero hτ_pos hτ ha hb hmin_ab
    (by decide : (1 : Fin 3) ≠ 2) h1 h2
  have hcomp_R5 : ∀ x y : ℝ, InR5 τ x y → InR5 τ (1 - x) (1 - y) := fun x y hxy =>
    ⟨by rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]; exact hxy.1,
     by linarith [hxy.2.2], by linarith [hxy.2.1]⟩
  rcases hu12 with ha1 | ha2 <;> rcases hv12 with hb1 | hb2
  · exfalso; apply h2
    have ha2_eq : a 2 = 1 - a 0 := by linarith [ha.2]
    have hb2_eq : b 2 = 1 - b 0 := by linarith [hb.2]
    rw [ha2_eq, hb2_eq]; exact hcomp_R5 _ _ h0
  · have hswap := slackA_perm τ (Equiv.swap 1 2) a b
    rw [← hswap]
    have ha' : a ∘ Equiv.swap 1 2 = ![a 0, 1 - a 0, 0] := by
      ext k; match k with
      | 0 => simp [Equiv.swap_apply_def]
      | 1 => simp; linarith [ha.2]
      | 2 => simp [ha1]
    have hb' : b ∘ Equiv.swap 1 2 = ![b 0, 0, 1 - b 0] := by
      ext k; match k with
      | 0 => simp [Equiv.swap_apply_def]
      | 1 => simp [hb2]
      | 2 => simp; linarith [hb.2]
    rw [ha', hb']
    have hcore := lemma_A_case_2b_core (le_of_lt hτ_pos) hτ (ha.1 0) (isSimplex3_le_one ha 0) (b := b 0)
    have hphi : phiInd τ ![a 0, 1 - a 0, 0] ![b 0, 0, 1 - b 0] = psi5 τ (a 0) (b 0) := by
      unfold phiInd
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [psiInd_eq_R5 h0,
          psiInd_zero_right' (by linarith) (by linarith [isSimplex3_le_one ha 0]) (by linarith [ha.1 0]),
          psiInd_zero_left' (by linarith) (by linarith [isSimplex3_le_one hb 0]) (by linarith [hb.1 0])]
      ring
    unfold slackA
    linarith
  · have ha' : a = ![a 0, 1 - a 0, 0] := by
      ext k; match k with
      | 0 => rfl
      | 1 => simp; linarith [ha.2]
      | 2 => simp [ha2]
    have hb' : b = ![b 0, 0, 1 - b 0] := by
      ext k; match k with
      | 0 => rfl
      | 1 => simp [hb1]
      | 2 => simp; linarith [hb.2]
    rw [ha', hb']
    have hcore := lemma_A_case_2b_core (le_of_lt hτ_pos) hτ (ha.1 0) (isSimplex3_le_one ha 0) (b := b 0)
    have hphi : phiInd τ ![a 0, 1 - a 0, 0] ![b 0, 0, 1 - b 0] = psi5 τ (a 0) (b 0) := by
      unfold phiInd
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [psiInd_eq_R5 h0,
          psiInd_zero_right' (by linarith) (by linarith [isSimplex3_le_one ha 0]) (by linarith [ha.1 0]),
          psiInd_zero_left' (by linarith) (by linarith [isSimplex3_le_one hb 0]) (by linarith [hb.1 0])]
      ring
    unfold slackA
    linarith
  · exfalso; apply h1
    have ha1_eq : a 1 = 1 - a 0 := by linarith [ha.2]
    have hb1_eq : b 1 = 1 - b 0 := by linarith [hb.2]
    rw [ha1_eq, hb1_eq]; exact hcomp_R5 _ _ h0

/-- **Extremal Lemma A (`δ = +deltaStar_A τ`)**: for ALL `τ ∈ [0, 2/3]` and ALL `u, v ∈ Δ₃`,
`slackA τ u v ≥ 0`. -/
theorem lemma_A_extremal {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    0 ≤ slackA τ u v := by
  rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
  · unfold slackA slackA_with phiM0_A C3_A D3_A deltaStar_A phiInd
    rw [psiInd_tau_zero (hu.1 0) (isSimplex3_le_one hu 0) (hv.1 0) (isSimplex3_le_one hv 0),
        psiInd_tau_zero (hu.1 1) (isSimplex3_le_one hu 1) (hv.1 1) (isSimplex3_le_one hv 1),
        psiInd_tau_zero (hu.1 2) (isSimplex3_le_one hu 2) (hv.1 2) (isSimplex3_le_one hv 2)]
    ring_nf; exact le_rfl
  · have hKne : ({ p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | IsSimplex3 p.1 ∧ IsSimplex3 p.2 }).Nonempty :=
      ⟨(u, v), hu, hv⟩
    obtain ⟨p₀, hp₀, hmin⟩ :=
      isCompact_simplex3_prod.exists_isMinOn hKne (continuous_slackA τ).continuousOn
    rcases p₀ with ⟨u₀, v₀⟩
    rcases hp₀ with ⟨hu₀, hv₀⟩
    have hmin' : ∀ u' v', IsSimplex3 u' → IsSimplex3 v' → slackA τ u₀ v₀ ≤ slackA τ u' v' :=
      fun u' v' hu' hv' => hmin (a := (u', v')) ⟨hu', hv'⟩
    suffices h0 : 0 ≤ slackA τ u₀ v₀ from le_trans h0 (hmin' u v hu hv)
    by_cases h0 : InR5 τ (u₀ 0) (v₀ 0) <;>
    by_cases h1 : InR5 τ (u₀ 1) (v₀ 1) <;>
    by_cases h2 : InR5 τ (u₀ 2) (v₀ 2)
    · exact lemma_A_case_all_R5 (le_of_lt hτ_pos) hτ hu₀ hv₀ h0 h1 h2
    · exact lemma_A_case_one_out hτ_pos hτ hu₀ hv₀ h0 h1 h2
    · rw [← slackA_perm τ (Equiv.swap 1 2)]
      exact lemma_A_case_one_out hτ_pos hτ (isSimplex3_perm hu₀ _) (isSimplex3_perm hv₀ _)
        (by simpa [Equiv.swap_apply_def] using h0) (by simpa [Equiv.swap_apply_def] using h2)
        (by simpa [Equiv.swap_apply_def] using h1)
    · exact lemma_A_case_two_out hτ_pos hτ hu₀ hv₀ hmin' h0 h1 h2
    · rw [← slackA_perm τ (Equiv.swap 0 2)]
      exact lemma_A_case_one_out hτ_pos hτ (isSimplex3_perm hu₀ _) (isSimplex3_perm hv₀ _)
        (by simpa [Equiv.swap_apply_def] using h2) (by simpa [Equiv.swap_apply_def] using h1)
        (by simpa [Equiv.swap_apply_def] using h0)
    · rw [← slackA_perm τ (Equiv.swap 0 1)]
      exact lemma_A_case_two_out hτ_pos hτ (isSimplex3_perm hu₀ _) (isSimplex3_perm hv₀ _)
        (fun u' v' hu' hv' => by rw [slackA_perm]; exact hmin' u' v' hu' hv')
        (by simpa [Equiv.swap_apply_def] using h1) (by simpa [Equiv.swap_apply_def] using h0)
        (by simpa [Equiv.swap_apply_def] using h2)
    · rw [← slackA_perm τ (Equiv.swap 0 2)]
      exact lemma_A_case_two_out hτ_pos hτ (isSimplex3_perm hu₀ _) (isSimplex3_perm hv₀ _)
        (fun u' v' hu' hv' => by rw [slackA_perm]; exact hmin' u' v' hu' hv')
        (by simpa [Equiv.swap_apply_def] using h2) (by simpa [Equiv.swap_apply_def] using h1)
        (by simpa [Equiv.swap_apply_def] using h0)
    · obtain ⟨hu01, hv01⟩ := min_slackA_not_inR5_zero hτ_pos hτ hu₀ hv₀ hmin' (by decide : (0 : Fin 3) ≠ 1) h0 h1
      obtain ⟨hu02, hv02⟩ := min_slackA_not_inR5_zero hτ_pos hτ hu₀ hv₀ hmin' (by decide : (0 : Fin 3) ≠ 2) h0 h2
      obtain ⟨hu12, hv12⟩ := min_slackA_not_inR5_zero hτ_pos hτ hu₀ hv₀ hmin' (by decide : (1 : Fin 3) ≠ 2) h1 h2
      have h_vert : ∀ w : Fin 3 → ℝ, IsSimplex3 w →
          (w 0 = 0 ∨ w 1 = 0) → (w 0 = 0 ∨ w 2 = 0) → (w 1 = 0 ∨ w 2 = 0) →
          (w 0 = 1 ∧ w 1 = 0 ∧ w 2 = 0) ∨ (w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 0) ∨ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 1) := by
        intro w hw h01 h02 h12
        rcases h01 with ha | hb <;> rcases h02 with hc | hd <;> rcases h12 with he | hf
        · right; right; exact ⟨ha, he, by linarith [hw.2]⟩
        · right; left; exact ⟨ha, by linarith [hw.2], hf⟩
        · right; right; exact ⟨ha, he, by linarith [hw.2]⟩
        · right; left; exact ⟨ha, by linarith [hw.2], hd⟩
        · right; right; exact ⟨hc, hb, by linarith [hw.2]⟩
        · right; right; exact ⟨hc, hb, by linarith [hw.2]⟩
        · left; exact ⟨by linarith [hw.2], hb, hd⟩
        · left; exact ⟨by linarith [hw.2], hb, hd⟩
      exact lemma_A_vertices (le_of_lt hτ_pos) hτ hu₀ hv₀
        (h_vert u₀ hu₀ hu01 hu02 hu12) (h_vert v₀ hv₀ hv01 hv02 hv12)

/-- **Full Polynomial Lemma A**: for ALL `τ ∈ [0, 2/3]`, ALL `u, v ∈ Δ₃`, and ALL
`δ ∈ [-deltaStar_A τ, +deltaStar_A τ]`,
`Φ^{(τ)}(u, v) - Φ^{(τ)}(m₀, m₀) ≤ C₃^{(τ)} ⟨g_u, g_v⟩ - D₃^{(τ)} ‖g_u - g_v‖² - δ(‖g_u‖² - ‖g_v‖²)`. -/
theorem lemma_A_full {τ δ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / 3)
    (hδ : |δ| ≤ deltaStar_A τ)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    0 ≤ slackA_with τ δ u v := by
  have hpos : 0 ≤ slackA_with τ (deltaStar_A τ) u v := lemma_A_extremal hτ0 hτ hu hv
  have hneg : 0 ≤ slackA_with τ (-deltaStar_A τ) u v := by
    have hswap := lemma_A_extremal hτ0 hτ hv hu
    have heq : slackA_with τ (-deltaStar_A τ) u v = slackA τ v u := by
      unfold slackA slackA_with gInner gDiffSq
      rw [phiInd_symm]
      ring
    linarith
  have hd_le := (abs_le.mp hδ).2
  have hd_ge := (abs_le.mp hδ).1
  have hdel_nn : 0 ≤ deltaStar_A τ := by unfold deltaStar_A; nlinarith
  rcases eq_or_lt_of_le hdel_nn with hzero | hd_pos
  · have hδ0 : δ = 0 := by linarith
    have hds0 : deltaStar_A τ = 0 := hzero.symm
    rw [hδ0]; rw [hds0] at hpos; exact hpos
  · -- Convex combination: slackA_with τ δ = ((δ*+δ)/(2δ*)) slackA(+δ*) + ((δ*-δ)/(2δ*)) slackA(-δ*)!
    have hcomb :
        2 * deltaStar_A τ * slackA_with τ δ u v
        = (deltaStar_A τ + δ) * slackA_with τ (deltaStar_A τ) u v
          + (deltaStar_A τ - δ) * slackA_with τ (-deltaStar_A τ) u v := by
      unfold slackA_with; ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ deltaStar_A τ + δ) hpos,
               mul_nonneg (by linarith : 0 ≤ deltaStar_A τ - δ) hneg]

/-! ## 4. Unconditional Algebraic Proof of Zero-Gauge Polynomial Lemma B (`r ∈ [0, 1/3]`) -/

/-- Single-coordinate `s`-potential `φ_B(r, s)` for the mirror pair `(2/3 + r, 2/3 - r)`. -/
def phiB (r s : ℝ) : ℝ :=
  (1 / 4) * r ^ 2 + (1 / 3 - (3 / 8) * r ^ 2) * (s - 2 / 3) ^ 2
    - (1 / 4) * ((max (2 / 3 + r - s) 0) ^ 2 + (max (2 / 3 - r - s) 0) ^ 2
      + (max (s - (4 / 3 - r)) 0) ^ 2 + (max (s - (4 / 3 + r)) 0) ^ 2)

/-- Three-coordinate `s`-part `P_B(r, s) = φ_B(s₀) + φ_B(s₁) + φ_B(s₂)`. -/
def P_B (r : ℝ) (s : Fin 3 → ℝ) : ℝ :=
  phiB r (s 0) + phiB r (s 1) + phiB r (s 2)

/-- Single-coordinate `t`-part `q_B(r, t)`. -/
def qB (r t : ℝ) : ℝ :=
  hSep (2 / 3 + r) t + hSep (2 / 3 - r) t - (4 / 9 - (1 / 2) * r ^ 2) * t ^ 2

/-- Exact `(s, t)` separation of `slackB r u v`. -/
lemma slackB_eq_P_add_q {r : ℝ} {u v : Fin 3 → ℝ}
    (hu : u 0 + u 1 + u 2 = 1) (hv : v 0 + v 1 + v 2 = 1) :
    slackB r u v =
      P_B r (fun i => u i + v i) + qB r (u 0 - v 0) + qB r (u 1 - v 1) + qB r (u 2 - v 2) := by
  unfold slackB phiM0_B C3_B D3_B gInner gDiffSq phiInd
  rw [psiInd_eq_fSep_sub_hSep, psiInd_eq_fSep_sub_hSep, psiInd_eq_fSep_sub_hSep,
      psiInd_eq_fSep_sub_hSep, psiInd_eq_fSep_sub_hSep, psiInd_eq_fSep_sub_hSep]
  unfold P_B phiB qB fSep
  have hu0 : u 0 = 1 - u 1 - u 2 := by linarith
  have hv0 : v 0 = 1 - v 1 - v 2 := by linarith
  have hnorm : ∀ x : ℝ, x - 2 + (2 / 3 + r) = x - (4 / 3 - r) := fun _ => by ring
  have hnorm2 : ∀ x : ℝ, x - 2 + (2 / 3 - r) = x - (4 / 3 + r) := fun _ => by ring
  simp only [hnorm, hnorm2]
  rw [hu0, hv0]
  ring

/-- 3-line coordinatewise positivity `q_B(r, t) ≥ 0` for all `r ∈ [0, 1/3]` and `|t| ≤ 1`. -/
lemma qB_nonneg {r t : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) (ht : |t| ≤ 1) :
    0 ≤ qB r t := by
  unfold qB hSep
  set a : ℝ := |t|
  have ha0 : 0 ≤ a := abs_nonneg t
  have ha1 : a ≤ 1 := ht
  have ht2 : t ^ 2 = a ^ 2 := (sq_abs t).symm
  rw [ht2]
  by_cases h1 : a ≤ 2 / 3 - r
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith [sq_nonneg a, sq_nonneg r]
  · push Not at h1
    by_cases h2 : a ≤ 2 / 3 + r
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      set A : ℝ := 7 / 36 - (1 / 2) * r ^ 2
      have hA : 0 ≤ A := by simp only [A]; nlinarith
      have hval : (1 / 4) * (a ^ 2 - 0 ^ 2) + (1 / 4) * (a ^ 2 - (a - (2 / 3 - r)) ^ 2)
            - (4 / 9 - (1 / 2) * r ^ 2) * a ^ 2
          = -A * a ^ 2 + ((1 / 3) - r / 2) * a - (1 / 4) * (2 / 3 - r) ^ 2 := by
        simp only [A]; ring
      rw [hval]
      have he_lo : 0 ≤ -A * (2 / 3 - r) ^ 2 + ((1 / 3) - r / 2) * (2 / 3 - r) - (1 / 4) * (2 / 3 - r) ^ 2 := by
        have : -A * (2 / 3 - r) ^ 2 + ((1 / 3) - r / 2) * (2 / 3 - r) - (1 / 4) * (2 / 3 - r) ^ 2
            = (1 / 18 + (1 / 2) * r ^ 2) * (2 / 3 - r) ^ 2 := by simp only [A]; ring
        rw [this]; positivity
      have he_hi : 0 ≤ -A * 1 ^ 2 + ((1 / 3) - r / 2) * 1 - (1 / 4) * (2 / 3 - r) ^ 2 := by
        have : -A * 1 ^ 2 + ((1 / 3) - r / 2) * 1 - (1 / 4) * (2 / 3 - r) ^ 2
            = (1 / 6 - r / 2) ^ 2 := by simp only [A]; ring
        rw [this]; positivity
      have hconc :
          (1 - (2 / 3 - r)) * (-A * a ^ 2 + ((1 / 3) - r / 2) * a - (1 / 4) * (2 / 3 - r) ^ 2)
          = (1 - a) * (-A * (2 / 3 - r) ^ 2 + ((1 / 3) - r / 2) * (2 / 3 - r) - (1 / 4) * (2 / 3 - r) ^ 2)
            + (a - (2 / 3 - r)) * (-A * 1 ^ 2 + ((1 / 3) - r / 2) * 1 - (1 / 4) * (2 / 3 - r) ^ 2)
            + A * (1 - (2 / 3 - r)) * (a - (2 / 3 - r)) * (1 - a) := by ring
      have hden : 0 < 1 - (2 / 3 - r) := by linarith
      have h1' : 0 ≤ (1 - a) * (-A * (2 / 3 - r) ^ 2 + ((1 / 3) - r / 2) * (2 / 3 - r) - (1 / 4) * (2 / 3 - r) ^ 2) :=
        mul_nonneg (by linarith) he_lo
      have h2' : 0 ≤ (a - (2 / 3 - r)) * (-A * 1 ^ 2 + ((1 / 3) - r / 2) * 1 - (1 / 4) * (2 / 3 - r) ^ 2) :=
        mul_nonneg (by linarith) he_hi
      have h3 : 0 ≤ A * (1 - (2 / 3 - r)) * (a - (2 / 3 - r)) * (1 - a) := by
        have : 0 ≤ a - (2 / 3 - r) := by linarith
        have : 0 ≤ 1 - a := by linarith
        positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hden
    · push Not at h2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have hfac :
          (1 / 4) * (a ^ 2 - (a - (2 / 3 + r)) ^ 2) + (1 / 4) * (a ^ 2 - (a - (2 / 3 - r)) ^ 2)
            - (4 / 9 - (1 / 2) * r ^ 2) * a ^ 2
          = (1 - a) * ((4 / 9 - (1 / 2) * r ^ 2) * a - (2 / 9 + (1 / 2) * r ^ 2)) := by ring
      rw [hfac]
      have hbr : 0 ≤ (4 / 9 - (1 / 2) * r ^ 2) * a - (2 / 9 + (1 / 2) * r ^ 2) := by
        have hc : 0 ≤ 4 / 9 - (1 / 2) * r ^ 2 := by nlinarith
        have hstep : (4 / 9 - (1 / 2) * r ^ 2) * (2 / 3 + r) ≤ (4 / 9 - (1 / 2) * r ^ 2) * a :=
          mul_le_mul_of_nonneg_left (le_of_lt h2) hc
        have hpoly : 0 ≤ (4 / 9 - (1 / 2) * r ^ 2) * (2 / 3 + r) - (2 / 9 + (1 / 2) * r ^ 2) := by
          have : (4 / 9 - (1 / 2) * r ^ 2) * (2 / 3 + r) - (2 / 9 + (1 / 2) * r ^ 2)
              = 2 / 27 + (4 / 9) * r - (5 / 6) * r ^ 2 - (1 / 2) * r ^ 3 := by ring
          have hr2 : r ^ 2 ≤ r / 3 := by nlinarith
          have hr3 : r ^ 3 ≤ r / 9 := by nlinarith
          linarith
        linarith
      exact mul_nonneg (by linarith) hbr

/-- 1-variable edge inequality `P_B(2 - x, x, 0) ≥ 0` for `x ∈ [0, 1]`, `r ∈ [0, 1/3]`. -/
private lemma PB_edge_nonneg {r x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ phiB r (2 - x) + phiB r x + phiB r 0 := by
  have hclean :
      phiB r (2 - x) + phiB r x + phiB r 0
      = (2 / 3 - (3 / 4) * r ^ 2) * (1 - x) ^ 2
        - (1 / 2) * (max (2 / 3 + r - x) 0) ^ 2
        - (1 / 2) * (max (2 / 3 - r - x) 0) ^ 2 := by
    unfold phiB
    have h0a : max (2 / 3 + r - 0) 0 = 2 / 3 + r := by rw [sub_zero]; exact max_eq_left (by linarith)
    have h0b : max (2 / 3 - r - 0) 0 = 2 / 3 - r := by rw [sub_zero]; exact max_eq_left (by linarith)
    have h0c : max ((0 : ℝ) - (4 / 3 - r)) 0 = 0 := max_eq_right (by linarith)
    have h0d : max ((0 : ℝ) - (4 / 3 + r)) 0 = 0 := max_eq_right (by linarith)
    have hxc : max (x - (4 / 3 - r)) 0 = 0 := max_eq_right (by linarith)
    have hxd : max (x - (4 / 3 + r)) 0 = 0 := max_eq_right (by linarith)
    have h2a : max (2 / 3 + r - (2 - x)) 0 = 0 := max_eq_right (by linarith)
    have h2b : max (2 / 3 - r - (2 - x)) 0 = 0 := max_eq_right (by linarith)
    have h2c : (2 - x) - (4 / 3 - r) = 2 / 3 + r - x := by ring
    have h2d : (2 - x) - (4 / 3 + r) = 2 / 3 - r - x := by ring
    rw [h0a, h0b, h0c, h0d, hxc, hxd, h2a, h2b, h2c, h2d]
    ring
  rw [hclean]
  by_cases h1 : 2 / 3 + r ≤ x
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have : 0 ≤ 2 / 3 - (3 / 4) * r ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - x)]
  · push Not at h1
    by_cases h2 : 2 / 3 - r ≤ x
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      have hc : 1 / 2 ≤ 2 / 3 - (3 / 4) * r ^ 2 := by nlinarith
      have hle : 2 / 3 + r - x ≤ 1 - x := by linarith
      have hnn : 0 ≤ 2 / 3 + r - x := by linarith
      nlinarith [sq_nonneg (1 - x), sq_nonneg (2 / 3 + r - x)]
    · push Not at h2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      set A : ℝ := 1 / 3 + (3 / 4) * r ^ 2
      have hA : 0 < A := by simp only [A]; positivity
      have he0 : 0 ≤ (2 / 3 - (3 / 4) * r ^ 2) * (1 - 0) ^ 2
          - (1 / 2) * (2 / 3 + r - 0) ^ 2 - (1 / 2) * (2 / 3 - r - 0) ^ 2 := by nlinarith
      have he1 : 0 ≤ (2 / 3 - (3 / 4) * r ^ 2) * (1 - (2 / 3 - r)) ^ 2
          - (1 / 2) * (2 / 3 + r - (2 / 3 - r)) ^ 2 - (1 / 2) * (2 / 3 - r - (2 / 3 - r)) ^ 2 := by
        have hc : 1 / 2 ≤ 2 / 3 - (3 / 4) * r ^ 2 := by nlinarith
        have : 2 * r ≤ 1 / 3 + r := by linarith
        nlinarith [sq_nonneg (1 / 3 + r), sq_nonneg (2 * r)]
      set ta : ℝ := 2 / 3 - r
      have hta : 0 < ta := by simp only [ta]; linarith
      have hta_sub : 0 ≤ ta - x := by linarith
      have hconc :
          ta * ((2 / 3 - (3 / 4) * r ^ 2) * (1 - x) ^ 2
              - (1 / 2) * (2 / 3 + r - x) ^ 2 - (1 / 2) * (ta - x) ^ 2)
          = (ta - x) * ((2 / 3 - (3 / 4) * r ^ 2) * (1 - 0) ^ 2
              - (1 / 2) * (2 / 3 + r - 0) ^ 2 - (1 / 2) * (ta - 0) ^ 2)
            + x * ((2 / 3 - (3 / 4) * r ^ 2) * (1 - ta) ^ 2
              - (1 / 2) * (2 / 3 + r - ta) ^ 2 - (1 / 2) * (ta - ta) ^ 2)
            + A * ta * x * (ta - x) := by simp only [A, ta]; ring
      have h1' : 0 ≤ (ta - x) * ((2 / 3 - (3 / 4) * r ^ 2) * (1 - 0) ^ 2
          - (1 / 2) * (2 / 3 + r - 0) ^ 2 - (1 / 2) * (ta - 0) ^ 2) := mul_nonneg hta_sub he0
      have h2' : 0 ≤ x * ((2 / 3 - (3 / 4) * r ^ 2) * (1 - ta) ^ 2
          - (1 / 2) * (2 / 3 + r - ta) ^ 2 - (1 / 2) * (ta - ta) ^ 2) := mul_nonneg hx0 he1
      have h3 : 0 ≤ A * ta * x * (ta - x) := by positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hta

/-- 1-variable symmetric inequality `2 φ_B(1 - x/2) + φ_B(x) ≥ 0` for `x ∈ [0, 2/3]`, `r ∈ [0, 1/3]`. -/
private lemma PB_sym_nonneg {r x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) (hx0 : 0 ≤ x) (hx : x ≤ 2 / 3) :
    0 ≤ 2 * phiB r (1 - x / 2) + phiB r x := by
  set u : ℝ := 2 / 3 - x
  have hu0 : 0 ≤ u := by simp only [u]; linarith
  have hu : u ≤ 2 / 3 := by simp only [u]; linarith
  have hclean :
      2 * phiB r (1 - x / 2) + phiB r x
      = (3 / 4) * r ^ 2 + (1 / 2 - (9 / 16) * r ^ 2) * u ^ 2
        - (1 / 4) * (r + u) ^ 2
        - (1 / 4) * (max (u - r) 0) ^ 2
        - (1 / 8) * (max (2 * r - u) 0) ^ 2 := by
    unfold phiB
    have hx_a : max (2 / 3 + r - x) 0 = r + u := by
      rw [show 2 / 3 + r - x = r + u by simp only [u]; ring]
      exact max_eq_left (by linarith)
    have hx_b : 2 / 3 - r - x = u - r := by simp only [u]; ring
    have hx_c : max (x - (4 / 3 - r)) 0 = 0 := max_eq_right (by linarith)
    have hx_d : max (x - (4 / 3 + r)) 0 = 0 := max_eq_right (by linarith)
    have hy_a : 2 / 3 + r - (1 - x / 2) = (2 * r - u) / 2 := by simp only [u]; ring
    have hy_b : max (2 / 3 - r - (1 - x / 2)) 0 = 0 := max_eq_right (by linarith)
    have hy_c : max ((1 - x / 2) - (4 / 3 - r)) 0 = 0 := max_eq_right (by linarith)
    have hy_d : max ((1 - x / 2) - (4 / 3 + r)) 0 = 0 := max_eq_right (by linarith)
    have hhalf : (max ((2 * r - u) / 2) 0) ^ 2 = (1 / 4) * (max (2 * r - u) 0) ^ 2 := by
      by_cases h : 0 ≤ 2 * r - u
      · rw [max_eq_left (by linarith), max_eq_left h]; ring
      · rw [max_eq_right (by linarith), max_eq_right (le_of_not_ge h)]; ring
    rw [hx_a, hx_b, hx_c, hx_d, hy_a, hy_b, hy_c, hy_d, hhalf]
    have hx_u : x = 2 / 3 - u := by simp only [u]; ring
    rw [hx_u]; ring
  rw [hclean]
  by_cases h1 : 2 * r ≤ u
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    have hid : (3 / 4) * r ^ 2 + (1 / 2 - (9 / 16) * r ^ 2) * u ^ 2
        - (1 / 4) * (r + u) ^ 2 - (1 / 4) * (u - r) ^ 2 - (1 / 8) * 0 ^ 2
        = (r ^ 2 / 16) * (4 - 9 * u ^ 2) := by ring
    rw [hid]
    have : 0 ≤ 4 - 9 * u ^ 2 := by nlinarith
    positivity
  · push Not at h1
    by_cases h2 : u ≤ r
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      have hid : (3 / 4) * r ^ 2 + (1 / 2 - (9 / 16) * r ^ 2) * u ^ 2
          - (1 / 4) * (r + u) ^ 2 - (1 / 4) * 0 ^ 2 - (1 / 8) * (2 * r - u) ^ 2
          = (u ^ 2 / 16) * (2 - 9 * r ^ 2) := by ring
      rw [hid]
      have : 0 ≤ 2 - 9 * r ^ 2 := by nlinarith
      positivity
    · push Not at h2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have hr_pos : 0 < r := by linarith
      set A : ℝ := 1 / 8 + (9 / 16) * r ^ 2
      have hA : 0 < A := by simp only [A]; positivity
      have hid : (3 / 4) * r ^ 2 + (1 / 2 - (9 / 16) * r ^ 2) * u ^ 2
            - (1 / 4) * (r + u) ^ 2 - (1 / 4) * (u - r) ^ 2 - (1 / 8) * (2 * r - u) ^ 2
          = (r ^ 2 / 16) * (4 - 9 * u ^ 2) - (1 / 8) * (2 * r - u) ^ 2 := by ring
      rw [hid]
      have he_r : 0 ≤ (r ^ 2 / 16) * (4 - 9 * r ^ 2) - (1 / 8) * (2 * r - r) ^ 2 := by
        have : (r ^ 2 / 16) * (4 - 9 * r ^ 2) - (1 / 8) * (2 * r - r) ^ 2
            = (r ^ 2 / 16) * (2 - 9 * r ^ 2) := by ring
        rw [this]
        have : 0 ≤ 2 - 9 * r ^ 2 := by nlinarith
        positivity
      have he_2r : 0 ≤ (r ^ 2 / 16) * (4 - 9 * (2 * r) ^ 2) - (1 / 8) * (2 * r - 2 * r) ^ 2 := by
        have : (r ^ 2 / 16) * (4 - 9 * (2 * r) ^ 2) - (1 / 8) * (2 * r - 2 * r) ^ 2
            = (r ^ 2 / 4) * (1 - 9 * r ^ 2) := by ring
        rw [this]
        have : 0 ≤ 1 - 9 * r ^ 2 := by nlinarith
        positivity
      have hconc :
          r * ((r ^ 2 / 16) * (4 - 9 * u ^ 2) - (1 / 8) * (2 * r - u) ^ 2)
          = (2 * r - u) * ((r ^ 2 / 16) * (4 - 9 * r ^ 2) - (1 / 8) * (2 * r - r) ^ 2)
            + (u - r) * ((r ^ 2 / 16) * (4 - 9 * (2 * r) ^ 2) - (1 / 8) * (2 * r - 2 * r) ^ 2)
            + A * r * (u - r) * (2 * r - u) := by simp only [A]; ring
      have h1' : 0 ≤ (2 * r - u) * ((r ^ 2 / 16) * (4 - 9 * r ^ 2) - (1 / 8) * (2 * r - r) ^ 2) :=
        mul_nonneg (by linarith) he_r
      have h2' : 0 ≤ (u - r) * ((r ^ 2 / 16) * (4 - 9 * (2 * r) ^ 2) - (1 / 8) * (2 * r - 2 * r) ^ 2) :=
        mul_nonneg (by linarith) he_2r
      have h3 : 0 ≤ A * r * (u - r) * (2 * r - u) := by
        have : 0 ≤ u - r := by linarith
        have : 0 ≤ 2 * r - u := by linarith
        positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hr_pos

/-- Midpoint convexity of `φ_B(r, ·)` on the convex interval `[2/3 - r, 4/3 + r]`. -/
private lemma phiB_midpoint_convex {r a b : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3)
    (ha_lo : 2 / 3 - r ≤ a) (ha_hi : a ≤ 4 / 3 + r)
    (hb_lo : 2 / 3 - r ≤ b) (hb_hi : b ≤ 4 / 3 + r) :
    2 * phiB r ((a + b) / 2) ≤ phiB r a + phiB r b := by
  -- Helper: on [2/3 - r, 4/3 + r], the two outer max terms vanish!
  have hphi_eq : ∀ x, 2 / 3 - r ≤ x → x ≤ 4 / 3 + r →
      phiB r x = (1 / 4) * r ^ 2 + (1 / 12 - (3 / 8) * r ^ 2) * (x - 2 / 3) ^ 2
        + (1 / 4) * ((x - 2 / 3) ^ 2 - (max (2 / 3 + r - x) 0) ^ 2
          - (max (x - (4 / 3 - r)) 0) ^ 2) := by
    intro x hx1 hx2
    unfold phiB
    rw [max_eq_right (by linarith : 2 / 3 - r - x ≤ 0),
        max_eq_right (by linarith : x - (4 / 3 + r) ≤ 0)]
    ring
  set m : ℝ := (a + b) / 2
  have hm_lo : 2 / 3 - r ≤ m := by simp only [m]; linarith
  have hm_hi : m ≤ 4 / 3 + r := by simp only [m]; linarith
  rw [hphi_eq m hm_lo hm_hi, hphi_eq a ha_lo ha_hi, hphi_eq b hb_lo hb_hi]
  have hq : 2 * ((1 / 12 - (3 / 8) * r ^ 2) * (m - 2 / 3) ^ 2)
      ≤ (1 / 12 - (3 / 8) * r ^ 2) * (a - 2 / 3) ^ 2
        + (1 / 12 - (3 / 8) * r ^ 2) * (b - 2 / 3) ^ 2 := by
    have hdiff : (a - 2 / 3) ^ 2 + (b - 2 / 3) ^ 2 - 2 * (m - 2 / 3) ^ 2 = (1 / 2) * (a - b) ^ 2 := by
      simp only [m]; ring
    have hc : 0 ≤ 1 / 12 - (3 / 8) * r ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a - b)]
  let g : ℝ → ℝ := fun x =>
    (x - 2 / 3) ^ 2 - (max (2 / 3 + r - x) 0) ^ 2 - (max (x - (4 / 3 - r)) 0) ^ 2
  have htan : ∃ s : ℝ, ∀ x : ℝ, g m + s * (x - m) ≤ g x := by
    have htb_tc : 2 / 3 + r ≤ 4 / 3 - r := by linarith
    by_cases hm1 : m ≤ 2 / 3 + r
    · refine ⟨2 * r, fun x => ?_⟩
      simp only [g]
      rw [max_eq_left (by linarith : 0 ≤ 2 / 3 + r - m),
          max_eq_right (by linarith : m - (4 / 3 - r) ≤ 0)]
      by_cases hx1 : x ≤ 2 / 3 + r
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      · push Not at hx1
        by_cases hx2 : x ≤ 4 / 3 - r
        · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
          nlinarith [sq_nonneg (x - (2 / 3 + r))]
        · push Not at hx2
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]
          nlinarith [sq_nonneg (2 / 3 - 2 * r)]
    · push Not at hm1
      by_cases hm2 : m ≤ 4 / 3 - r
      · refine ⟨2 * (m - 2 / 3), fun x => ?_⟩
        simp only [g]
        rw [max_eq_right (by linarith : 2 / 3 + r - m ≤ 0),
            max_eq_right (by linarith : m - (4 / 3 - r) ≤ 0)]
        by_cases hx1 : x ≤ 2 / 3 + r
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          have : (x - 2 / 3) ^ 2 - (2 / 3 + r - x) ^ 2 - ((m - 2 / 3) ^ 2 + 2 * (m - 2 / 3) * (x - m))
              = (m - (2 / 3 + r)) * ((m - (2 / 3 + r)) + 2 * ((2 / 3 + r) - x)) := by ring
          nlinarith [mul_nonneg (by linarith : 0 ≤ m - (2 / 3 + r)) (by linarith : 0 ≤ (m - (2 / 3 + r)) + 2 * ((2 / 3 + r) - x))]
        · push Not at hx1
          by_cases hx2 : x ≤ 4 / 3 - r
          · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
            nlinarith [sq_nonneg (x - m)]
          · push Not at hx2
            rw [max_eq_right (by linarith), max_eq_left (by linarith)]
            have : (x - 2 / 3) ^ 2 - (x - (4 / 3 - r)) ^ 2 - ((m - 2 / 3) ^ 2 + 2 * (m - 2 / 3) * (x - m))
                = ((4 / 3 - r) - m) * (((4 / 3 - r) - m) + 2 * (x - (4 / 3 - r))) := by ring
            nlinarith [mul_nonneg (by linarith : 0 ≤ (4 / 3 - r) - m) (by linarith : 0 ≤ ((4 / 3 - r) - m) + 2 * (x - (4 / 3 - r)))]
      · push Not at hm2
        refine ⟨2 * (2 / 3 - r), fun x => ?_⟩
        simp only [g]
        rw [max_eq_right (by linarith : 2 / 3 + r - m ≤ 0),
            max_eq_left (by linarith : 0 ≤ m - (4 / 3 - r))]
        by_cases hx1 : x ≤ 2 / 3 + r
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          nlinarith [sq_nonneg (2 / 3 - 2 * r)]
        · push Not at hx1
          by_cases hx2 : x ≤ 4 / 3 - r
          · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
            nlinarith [sq_nonneg ((4 / 3 - r) - x)]
          · push Not at hx2
            rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  obtain ⟨s, hs⟩ := htan
  have hga := hs a
  have hgb := hs b
  have hmid : (g m + s * (a - m)) + (g m + s * (b - m)) = 2 * g m := by simp only [m]; ring
  have hg_conv : 2 * g m ≤ g a + g b := by linarith
  dsimp only [g] at hg_conv
  linarith

/-- Strict concavity of `φ_B(r, ·)` on `(0, 2/3 - r) ∪ (4/3 + r, 2)`. -/
private lemma phiB_concave_on_outer {r x : ℝ} (hr0 : 0 ≤ r) (_hr : r ≤ 1 / 3)
    (hx : (0 < x ∧ x < 2 / 3 - r) ∨ (4 / 3 + r < x ∧ x < 2)) :
    ∃ ε₀ > 0, ∀ ε, |ε| ≤ ε₀ →
      phiB r (x + ε) + phiB r (x - ε) - 2 * phiB r x = -(1 / 3 + (3 / 4) * r ^ 2) * ε ^ 2 := by
  rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨min x (2 / 3 - r - x) / 2, by positivity, fun ε hε => ?_⟩
    have hε1 : |ε| ≤ (2 / 3 - r - x) / 2 := le_trans hε (by linarith [min_le_right x (2 / 3 - r - x)])
    have he := abs_le.mp hε1
    have heval : ∀ y, y ≤ 2 / 3 - r →
        phiB r y = (1 / 4) * r ^ 2 + (1 / 3 - (3 / 8) * r ^ 2) * (y - 2 / 3) ^ 2
          - (1 / 4) * ((2 / 3 + r - y) ^ 2 + (2 / 3 - r - y) ^ 2) := by
      intro y hy; unfold phiB
      rw [max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [heval (x + ε) (by linarith), heval (x - ε) (by linarith), heval x (by linarith)]
    ring
  · refine ⟨min (x - (4 / 3 + r)) (2 - x) / 2, by positivity, fun ε hε => ?_⟩
    have hε1 : |ε| ≤ (x - (4 / 3 + r)) / 2 := le_trans hε (by linarith [min_le_left (x - (4 / 3 + r)) (2 - x)])
    have he := abs_le.mp hε1
    have heval : ∀ y, 4 / 3 + r ≤ y →
        phiB r y = (1 / 4) * r ^ 2 + (1 / 3 - (3 / 8) * r ^ 2) * (y - 2 / 3) ^ 2
          - (1 / 4) * ((y - (4 / 3 - r)) ^ 2 + (y - (4 / 3 + r)) ^ 2) := by
      intro y hy; unfold phiB
      rw [max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [heval (x + ε) (by linarith), heval (x - ε) (by linarith), heval x (by linarith)]
    ring

/-- Global nonnegativity `P_B(r, s) ≥ 0` for all `s ∈ 2 Δ₃` and `r ∈ [0, 1/3]`. -/
theorem P_B_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3)
    {s : Fin 3 → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : s 0 + s 1 + s 2 = 2) :
    0 ≤ P_B r s := by
  let S2 : Set (Fin 3 → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ w 0 + w 1 + w 2 = 2 }
  have hS2_compact : IsCompact S2 := by
    have hcube : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : S2 ⊆ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 2) := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have h0 := hw.1 0; have h1 := hw.1 1; have h2 := hw.1 2; have hs := hw.2
      match i with
      | 0 => linarith
      | 1 => linarith
      | 2 => linarith
    have hclosed : IsClosed S2 := by
      have h1 : IsClosed { w : Fin 3 → ℝ | ∀ i : Fin 3, 0 ≤ w i } := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin 3 =>
          isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { w : Fin 3 → ℝ | w 0 + w 1 + w 2 = 2 } :=
        isClosed_eq (((continuous_apply (0 : Fin 3)).add (continuous_apply 1)).add (continuous_apply 2))
          continuous_const
      exact h1.inter h2
    exact hcube.of_isClosed_subset hclosed hsub
  have hcont : Continuous (P_B r) := by
    have hphi : Continuous (phiB r) := by unfold phiB; fun_prop
    unfold P_B
    exact ((hphi.comp (continuous_apply 0)).add (hphi.comp (continuous_apply 1))).add
      (hphi.comp (continuous_apply 2))
  obtain ⟨w, ⟨hw_nn, hw_sum⟩, hmin⟩ := hS2_compact.exists_isMinOn ⟨s, hs_nn, hs_sum⟩ hcont.continuousOn
  suffices h0 : 0 ≤ P_B r w from le_trans h0 (hmin ⟨hs_nn, hs_sum⟩)
  -- Sort w into w0 ≥ w1 ≥ w2 by S_3 symmetry!
  have hPB_perm : ∀ σ : Equiv.Perm (Fin 3), P_B r (w ∘ σ) = P_B r w := by
    intro σ; unfold P_B
    have h1 : phiB r (w (σ 0)) + phiB r (w (σ 1)) + phiB r (w (σ 2)) = ∑ i : Fin 3, phiB r (w (σ i)) := by
      simp [Fin.sum_univ_three]
    have h2 : phiB r (w 0) + phiB r (w 1) + phiB r (w 2) = ∑ i : Fin 3, phiB r (w i) := by
      simp [Fin.sum_univ_three]
    simp only [Function.comp_apply]
    rw [h1, Equiv.sum_comp σ (fun i => phiB r (w i)), ← h2]
  have hsort : ∃ σ : Equiv.Perm (Fin 3), w (σ 2) ≤ w (σ 1) ∧ w (σ 1) ≤ w (σ 0) := by
    by_cases h01 : w 1 ≤ w 0 <;> by_cases h12 : w 2 ≤ w 1 <;> by_cases h02 : w 2 ≤ w 0
    · exact ⟨Equiv.refl _, h12, h01⟩
    · exact (by linarith : False).elim
    · refine ⟨Equiv.swap 1 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith
    · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith
    · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith
    · exact (by linarith : False).elim
    · refine ⟨Equiv.swap 0 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> linarith
  obtain ⟨σ, h21_w, h10_w⟩ := hsort
  let z : Fin 3 → ℝ := w ∘ σ
  have h21 : z 2 ≤ z 1 := h21_w
  have h10 : z 1 ≤ z 0 := h10_w
  have hz_nn : ∀ i, 0 ≤ z i := fun i => hw_nn (σ i)
  have hz_sum : z 0 + z 1 + z 2 = 2 := by
    have h1 : z 0 + z 1 + z 2 = ∑ i : Fin 3, w (σ i) := by simp [z, Fin.sum_univ_three]
    have h2 : w 0 + w 1 + w 2 = ∑ i : Fin 3, w i := by simp [Fin.sum_univ_three]
    rw [h1, Equiv.sum_comp σ w, ← h2]; exact hw_sum
  have hz_min : ∀ z', (∀ i, 0 ≤ z' i) → z' 0 + z' 1 + z' 2 = 2 → P_B r z ≤ P_B r z' := by
    intro z' h1 h2; rw [show P_B r z = P_B r w from hPB_perm σ]; exact hmin ⟨h1, h2⟩
  rw [← hPB_perm σ]; change 0 ≤ P_B r z
  -- Helper: two distinct indices cannot BOTH be in the open concave outer region!
  have hno_two_outer : ∀ i j : Fin 3, i ≠ j →
      ((0 < z i ∧ z i < 2 / 3 - r) ∨ (4 / 3 + r < z i ∧ z i < 2)) →
      ((0 < z j ∧ z j < 2 / 3 - r) ∨ (4 / 3 + r < z j ∧ z j < 2)) → False := by
    intro i j hij hi hj
    obtain ⟨εi, hεi, hci⟩ := phiB_concave_on_outer hr0 hr hi
    obtain ⟨εj, hεj, hcj⟩ := phiB_concave_on_outer hr0 hr hj
    have hzi_pos : 0 < z i := by rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hzj_pos : 0 < z j := by rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    set ε : ℝ := min (min (z i) (z j)) (min εi εj) / 2
    have hε_pos : 0 < ε := by positivity
    have hε_zi : ε ≤ z i := by
      have : ε ≤ min (z i) (z j) / 2 := by simp only [ε]; linarith [min_le_left (min (z i) (z j)) (min εi εj)]
      linarith [min_le_left (z i) (z j)]
    have hε_zj : ε ≤ z j := by
      have : ε ≤ min (z i) (z j) / 2 := by simp only [ε]; linarith [min_le_left (min (z i) (z j)) (min εi εj)]
      linarith [min_le_right (z i) (z j)]
    have hε_ei : |ε| ≤ εi := by
      rw [abs_of_pos hε_pos]
      have : ε ≤ min εi εj / 2 := by simp only [ε]; linarith [min_le_right (min (z i) (z j)) (min εi εj)]
      linarith [min_le_left εi εj]
    have hε_ej : |ε| ≤ εj := by
      rw [abs_of_pos hε_pos]
      have : ε ≤ min εi εj / 2 := by simp only [ε]; linarith [min_le_right (min (z i) (z j)) (min εi εj)]
      linarith [min_le_right εi εj]
    let zP : Fin 3 → ℝ := fun k => if k = i then z k + ε else if k = j then z k - ε else z k
    let zM : Fin 3 → ℝ := fun k => if k = i then z k - ε else if k = j then z k + ε else z k
    have hzP_nn : ∀ k, 0 ≤ zP k := fun k => by
      dsimp only [zP]; split_ifs with hki hkj
      · subst hki; linarith
      · subst hkj; linarith
      · exact hz_nn k
    have hzM_nn : ∀ k, 0 ≤ zM k := fun k => by
      dsimp only [zM]; split_ifs with hki hkj
      · subst hki; linarith
      · subst hkj; linarith
      · exact hz_nn k
    have hsum_step : ∀ sgn : ℝ,
        (∑ k : Fin 3, (if k = i then z k + sgn * ε else if k = j then z k - sgn * ε else z k))
        = ∑ k : Fin 3, z k := by
      intro sgn
      have h1 : ∀ k : Fin 3, (if k = i then z k + sgn * ε else if k = j then z k - sgn * ε else z k)
          = z k + (if k = i then sgn * ε else 0) - (if k = j then sgn * ε else 0) := by
        intro k; split_ifs with hki hkj
        · subst hki; exact (hij hkj).elim
        · ring
        · ring
        · ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hzP_sum : zP 0 + zP 1 + zP 2 = 2 := by
      have h1 : zP 0 + zP 1 + zP 2 = ∑ k : Fin 3, (if k = i then z k + 1 * ε else if k = j then z k - 1 * ε else z k) := by
        simp [zP, Fin.sum_univ_three]
      rw [h1, hsum_step 1]; simp [Fin.sum_univ_three, hz_sum]
    have hzM_sum : zM 0 + zM 1 + zM 2 = 2 := by
      have h1 : zM 0 + zM 1 + zM 2 = ∑ k : Fin 3, (if k = i then z k + (-1) * ε else if k = j then z k - (-1) * ε else z k) := by
        simp [zM, Fin.sum_univ_three, sub_eq_add_neg]
      rw [h1, hsum_step (-1)]; simp [Fin.sum_univ_three, hz_sum]
    have hleP := hz_min zP hzP_nn hzP_sum
    have hleM := hz_min zM hzM_nn hzM_sum
    have hdiff : P_B r zP + P_B r zM - 2 * P_B r z = -2 * (1 / 3 + (3 / 4) * r ^ 2) * ε ^ 2 := by
      have hsum_phi : P_B r zP + P_B r zM - 2 * P_B r z
          = ∑ k : Fin 3, (phiB r (zP k) + phiB r (zM k) - 2 * phiB r (z k)) := by
        unfold P_B; simp [Fin.sum_univ_three]; ring
      rw [hsum_phi]
      have hterm : ∀ k : Fin 3, phiB r (zP k) + phiB r (zM k) - 2 * phiB r (z k)
          = (if k = i then -(1 / 3 + (3 / 4) * r ^ 2) * ε ^ 2 else 0)
            + (if k = j then -(1 / 3 + (3 / 4) * r ^ 2) * ε ^ 2 else 0) := by
        intro k; dsimp only [zP, zM]
        by_cases hki : k = i
        · subst hki; simp [hij, hci ε hε_ei]
        · by_cases hkj : k = j
          · subst hkj; simp [hki, add_comm (phiB r (z k - ε)), hcj ε hε_ej]
          · simp [hki, hkj]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hneg : -2 * (1 / 3 + (3 / 4) * r ^ 2) * ε ^ 2 < 0 := by nlinarith [sq_pos_of_pos hε_pos]
    linarith
  -- Now either z 2 = 0 (Edge!) or z 2 > 0 (forces z 0, z 1 ∈ [2/3 - r, 4/3 + r] => Jensen => Sym!)
  rcases eq_or_lt_of_le (hz_nn 2) with hz2_eq | hz2_pos
  · have hz20 : z 2 = 0 := hz2_eq.symm
    have hz0_eq : z 0 = 2 - z 1 := by linarith [hz_sum]
    unfold P_B
    rw [hz0_eq, hz20]
    exact PB_edge_nonneg hr0 hr (hz_nn 1) (by linarith [h10, hz_sum])
  · have hz1_ge : 2 / 3 - r ≤ z 1 := by
      by_contra hlt; push Not at hlt
      have hz2_lt : z 2 < 2 / 3 - r := lt_of_le_of_lt h21 hlt
      exact hno_two_outer 1 2 (by decide) (Or.inl ⟨by linarith, hlt⟩) (Or.inl ⟨hz2_pos, hz2_lt⟩)
    have hz0_le : z 0 ≤ 4 / 3 + r := by
      by_contra hgt; push Not at hgt
      have hz0_lt2 : z 0 < 2 := by linarith [hz_nn 1, hz_sum]
      have hz2_lt : z 2 < 2 / 3 - r := by linarith [h21, hz_sum]
      exact hno_two_outer 0 2 (by decide) (Or.inr ⟨hgt, hz0_lt2⟩) (Or.inl ⟨hz2_pos, hz2_lt⟩)
    have hconv := phiB_midpoint_convex hr0 hr (le_trans hz1_ge h10) hz0_le hz1_ge (le_trans h10 hz0_le)
    have hmid : (z 0 + z 1) / 2 = 1 - z 2 / 2 := by linarith [hz_sum]
    rw [hmid] at hconv
    have hsym := PB_sym_nonneg hr0 hr (le_of_lt hz2_pos) (by linarith [h21, h10, hz_sum])
    unfold P_B; linarith

/-- **Zero-Gauge Polynomial Lemma B**: for ALL `r ∈ [0, 1/3]` and ALL `u, v ∈ Δ₃`,
`Φ^{(2/3+r)}(u, v) + Φ^{(2/3-r)}(u, v) - (Φ^{(2/3+r)} + Φ^{(2/3-r)})(m₀, m₀) ≤ C₃^B ⟨g_u, g_v⟩ - D₃^B ‖g_u - g_v‖²`. -/
theorem lemma_B_mirror_zero_gauge {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    0 ≤ slackB r u v := by
  rw [slackB_eq_P_add_q hu.2 hv.2]
  have hP := P_B_nonneg hr0 hr (s := fun i => u i + v i)
    (fun i => add_nonneg (hu.1 i) (hv.1 i)) (by linarith [hu.2, hv.2])
  have habs : ∀ i : Fin 3, |u i - v i| ≤ 1 := fun i =>
    abs_le.mpr ⟨by linarith [hu.1 i, isSimplex3_le_one hv i],
                by linarith [hv.1 i, isSimplex3_le_one hu i]⟩
  have hq0 := qB_nonneg hr0 hr (habs 0)
  have hq1 := qB_nonneg hr0 hr (habs 1)
  have hq2 := qB_nonneg hr0 hr (habs 2)
  linarith

/-! ## 5. Mirror Layer-Cake Positivity and Exact Integral Lifting -/

/-- Layer-cake density `g_z(s) = π z sin(π s) exp(z cos(π s))` of the Von Mises kernel `e^{z cos δ}`. -/
def layerCakeDensity (z s : ℝ) : ℝ :=
  Real.pi * z * Real.sin (Real.pi * s) * Real.exp (z * Real.cos (Real.pi * s))

/-- **Mirror Layer-Cake Positivity**: for ALL `z ≥ 0` and ALL `s ∈ [2/3, 1]`,
`g_z(4/3 - s) ≥ g_z(s) ≥ 0`. This makes the 3-interval mirror decomposition of `e^{z cos δ}`
have strictly nonnegative weights everywhere on `[0, 1]`. -/
theorem mirror_layer_cake_weight_nonneg {z s : ℝ} (hz : 0 ≤ z) (hs1 : 2 / 3 ≤ s) (hs2 : s ≤ 1) :
    0 ≤ layerCakeDensity z s ∧ layerCakeDensity z s ≤ layerCakeDensity z (4 / 3 - s) := by
  unfold layerCakeDensity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_s_nn : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have hcos_le : Real.cos (Real.pi * s) ≤ Real.cos (Real.pi * (4 / 3 - s)) := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
    · nlinarith
  have hsin_le : Real.sin (Real.pi * s) ≤ Real.sin (Real.pi * (4 / 3 - s)) := by
    -- On [2/3, 1], π*s ∈ [2π/3, π] and π - π*(4/3 - s) = π*(s - 1/3) ∈ [π/3, 2π/3];
    -- compare via sin(π*s) = sin(π*(1 - s)) where π*(1-s) ∈ [0, π/3] ≤ π*(4/3 - s) ∈ [π/3, 2π/3]!
    have h1 : Real.sin (Real.pi * s) = Real.sin (Real.pi * (1 - s)) := by
      rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub]
    rw [h1]
    by_cases hmid : 4 / 3 - s ≤ 1 / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
    · push Not at hmid
      have h2 : Real.sin (Real.pi * (4 / 3 - s)) = Real.sin (Real.pi * (s - 1 / 3)) := by
        rw [show Real.pi * (s - 1 / 3) = Real.pi - Real.pi * (4 / 3 - s) by ring, Real.sin_pi_sub]
      rw [h2]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  refine ⟨by positivity, ?_⟩
  have hsin_m_nn : 0 ≤ Real.sin (Real.pi * (4 / 3 - s)) := le_trans hsin_s_nn hsin_le
  have hexp_le : Real.exp (z * Real.cos (Real.pi * s)) ≤ Real.exp (z * Real.cos (Real.pi * (4 / 3 - s))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos_le hz)
  have h1 : Real.pi * z * Real.sin (Real.pi * s) ≤ Real.pi * z * Real.sin (Real.pi * (4 / 3 - s)) :=
    mul_le_mul_of_nonneg_left hsin_le (by positivity)
  exact mul_le_mul h1 hexp_le (by positivity) (by positivity)

/-- **Exact Mirror Layer-Cake Integral Lifting (`Simplex–Von Mises Majorant`)**:
Integrating `lemma_A_full` against the nonnegative weights `w₁(s) = g_z(s)` on `[0, 1/3]` and
`w₂(s) = g_z(s) - g_z(4/3 - s)` on `[1/3, 2/3]`, plus `lemma_B_mirror_zero_gauge` against
`w₃(r) = g_z(2/3 + r)` on `[0, 1/3]`, yields a pointwise majorant on `Δ₃ × Δ₃` with admissible
antisymmetric gauge amplitude `δ_alg(z) = ∫₀^{1/3} g_z(s) δ_*^A(s) ds + ∫_{1/3}^{2/3} (g_z(s)-g_z(4/3-s)) δ_*^A(s) ds`
and arbitrary gauge scaling `φ ∈ [-1, 1]`. -/
theorem mirror_layer_cake_integral_nonneg {z φ : ℝ} (hz : 0 ≤ z) (hφ : |φ| ≤ 1)
    {u v : Fin 3 → ℝ} (hu : IsSimplex3 u) (hv : IsSimplex3 v) :
    0 ≤ (∫ s in (0 : ℝ)..(1 / 3 : ℝ),
            layerCakeDensity z s * slackA_with s (φ * deltaStar_A s) u v)
      + (∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ),
            (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s))
              * slackA_with s (φ * deltaStar_A s) u v)
      + (∫ r in (0 : ℝ)..(1 / 3 : ℝ),
            layerCakeDensity z (2 / 3 + r) * slackB r u v) := by
  have hI1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 3 : ℝ),
      layerCakeDensity z s * slackA_with s (φ * deltaStar_A s) u v := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    have hw : 0 ≤ layerCakeDensity z s := by
      unfold layerCakeDensity
      have hpi : 0 < Real.pi := Real.pi_pos
      have : 0 ≤ Real.sin (Real.pi * s) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1]) (by nlinarith [hs.2])
      positivity
    have hd_nn : 0 ≤ deltaStar_A s := by unfold deltaStar_A; nlinarith [hs.1, hs.2]
    have hδ : |φ * deltaStar_A s| ≤ deltaStar_A s := by
      rw [abs_mul, abs_of_nonneg hd_nn]
      nlinarith
    exact mul_nonneg hw (lemma_A_full hs.1 (by linarith [hs.2]) hδ hu hv)
  have hI2 : 0 ≤ ∫ s in (1 / 3 : ℝ)..(2 / 3 : ℝ),
      (layerCakeDensity z s - layerCakeDensity z (4 / 3 - s))
        * slackA_with s (φ * deltaStar_A s) u v := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    have hmir := mirror_layer_cake_weight_nonneg hz (s := 4 / 3 - s) (by linarith [hs.2]) (by linarith [hs.1])
    have hw : 0 ≤ layerCakeDensity z s - layerCakeDensity z (4 / 3 - s) := by
      have : 4 / 3 - (4 / 3 - s) = s := by ring
      rw [this] at hmir
      linarith [hmir.2]
    have hd_nn : 0 ≤ deltaStar_A s := by unfold deltaStar_A; nlinarith [hs.1, hs.2]
    have hδ : |φ * deltaStar_A s| ≤ deltaStar_A s := by
      rw [abs_mul, abs_of_nonneg hd_nn]
      nlinarith
    exact mul_nonneg hw (lemma_A_full (by linarith [hs.1]) hs.2 hδ hu hv)
  have hI3 : 0 ≤ ∫ r in (0 : ℝ)..(1 / 3 : ℝ),
      layerCakeDensity z (2 / 3 + r) * slackB r u v := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro r hr
    have hw := (mirror_layer_cake_weight_nonneg hz (s := 2 / 3 + r) (by linarith [hr.1]) (by linarith [hr.2])).1
    exact mul_nonneg hw (lemma_B_mirror_zero_gauge hr.1 hr.2 hu hv)
  linarith

end PluralityStablest
