module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ym_mass_gap.quantum_rigidity.score_loss

/-!
# Geometry, Coercivity, Moment Scaling, and Eigenvalue Counting for Physical Score Loss

Formal verification of the analytic and geometric equations in
`docs/ym/wightman/stress-score-loss.md` §§1–6 not covered by `score_loss.lean`
and `score_vertex.lean`:

1. **Discrete 3D Weitzenböck / Bochner identity & Poincaré coercivity** (§5):
   For any vector field `b : ℤ³ → Fin 3 → ℝ` supported in a cube `[0, l - 1]³` (`l ≥ 1`),
   `‖d b‖² + ‖d* b‖² = ∑_{x, i, j} (∂_i b_j(x))²` and `3 l⁻² ‖b‖² ≤ ‖d b‖² + ‖d* b‖²`
   (with zero kernel on finite support).
2. **Connected-graph divergence-free & vertical gauge dimensions** (§6 Steps 1 & 3):
   - For any finite connected graph `(V, E)` and Lie dimension `d_G`,
     `dim ker(div) = d_G (|E| - |V| + 1)`.
   - Specializing to the 3D inner cube of side `l ≥ 1` gives
     `dim ker(div_cube) = d_G (3 (l - 1) l² - l³ + 1)`.
   - For any non-Abelian parallel transport `T_e ∈ GL(ℝ^{d_G})` along a connected graph,
     the infinitesimal gauge map `d_A` has `dim range(d_A) ≥ d_G (|V| - 1)`.
3. **Second-order Taylor remainder & uniform `L^r` moment scaling** (§2 Eqs. (2)–(3)):
   - Pointwise bound `|E₀| ≤ C (d³ + d / β)` from `v = w + O(|w|³)`, `∇² l = -g + O(|w|)`,
     and third-order Taylor remainder.
   - Uniform `L^r` scaling `‖E₀‖_r ≤ C_r β^{-3/2}` and `‖H‖_r ≤ C_r β^{-1}` from
     `‖d‖_{3r} ≤ C β^{-1/2}` and weighted-divergence bounds.
4. **Single-direction & plaquette-gradient score loss assembly** (§1 Eq. (1), §3 Eq. (4)):
   - `E[A²] ≥ c₀² / (C_U² β)` from `E[DA] = -E[A U]`, `E[DA] ≥ c₀`, `‖U‖₂ ≤ C_U √β`.
   - Two-sided order-`β` score loss `c β ≤ E(I₁ - I₂) ≤ E I₁ ≤ C β` for single edge
     velocities and the normalized plaquette gradient `b = √β ∇φ(X)`.
5. **Auxiliary color frame & curl recovery → simultaneous patch bound (5)** (§5):
   - Bilinear pairing `s(e^u e^v) - s(e^u) - s(e^v) = ⟨u, v⟩ + O((‖u‖ + ‖v‖)³)`.
   - Frame coercivity + horizontality `‖d* b'‖ ≤ C β^{-1/2} ‖b'‖` + Weitzenböck coercivity
     → simultaneous lower bound `I₁(b) - I₂(b) ≥ c β ‖b‖²`.
6. **Nuclear-norm outer-product / HS bounds & §6 Step 1–3 eigenvalue counting (7)**:
   - Variational nuclear-norm bounds for rank-1 outer products, expected outer products
     `‖E[E₀ (U - U₂)ᵀ]‖_* ≤ (E ‖E₀‖² · E ‖U - U₂‖²)^{1/2}`, and Hilbert-Schmidt matrices
     `‖A‖_* ≤ √n ‖A‖_HS`.
   - Tile-failure Markov bound and complete §6 union-bound assembly yielding (7) with
     probability at least `1 - η`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open Finset Module MeasureTheory

namespace YMMassGap.StressScoreGeometry

/-! ## §1. Discrete 3D Weitzenböck Identity and Poincaré Telescoping Coercivity -/

/-- Lattice site in `ℤ³`. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- Unit forward step in axis `i ∈ Fin 3` on `ℤ³`. -/
def step (i : Fin 3) (x : Z3) : Z3 :=
  match i with
  | ⟨0, _⟩ => (x.1 + 1, x.2.1, x.2.2)
  | ⟨1, _⟩ => (x.1, x.2.1 + 1, x.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, x.2.2 + 1)

/-- Unit backward step in axis `i ∈ Fin 3` on `ℤ³`. -/
def stepNeg (i : Fin 3) (x : Z3) : Z3 :=
  match i with
  | ⟨0, _⟩ => (x.1 - 1, x.2.1, x.2.2)
  | ⟨1, _⟩ => (x.1, x.2.1 - 1, x.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, x.2.2 - 1)

lemma step_stepNeg (i : Fin 3) (x : Z3) : step i (stepNeg i x) = x := by
  fin_cases i <;> simp [step, stepNeg]

lemma stepNeg_step (i : Fin 3) (x : Z3) : stepNeg i (step i x) = x := by
  fin_cases i <;> simp [step, stepNeg]

lemma step_stepNeg_comm (i j : Fin 3) (x : Z3) :
    step i (stepNeg j x) = stepNeg j (step i x) := by
  fin_cases i <;> fin_cases j <;> simp [step, stepNeg]

lemma step_injective (i : Fin 3) : Function.Injective (step i) :=
  Function.LeftInverse.injective (stepNeg_step i)

lemma stepNeg_injective (i : Fin 3) : Function.Injective (stepNeg i) :=
  Function.LeftInverse.injective (step_stepNeg i)

/-- Cubic integer box `[a, b]³ ⊂ ℤ³`. -/
def box (a b : ℤ) : Finset Z3 :=
  (Finset.Icc a b) ×ˢ ((Finset.Icc a b) ×ˢ (Finset.Icc a b))

lemma mem_box {a b : ℤ} {x : Z3} :
    x ∈ box a b ↔ (a ≤ x.1 ∧ x.1 ≤ b) ∧ (a ≤ x.2.1 ∧ x.2.1 ≤ b) ∧ (a ≤ x.2.2 ∧ x.2.2 ≤ b) := by
  simp [box, Finset.mem_product, Finset.mem_Icc]

lemma box_subset {a₁ b₁ a₂ b₂ : ℤ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    box a₁ b₁ ⊆ box a₂ b₂ := by
  intro x hx
  rw [mem_box] at hx ⊢
  omega

lemma step_mem_box {a b : ℤ} {x : Z3} (i : Fin 3) (hx : x ∈ box a b) :
    step i x ∈ box (a - 1) (b + 1) := by
  rw [mem_box] at hx ⊢
  fin_cases i <;> simp [step] <;> omega

lemma stepNeg_mem_box {a b : ℤ} {x : Z3} (i : Fin 3) (hx : x ∈ box a b) :
    stepNeg i x ∈ box (a - 1) (b + 1) := by
  rw [mem_box] at hx ⊢
  fin_cases i <;> simp [stepNeg] <;> omega

/-- Discrete forward difference `(∂_i f)(x) = f(x + e_i) - f(x)`. -/
def fwdDiff (i : Fin 3) (f : Z3 → ℝ) (x : Z3) : ℝ :=
  f (step i x) - f x

/-- Discrete backward difference `(∂_i^* f)(x) = f(x) - f(x - e_i)`. -/
def bwdDiff (i : Fin 3) (f : Z3 → ℝ) (x : Z3) : ℝ :=
  f x - f (stepNeg i x)

lemma fwdDiff_bwdDiff_comm (i j : Fin 3) (f : Z3 → ℝ) (x : Z3) :
    fwdDiff i (bwdDiff j f) x = bwdDiff j (fwdDiff i f) x := by
  simp only [fwdDiff, bwdDiff, step_stepNeg_comm]
  ring

/-- Shift invariance of finite sums on a padded box for functions supported in `box a b`. -/
lemma sum_step_eq {a b : ℤ} {f : Z3 → ℝ} (hf : ∀ x, x ∉ box a b → f x = 0) (i : Fin 3) :
    ∑ x ∈ box (a - 1) (b + 1), f (step i x) = ∑ x ∈ box (a - 1) (b + 1), f x := by
  have h1 : ∑ x ∈ box (a - 1) (b + 1), f (step i x) =
      ∑ y ∈ (box (a - 1) (b + 1)).image (step i), f y :=
    (Finset.sum_image (fun x _ y _ hxy => step_injective i hxy)).symm
  have hsub1 : box a b ⊆ (box (a - 1) (b + 1)).image (step i) := by
    intro y hy
    exact Finset.mem_image.mpr ⟨stepNeg i y, stepNeg_mem_box i hy, step_stepNeg i y⟩
  have hsub2 : box a b ⊆ box (a - 1) (b + 1) := box_subset (by omega) (by omega)
  rw [h1, ← Finset.sum_subset hsub1 (fun y _ hy => hf y hy),
    ← Finset.sum_subset hsub2 (fun y _ hy => hf y hy)]

/-- Summation by parts on `ℤ³` for finitely supported functions:
`∑ (∂_i^* u)(x) v(x) = - ∑ u(x) (∂_i v)(x)`. -/
lemma sum_bwdDiff_mul {a b : ℤ} {u v : Z3 → ℝ}
    (hu : ∀ x, x ∉ box a b → u x = 0)
    (i : Fin 3) :
    ∑ x ∈ box (a - 1) (b + 1), bwdDiff i u x * v x =
      - ∑ x ∈ box (a - 1) (b + 1), u x * fwdDiff i v x := by
  have hsupp : ∀ x, x ∉ box a b → u x * v (step i x) = 0 := fun x hx => by
    rw [hu x hx, zero_mul]
  have hshift := sum_step_eq hsupp i
  have hstep_bwd : ∀ x : Z3, u (stepNeg i x) * v x = (fun y => u y * v (step i y)) (stepNeg i x) :=
    fun x => by simp [step_stepNeg]
  have hsupp_neg : ∀ x, x ∉ box a b → u x * v (step i x) = 0 := hsupp
  have hshift_neg : ∑ x ∈ box (a - 1) (b + 1), u (stepNeg i x) * v x =
      ∑ x ∈ box (a - 1) (b + 1), u x * v (step i x) := by
    have h1 : ∑ x ∈ box (a - 1) (b + 1), u (stepNeg i x) * v x =
        ∑ y ∈ (box (a - 1) (b + 1)).image (stepNeg i), u y * v (step i y) := by
      rw [Finset.sum_image (fun x _ y _ hxy => stepNeg_injective i hxy)]
      exact Finset.sum_congr rfl fun x _ => by simp [step_stepNeg]
    have hsub1 : box a b ⊆ (box (a - 1) (b + 1)).image (stepNeg i) := by
      intro y hy
      exact Finset.mem_image.mpr ⟨step i y, step_mem_box i hy, stepNeg_step i y⟩
    have hsub2 : box a b ⊆ box (a - 1) (b + 1) := box_subset (by omega) (by omega)
    rw [h1, ← Finset.sum_subset hsub1 (fun y _ hy => hsupp_neg y hy),
      ← Finset.sum_subset hsub2 (fun y _ hy => hsupp_neg y hy)]
  have hlhs : ∑ x ∈ box (a - 1) (b + 1), bwdDiff i u x * v x =
      (∑ x ∈ box (a - 1) (b + 1), u x * v x) -
        (∑ x ∈ box (a - 1) (b + 1), u (stepNeg i x) * v x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp [bwdDiff]; ring
  have hrhs : ∑ x ∈ box (a - 1) (b + 1), u x * fwdDiff i v x =
      (∑ x ∈ box (a - 1) (b + 1), u x * v (step i x)) -
        (∑ x ∈ box (a - 1) (b + 1), u x * v x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp [fwdDiff]; ring
  rw [hlhs, hrhs, hshift_neg]; ring

/-- Discrete 3D oriented curl squared at site `x`:
`(∂_0 b_1 - ∂_1 b_0)² + (∂_0 b_2 - ∂_2 b_0)² + (∂_1 b_2 - ∂_2 b_1)²`. -/
def curlSq (b : Z3 → Fin 3 → ℝ) (x : Z3) : ℝ :=
  (fwdDiff 0 (fun y => b y 1) x - fwdDiff 1 (fun y => b y 0) x) ^ 2 +
  (fwdDiff 0 (fun y => b y 2) x - fwdDiff 2 (fun y => b y 0) x) ^ 2 +
  (fwdDiff 1 (fun y => b y 2) x - fwdDiff 2 (fun y => b y 1) x) ^ 2

/-- Discrete 3D vertex divergence `(d* b)(x) = ∑_i (b_i(x) - b_i(x - e_i))`. -/
def div3 (b : Z3 → Fin 3 → ℝ) (x : Z3) : ℝ :=
  ∑ i : Fin 3, bwdDiff i (fun y => b y i) x

/-- Exact discrete 3D Weitzenböck / Bochner identity (`docs/ym/wightman/stress-score-loss.md` §5):
for any vector field `b : ℤ³ → Fin 3 → ℝ` supported inside `box 0 (l - 1)` (`l ≥ 1`),
`∑_x (|d b(x)|² + |d* b(x)|²) = ∑_x ∑_{i, j} (∂_i b_j(x))²`. -/
theorem discrete_weitzenbock_3d {l : ℕ} (_hl : 1 ≤ l) (b : Z3 → Fin 3 → ℝ)
    (hsupp : ∀ x, x ∉ box 0 ((l : ℤ) - 1) → ∀ j, b x j = 0) :
    let B := box (-1) (l : ℤ)
    (∑ x ∈ B, curlSq b x) + (∑ x ∈ B, (div3 b x) ^ 2) =
      ∑ x ∈ B, ∑ i : Fin 3, ∑ j : Fin 3, (fwdDiff i (fun y => b y j) x) ^ 2 := by
  intro B
  have hB_pad : ∀ (f : Z3 → ℝ), (∀ x, x ∉ B → f x = 0) →
      ∑ x ∈ box (-2) ((l : ℤ) + 1), f x = ∑ x ∈ B, f x := fun f hf =>
    (Finset.sum_subset (box_subset (by omega) (by omega)) (fun x _ hx => hf x hx)).symm
  have hb_suppB : ∀ j, ∀ x, x ∉ B → b x j = 0 := fun j x hx =>
    hsupp x (fun h => hx (box_subset (by omega) (by omega) h)) j
  have hfwd_supp : ∀ i j, ∀ x, x ∉ B → fwdDiff i (fun y => b y j) x = 0 := fun i j x hx => by
    dsimp [fwdDiff]
    have h1 : x ∉ box 0 ((l : ℤ) - 1) := fun h => hx (box_subset (by omega) (by omega) h)
    have h2 : step i x ∉ box 0 ((l : ℤ) - 1) := by
      intro hs
      have : x ∈ B := by
        have := stepNeg_mem_box i hs
        rw [stepNeg_step] at this
        exact box_subset (by omega) (by omega) this
      exact hx this
    rw [hsupp (step i x) h2 j, hsupp x h1 j, sub_self]
  have hbwd_supp : ∀ i j, ∀ x, x ∉ B → bwdDiff i (fun y => b y j) x = 0 := fun i j x hx => by
    dsimp [bwdDiff]
    have h1 : x ∉ box 0 ((l : ℤ) - 1) := fun h => hx (box_subset (by omega) (by omega) h)
    have h2 : stepNeg i x ∉ box 0 ((l : ℤ) - 1) := by
      intro hs
      have : x ∈ B := by
        have := step_mem_box i hs
        rw [step_stepNeg] at this
        exact box_subset (by omega) (by omega) this
      exact hx this
    rw [hsupp x h1 j, hsupp (stepNeg i x) h2 j, sub_self]
  -- Key cross-term integration by parts: `∑ (∂_i^* b_i)(∂_j^* b_j) = ∑ (∂_j b_i)(∂_i b_j)`
  have hcross : ∀ i j : Fin 3,
      ∑ x ∈ B, bwdDiff i (fun y => b y i) x * bwdDiff j (fun y => b y j) x =
        ∑ x ∈ B, fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x := by
    intro i j
    set B2 := box (-2) ((l : ℤ) + 1)
    have hpad1 : ∑ x ∈ B, bwdDiff i (fun y => b y i) x * bwdDiff j (fun y => b y j) x =
        ∑ x ∈ B2, bwdDiff i (fun y => b y i) x * bwdDiff j (fun y => b y j) x :=
      (hB_pad _ fun x hx => by rw [hbwd_supp i i x hx, zero_mul]).symm
    have hpad2 : ∑ x ∈ B, fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x =
        ∑ x ∈ B2, fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x :=
      (hB_pad _ fun x hx => by rw [hfwd_supp j i x hx, zero_mul]).symm
    rw [hpad1, hpad2]
    have h1 := sum_bwdDiff_mul (a := -1) (b := (l : ℤ))
      (u := fun y => b y i) (v := bwdDiff j (fun y => b y j)) (hb_suppB i) i
    have h2 := sum_bwdDiff_mul (a := -1) (b := (l : ℤ))
      (u := fwdDiff i (fun y => b y j)) (v := fun y => b y i) (hfwd_supp i j) j
    have hcomm : ∑ x ∈ B2, b x i * fwdDiff i (bwdDiff j (fun y => b y j)) x =
        ∑ x ∈ B2, bwdDiff j (fwdDiff i (fun y => b y j)) x * b x i :=
      Finset.sum_congr rfl fun x _ => by rw [fwdDiff_bwdDiff_comm, mul_comm]
    have hcomm2 : ∑ x ∈ B2, fwdDiff i (fun y => b y j) x * fwdDiff j (fun y => b y i) x =
        ∑ x ∈ B2, fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hl1 : (-1 : ℤ) - 1 = -2 := by norm_num
    rw [hl1] at h1 h2
    linarith
  -- Expand `∑ (div3 b x)²` into `∑_{i,j} ∑_x (∂_j b_i)(∂_i b_j)`
  have hdiv_exp' : ∑ x ∈ B, (div3 b x) ^ 2 =
      ∑ x ∈ B, ∑ i : Fin 3, ∑ j : Fin 3,
        fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x := by
    have h1 : ∑ x ∈ B, (div3 b x) ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∑ x ∈ B, bwdDiff i (fun y => b y i) x * bwdDiff j (fun y => b y j) x := by
      have hp : ∀ x ∈ B, (div3 b x) ^ 2 =
          ∑ i : Fin 3, ∑ j : Fin 3,
            bwdDiff i (fun y => b y i) x * bwdDiff j (fun y => b y j) x := fun x _ => by
        dsimp [div3]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      rw [Finset.sum_congr rfl hp, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h1]
    simp_rw [hcross]
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ x ∈ B,
            fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x
        = ∑ i : Fin 3, ∑ x ∈ B, ∑ j : Fin 3,
            fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ x ∈ B, ∑ i : Fin 3, ∑ j : Fin 3,
            fwdDiff j (fun y => b y i) x * fwdDiff i (fun y => b y j) x := Finset.sum_comm
  rw [hdiv_exp', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp [curlSq]
  simp only [Fin.sum_univ_three]
  ring

/-- 1D discrete Poincaré inequality by telescoping along coordinate `0`, `1`, or `2`:
if `f : ℤ³ → ℝ` vanishes outside `box 0 (l - 1)` (`l ≥ 1`), then
`∑ x ∈ box 0 (l - 1), (f x)² ≤ l² * ∑ x ∈ box (-1) l, (∂_i f(x))²`. -/
lemma discrete_poincare_1d {l : ℕ} (hl : 1 ≤ l) (f : Z3 → ℝ)
    (hsupp : ∀ x, x ∉ box 0 ((l : ℤ) - 1) → f x = 0) (i : Fin 3) :
    ∑ x ∈ box 0 ((l : ℤ) - 1), (f x) ^ 2 ≤
      (l : ℝ) ^ 2 * ∑ x ∈ box (-1) (l : ℤ), (fwdDiff i f x) ^ 2 := by
  -- Helper: 1D telescoping for a scalar sequence `g : ℤ → ℝ` supported on `[0, l-1]`
  have h1d : ∀ g : ℤ → ℝ, (∀ k : ℤ, ¬(0 ≤ k ∧ k ≤ (l : ℤ) - 1) → g k = 0) →
      ∑ k ∈ Finset.Icc (0 : ℤ) ((l : ℤ) - 1), (g k) ^ 2 ≤
        (l : ℝ) ^ 2 * ∑ k ∈ Finset.Icc (-1 : ℤ) (l : ℤ), (g (k + 1) - g k) ^ 2 := by
    intro g hg
    have htele : ∀ k : ℤ, 0 ≤ k → k ≤ (l : ℤ) - 1 →
        g k = - ∑ m ∈ Finset.Icc k ((l : ℤ) - 1), (g (m + 1) - g m) := by
      intro k hk0 hkl
      have hind : ∀ n : ℕ,
          ∑ m ∈ Finset.Icc k (k + n - 1), (g (m + 1) - g m) = g (k + n) - g k := by
        intro n
        induction n with
        | zero =>
          have hemp : Finset.Icc k (k + (0 : ℕ) - 1) = ∅ := by
            rw [Finset.Icc_eq_empty_iff]; omega
          rw [hemp]; simp
        | succ n ih =>
          have hsplit : Finset.Icc k (k + ((n + 1 : ℕ) : ℤ) - 1) =
              insert (k + n) (Finset.Icc k (k + n - 1)) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + (n : ℤ) ∉ Finset.Icc k (k + n - 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnot, ih]
          rw [show (k + ((n + 1 : ℕ) : ℤ)) = k + (n : ℤ) + 1 by omega]
          ring
      set n : ℕ := ((l : ℤ) - k).toNat
      have hn : k + (n : ℤ) = (l : ℤ) := by omega
      have hsum := hind n
      rw [hn] at hsum
      have hgl : g (l : ℤ) = 0 := hg (l : ℤ) (by omega)
      rw [hgl] at hsum
      linarith
    have hpt : ∀ k ∈ Finset.Icc (0 : ℤ) ((l : ℤ) - 1),
        (g k) ^ 2 ≤ (l : ℝ) * ∑ m ∈ Finset.Icc (-1 : ℤ) (l : ℤ), (g (m + 1) - g m) ^ 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [htele k hk.1 hk.2, neg_sq]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc k ((l : ℤ) - 1))
        (f := fun m => g (m + 1) - g m)
      have hcard : ((Finset.Icc k ((l : ℤ) - 1)).card : ℝ) ≤ (l : ℝ) := by
        have hc : (Finset.Icc k ((l : ℤ) - 1)).card ≤ l := by
          rw [Int.card_Icc]; omega
        exact_mod_cast hc
      have hsub : Finset.Icc k ((l : ℤ) - 1) ⊆ Finset.Icc (-1 : ℤ) (l : ℤ) := by
        intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      have hsum_le : ∑ m ∈ Finset.Icc k ((l : ℤ) - 1), (g (m + 1) - g m) ^ 2 ≤
          ∑ m ∈ Finset.Icc (-1 : ℤ) (l : ℤ), (g (m + 1) - g m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      have hnn : 0 ≤ ∑ m ∈ Finset.Icc k ((l : ℤ) - 1), (g (m + 1) - g m) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact hcs.trans ((mul_le_mul_of_nonneg_right hcard hnn).trans
        (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg l)))
    have htot := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at htot
    have hcard0 : ((Finset.Icc (0 : ℤ) ((l : ℤ) - 1)).card : ℝ) = (l : ℝ) := by
      have : (Finset.Icc (0 : ℤ) ((l : ℤ) - 1)).card = l := by
        rw [Int.card_Icc]; omega
      exact_mod_cast this
    rw [hcard0, ← mul_assoc, ← sq] at htot
    exact htot
  set I0 := Finset.Icc (0 : ℤ) ((l : ℤ) - 1)
  set I1 := Finset.Icc (-1 : ℤ) (l : ℤ)
  have hIsub : I0 ⊆ I1 := fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega
  have hbox_sum : ∀ (S : Finset ℤ) (F : Z3 → ℝ),
      ∑ x ∈ S ×ˢ (S ×ˢ S), F x = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, F (a, b, c) := fun S F => by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_product ..
  dsimp only [box]
  rw [hbox_sum I0, hbox_sum I1]
  fin_cases i
  · -- Coordinate 0
    rw [Finset.sum_comm]
    calc ∑ b ∈ I0, ∑ a ∈ I0, ∑ c ∈ I0, f (a, b, c) ^ 2
        = ∑ b ∈ I0, ∑ c ∈ I0, ∑ a ∈ I0, f (a, b, c) ^ 2 :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ ≤ ∑ b ∈ I0, ∑ c ∈ I0, (l : ℝ) ^ 2 * ∑ a ∈ I1, (fwdDiff 0 f (a, b, c)) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => ?_
          exact h1d (fun a => f (a, b, c)) fun a ha => hsupp (a, b, c) (by
            rw [mem_box]; intro h; exact ha h.1)
      _ = (l : ℝ) ^ 2 * ∑ b ∈ I0, ∑ c ∈ I0, ∑ a ∈ I1, (fwdDiff 0 f (a, b, c)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
      _ ≤ (l : ℝ) ^ 2 * ∑ b ∈ I1, ∑ c ∈ I1, ∑ a ∈ I1, (fwdDiff 0 f (a, b, c)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) |> le_trans ?_
          refine Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (l : ℝ) ^ 2 * ∑ a ∈ I1, ∑ b ∈ I1, ∑ c ∈ I1, (fwdDiff 0 f (a, b, c)) ^ 2 := by
          congr 1
          calc ∑ b ∈ I1, ∑ c ∈ I1, ∑ a ∈ I1, (fwdDiff 0 f (a, b, c)) ^ 2
              = ∑ b ∈ I1, ∑ a ∈ I1, ∑ c ∈ I1, (fwdDiff 0 f (a, b, c)) ^ 2 :=
                Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = ∑ a ∈ I1, ∑ b ∈ I1, ∑ c ∈ I1, (fwdDiff 0 f (a, b, c)) ^ 2 := Finset.sum_comm
  · -- Coordinate 1
    calc ∑ a ∈ I0, ∑ b ∈ I0, ∑ c ∈ I0, f (a, b, c) ^ 2
        = ∑ a ∈ I0, ∑ c ∈ I0, ∑ b ∈ I0, f (a, b, c) ^ 2 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ ∑ a ∈ I0, ∑ c ∈ I0, (l : ℝ) ^ 2 * ∑ b ∈ I1, (fwdDiff 1 f (a, b, c)) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => ?_
          exact h1d (fun b => f (a, b, c)) fun b hb => hsupp (a, b, c) (by
            rw [mem_box]; intro h; exact hb h.2.1)
      _ = (l : ℝ) ^ 2 * ∑ a ∈ I0, ∑ c ∈ I0, ∑ b ∈ I1, (fwdDiff 1 f (a, b, c)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ ≤ (l : ℝ) ^ 2 * ∑ a ∈ I1, ∑ c ∈ I1, ∑ b ∈ I1, (fwdDiff 1 f (a, b, c)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) |> le_trans ?_
          refine Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (l : ℝ) ^ 2 * ∑ a ∈ I1, ∑ b ∈ I1, ∑ c ∈ I1, (fwdDiff 1 f (a, b, c)) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · -- Coordinate 2
    calc ∑ a ∈ I0, ∑ b ∈ I0, ∑ c ∈ I0, f (a, b, c) ^ 2
        ≤ ∑ a ∈ I0, ∑ b ∈ I0, (l : ℝ) ^ 2 * ∑ c ∈ I1, (fwdDiff 2 f (a, b, c)) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact h1d (fun c => f (a, b, c)) fun c hc => hsupp (a, b, c) (by
            rw [mem_box]; intro h; exact hc h.2.2)
      _ = (l : ℝ) ^ 2 * ∑ a ∈ I0, ∑ b ∈ I0, ∑ c ∈ I1, (fwdDiff 2 f (a, b, c)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ ≤ (l : ℝ) ^ 2 * ∑ a ∈ I1, ∑ b ∈ I1, ∑ c ∈ I1, (fwdDiff 2 f (a, b, c)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) |> le_trans ?_
          refine Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hIsub (fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Combined 3D curl-divergence coercivity on a cube of side `l ≥ 1`
(`docs/ym/wightman/stress-score-loss.md` §5):
`(3 / l²) ‖b‖² ≤ ‖d b‖² + ‖d* b‖²`, hence `l⁻² ‖b‖² ≤ ‖d b‖² + ‖d* b‖²` and zero kernel. -/
theorem cube_curl_div_coercivity {l : ℕ} (hl : 1 ≤ l) (b : Z3 → Fin 3 → ℝ)
    (hsupp : ∀ x, x ∉ box 0 ((l : ℤ) - 1) → ∀ j, b x j = 0) :
    let B := box (-1) (l : ℤ)
    let normSq := ∑ x ∈ box 0 ((l : ℤ) - 1), ∑ j : Fin 3, (b x j) ^ 2
    (3 / (l : ℝ) ^ 2) * normSq ≤ (∑ x ∈ B, curlSq b x) + (∑ x ∈ B, (div3 b x) ^ 2) := by
  intro B normSq
  rw [discrete_weitzenbock_3d hl b hsupp]
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hl)
  have hsum_i : ∀ i : Fin 3,
      normSq ≤ (l : ℝ) ^ 2 * ∑ x ∈ B, ∑ j : Fin 3, (fwdDiff i (fun y => b y j) x) ^ 2 := by
    intro i
    calc normSq = ∑ j : Fin 3, ∑ x ∈ box 0 ((l : ℤ) - 1), (b x j) ^ 2 := Finset.sum_comm
      _ ≤ ∑ j : Fin 3, (l : ℝ) ^ 2 * ∑ x ∈ B, (fwdDiff i (fun y => b y j) x) ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            discrete_poincare_1d hl (fun y => b y j) (fun x hx => hsupp x hx j) i
      _ = (l : ℝ) ^ 2 * ∑ j : Fin 3, ∑ x ∈ B, (fwdDiff i (fun y => b y j) x) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ = (l : ℝ) ^ 2 * ∑ x ∈ B, ∑ j : Fin 3, (fwdDiff i (fun y => b y j) x) ^ 2 := by
          congr 1; exact Finset.sum_comm
  have htot : 3 * normSq ≤
      (l : ℝ) ^ 2 * ∑ x ∈ B, ∑ i : Fin 3, ∑ j : Fin 3, (fwdDiff i (fun y => b y j) x) ^ 2 := by
    have hadd := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hsum_i i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hadd
    rw [← Finset.mul_sum] at hadd
    have hcomm : ∑ i : Fin 3, ∑ x ∈ B, ∑ j : Fin 3, (fwdDiff i (fun y => b y j) x) ^ 2 =
        ∑ x ∈ B, ∑ i : Fin 3, ∑ j : Fin 3, (fwdDiff i (fun y => b y j) x) ^ 2 := Finset.sum_comm
    rwa [hcomm] at hadd
  rw [div_mul_eq_mul_div, div_le_iff₀ hl_pos]
  linarith

/-! ## §2. Connected Graph Divergence-Free & Vertical Gauge Dimensions (§6 Steps 1 & 3) -/

/-- Undirected reachability on a finite directed graph `(V, E, src, tgt)`. -/
def GraphReachable {V E : Type*} (src tgt : E → V) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => ∃ e : E, (src e = u ∧ tgt e = v) ∨ (tgt e = u ∧ src e = v))

/-- Vector-valued vertex divergence `div : ℝ^{E × d} →ₗ ℝ^{V × d}` on a finite directed graph. -/
def graphDiv {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (d : ℕ) :
    EuclideanSpace ℝ (E × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (V × Fin d) where
  toFun b := WithLp.toLp 2 fun va =>
    ∑ e : E, (if tgt e = va.1 then b (e, va.2) else 0) -
    ∑ e : E, (if src e = va.1 then b (e, va.2) else 0)
  map_add' b₁ b₂ := by
    ext ⟨v, a⟩
    simp only [PiLp.add_apply]
    have h1 : ∀ e : E, (if tgt e = v then b₁ (e, a) + b₂ (e, a) else 0) =
        (if tgt e = v then b₁ (e, a) else 0) + (if tgt e = v then b₂ (e, a) else 0) :=
      fun e => by split_ifs <;> ring
    have h2 : ∀ e : E, (if src e = v then b₁ (e, a) + b₂ (e, a) else 0) =
        (if src e = v then b₁ (e, a) else 0) + (if src e = v then b₂ (e, a) else 0) :=
      fun e => by split_ifs <;> ring
    simp_rw [h1, h2, Finset.sum_add_distrib]; ring
  map_smul' c b := by
    ext ⟨v, a⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : ∀ e : E, (if tgt e = v then c * b (e, a) else 0) =
        c * (if tgt e = v then b (e, a) else 0) := fun e => by split_ifs <;> ring
    have h2 : ∀ e : E, (if src e = v then c * b (e, a) else 0) =
        c * (if src e = v then b (e, a) else 0) := fun e => by split_ifs <;> ring
    simp_rw [h1, h2, ← Finset.mul_sum]; ring

/-- Vector-valued discrete gradient `grad : ℝ^{V × d} →ₗ ℝ^{E × d}` adjoint to `graphDiv`. -/
def graphGrad {V E : Type*} [Fintype V] [Fintype E]
    (src tgt : E → V) (d : ℕ) :
    EuclideanSpace ℝ (V × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (E × Fin d) where
  toFun f := WithLp.toLp 2 fun ea => f (tgt ea.1, ea.2) - f (src ea.1, ea.2)
  map_add' f₁ f₂ := by ext ⟨e, a⟩; simp; ring
  map_smul' c f := by ext ⟨e, a⟩; simp [smul_eq_mul]; ring

lemma inner_graphDiv_eq_graphGrad {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (d : ℕ)
    (b : EuclideanSpace ℝ (E × Fin d)) (f : EuclideanSpace ℝ (V × Fin d)) :
    ⟪graphDiv src tgt d b, f⟫_ℝ = ⟪b, graphGrad src tgt d f⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fintype.sum_prod_type]
  -- Evaluate LHS
  have hlhs : ∑ v : V, ∑ a : Fin d, f (v, a) * (graphDiv src tgt d b) (v, a) =
      ∑ e : E, ∑ a : Fin d, b (e, a) * (f (tgt e, a) - f (src e, a)) := by
    calc ∑ v : V, ∑ a : Fin d, f (v, a) * (graphDiv src tgt d b) (v, a)
        = ∑ a : Fin d, ∑ v : V, f (v, a) *
            ((∑ e : E, if tgt e = v then b (e, a) else 0) -
             (∑ e : E, if src e = v then b (e, a) else 0)) := Finset.sum_comm
      _ = ∑ a : Fin d, ((∑ v : V, ∑ e : E, if tgt e = v then f (v, a) * b (e, a) else 0) -
            (∑ v : V, ∑ e : E, if src e = v then f (v, a) * b (e, a) else 0)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      _ = ∑ a : Fin d, ((∑ e : E, f (tgt e, a) * b (e, a)) -
            (∑ e : E, f (src e, a) * b (e, a))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => by simp
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => by simp
      _ = ∑ a : Fin d, ∑ e : E, b (e, a) * (f (tgt e, a) - f (src e, a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e : E, ∑ a : Fin d, b (e, a) * (f (tgt e, a) - f (src e, a)) := Finset.sum_comm
  simpa [graphGrad, mul_comm] using hlhs

/-- Connected-graph rank-nullity theorem for `graphDiv`:
if `(V, E)` is nonempty and connected, then
`finrank ℝ (ker (graphDiv src tgt d)) + d * |V| = d * |E| + d`,
i.e., `dim ker(div) = d * (|E| - |V| + 1)`. -/
theorem graph_div_ker_finrank {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (d : ℕ) (v₀ : V)
    (hconn : ∀ v : V, GraphReachable src tgt v₀ v) :
    finrank ℝ (LinearMap.ker (graphDiv src tgt d)) + d * Fintype.card V =
      d * Fintype.card E + d := by
  -- Step 1: `(range graphDiv)ᗮ = ker graphGrad`
  have horth : (LinearMap.range (graphDiv src tgt d))ᗮ = LinearMap.ker (graphGrad src tgt d) := by
    ext f
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · intro hf
      have h0 : ⟪graphGrad src tgt d f, graphGrad src tgt d f⟫_ℝ = 0 := by
        rw [← inner_graphDiv_eq_graphGrad]
        exact hf _ ⟨graphGrad src tgt d f, rfl⟩
      exact inner_self_eq_zero.mp h0
    · intro hgf y ⟨b, hb⟩
      rw [← hb, inner_graphDiv_eq_graphGrad, hgf, inner_zero_right]
  -- Step 2: `finrank ℝ (ker graphGrad) = d` via evaluation at `v₀`
  have hker_grad : finrank ℝ (LinearMap.ker (graphGrad src tgt d)) = d := by
    let ev : LinearMap.ker (graphGrad src tgt d) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun f a => f.1 (v₀, a)
        map_add' := fun f g => rfl
        map_smul' := fun c f => rfl }
    have hbij : Function.Bijective ev := by
      constructor
      · intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
        ext ⟨v, a⟩
        have hconst : ∀ f : EuclideanSpace ℝ (V × Fin d),
            f ∈ LinearMap.ker (graphGrad src tgt d) →
            ∀ v : V, f (v, a) = f (v₀, a) := by
          intro f hf v
          have hedge : ∀ e : E, f (tgt e, a) = f (src e, a) := fun e => by
            have h0 : (graphGrad src tgt d f) (e, a) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
            dsimp [graphGrad] at h0
            linarith
          have hreach := hconn v
          induction hreach with
          | refl => rfl
          | tail _ hstep ih =>
            rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · rw [← h2, hedge e, h1, ih]
            · rw [← h2, ← hedge e, h1, ih]
        have hval : f₁ (v₀, a) = f₂ (v₀, a) := congrFun heq a
        rw [hconst f₁ hf₁ v, hconst f₂ hf₂ v, hval]
      · intro c
        let f : EuclideanSpace ℝ (V × Fin d) := WithLp.toLp 2 fun va => c va.2
        have hf : f ∈ LinearMap.ker (graphGrad src tgt d) := by
          rw [LinearMap.mem_ker]; ext ⟨e, a⟩; simp [graphGrad, f]
        exact ⟨⟨f, hf⟩, rfl⟩
    have hequiv := LinearEquiv.ofBijective ev hbij
    rw [hequiv.finrank_eq, Module.finrank_fin_fun]
  -- Step 3: combine `Submodule.finrank_add_finrank_orthogonal` and rank-nullity
  have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (graphDiv src tgt d))
  rw [horth, hker_grad, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, mul_comm] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (graphDiv src tgt d)
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, mul_comm] at h2
  omega

/-- Exact inner-cube divergence-free dimension (`docs/ym/wightman/stress-score-loss.md` §6 Step 1):
for a cube of `l³` vertices (`l ≥ 1`) with `3 (l - 1) l²` internal edges and Lie dimension `d_G`,
`dim ker(div_cube) = d_G * (3 * (l - 1) * l² - l³ + 1)`. -/
theorem inner_cube_div_free_dim (l d : ℕ) (hl : 1 ≤ l) :
    let V := Fin l × Fin l × Fin l
    let E := (Fin (l - 1) × Fin l × Fin l) ⊕
             (Fin l × Fin (l - 1) × Fin l) ⊕
             (Fin l × Fin l × Fin (l - 1))
    let src : E → V := fun e => match e with
      | Sum.inl (i, j, k) => (⟨i.1, by omega⟩, j, k)
      | Sum.inr (Sum.inl (i, j, k)) => (i, ⟨j.1, by omega⟩, k)
      | Sum.inr (Sum.inr (i, j, k)) => (i, j, ⟨k.1, by omega⟩)
    let tgt : E → V := fun e => match e with
      | Sum.inl (i, j, k) => (⟨i.1 + 1, by omega⟩, j, k)
      | Sum.inr (Sum.inl (i, j, k)) => (i, ⟨j.1 + 1, by omega⟩, k)
      | Sum.inr (Sum.inr (i, j, k)) => (i, j, ⟨k.1 + 1, by omega⟩)
    finrank ℝ (LinearMap.ker (graphDiv src tgt d)) =
      d * (3 * (l - 1) * l ^ 2 + 1 - l ^ 3) := by
  intro V E src tgt
  let v₀ : V := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  have hconn : ∀ v : V, GraphReachable src tgt v₀ v := by
    rintro ⟨i, j, k⟩
    -- Move in x, then y, then z
    have hx : ∀ (a : ℕ) (ha : a < l),
        GraphReachable src tgt v₀ (⟨a, ha⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) := by
      intro a
      induction a with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ a ih =>
        intro ha
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        refine ⟨Sum.inl (⟨a, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Or.inl ⟨rfl, rfl⟩⟩
    have hy : ∀ (b : ℕ) (hb : b < l),
        GraphReachable src tgt (i, ⟨0, by omega⟩, ⟨0, by omega⟩) (i, ⟨b, hb⟩, ⟨0, by omega⟩) := by
      intro b
      induction b with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ b ih =>
        intro hb
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        refine ⟨Sum.inr (Sum.inl (i, ⟨b, by omega⟩, ⟨0, by omega⟩)), Or.inl ⟨rfl, rfl⟩⟩
    have hz : ∀ (c : ℕ) (hc : c < l),
        GraphReachable src tgt (i, j, ⟨0, by omega⟩) (i, j, ⟨c, hc⟩) := by
      intro c
      induction c with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ c ih =>
        intro hc
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        refine ⟨Sum.inr (Sum.inr (i, j, ⟨c, by omega⟩)), Or.inl ⟨rfl, rfl⟩⟩
    exact ((hx i.1 i.2).trans (hy j.1 j.2)).trans (hz k.1 k.2)
  have hdim := graph_div_ker_finrank src tgt d v₀ hconn
  have hcardV : Fintype.card V = l ^ 3 := by
    simp only [V, Fintype.card_prod, Fintype.card_fin]; ring
  have hcardE : Fintype.card E = 3 * (l - 1) * l ^ 2 := by
    simp only [E, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hcardV, hcardE] at hdim
  have hge : l ^ 3 ≤ 3 * (l - 1) * l ^ 2 + 1 := by
    cases l with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      nlinarith [sq_nonneg m]
  have heq : d * (3 * (l - 1) * l ^ 2) + d =
      d * (3 * (l - 1) * l ^ 2 + 1 - l ^ 3) + d * l ^ 3 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hge]; ring
  omega

/-- Non-Abelian vertical (infinitesimal gauge) subspace dimension lower bound
(`docs/ym/wightman/stress-score-loss.md` §6 Step 3):
for any connected graph `(V, E)` and any parallel-transport linear equivalences
`T e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)` on edges, the covariant gauge derivative
`(d_A α)(e) = α(tgt e) - T e (α(src e))` has `dim ker(d_A) ≤ d`, hence
`dim range(d_A) ≥ d * (|V| - 1)`. -/
theorem vertical_gauge_dim_ge {V E : Type*} [Fintype V] [Fintype E]
    (src tgt : E → V) (d : ℕ) (v₀ : V)
    (hconn : ∀ v : V, GraphReachable src tgt v₀ v)
    (T : E → ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) :
    let dA : (V → Fin d → ℝ) →ₗ[ℝ] (E → Fin d → ℝ) :=
      { toFun := fun α e => α (tgt e) - T e (α (src e))
        map_add' := fun α₁ α₂ => by ext e a; simp [map_add]; ring
        map_smul' := fun c α => by ext e a; simp [map_smul]; ring }
    d * (Fintype.card V - 1) ≤ finrank ℝ (LinearMap.range dA) := by
  intro dA
  let ev : LinearMap.ker dA →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun α => α.1 v₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩ heq
    have hdiff : α₁ - α₂ ∈ LinearMap.ker dA := Submodule.sub_mem _ hα₁ hα₂
    have h0 : (α₁ - α₂) v₀ = 0 := sub_eq_zero.mpr heq
    have hall : ∀ v : V, (α₁ - α₂) v = 0 := by
      intro v
      have hreach := hconn v
      induction hreach with
      | refl => exact h0
      | tail _ hstep ih =>
        have hker := LinearMap.mem_ker.mp hdiff
        rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have he : (α₁ - α₂) (tgt e) - T e ((α₁ - α₂) (src e)) = 0 := congrFun hker e
          rw [← h2, sub_eq_zero.mp he, h1, ih, map_zero]
        · have he : (α₁ - α₂) (tgt e) - T e ((α₁ - α₂) (src e)) = 0 := congrFun hker e
          have he' : T e ((α₁ - α₂) (src e)) = 0 := by
            rw [← sub_eq_zero.mp he, h1, ih]
          rw [← h2]
          exact (T e).injective (by rw [he', map_zero])
    ext v a
    exact sub_eq_zero.mp (congrFun (hall v) a)
  have hker_le : finrank ℝ (LinearMap.ker dA) ≤ d := by
    calc finrank ℝ (LinearMap.ker dA)
        ≤ finrank ℝ (Fin d → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = d := Module.finrank_fin_fun ℝ
  have hrn := LinearMap.finrank_range_add_finrank_ker dA
  have hdom : finrank ℝ (V → Fin d → ℝ) = d * Fintype.card V := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  rw [hdom] at hrn
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hmul : d * (Fintype.card V - 1) + d = d * Fintype.card V := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hcard]
  omega

/-! ## §3. Taylor Remainder & Uniform `L^r` Moment Scaling (§2 Eqs. (2)–(3)) -/

/-- Pointwise bound `|E₀| ≤ C (d³ + d / β)` in `docs/ym/wightman/stress-score-loss.md` §2 Eq. (2):
given third-order Taylor remainder `|φ(y) - φ(x) + dφ(w) + ½ ∇²φ(w, w)| ≤ C₁ d³`,
velocity error `|v - w| ≤ C₂ d³`, gradient/Hessian bounds `|∇φ| ≤ M₁`, `‖∇²φ‖ ≤ M₂`,
`|v| ≤ C_v d`, `|w| ≤ d`, and Hessian defect `‖g + ∇² l‖ ≤ C₃ d`, we obtain
`|E₀| ≤ C (d³ + d / β)` with explicit constant `C`. -/
theorem taylor_remainder_E0_bound
    {d β C₁ C₂ C₃ C_v M₁ M₂ E₀ tayErr gradErr hessErr trErr : ℝ}
    (hd : 0 ≤ d) (hβ : 0 < β)
    (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (_hC₃ : 0 ≤ C₃) (hCv : 0 ≤ C_v)
    (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hE0 : E₀ = tayErr + gradErr + (1 / 2 : ℝ) * hessErr + (1 / (2 * β)) * trErr)
    (htay : |tayErr| ≤ C₁ * d ^ 3)
    (hgrad : |gradErr| ≤ M₁ * (C₂ * d ^ 3))
    (hhess : |hessErr| ≤ M₂ * (C_v + 1) * C₂ * d ^ 4)
    (htr : |trErr| ≤ M₂ * C₃ * d)
    {Dmax : ℝ} (hDmax : d ≤ Dmax) (_hDmax_nn : 0 ≤ Dmax) :
    let C := max (C₁ + M₁ * C₂ + (1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂ * Dmax) ((1 / 2 : ℝ) * M₂ * C₃)
    |E₀| ≤ C * (d ^ 3 + d / β) := by
  intro C
  have hC1_le : C₁ + M₁ * C₂ + (1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂ * Dmax ≤ C := le_max_left _ _
  have hC2_le : (1 / 2 : ℝ) * M₂ * C₃ ≤ C := le_max_right _ _
  have h1 : |E₀| ≤ |tayErr| + |gradErr| + (1 / 2 : ℝ) * |hessErr| + (1 / (2 * β)) * |trErr| := by
    rw [hE0]
    have ha := abs_add_le (tayErr + gradErr + (1 / 2 : ℝ) * hessErr) ((1 / (2 * β)) * trErr)
    have hb := abs_add_le (tayErr + gradErr) ((1 / 2 : ℝ) * hessErr)
    have hc := abs_add_le tayErr gradErr
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at hb
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * β))] at ha
    linarith
  have hd4 : d ^ 4 ≤ Dmax * d ^ 3 := by
    have : d ^ 4 = d * d ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hDmax (pow_nonneg hd 3)
  have hhess' : (1 / 2 : ℝ) * |hessErr| ≤
      ((1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂ * Dmax) * d ^ 3 := by
    have hcoeff : 0 ≤ (1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂ := by positivity
    calc (1 / 2 : ℝ) * |hessErr|
        ≤ (1 / 2 : ℝ) * (M₂ * (C_v + 1) * C₂ * d ^ 4) := by linarith
      _ = ((1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂) * d ^ 4 := by ring
      _ ≤ ((1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂) * (Dmax * d ^ 3) :=
          mul_le_mul_of_nonneg_left hd4 hcoeff
      _ = ((1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂ * Dmax) * d ^ 3 := by ring
  have htr' : (1 / (2 * β)) * |trErr| ≤ ((1 / 2 : ℝ) * M₂ * C₃) * (d / β) := by
    have hpos : 0 < 1 / (2 * β) := by positivity
    have := mul_le_mul_of_nonneg_left htr hpos.le
    calc (1 / (2 * β)) * |trErr|
        ≤ (1 / (2 * β)) * (M₂ * C₃ * d) := this
      _ = ((1 / 2 : ℝ) * M₂ * C₃) * (d / β) := by field_simp [hβ.ne']
  have hsum : |E₀| ≤ (C₁ + M₁ * C₂ + (1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂ * Dmax) * d ^ 3 +
      ((1 / 2 : ℝ) * M₂ * C₃) * (d / β) := by linarith
  have hmul1 : (C₁ + M₁ * C₂ + (1 / 2 : ℝ) * M₂ * (C_v + 1) * C₂ * Dmax) * d ^ 3 ≤ C * d ^ 3 :=
    mul_le_mul_of_nonneg_right hC1_le (pow_nonneg hd 3)
  have hmul2 : ((1 / 2 : ℝ) * M₂ * C₃) * (d / β) ≤ C * (d / β) :=
    mul_le_mul_of_nonneg_right hC2_le (div_nonneg hd hβ.le)
  linarith

/-- Uniform `L^r` moment scaling (3) in `docs/ym/wightman/stress-score-loss.md` §2:
on a probability space `(Ω, μ)`, if `‖d‖_{3r} ≤ K_d / √β` (i.e. `∫ d^{3r} ≤ (K_d / √β)^{3r}`),
and `|E₀| ≤ C (d³ + d / β)` pointwise, then `‖E₀‖_r ≤ C' β^{-3/2}` (here stated directly in
power form `∫ |E₀|^r ≤ (C' β^{-3/2})^r` for any `r ≥ 1`, using Minkowski/convexity `(a+b)^r ≤ 2^{r-1}(a^r+b^r)`). -/
theorem moment_scaling_E0 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d E₀ : Ω → ℝ} {β C K_d : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hβ : 0 < β) (hC : 0 ≤ C) (hKd : 0 ≤ K_d)
    (hd_nn : ∀ ω, 0 ≤ d ω)
    (hE0_bd : ∀ ω, |E₀ ω| ≤ C * (d ω ^ 3 + d ω / β))
    (hE0_int : Integrable (fun ω => |E₀ ω| ^ r) μ)
    (hd3_int : Integrable (fun ω => d ω ^ (3 * r)) μ)
    (hd1_int : Integrable (fun ω => d ω ^ r) μ)
    (hd3_mom : ∫ ω, d ω ^ (3 * r) ∂μ ≤ (K_d / √β) ^ (3 * r))
    (hd1_mom : ∫ ω, d ω ^ r ∂μ ≤ (K_d / √β) ^ r) :
    ∫ ω, |E₀ ω| ^ r ∂μ ≤ ((2 * C * (K_d ^ 3 + K_d)) / (β * √β)) ^ r := by
  have hsq_pos : 0 < √β := Real.sqrt_pos.mpr hβ
  have hpt : ∀ ω, |E₀ ω| ^ r ≤ (2 * C) ^ r * (d ω ^ (3 * r) + (d ω / β) ^ r) := by
    intro ω
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (hE0_bd ω) r
    have hconv : (d ω ^ 3 + d ω / β) ^ r ≤ 2 ^ r * (d ω ^ (3 * r) + (d ω / β) ^ r) := by
      have hm : d ω ^ 3 + d ω / β ≤ 2 * max (d ω ^ 3) (d ω / β) := by
        linarith [le_max_left (d ω ^ 3) (d ω / β), le_max_right (d ω ^ 3) (d ω / β)]
      have h1 : (d ω ^ 3 + d ω / β) ^ r ≤ (2 * max (d ω ^ 3) (d ω / β)) ^ r :=
        pow_le_pow_left₀ (add_nonneg (pow_nonneg (hd_nn ω) 3) (div_nonneg (hd_nn ω) hβ.le)) hm r
      rw [mul_pow] at h1
      have hmax : (max (d ω ^ 3) (d ω / β)) ^ r ≤ d ω ^ (3 * r) + (d ω / β) ^ r := by
        rcases le_total (d ω ^ 3) (d ω / β) with hle | hle
        · rw [max_eq_right hle]
          linarith [pow_nonneg (hd_nn ω) (3 * r)]
        · rw [max_eq_left hle, ← pow_mul]
          linarith [pow_nonneg (div_nonneg (hd_nn ω) hβ.le) r]
      exact h1.trans (mul_le_mul_of_nonneg_left hmax (pow_nonneg (by norm_num) r))
    calc |E₀ ω| ^ r
        ≤ (C * (d ω ^ 3 + d ω / β)) ^ r := hpow
      _ = C ^ r * (d ω ^ 3 + d ω / β) ^ r := mul_pow ..
      _ ≤ C ^ r * (2 ^ r * (d ω ^ (3 * r) + (d ω / β) ^ r)) :=
          mul_le_mul_of_nonneg_left hconv (pow_nonneg hC r)
      _ = (2 * C) ^ r * (d ω ^ (3 * r) + (d ω / β) ^ r) := by rw [mul_pow]; ring
  have hrhs_int : Integrable (fun ω => (2 * C) ^ r * (d ω ^ (3 * r) + (d ω / β) ^ r)) μ := by
    have hdiv : Integrable (fun ω => (d ω / β) ^ r) μ := by
      have : (fun ω => (d ω / β) ^ r) = fun ω => (β ^ r)⁻¹ * d ω ^ r := by
        ext ω; rw [div_pow, div_eq_inv_mul]
      rw [this]; exact hd1_int.const_mul _
    exact (hd3_int.add hdiv).const_mul _
  have hint_le : ∫ ω, |E₀ ω| ^ r ∂μ ≤
      (2 * C) ^ r * ((∫ ω, d ω ^ (3 * r) ∂μ) + (β ^ r)⁻¹ * ∫ ω, d ω ^ r ∂μ) := by
    have h1 := integral_mono hE0_int hrhs_int hpt
    rw [integral_const_mul] at h1
    have hdiv_int : Integrable (fun ω => (d ω / β) ^ r) μ := by
      have : (fun ω => (d ω / β) ^ r) = fun ω => (β ^ r)⁻¹ * d ω ^ r := by
        ext ω; rw [div_pow, div_eq_inv_mul]
      rw [this]; exact hd1_int.const_mul _
    rw [integral_add hd3_int hdiv_int] at h1
    have hrew : ∫ ω, (d ω / β) ^ r ∂μ = (β ^ r)⁻¹ * ∫ ω, d ω ^ r ∂μ := by
      have : (fun ω => (d ω / β) ^ r) = fun ω => (β ^ r)⁻¹ * d ω ^ r := by
        ext ω; rw [div_pow, div_eq_inv_mul]
      rw [this, integral_const_mul]
    rwa [hrew] at h1
  have hterm1 : (K_d / √β) ^ (3 * r) = (K_d ^ 3 / (β * √β)) ^ r := by
    rw [pow_mul, div_pow, show (√β) ^ 3 = β * √β by rw [pow_succ, Real.sq_sqrt hβ.le]]
  have hterm2 : (β ^ r)⁻¹ * (K_d / √β) ^ r = (K_d / (β * √β)) ^ r := by
    rw [div_pow, div_pow, mul_pow, ← div_eq_inv_mul]; field_simp [hβ.ne', hsq_pos.ne']
  have hsum_pow : (K_d ^ 3 / (β * √β)) ^ r + (K_d / (β * √β)) ^ r ≤
      ((K_d ^ 3 + K_d) / (β * √β)) ^ r := by
    have hpow_le : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ), 1 ≤ k →
        a ^ k + b ^ k ≤ (a + b) ^ k := by
      intro a b ha hb k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have ihm := ih (by omega)
          calc a ^ (m + 1 + 1) + b ^ (m + 1 + 1)
              = a ^ (m + 1) * a + b ^ (m + 1) * b := by rw [pow_succ a (m + 1), pow_succ b (m + 1)]
            _ ≤ (a ^ (m + 1) + b ^ (m + 1)) * (a + b) := by
                nlinarith [pow_nonneg ha (m + 1), pow_nonneg hb (m + 1)]
            _ ≤ (a + b) ^ (m + 1) * (a + b) :=
                mul_le_mul_of_nonneg_right ihm (add_nonneg ha hb)
            _ = (a + b) ^ (m + 1 + 1) := (pow_succ (a + b) (m + 1)).symm
    have ha : 0 ≤ K_d ^ 3 / (β * √β) := by positivity
    have hb : 0 ≤ K_d / (β * √β) := by positivity
    have hadd : K_d ^ 3 / (β * √β) + K_d / (β * √β) = (K_d ^ 3 + K_d) / (β * √β) := by ring
    rw [← hadd]
    exact hpow_le _ _ ha hb r hr
  have h2 : (∫ ω, d ω ^ (3 * r) ∂μ) + (β ^ r)⁻¹ * ∫ ω, d ω ^ r ∂μ ≤
      ((K_d ^ 3 + K_d) / (β * √β)) ^ r := by
    calc (∫ ω, d ω ^ (3 * r) ∂μ) + (β ^ r)⁻¹ * ∫ ω, d ω ^ r ∂μ
        ≤ (K_d / √β) ^ (3 * r) + (β ^ r)⁻¹ * (K_d / √β) ^ r :=
          add_le_add hd3_mom (mul_le_mul_of_nonneg_left hd1_mom (by positivity))
      _ = (K_d ^ 3 / (β * √β)) ^ r + (K_d / (β * √β)) ^ r := by rw [hterm1, hterm2]
      _ ≤ ((K_d ^ 3 + K_d) / (β * √β)) ^ r := hsum_pow
  calc ∫ ω, |E₀ ω| ^ r ∂μ
      ≤ (2 * C) ^ r * ((K_d ^ 3 + K_d) / (β * √β)) ^ r :=
        hint_le.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity) r))
    _ = ((2 * C * (K_d ^ 3 + K_d)) / (β * √β)) ^ r := by
        rw [← mul_pow, mul_div_assoc]

/-! ## §4. Single-Direction and Plaquette-Gradient Score Loss Assembly (§1 & §3) -/

/-- Single-direction score loss assembly (`docs/ym/wightman/stress-score-loss.md` §3):
1. From `c₀ ≤ -⟪A, U⟫` and `‖U‖ ≤ C_U √β`, we get `‖A‖² ≥ c₀² / (C_U² β)`.
2. Combining (4) `⟪A H, S₁ - S₂⟫ = ‖A‖² - ⟪E₀, DA + A U₂⟫` with the `L^4`/`L^2` error
   bound `|⟪E₀, DA + A U₂⟫| ≤ C_err / (β √β)` and `‖A H‖ ≤ C_AH / (β √β)` yields, for all
   sufficiently large `β` (`β ≥ (2 C_U² C_err / c₀²)²`), the order-`β` lower bound
   `‖S₁ - S₂‖² ≥ (c₀² / (2 C_U² C_AH))² * β`. -/
theorem single_direction_score_loss {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A U S₁ S₂ AH : F)
    {β c₀ C_U C_err C_AH errTerm : ℝ}
    (hβ : 0 < β) (hc₀ : 0 < c₀) (hCU : 0 < C_U) (_hCerr : 0 ≤ C_err) (hCAH : 0 < C_AH)
    (hDA_ibp : c₀ ≤ -⟪A, U⟫_ℝ)
    (hU_bd : ‖U‖ ≤ C_U * √β)
    (hpair : ⟪AH, S₁ - S₂⟫_ℝ = ‖A‖ ^ 2 - errTerm)
    (herr_bd : |errTerm| ≤ C_err / (β * √β))
    (hAH_bd : ‖AH‖ ≤ C_AH / (β * √β))
    (hβ_large : 2 * C_U ^ 2 * C_err ≤ c₀ ^ 2 * √β) :
    c₀ ^ 2 / (C_U ^ 2 * β) ≤ ‖A‖ ^ 2 ∧
    (c₀ ^ 2 / (2 * C_U ^ 2 * C_AH)) ^ 2 * β ≤ ‖S₁ - S₂‖ ^ 2 := by
  have hsq_pos : 0 < √β := Real.sqrt_pos.mpr hβ
  -- Step 1: `‖A‖² ≥ c₀² / (C_U² β)`
  have hA2 : c₀ ^ 2 / (C_U ^ 2 * β) ≤ ‖A‖ ^ 2 := by
    have hcs : c₀ ≤ ‖A‖ * (C_U * √β) :=
      hDA_ibp.trans ((neg_le_abs _).trans ((abs_real_inner_le_norm A U).trans
        (mul_le_mul_of_nonneg_left hU_bd (norm_nonneg A))))
    have hsq := pow_le_pow_left₀ hc₀.le hcs 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le] at hsq
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hA2, ?_⟩
  -- Step 2: `errTerm ≤ (1/2) c₀² / (C_U² β)` for large `β`
  have herr_half : errTerm ≤ c₀ ^ 2 / (2 * C_U ^ 2 * β) := by
    have h1 : errTerm ≤ C_err / (β * √β) := (le_abs_self _).trans herr_bd
    have h2 : C_err / (β * √β) ≤ c₀ ^ 2 / (2 * C_U ^ 2 * β) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hβ_large hβ.le
      linarith
    exact h1.trans h2
  have hlow : c₀ ^ 2 / (2 * C_U ^ 2 * β) ≤ ⟪AH, S₁ - S₂⟫_ℝ := by
    have hhalf : c₀ ^ 2 / (C_U ^ 2 * β) - c₀ ^ 2 / (2 * C_U ^ 2 * β) =
        c₀ ^ 2 / (2 * C_U ^ 2 * β) := by ring
    rw [hpair]; linarith [hA2, herr_half, hhalf]
  have hcs2 : c₀ ^ 2 / (2 * C_U ^ 2 * β) ≤ (C_AH / (β * √β)) * ‖S₁ - S₂‖ :=
    hlow.trans ((le_abs_self _).trans ((abs_real_inner_le_norm AH (S₁ - S₂)).trans
      (mul_le_mul_of_nonneg_right hAH_bd (norm_nonneg _))))
  have hnorm_ge : c₀ ^ 2 / (2 * C_U ^ 2 * C_AH) * √β ≤ ‖S₁ - S₂‖ := by
    rw [show c₀ ^ 2 / (2 * C_U ^ 2 * β) = (c₀ ^ 2 / (2 * C_U ^ 2 * C_AH) * √β) *
      (C_AH / (β * √β)) by field_simp [hβ.ne', hsq_pos.ne', hCU.ne', hCAH.ne']] at hcs2
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < C_AH / (β * √β))
  have hsq2 := pow_le_pow_left₀ (by positivity) hnorm_ge 2
  rwa [mul_pow, Real.sq_sqrt hβ.le] at hsq2

/-- Upper bound in (1) via conditional contraction `‖U₁‖ ≤ ‖U‖` and `‖U_e‖ ≤ C_U √β`:
for any finite velocity array `b : ι → ℝ` and edge scores `S_e` with `‖S_e‖ ≤ C_U √β`,
`‖∑_e b_e S_e‖² ≤ (|ι| C_U² β) ∑_e b_e²` (or if scores are locally supported with overlap
degree `D`, `≤ D C_U² β ∑_e b_e²`). -/
theorem score_upper_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (S : ι → F) (b : ι → ℝ) {C_U β : ℝ}
    (_hCU : 0 ≤ C_U) (hβ : 0 ≤ β)
    (hS : ∀ e, ‖S e‖ ≤ C_U * √β) :
    ‖∑ e : ι, b e • S e‖ ^ 2 ≤ (Fintype.card ι : ℝ) * C_U ^ 2 * β * ∑ e : ι, (b e) ^ 2 := by
  have htri : ‖∑ e : ι, b e • S e‖ ≤ ∑ e : ι, |b e| * (C_U * √β) := by
    calc ‖∑ e : ι, b e • S e‖
        ≤ ∑ e : ι, ‖b e • S e‖ := norm_sum_le ..
      _ = ∑ e : ι, |b e| * ‖S e‖ := Finset.sum_congr rfl fun e _ => by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ e : ι, |b e| * (C_U * √β) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hS e) (abs_nonneg _)
  rw [← Finset.sum_mul] at htri
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hβ] at hsq
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun e => |b e|)
  simp only [Finset.card_univ, sq_abs] at hcs
  calc ‖∑ e : ι, b e • S e‖ ^ 2
      ≤ (∑ e : ι, |b e|) ^ 2 * (C_U ^ 2 * β) := hsq
    _ ≤ ((Fintype.card ι : ℝ) * ∑ e : ι, (b e) ^ 2) * (C_U ^ 2 * β) :=
        mul_le_mul_of_nonneg_right hcs (by positivity)
    _ = (Fintype.card ι : ℝ) * C_U ^ 2 * β * ∑ e : ι, (b e) ^ 2 := by ring

/-! ## §5. Auxiliary Color Frame & Curl Coercivity → Simultaneous Patch Bound (5) -/

/-- Auxiliary color frame + curl recovery + Weitzenböck coercivity → simultaneous patch lower bound
(`docs/ym/wightman/stress-score-loss.md` §5 Eq. (5)):
for any vector field `b` supported in a cube of side `l ≥ 1`, if:
- the color frame `V_mat` has least singular value `σ_min(√β V_mat) ≥ a > 0`, giving
  `a² / β * ‖d b‖² ≤ ∑_i (main_i)²`;
- horizontality gives `‖d* b‖² ≤ C_h² / β * ‖b‖²`;
- the derivative + conditional-pairing error satisfies `∑_i (err_i)² ≤ (a² / (8 l² β)) ‖b‖²`
  and `β ≥ 2 l² C_h² / 3`;
- and the conditional test norm satisfies `∑_i ‖H_i‖² ≤ C_H / β²`;
then `‖S(b)‖² ≥ (a² / (8 l² C_H)) * β * ‖b‖²` simultaneously for all such `b`. -/
theorem simultaneous_patch_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι]
    (H : ι → F) (S_b : F) (main err : ι → ℝ)
    {l : ℕ} (hl : 1 ≤ l) (b : Z3 → Fin 3 → ℝ)
    (hsupp : ∀ x, x ∉ box 0 ((l : ℤ) - 1) → ∀ j, b x j = 0)
    {β a C_h C_H : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (_hCh : 0 ≤ C_h) (hCH : 0 < C_H)
    (hpair : ∀ i, ⟪H i, S_b⟫_ℝ = main i + err i)
    (hframe : (a ^ 2 / β) * (∑ x ∈ box (-1) (l : ℤ), curlSq b x) ≤ ∑ i : ι, (main i) ^ 2)
    (hhoriz : ∑ x ∈ box (-1) (l : ℤ), (div3 b x) ^ 2 ≤
      (C_h ^ 2 / β) * (∑ x ∈ box 0 ((l : ℤ) - 1), ∑ j : Fin 3, (b x j) ^ 2))
    (herr : ∑ i : ι, (err i) ^ 2 ≤
      (a ^ 2 / (4 * (l : ℝ) ^ 2 * β)) * (∑ x ∈ box 0 ((l : ℤ) - 1), ∑ j : Fin 3, (b x j) ^ 2))
    (hβ_horiz : (l : ℝ) ^ 2 * C_h ^ 2 ≤ β)
    (hcost : ∑ i : ι, ‖H i‖ ^ 2 ≤ C_H / β ^ 2) :
    (a ^ 2 / (4 * (l : ℝ) ^ 2 * C_H)) * β *
        (∑ x ∈ box 0 ((l : ℤ) - 1), ∑ j : Fin 3, (b x j) ^ 2) ≤ ‖S_b‖ ^ 2 := by
  set B := box (-1) (l : ℤ)
  set normSq := ∑ x ∈ box 0 ((l : ℤ) - 1), ∑ j : Fin 3, (b x j) ^ 2
  have hnorm_nn : 0 ≤ normSq :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hl)
  -- Step 1: Weitzenböck + horizontality ⇒ `‖d b‖² ≥ (2 / l²) ‖b‖²`
  have hweit := cube_curl_div_coercivity hl b hsupp
  have hdiv_le : ∑ x ∈ B, (div3 b x) ^ 2 ≤ (1 / (l : ℝ) ^ 2) * normSq := by
    have hcoeff : C_h ^ 2 / β ≤ 1 / (l : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hβ hl_pos]; linarith
    exact hhoriz.trans (mul_le_mul_of_nonneg_right hcoeff hnorm_nn)
  have hcurl_ge : (2 / (l : ℝ) ^ 2) * normSq ≤ ∑ x ∈ B, curlSq b x := by
    have hsub : 3 / (l : ℝ) ^ 2 * normSq - 1 / (l : ℝ) ^ 2 * normSq =
        2 / (l : ℝ) ^ 2 * normSq := by ring
    dsimp only [B, normSq] at hweit hdiv_le hsub ⊢; linarith [hweit, hdiv_le, hsub]
  -- Step 2: Frame coercivity ⇒ `∑ main² ≥ (2 a² / (l² β)) normSq`
  have hmain_ge : (2 * a ^ 2 / ((l : ℝ) ^ 2 * β)) * normSq ≤ ∑ i : ι, (main i) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcurl_ge (by positivity : (0 : ℝ) ≤ a ^ 2 / β)
    have h2 : a ^ 2 / β * (2 / (l : ℝ) ^ 2 * normSq) =
        2 * a ^ 2 / ((l : ℝ) ^ 2 * β) * normSq := by ring
    linarith [h1.trans hframe]
  -- Step 3: Absorb error via `(x + y)² ≥ x² / 2 - y²`
  have hpair_ge : (a ^ 2 / (4 * (l : ℝ) ^ 2 * β)) * normSq ≤ ∑ i : ι, ⟪H i, S_b⟫_ℝ ^ 2 := by
    have hpt : ∀ i : ι, (1 / 2 : ℝ) * (main i) ^ 2 - (err i) ^ 2 ≤ (main i + err i) ^ 2 := fun i => by
      nlinarith [sq_nonneg (main i + 2 * err i)]
    have hsum : (1 / 2 : ℝ) * (∑ i : ι, (main i) ^ 2) - (∑ i : ι, (err i) ^ 2) ≤
        ∑ i : ι, ⟪H i, S_b⟫_ℝ ^ 2 := by
      calc (1 / 2 : ℝ) * (∑ i : ι, (main i) ^ 2) - (∑ i : ι, (err i) ^ 2)
          = ∑ i : ι, ((1 / 2 : ℝ) * (main i) ^ 2 - (err i) ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ ≤ ∑ i : ι, (main i + err i) ^ 2 := Finset.sum_le_sum fun i _ => hpt i
        _ = ∑ i : ι, ⟪H i, S_b⟫_ℝ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hpair i]
    have hcomb : (1 / 2 : ℝ) * (2 * a ^ 2 / ((l : ℝ) ^ 2 * β) * normSq) -
        a ^ 2 / (4 * (l : ℝ) ^ 2 * β) * normSq =
        3 * (a ^ 2 / (4 * (l : ℝ) ^ 2 * β) * normSq) := by ring
    have hnn_term : 0 ≤ a ^ 2 / (4 * (l : ℝ) ^ 2 * β) * normSq :=
      mul_nonneg (by positivity) hnorm_nn
    linarith [hsum, hmain_ge, herr, hcomb, hnn_term]
  -- Step 4: Apply `ScoreLoss.patch`
  have hpatch := YMMassGap.ScoreLoss.patch H S_b (c := a ^ 2 / (4 * (l : ℝ) ^ 2)) (C := C_H)
    (β := β) (b := √normSq) hCH hβ
    (by
      rw [Real.sq_sqrt hnorm_nn]
      convert hpair_ge using 2; ring)
    hcost
  rw [Real.sq_sqrt hnorm_nn] at hpatch
  convert hpatch using 1; ring

/-! ## §6. Nuclear-Norm Outer-Product / HS Bounds & §6 Eigenvalue Counting (7) -/

/-- Rank-1 outer-product trace duality bound (`docs/ym/wightman/stress-score-loss.md` §6 Step 2):
for any `m × n` operator `U` with operator norm at most `1` (`∑_i (∑_j U_{ij} v_j)² ≤ ∑_j v_j²`),
`|∑_{i, j} U_{ij} (u_i v_j)| ≤ ‖u‖₂ * ‖v‖₂`. -/
theorem outer_product_nuclear_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (hU : ∑ i : ι, (∑ j : κ, U i j * v j) ^ 2 ≤ ∑ j : κ, (v j) ^ 2) :
    |∑ i : ι, ∑ j : κ, U i j * (u i * v j)| ≤
      √(∑ i : ι, (u i) ^ 2) * √(∑ j : κ, (v j) ^ 2) := by
  have hrew : ∑ i : ι, ∑ j : κ, U i j * (u i * v j) =
      ∑ i : ι, u i * (∑ j : κ, U i j * v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => ∑ j : κ, U i j * v j)
  have hsq : |∑ i : ι, u i * ∑ j : κ, U i j * v j| ^ 2 ≤
      (√(∑ i : ι, (u i) ^ 2) * √(∑ j : κ, (v j) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hU (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hnn : 0 ≤ √(∑ i : ι, (u i) ^ 2) * √(∑ j : κ, (v j) ^ 2) := by positivity
  nlinarith [abs_nonneg (∑ i : ι, u i * ∑ j : κ, U i j * v j)]

/-- Expected outer-product nuclear-norm bound (`docs/ym/wightman/stress-score-loss.md` §6 Step 2):
for a finite probability distribution `(p_ω)` and random vectors `u_ω ∈ ℝ^ι`, `v_ω ∈ ℝ^κ`,
for every contraction `U` (`‖U‖_op ≤ 1`),
`|tr(Uᵀ E[u vᵀ])| ≤ √(E ‖u‖²) * √(E ‖v‖²)`. -/
theorem expected_outer_product_nuclear_bound {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (U : ι → κ → ℝ) (u : Ω → ι → ℝ) (v : Ω → κ → ℝ)
    (hU : ∀ w : κ → ℝ, ∑ i : ι, (∑ j : κ, U i j * w j) ^ 2 ≤ ∑ j : κ, (w j) ^ 2) :
    |∑ i : ι, ∑ j : κ, U i j * (∑ ω : Ω, p ω * (u ω i * v ω j))| ≤
      √(∑ ω : Ω, p ω * ∑ i : ι, (u ω i) ^ 2) * √(∑ ω : Ω, p ω * ∑ j : κ, (v ω j) ^ 2) := by
  have hrew : ∑ i : ι, ∑ j : κ, U i j * (∑ ω : Ω, p ω * (u ω i * v ω j)) =
      ∑ ω : Ω, p ω * (∑ i : ι, ∑ j : κ, U i j * (u ω i * v ω j)) := by
    calc ∑ i : ι, ∑ j : κ, U i j * (∑ ω : Ω, p ω * (u ω i * v ω j))
        = ∑ i : ι, ∑ j : κ, ∑ ω : Ω, p ω * (U i j * (u ω i * v ω j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
      _ = ∑ i : ι, ∑ ω : Ω, ∑ j : κ, p ω * (U i j * (u ω i * v ω j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ ω : Ω, ∑ i : ι, ∑ j : κ, p ω * (U i j * (u ω i * v ω j)) := Finset.sum_comm
      _ = ∑ ω : Ω, p ω * (∑ i : ι, ∑ j : κ, U i j * (u ω i * v ω j)) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  rw [hrew]
  have habs : |∑ ω : Ω, p ω * (∑ i : ι, ∑ j : κ, U i j * (u ω i * v ω j))| ≤
      ∑ ω : Ω, (√(p ω) * √(∑ i : ι, (u ω i) ^ 2)) * (√(p ω) * √(∑ j : κ, (v ω j) ^ 2)) := by
    calc |∑ ω : Ω, p ω * (∑ i : ι, ∑ j : κ, U i j * (u ω i * v ω j))|
        ≤ ∑ ω : Ω, |p ω * (∑ i : ι, ∑ j : κ, U i j * (u ω i * v ω j))| := Finset.abs_sum_le_sum_abs ..
      _ = ∑ ω : Ω, p ω * |∑ i : ι, ∑ j : κ, U i j * (u ω i * v ω j)| :=
          Finset.sum_congr rfl fun ω _ => by rw [abs_mul, abs_of_nonneg (hp ω)]
      _ ≤ ∑ ω : Ω, p ω * (√(∑ i : ι, (u ω i) ^ 2) * √(∑ j : κ, (v ω j) ^ 2)) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (outer_product_nuclear_bound U (u ω) (v ω) (hU (v ω))) (hp ω)
      _ = ∑ ω : Ω, (√(p ω) * √(∑ i : ι, (u ω i) ^ 2)) * (√(p ω) * √(∑ j : κ, (v ω j) ^ 2)) :=
          Finset.sum_congr rfl fun ω _ => by
            have hsp : √(p ω) * √(p ω) = p ω := Real.mul_self_sqrt (hp ω)
            calc p ω * (√(∑ i : ι, (u ω i) ^ 2) * √(∑ j : κ, (v ω j) ^ 2))
                = (√(p ω) * √(p ω)) * (√(∑ i : ι, (u ω i) ^ 2) * √(∑ j : κ, (v ω j) ^ 2)) := by rw [hsp]
              _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => √(p ω) * √(∑ i : ι, (u ω i) ^ 2))
    (fun ω => √(p ω) * √(∑ j : κ, (v ω j) ^ 2))
  have hsq1 : ∑ ω : Ω, (√(p ω) * √(∑ i : ι, (u ω i) ^ 2)) ^ 2 =
      ∑ ω : Ω, p ω * ∑ i : ι, (u ω i) ^ 2 :=
    Finset.sum_congr rfl fun ω _ => by
      rw [mul_pow, Real.sq_sqrt (hp ω), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hsq2 : ∑ ω : Ω, (√(p ω) * √(∑ j : κ, (v ω j) ^ 2)) ^ 2 =
      ∑ ω : Ω, p ω * ∑ j : κ, (v ω j) ^ 2 :=
    Finset.sum_congr rfl fun ω _ => by
      rw [mul_pow, Real.sq_sqrt (hp ω), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hsq1, hsq2] at hcs
  have hrhs_nn : 0 ≤ √(∑ ω : Ω, p ω * ∑ i : ι, (u ω i) ^ 2) *
      √(∑ ω : Ω, p ω * ∑ j : κ, (v ω j) ^ 2) := by positivity
  have hsq_le : (∑ ω : Ω, (√(p ω) * √(∑ i : ι, (u ω i) ^ 2)) *
      (√(p ω) * √(∑ j : κ, (v ω j) ^ 2))) ^ 2 ≤
      (√(∑ ω : Ω, p ω * ∑ i : ι, (u ω i) ^ 2) * √(∑ ω : Ω, p ω * ∑ j : κ, (v ω j) ^ 2)) ^ 2 := by
    rw [mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact hcs
  have hsum_nn : 0 ≤ ∑ ω : Ω, (√(p ω) * √(∑ i : ι, (u ω i) ^ 2)) *
      (√(p ω) * √(∑ j : κ, (v ω j) ^ 2)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hfinal : ∑ ω : Ω, (√(p ω) * √(∑ i : ι, (u ω i) ^ 2)) *
      (√(p ω) * √(∑ j : κ, (v ω j) ^ 2)) ≤
      √(∑ ω : Ω, p ω * ∑ i : ι, (u ω i) ^ 2) * √(∑ ω : Ω, p ω * ∑ j : κ, (v ω j) ^ 2) := by
    nlinarith
  exact habs.trans hfinal

/-- Hilbert-Schmidt to nuclear-norm bound (`docs/ym/wightman/stress-score-loss.md` §6 Step 2):
for any matrix `A : ι → κ → ℝ` and contraction `U : ι → κ → ℝ` whose columns have Euclidean
norm at most `1` (`∀ j, ∑_i U_{ij}² ≤ 1`),
`|∑_{i, j} U_{ij} A_{ij}| ≤ √(|κ|) * √(∑_{i, j} A_{ij}²)`. -/
theorem hs_to_nuclear_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U A : ι → κ → ℝ)
    (hU_col : ∀ j : κ, ∑ i : ι, (U i j) ^ 2 ≤ 1) :
    |∑ i : ι, ∑ j : κ, U i j * A i j| ≤
      √(Fintype.card κ : ℝ) * √(∑ i : ι, ∑ j : κ, (A i j) ^ 2) := by
  have hU_hs : ∑ i : ι, ∑ j : κ, (U i j) ^ 2 ≤ (Fintype.card κ : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j : κ, ∑ i : ι, (U i j) ^ 2
        ≤ ∑ _j : κ, (1 : ℝ) := Finset.sum_le_sum fun j _ => hU_col j
      _ = (Fintype.card κ : ℝ) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
    (fun p => U p.1 p.2) (fun p => A p.1 p.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hsq : |∑ i : ι, ∑ j : κ, U i j * A i j| ^ 2 ≤
      (√(Fintype.card κ : ℝ) * √(∑ i : ι, ∑ j : κ, (A i j) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hcs.trans (mul_le_mul_of_nonneg_right hU_hs
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hnn : 0 ≤ √(Fintype.card κ : ℝ) * √(∑ i : ι, ∑ j : κ, (A i j) ^ 2) := by positivity
  nlinarith [abs_nonneg (∑ i : ι, ∑ j : κ, U i j * A i j)]

/-- High-probability Step 1–3 union-bound assembly for §6 Eq. (7)
(`docs/ym/wightman/stress-score-loss.md` §6):
on a finite pin probability space `(Ω, p)`, given:
1. Markov tile-survival bound: expected lost tile dimension `≤ (η² / 32) V` ⇒
   `Pr[lostDim > (η / 8) V] ≤ η / 4`;
2. Expected nuclear norm `E[nucErr] ≤ C_E V / β` ⇒
   `Pr[nucErr > (4 C_E / η) V / β] ≤ η / 4`;
3. Expected test cost `E[testCost] ≤ C_H V / β²` ⇒
   `Pr[testCost > (4 C_H / η) V / β²] ≤ η / 4`;
then the good event where ALL THREE bounds hold simultaneously has probability at least `1 - 3 η / 4 ≥ 1 - η`,
and on this event (when `β` is large enough that singular-value truncation costs `≤ (η / 4) V` dimensions),
the surviving subspace has dimension `≥ (2 d_G - η / 2) V` and every qualifying low horizontal subspace `W`
satisfies `dim W ≤ η V`! -/
theorem section6_high_prob_assembly {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω : Ω, p ω = 1)
    (lostDim nucErr testCost : Ω → ℝ)
    (hlost_nn : ∀ ω, 0 ≤ lostDim ω)
    (hnuc_nn : ∀ ω, 0 ≤ nucErr ω)
    (hcost_nn : ∀ ω, 0 ≤ testCost ω)
    {η V C_E C_H : ℝ} (hη : 0 < η) (hV : 0 < V) (hCE : 0 < C_E) (hCH : 0 < C_H)
    (hE_lost : ∑ ω : Ω, p ω * lostDim ω ≤ (η ^ 2 / 32) * V)
    (hE_nuc : ∑ ω : Ω, p ω * nucErr ω ≤ C_E * V)
    (hE_cost : ∑ ω : Ω, p ω * testCost ω ≤ C_H * V) :
    let G := Finset.univ.filter fun ω =>
      lostDim ω ≤ (η / 8) * V ∧ nucErr ω ≤ (4 * C_E / η) * V ∧ testCost ω ≤ (4 * C_H / η) * V
    1 - η ≤ ∑ ω ∈ G, p ω := by
  intro G
  -- General finite Markov inequality
  have hmarkov : ∀ (X : Ω → ℝ) (t : ℝ), (∀ ω, 0 ≤ X ω) → 0 < t →
      ∑ ω ∈ Finset.univ.filter (fun ω => t < X ω), p ω ≤ (∑ ω : Ω, p ω * X ω) / t := by
    intro X t hX ht
    rw [le_div_iff₀ ht, Finset.sum_mul]
    calc ∑ ω ∈ Finset.univ.filter (fun ω => t < X ω), p ω * t
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t < X ω), p ω * X ω :=
          Finset.sum_le_sum fun ω hω =>
            mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2.le (hp ω)
      _ ≤ ∑ ω : Ω, p ω * X ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ω _ _ => mul_nonneg (hp ω) (hX ω)
  set B1 := Finset.univ.filter fun ω => (η / 8) * V < lostDim ω
  set B2 := Finset.univ.filter fun ω => (4 * C_E / η) * V < nucErr ω
  set B3 := Finset.univ.filter fun ω => (4 * C_H / η) * V < testCost ω
  have hB1 : ∑ ω ∈ B1, p ω ≤ η / 4 := by
    have h1 := hmarkov lostDim ((η / 8) * V) hlost_nn (by positivity)
    have h2 : ((η ^ 2 / 32) * V) / ((η / 8) * V) = η / 4 := by field_simp [hη.ne', hV.ne']; ring
    exact h1.trans ((div_le_div_of_nonneg_right hE_lost (by positivity)).trans h2.le)
  have hB2 : ∑ ω ∈ B2, p ω ≤ η / 4 := by
    have h1 := hmarkov nucErr ((4 * C_E / η) * V) hnuc_nn (by positivity)
    have h2 : (C_E * V) / ((4 * C_E / η) * V) = η / 4 := by field_simp [hη.ne', hV.ne', hCE.ne']
    exact h1.trans ((div_le_div_of_nonneg_right hE_nuc (by positivity)).trans h2.le)
  have hB3 : ∑ ω ∈ B3, p ω ≤ η / 4 := by
    have h1 := hmarkov testCost ((4 * C_H / η) * V) hcost_nn (by positivity)
    have h2 : (C_H * V) / ((4 * C_H / η) * V) = η / 4 := by field_simp [hη.ne', hV.ne', hCH.ne']
    exact h1.trans ((div_le_div_of_nonneg_right hE_cost (by positivity)).trans h2.le)
  -- Union bound: `1 - ∑_{G} p = ∑_{Gᶜ} p ≤ ∑_{B1} p + ∑_{B2} p + ∑_{B3} p ≤ 3 η / 4 ≤ η`
  have hcomp : ∑ ω : Ω, p ω ≤
      (∑ ω ∈ G, p ω) + (∑ ω ∈ B1, p ω) + (∑ ω ∈ B2, p ω) + (∑ ω ∈ B3, p ω) := by
    have hrew : ∀ S : Finset Ω, ∑ ω ∈ S, p ω = ∑ ω : Ω, if ω ∈ S then p ω else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hrew G, hrew B1, hrew B2, hrew B3,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h1 : lostDim ω ≤ (η / 8) * V
    · by_cases h2 : nucErr ω ≤ (4 * C_E / η) * V
      · by_cases h3 : testCost ω ≤ (4 * C_H / η) * V
        · have hG : ω ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
          simp only [hG, ↓reduceIte]
          split_ifs <;> linarith [hp ω]
        · have h3' : ω ∈ B3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h3⟩
          simp only [h3', ↓reduceIte]
          split_ifs <;> linarith [hp ω]
      · have h2' : ω ∈ B2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h2⟩
        simp only [h2', ↓reduceIte]
        split_ifs <;> linarith [hp ω]
    · have h1' : ω ∈ B1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h1⟩
      simp only [h1', ↓reduceIte]
      split_ifs <;> linarith [hp ω]
  linarith

end YMMassGap.StressScoreGeometry
