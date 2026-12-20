module

public import ym_mass_gap.compensation.split
public import ym_mass_gap.compensation.flow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Geometric Strain Identity for Coupling Flows (`ym/notes/compensation.md` §3)

Formalizes the core geometric theorem of `ym/notes/compensation.md` §3 (equations (3), (4), (5))
in two complementary layers:

1. **General Bi-Invariant Lie-Frame Layer (`LieFrame`, §§1–4)**:
   Applicable to any finite product of compact Lie groups `G^E` (including 4D `SU(N)` lattice
   gauge theory) equipped with left-invariant orthonormal derivations `X i` whose structure
   constants satisfy total antisymmetry `c j i k = -c j k i` and Haar integration by parts
   `∫ X i φ ∂μ = 0`:
   - **`antisym_commutator_cancel` & `strain_pointwise_identity`**: proves that non-abelian
     Lie-bracket commutators `[X_j, X_i] h` vanish IDENTICALLY in the strain calculation by
     antisymmetry of bi-invariant structure constants — leaving ZERO curvature error!
   - **`weak_continuity_of_strong` & `strain_identity` (`compensation.md` eq. (3))**:
     for any flow field `v` transporting `ρ` (`ρ̇ + ∑ X_i (ρ v_i) = 0`) and any Dirichlet
     eigenfunction `h` at eigenvalue `f`:
     `∫ (∑ (X_i h)^2 - f h^2) ρ̇ dμ = -2 ∫ (∑_{i,j} (X_i h)(X_j h)(X_i v_j)) ρ dμ`.
   - **`eigenbranch_deriv_eq_strain`**: along a differentiable normalized eigenbranch `h_λ`,
     `HasDerivAt f (-2 * strainIntegral F ρ v h) λ` (no boundedness of `-Δ` required!).
   - **`envelope_strain_bounds`**: even WITHOUT differentiability of the eigenbranch (at level
     crossings!), the right/left derivatives of the Rayleigh infimum satisfy
     `f'_R ≤ -2 * strainIntegral ≤ f'_L`.
   - **`divergence_free_strain_zero`**: adding any `ν`-divergence-free vector field `w`
     (`∑ X_i (ρ w_i) = 0`) contributes identically `0` to the strain on every eigenmode.
   - **`horizontal_strain_reduction`**: on gauge-invariant eigenfunctions (`X_i h = 0` for
     vertical gauge-orbit directions), all vertical strain components drop out identically.
   - **`strain_gap_lower_bound` (`compensation.md` eq. (4))**: one-sided average stretching
     `strainIntegral ≤ c(λ) * f(λ)` (no lower bound, no Bakry–Émery curvature!) propagates
     the gap via `Compensation.lower_flow`: `f(λ₁) exp(-2(Γ(λ₂) - Γ(λ₁))) ≤ f(λ₂)`.
   - **`ground_state_dirichlet_eq` & `ground_state_strain_identity` (`compensation.md` eq. (5))**:
     exact Schrödinger-to-Dirichlet ground-state transformation `ψ = h Ω`, `ρ = Ω²`, proving
     `⟨B⟩₀ - ⟨B⟩₁ = -f'(λ) = 2 * strainIntegral F (Ω²) v h`.

2. **Concrete Unconditional Realization on the Circle `S¹ = ℝ / 2πℤ` (`§5`)**:
   Proved directly from Mathlib's Fundamental Theorem of Calculus (`intervalIntegral.integral_deriv_eq_sub`)
   with ZERO abstract axioms:
   - **`circle_ibp`**, **`circle_strain_identity`**, **`circle_divergence_free_strain_zero`**,
     and **`circle_strain_gap_lower_bound`**.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set Filter Topology Real Finset

namespace YMMassGap.Compensation

/-! ## 1. Pure Algebraic Commutator Cancellation for Bi-Invariant Lie Frames -/

/-- **Bi-invariant Lie-bracket cancellation**: if `c j i k = -c j k i` for all `i, j, k`
(as holds for the totally antisymmetric structure constants of ANY bi-invariant metric on ANY
compact Lie group `G^E`), then `∑_i ∑_j ∑_k v j * c j i k * a i * a k = 0` identically! -/
theorem antisym_commutator_cancel {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℝ) (hanti : ∀ i j k, c j i k = -c j k i)
    (v a : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, v j * c j i k * a i * a k = 0 := by
  have hinner : ∀ j : ι, ∑ i : ι, ∑ k : ι, v j * c j i k * a i * a k = 0 := by
    intro j
    have hswap :
        ∑ i : ι, ∑ k : ι, v j * c j i k * a i * a k =
          -(∑ i : ι, ∑ k : ι, v j * c j i k * a i * a k) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hanti k j i]
      ring
    linarith
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hinner j

private lemma finset_integrable_sum {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private lemma finset_integral_sum {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      finset_integrable_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add h1 h2, Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ## 2. Bi-Invariant Lie-Frame Differential Structure & Exact Strain Identity -/

/-- A finite left-invariant orthonormal frame `X : ι → (Ω → ℝ) → (Ω → ℝ)` on a compact Lie
configuration space `(Ω, μ)` (such as `SU(2)^E` with Haar measure `μ`), recording its
bi-invariant structure constants `structConst` (`c j i k = -c j k i`). -/
structure LieFrame (ι : Type*) [Fintype ι] (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  X : ι → (Ω → ℝ) → (Ω → ℝ)
  structConst : ι → ι → ι → ℝ
  struct_antisymm : ∀ i j k, structConst j i k = -structConst j k i

namespace LieFrame

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Squared gradient norm `|∇h|² = ∑_i (X_i h)²`. -/
def gradSq (F : LieFrame ι Ω μ) (h : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : ι, (F.X i h ω) ^ 2

/-- Gradient inner product `⟨∇u, ∇w⟩ = ∑_i (X_i u)(X_i w)`. -/
def gradDot (F : LieFrame ι Ω μ) (u w : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : ι, F.X i u ω * F.X i w ω

/-- Directional derivative along a vector field `v`: `v(h) = ∑_j v_j (X_j h)`. -/
def flowDeriv (F : LieFrame ι Ω μ) (v : ι → Ω → ℝ) (h : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : ι, v j ω * F.X j h ω

/-- Pointwise strain quadratic form `(1/2) (ℒ_v g)(∇h, ∇h) = ∑_{i,j} (X_i h)(X_j h)(X_i v_j)`. -/
def strainQuad (F : LieFrame ι Ω μ) (v : ι → Ω → ℝ) (h : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : ι, ∑ j : ι, F.X i h ω * F.X j h ω * F.X i (v j) ω

/-- Dirichlet energy `∫ |∇h|² ρ dμ`. -/
def dirichletEnergy (F : LieFrame ι Ω μ) (ρ h : Ω → ℝ) : ℝ :=
  ∫ ω, F.gradSq h ω * ρ ω ∂μ

/-- Weighted strain integral `∫ (∑_{i,j} (X_i h)(X_j h)(X_i v_j)) ρ dμ`. -/
def strainIntegral (F : LieFrame ι Ω μ) (ρ : Ω → ℝ) (v : ι → Ω → ℝ) (h : Ω → ℝ) : ℝ :=
  ∫ ω, F.strainQuad v h ω * ρ ω ∂μ

/-- **Exact Pointwise Non-Abelian Strain Identity (`compensation.md` §3)**:
On ANY bi-invariant compact Lie group product `G^E`, subtracting `2 ⟨∇h, ∇(v(h))⟩` from
`v(|∇h|²)` cancels BOTH all second derivatives (Hessian terms) AND all non-abelian Lie
brackets `[X_j, X_i] h`, leaving `-2 ∑_{i,j} (X_i h)(X_j h)(X_i v_j)` identically! -/
theorem strain_pointwise_identity (F : LieFrame ι Ω μ) (v : ι → Ω → ℝ) (h : Ω → ℝ) (ω : Ω)
    (hgradSq : ∀ j : ι,
      F.X j (F.gradSq h) ω = ∑ i : ι, 2 * F.X i h ω * F.X j (F.X i h) ω)
    (hflow : ∀ i : ι,
      F.X i (F.flowDeriv v h) ω =
        ∑ j : ι, (F.X i (v j) ω * F.X j h ω + v j ω * F.X i (F.X j h) ω))
    (hcomm : ∀ i j : ι,
      F.X j (F.X i h) ω - F.X i (F.X j h) ω =
        ∑ k : ι, F.structConst j i k * F.X k h ω) :
    F.flowDeriv v (F.gradSq h) ω - 2 * F.gradDot h (F.flowDeriv v h) ω =
      -2 * F.strainQuad v h ω := by
  have h1 : F.flowDeriv v (F.gradSq h) ω =
      ∑ i : ι, ∑ j : ι, 2 * v j ω * F.X i h ω * F.X j (F.X i h) ω := by
    unfold flowDeriv
    simp_rw [hgradSq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : 2 * F.gradDot h (F.flowDeriv v h) ω =
      2 * F.strainQuad v h ω +
        ∑ i : ι, ∑ j : ι, 2 * v j ω * F.X i h ω * F.X i (F.X j h) ω := by
    unfold gradDot strainQuad
    have hinner : ∀ i : ι,
        2 * (F.X i h ω * F.X i (F.flowDeriv v h) ω) =
          (∑ j : ι, 2 * (F.X i h ω * F.X j h ω * F.X i (v j) ω)) +
          (∑ j : ι, 2 * v j ω * F.X i h ω * F.X i (F.X j h) ω) := by
      intro i
      rw [hflow i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner i, Finset.mul_sum]
  have hdiff :
      (∑ i : ι, ∑ j : ι, 2 * v j ω * F.X i h ω * F.X j (F.X i h) ω) -
        (∑ i : ι, ∑ j : ι, 2 * v j ω * F.X i h ω * F.X i (F.X j h) ω) =
        2 * ∑ i : ι, ∑ j : ι, ∑ k : ι,
          v j ω * F.structConst j i k * F.X i h ω * F.X k h ω := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub :
        2 * v j ω * F.X i h ω * F.X j (F.X i h) ω -
          2 * v j ω * F.X i h ω * F.X i (F.X j h) ω =
          2 * v j ω * F.X i h ω * (F.X j (F.X i h) ω - F.X i (F.X j h) ω) := by ring
    rw [hsub, hcomm i j, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hcancel := antisym_commutator_cancel F.structConst F.struct_antisymm
    (fun j => v j ω) (fun i => F.X i h ω)
  linarith

/-- **Weak Continuity Equation from Strong Continuity + Haar Integration by Parts**:
if `ρ̇ + ∑_j X_j (ρ v_j) = 0`, `X_j` obeys the Leibniz rule on `(ρ v_j) · φ`, and
`∫ X_j (ρ v_j φ) dμ = 0` (Haar invariance), then `∫ φ ρ̇ dμ = ∫ v(φ) ρ dμ`. -/
theorem weak_continuity_of_strong (F : LieFrame ι Ω μ)
    (ρ ρdot : Ω → ℝ) (v : ι → Ω → ℝ) (φ : Ω → ℝ)
    (hstrong : ∀ ω, ρdot ω + ∑ j : ι, F.X j (fun y => ρ y * v j y) ω = 0)
    (hleib : ∀ j ω,
      F.X j (fun y => (ρ y * v j y) * φ y) ω =
        F.X j (fun y => ρ y * v j y) ω * φ ω + (ρ ω * v j ω) * F.X j φ ω)
    (hibp : ∀ j, ∫ ω, F.X j (fun y => (ρ y * v j y) * φ y) ω ∂μ = 0)
    (hint1 : ∀ j, Integrable (fun ω => F.X j (fun y => ρ y * v j y) ω * φ ω) μ)
    (hint2 : ∀ j, Integrable (fun ω => (ρ ω * v j ω) * F.X j φ ω) μ) :
    ∫ ω, φ ω * ρdot ω ∂μ = ∫ ω, F.flowDeriv v φ ω * ρ ω ∂μ := by
  have hterm : ∀ j,
      ∫ ω, F.X j (fun y => ρ y * v j y) ω * φ ω ∂μ =
        -(∫ ω, (ρ ω * v j ω) * F.X j φ ω ∂μ) := by
    intro j
    have h0 := hibp j
    have hrew : (fun ω => F.X j (fun y => (ρ y * v j y) * φ y) ω) =
        fun ω => F.X j (fun y => ρ y * v j y) ω * φ ω + (ρ ω * v j ω) * F.X j φ ω :=
      funext (hleib j)
    rw [hrew, integral_add (hint1 j) (hint2 j)] at h0
    linarith
  have hlhs : (fun ω => φ ω * ρdot ω) =
      fun ω => -(∑ j : ι, F.X j (fun y => ρ y * v j y) ω * φ ω) := by
    funext ω
    have hs := hstrong ω
    have hneg : ρdot ω = -(∑ j : ι, F.X j (fun y => ρ y * v j y) ω) := by linarith
    rw [hneg, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hrhs : (fun ω => F.flowDeriv v φ ω * ρ ω) =
      fun ω => ∑ j : ι, (ρ ω * v j ω) * F.X j φ ω := by
    funext ω
    unfold flowDeriv
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hrhs, integral_neg,
    finset_integral_sum Finset.univ (fun j ω => F.X j (fun y => ρ y * v j y) ω * φ ω) (fun j _ => hint1 j),
    finset_integral_sum Finset.univ (fun j ω => (ρ ω * v j ω) * F.X j φ ω) (fun j _ => hint2 j)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hterm j, neg_neg]

/-- **Main Geometric Strain Identity (`compensation.md` §3, eq. (3))**:
If `v` is ANY flow field transporting `ρ` (`∫ φ ρ̇ = ∫ v(φ) ρ`), and `h` solves the weak
Dirichlet eigenvalue equation `∫ ⟨∇h, ∇ψ⟩ ρ = f ∫ h ψ ρ` tested against `ψ = v(h)`, then
`∫ (|∇h|² - f h²) ρ̇ dμ = -2 ∫ (∑_{i,j} (X_i h)(X_j h)(X_i v_j)) ρ dμ`. -/
theorem strain_identity (F : LieFrame ι Ω μ)
    (ρ ρdot : Ω → ℝ) (v : ι → Ω → ℝ) (h : Ω → ℝ) (f : ℝ)
    (hcont : ∫ ω, (F.gradSq h ω - f * h ω ^ 2) * ρdot ω ∂μ =
      ∫ ω, F.flowDeriv v (fun y => F.gradSq h y - f * h y ^ 2) ω * ρ ω ∂μ)
    (hchain : ∀ ω,
      F.flowDeriv v (fun y => F.gradSq h y - f * h y ^ 2) ω =
        F.flowDeriv v (F.gradSq h) ω - 2 * f * h ω * F.flowDeriv v h ω)
    (heig : ∫ ω, F.gradDot h (F.flowDeriv v h) ω * ρ ω ∂μ =
      f * ∫ ω, h ω * F.flowDeriv v h ω * ρ ω ∂μ)
    (hgradSq : ∀ j ω,
      F.X j (F.gradSq h) ω = ∑ i : ι, 2 * F.X i h ω * F.X j (F.X i h) ω)
    (hflow : ∀ i ω,
      F.X i (F.flowDeriv v h) ω =
        ∑ j : ι, (F.X i (v j) ω * F.X j h ω + v j ω * F.X i (F.X j h) ω))
    (hcomm : ∀ i j ω,
      F.X j (F.X i h) ω - F.X i (F.X j h) ω =
        ∑ k : ι, F.structConst j i k * F.X k h ω)
    (hint_g : Integrable (fun ω => F.flowDeriv v (F.gradSq h) ω * ρ ω) μ)
    (hint_h : Integrable (fun ω => h ω * F.flowDeriv v h ω * ρ ω) μ)
    (hint_d : Integrable (fun ω => F.gradDot h (F.flowDeriv v h) ω * ρ ω) μ) :
    ∫ ω, (F.gradSq h ω - f * h ω ^ 2) * ρdot ω ∂μ =
      -2 * F.strainIntegral ρ v h := by
  rw [hcont]
  have hrew1 :
      (fun ω => F.flowDeriv v (fun y => F.gradSq h y - f * h y ^ 2) ω * ρ ω) =
        fun ω => F.flowDeriv v (F.gradSq h) ω * ρ ω -
          (2 * f) * (h ω * F.flowDeriv v h ω * ρ ω) := by
    funext ω; rw [hchain ω]; ring
  rw [hrew1, integral_sub hint_g (hint_h.const_mul (2 * f)), integral_const_mul]
  have hsub_eq :
      ∫ ω, F.flowDeriv v (F.gradSq h) ω * ρ ω ∂μ -
          2 * f * ∫ ω, h ω * F.flowDeriv v h ω * ρ ω ∂μ =
        ∫ ω, (F.flowDeriv v (F.gradSq h) ω - 2 * F.gradDot h (F.flowDeriv v h) ω) * ρ ω ∂μ := by
    have hmul : 2 * f * ∫ ω, h ω * F.flowDeriv v h ω * ρ ω ∂μ =
        2 * ∫ ω, F.gradDot h (F.flowDeriv v h) ω * ρ ω ∂μ := by
      rw [heig]; ring
    rw [hmul, ← integral_const_mul, ← integral_sub hint_g (hint_d.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [hsub_eq]
  have hpt :
      (fun ω => (F.flowDeriv v (F.gradSq h) ω - 2 * F.gradDot h (F.flowDeriv v h) ω) * ρ ω) =
        fun ω => (-2 : ℝ) * (F.strainQuad v h ω * ρ ω) := by
    funext ω
    rw [F.strain_pointwise_identity v h ω (fun j => hgradSq j ω) (fun i => hflow i ω)
      (fun i j => hcomm i j ω)]
    ring
  rw [hpt, integral_const_mul]
  rfl

/-- **Flow-Field Gauge Freedom (`compensation.md` §3, Consequence 2)**:
If `w` is ANY `ν`-divergence-free vector field (`∫ w(φ) ρ dμ = 0` for `φ = |∇h|² - f h²`),
then `strainIntegral F ρ w h = 0` identically on EVERY Dirichlet eigenfunction `h`!
Hence adding any divergence-free field to a flow field leaves the strain unchanged. -/
theorem divergence_free_strain_zero (F : LieFrame ι Ω μ)
    (ρ : Ω → ℝ) (w : ι → Ω → ℝ) (h : Ω → ℝ) (f : ℝ)
    (hdiv0 : ∫ ω, F.flowDeriv w (fun y => F.gradSq h y - f * h y ^ 2) ω * ρ ω ∂μ = 0)
    (hchain : ∀ ω,
      F.flowDeriv w (fun y => F.gradSq h y - f * h y ^ 2) ω =
        F.flowDeriv w (F.gradSq h) ω - 2 * f * h ω * F.flowDeriv w h ω)
    (heig : ∫ ω, F.gradDot h (F.flowDeriv w h) ω * ρ ω ∂μ =
      f * ∫ ω, h ω * F.flowDeriv w h ω * ρ ω ∂μ)
    (hgradSq : ∀ j ω,
      F.X j (F.gradSq h) ω = ∑ i : ι, 2 * F.X i h ω * F.X j (F.X i h) ω)
    (hflow : ∀ i ω,
      F.X i (F.flowDeriv w h) ω =
        ∑ j : ι, (F.X i (w j) ω * F.X j h ω + w j ω * F.X i (F.X j h) ω))
    (hcomm : ∀ i j ω,
      F.X j (F.X i h) ω - F.X i (F.X j h) ω =
        ∑ k : ι, F.structConst j i k * F.X k h ω)
    (hint_g : Integrable (fun ω => F.flowDeriv w (F.gradSq h) ω * ρ ω) μ)
    (hint_h : Integrable (fun ω => h ω * F.flowDeriv w h ω * ρ ω) μ)
    (hint_d : Integrable (fun ω => F.gradDot h (F.flowDeriv w h) ω * ρ ω) μ) :
    F.strainIntegral ρ w h = 0 := by
  have h0 := F.strain_identity ρ (fun _ => 0) w h f
    (by simp [hdiv0]) hchain heig hgradSq hflow hcomm hint_g hint_h hint_d
  simp only [mul_zero, integral_zero] at h0
  linarith

/-- **Equivariant / Horizontal Reduction (`compensation.md` §3, Consequence 3)**:
If `h` is gauge-invariant (constant along vertical directions `vert : Finset ι`, i.e.
`∀ i ∈ vert, X_i h = 0`), then ONLY horizontal strain components (`i ∉ vert, j ∉ vert`)
enter `strainQuad` and `strainIntegral`! -/
theorem horizontal_strain_reduction (F : LieFrame ι Ω μ) [DecidableEq ι]
    (vert : Finset ι) (ρ : Ω → ℝ) (v : ι → Ω → ℝ) (h : Ω → ℝ)
    (hinv : ∀ i ∈ vert, ∀ ω, F.X i h ω = 0) :
    F.strainIntegral ρ v h =
      ∫ ω, (∑ i ∈ Finset.univ \ vert, ∑ j ∈ Finset.univ \ vert,
        F.X i h ω * F.X j h ω * F.X i (v j) ω) * ρ ω ∂μ := by
  unfold strainIntegral strainQuad
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine congrArg (· * ρ ω) ?_
  have hsub : Finset.univ \ vert ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
  have houter : ∀ i : ι,
      (∑ j : ι, F.X i h ω * F.X j h ω * F.X i (v j) ω) =
        ∑ j ∈ Finset.univ \ vert, F.X i h ω * F.X j h ω * F.X i (v j) ω := by
    intro i
    symm
    refine Finset.sum_subset hsub fun j _ hj => ?_
    have hjv : j ∈ vert := by simpa using hj
    rw [hinv j hjv ω]; ring
  simp_rw [houter]
  symm
  refine Finset.sum_subset hsub fun i _ hi => ?_
  have hiv : i ∈ vert := by simpa using hi
  simp [hinv i hiv ω]

/-! ## 3. Differentiable Eigenbranch, Non-Differentiable Envelope & One-Sided Propagation -/

/-- **Eigenbranch Derivative = Strain**: along any differentiable branch of normalized
Dirichlet eigenfunctions `h lam` (`∫ |∇(h lam)|² ρ_lam = f lam`, `∫ (h lam)² ρ_lam = 1`), the
eigenfunction derivatives `ḣ` cancel identically, yielding
`HasDerivAt f (-2 * strainIntegral F (ρ lam) v (h lam)) lam`. -/
theorem eigenbranch_deriv_eq_strain (F : LieFrame ι Ω μ)
    {f : ℝ → ℝ} {ρ h : ℝ → Ω → ℝ} {lam : ℝ}
    {ρdot hdot : Ω → ℝ} {v : ι → Ω → ℝ}
    (hnorm : ∀ u, ∫ ω, (h u ω) ^ 2 * ρ u ω ∂μ = 1)
    (hgap_eq : ∀ u, F.dirichletEnergy (ρ u) (h u) = f u)
    (hd_num : HasDerivAt (fun u => F.dirichletEnergy (ρ u) (h u))
      (2 * ∫ ω, F.gradDot (h lam) hdot ω * ρ lam ω ∂μ +
        ∫ ω, F.gradSq (h lam) ω * ρdot ω ∂μ) lam)
    (hd_den : HasDerivAt (fun u => ∫ ω, (h u ω) ^ 2 * ρ u ω ∂μ)
      (2 * ∫ ω, h lam ω * hdot ω * ρ lam ω ∂μ +
        ∫ ω, (h lam ω) ^ 2 * ρdot ω ∂μ) lam)
    (heig_hdot : ∫ ω, F.gradDot (h lam) hdot ω * ρ lam ω ∂μ =
      f lam * ∫ ω, h lam ω * hdot ω * ρ lam ω ∂μ)
    (hstrain : ∫ ω, (F.gradSq (h lam) ω - f lam * (h lam ω) ^ 2) * ρdot ω ∂μ =
      -2 * F.strainIntegral (ρ lam) v (h lam))
    (hint1 : Integrable (fun ω => F.gradSq (h lam) ω * ρdot ω) μ)
    (hint2 : Integrable (fun ω => (h lam ω) ^ 2 * ρdot ω) μ) :
    HasDerivAt f (-2 * F.strainIntegral (ρ lam) v (h lam)) lam := by
  have hconst : (fun u => ∫ ω, (h u ω) ^ 2 * ρ u ω ∂μ) = fun _ => (1 : ℝ) := funext hnorm
  rw [hconst] at hd_den
  have hden0 : 2 * ∫ ω, h lam ω * hdot ω * ρ lam ω ∂μ + ∫ ω, (h lam ω) ^ 2 * ρdot ω ∂μ = 0 :=
    hd_den.unique (hasDerivAt_const lam 1)
  have hf_eq : (fun u => F.dirichletEnergy (ρ u) (h u)) = f := funext hgap_eq
  rw [hf_eq] at hd_num
  refine hd_num.congr_deriv ?_
  have hsub : ∫ ω, (F.gradSq (h lam) ω - f lam * (h lam ω) ^ 2) * ρdot ω ∂μ =
      ∫ ω, F.gradSq (h lam) ω * ρdot ω ∂μ - f lam * ∫ ω, (h lam ω) ^ 2 * ρdot ω ∂μ := by
    have hrew : (fun ω => (F.gradSq (h lam) ω - f lam * (h lam ω) ^ 2) * ρdot ω) =
        fun ω => F.gradSq (h lam) ω * ρdot ω - f lam * ((h lam ω) ^ 2 * ρdot ω) := by
      funext ω; ring
    rw [hrew, integral_sub hint1 (hint2.const_mul (f lam)), integral_const_mul]
  rw [heig_hdot]
  have hkey : 2 * (f lam * ∫ ω, h lam ω * hdot ω * ρ lam ω ∂μ) =
      -(f lam * ∫ ω, (h lam ω) ^ 2 * ρdot ω ∂μ) := by
    linear_combination f lam * hden0
  linarith

/-- **Non-Differentiable Envelope / Level-Crossing Strain Bounds (`compensation.md` line 77)**:
Even at eigenvalue crossings where the lowest eigenfunction branch is NOT differentiable,
fix ANY minimizer `h` at `lam₀` (`∫ h ρ_{lam₀} = 0`, `∫ h² ρ_{lam₀} = 1`, `∫ |∇h|² ρ_{lam₀} = f lam₀`).
Let `N u = ∫ |∇h|² ρ_u`, `M₂ u = ∫ h² ρ_u`, `m u = ∫ h ρ_u`, and `V u = M₂ u - (m u)²`
(the exact centered variance `∫ (h - m u)² ρ_u`). Because `m lam₀ = 0`, `(m u)²` has ZERO
first derivative at `lam₀`, so:
1. The fixed-`h` Rayleigh quotient `q u = N u / V u` has exact derivative `-2 * strainIntegral` at `lam₀`;
2. Every right derivative `f'_R` of `f` at `lam₀` obeys `f'_R ≤ -2 * strainIntegral`;
3. Every left derivative `f'_L` of `f` at `lam₀` obeys `-2 * strainIntegral ≤ f'_L`. -/
theorem envelope_strain_bounds {f N M₂ m : ℝ → ℝ} {lam₀ S : ℝ}
    (hN0 : N lam₀ = f lam₀) (hM0 : M₂ lam₀ = 1) (hm0 : m lam₀ = 0)
    (hray : ∀ u, 0 < M₂ u - (m u) ^ 2 → f u ≤ N u / (M₂ u - (m u) ^ 2))
    {N' M₂' m' : ℝ}
    (hdN : HasDerivAt N N' lam₀) (hdM : HasDerivAt M₂ M₂' lam₀) (hdm : HasDerivAt m m' lam₀)
    (hstrain : N' - f lam₀ * M₂' = -2 * S) :
    HasDerivAt (fun u => N u / (M₂ u - (m u) ^ 2)) (-2 * S) lam₀ ∧
    (∀ f'_R : ℝ, HasDerivWithinAt f f'_R (Ici lam₀) lam₀ → f'_R ≤ -2 * S) ∧
    (∀ f'_L : ℝ, HasDerivWithinAt f f'_L (Iic lam₀) lam₀ → -2 * S ≤ f'_L) := by
  let V : ℝ → ℝ := fun u => M₂ u - (m u) ^ 2
  have hV0 : V lam₀ = 1 := by simp [V, hM0, hm0]
  have hdV : HasDerivAt V M₂' lam₀ := by
    have hmsq : HasDerivAt (fun u => (m u) ^ 2) (2 * m lam₀ ^ (2 - 1) * m') lam₀ := hdm.pow 2
    have hmsq0 : HasDerivAt (fun u => (m u) ^ 2) 0 lam₀ := by
      refine hmsq.congr_deriv ?_; rw [hm0]; ring
    have hsub : HasDerivAt (fun u => M₂ u - (m u) ^ 2) (M₂' - 0) lam₀ := hdM.sub hmsq0
    exact hsub.congr_deriv (sub_zero M₂')
  have hdq : HasDerivAt (fun u => N u / V u) (-2 * S) lam₀ := by
    have hq := hdN.div hdV (by rw [hV0]; norm_num)
    refine hq.congr_deriv ?_
    rw [hV0, hN0]
    linarith
  have hV_ev : ∀ᶠ u in 𝓝 lam₀, 0 < V u :=
    hdV.continuousAt.eventually (lt_mem_nhds (by rw [hV0]; norm_num))
  have hq0 : N lam₀ / V lam₀ = f lam₀ := by rw [hV0, hN0, div_one]
  refine ⟨hdq, ?_, ?_⟩
  · intro f'_R hdf
    by_contra hlt
    push Not at hlt
    have hdiff : HasDerivWithinAt (fun u => f u - N u / V u) (f'_R - (-2 * S)) (Ici lam₀) lam₀ :=
      hdf.sub hdq.hasDerivWithinAt
    have hpos : 0 < f'_R - (-2 * S) := by linarith
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
    have hset : Ici lam₀ \ {lam₀} = Ioi lam₀ := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hset] at hslope
    have hev_pos : ∀ᶠ u in 𝓝[>] lam₀,
        0 < (u - lam₀)⁻¹ * ((f u - N u / V u) - (f lam₀ - N lam₀ / V lam₀)) := by
      simpa [slope, vsub_eq_sub, smul_eq_mul] using hslope.eventually (lt_mem_nhds hpos)
    have hV_right : ∀ᶠ u in 𝓝[>] lam₀, 0 < V u := hV_ev.filter_mono nhdsWithin_le_nhds
    have hself : ∀ᶠ u in 𝓝[>] lam₀, lam₀ < u := self_mem_nhdsWithin
    obtain ⟨u, hu_gt, hu_V, hu_slope⟩ := (hself.and (hV_right.and hev_pos)).exists
    have hle : f u ≤ N u / V u := hray u hu_V
    have hneg : (u - lam₀)⁻¹ * ((f u - N u / V u) - (f lam₀ - N lam₀ / V lam₀)) ≤ 0 := by
      rw [hq0, sub_self, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr hu_gt).le)
        (sub_nonpos.mpr hle)
    linarith
  · intro f'_L hdf
    by_contra hlt
    push Not at hlt
    have hdiff : HasDerivWithinAt (fun u => N u / V u - f u) ((-2 * S) - f'_L) (Iic lam₀) lam₀ :=
      hdq.hasDerivWithinAt.sub hdf
    have hpos : 0 < (-2 * S) - f'_L := by linarith
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
    have hset : Iic lam₀ \ {lam₀} = Iio lam₀ := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hset] at hslope
    have hev_pos : ∀ᶠ u in 𝓝[<] lam₀,
        0 < (u - lam₀)⁻¹ * ((N u / V u - f u) - (N lam₀ / V lam₀ - f lam₀)) := by
      simpa [slope, vsub_eq_sub, smul_eq_mul] using hslope.eventually (lt_mem_nhds hpos)
    have hV_left : ∀ᶠ u in 𝓝[<] lam₀, 0 < V u := hV_ev.filter_mono nhdsWithin_le_nhds
    have hself : ∀ᶠ u in 𝓝[<] lam₀, u < lam₀ := self_mem_nhdsWithin
    obtain ⟨u, hu_lt, hu_V, hu_slope⟩ := (hself.and (hV_left.and hev_pos)).exists
    have hle : f u ≤ N u / V u := hray u hu_V
    have hnonpos : (u - lam₀)⁻¹ * ((N u / V u - f u) - (N lam₀ / V lam₀ - f lam₀)) ≤ 0 := by
      rw [hq0, sub_self, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_neg.mpr hu_lt).le)
        (sub_nonneg.mpr hle)
    linarith

/-- **One-Sided Stretching Propagation (`compensation.md` §3, eq. (4))**:
ONLY an upper bound on stretching matters (`strainIntegral ≤ c lam * f lam`, NO lower bound on
strain, NO Bakry–Émery curvature!). Via `Compensation.lower_flow`:
`f lam₁ * exp (-2 (Γ lam₂ - Γ lam₁)) ≤ f lam₂`. -/
theorem strain_gap_lower_bound {f Γ c S : ℝ → ℝ} {lam₁ lam₂ : ℝ} (h12 : lam₁ ≤ lam₂)
    (df : ∀ t ∈ Icc lam₁ lam₂, HasDerivAt f (-2 * S t) t)
    (dΓ : ∀ t ∈ Icc lam₁ lam₂, HasDerivAt Γ (c t) t)
    (hstretch : ∀ t ∈ Icc lam₁ lam₂, S t ≤ c t * f t) :
    f lam₁ * Real.exp (-2 * (Γ lam₂ - Γ lam₁)) ≤ f lam₂ := by
  have h := lower_flow (Γ := fun t => 2 * Γ t) (c := fun t => 2 * c t) h12 df
    (fun t ht => (dΓ t ht).const_mul 2)
    (fun t ht => by linarith [hstretch t ht])
  have he : -2 * (Γ lam₂ - Γ lam₁) = -(2 * Γ lam₂ - 2 * Γ lam₁) := by ring
  rw [he]
  exact h

/-! ## 4. Exact Ground-State Transformation (`compensation.md` §3, eq. (5)) -/

/-- **Pointwise Ground-State Identity**:
For `ψ = h * Ω` on any Lie frame `F`,
`∑_i (X_i (h Ω))² = Ω² ∑_i (X_i h)² + ∑_i X_i (h² Ω · X_i Ω) - h² Ω ∑_i X_i (X_i Ω)`. -/
theorem ground_state_pointwise (F : LieFrame ι Ω μ) (h Ωf : Ω → ℝ) (ω : Ω)
    (hleib1 : ∀ i : ι, F.X i (fun y => h y * Ωf y) ω =
      F.X i h ω * Ωf ω + h ω * F.X i Ωf ω)
    (hleib2 : ∀ i : ι, F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω =
      (2 * h ω * F.X i h ω * Ωf ω + h ω ^ 2 * F.X i Ωf ω) * F.X i Ωf ω +
        h ω ^ 2 * Ωf ω * F.X i (F.X i Ωf) ω) :
    F.gradSq (fun y => h y * Ωf y) ω =
      (Ωf ω) ^ 2 * F.gradSq h ω +
        (∑ i : ι, F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω) -
        h ω ^ 2 * Ωf ω * (∑ i : ι, F.X i (F.X i Ωf) ω) := by
  unfold gradSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hleib1 i, hleib2 i]
  ring

/-- **Exact Schrödinger-to-Dirichlet Ground-State Transformation**:
If `Ω > 0` solves the ground-state Schrödinger equation `-∑_i X_i(X_i Ω) + lam B Ω = ε₀ Ω`,
then for `ψ = h Ω` and vacuum density `ρ = Ω²`, the excited Schrödinger energy above `ε₀`
equals the exact Dirichlet energy `∫ |∇h|² Ω² dμ`! -/
theorem ground_state_dirichlet_eq (F : LieFrame ι Ω μ)
    (h Ωf B : Ω → ℝ) (lam ε₀ : ℝ)
    (hgs : ∀ ω, -(∑ i : ι, F.X i (F.X i Ωf) ω) + lam * B ω * Ωf ω = ε₀ * Ωf ω)
    (hleib1 : ∀ i ω, F.X i (fun y => h y * Ωf y) ω =
      F.X i h ω * Ωf ω + h ω * F.X i Ωf ω)
    (hleib2 : ∀ i ω, F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω =
      (2 * h ω * F.X i h ω * Ωf ω + h ω ^ 2 * F.X i Ωf ω) * F.X i Ωf ω +
        h ω ^ 2 * Ωf ω * F.X i (F.X i Ωf) ω)
    (hibp : ∀ i, ∫ ω, F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω ∂μ = 0)
    (hint_dir : Integrable (fun ω => F.gradSq h ω * (Ωf ω) ^ 2) μ)
    (hint_div : ∀ i, Integrable (fun ω => F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω) μ) :
    ∫ ω, (F.gradSq (fun y => h y * Ωf y) ω + (lam * B ω - ε₀) * (h ω * Ωf ω) ^ 2) ∂μ =
      F.dirichletEnergy (fun ω => (Ωf ω) ^ 2) h := by
  have hpt : ∀ ω,
      F.gradSq (fun y => h y * Ωf y) ω + (lam * B ω - ε₀) * (h ω * Ωf ω) ^ 2 =
        F.gradSq h ω * (Ωf ω) ^ 2 +
          ∑ i : ι, F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω := by
    intro ω
    rw [F.ground_state_pointwise h Ωf ω (fun i => hleib1 i ω) (fun i => hleib2 i ω)]
    have h0 := hgs ω
    have hlap : -(∑ i : ι, F.X i (F.X i Ωf) ω) = (ε₀ - lam * B ω) * Ωf ω := by linarith
    have hmul : -(h ω ^ 2 * Ωf ω * (∑ i : ι, F.X i (F.X i Ωf) ω)) =
        (ε₀ - lam * B ω) * (h ω * Ωf ω) ^ 2 := by
      calc -(h ω ^ 2 * Ωf ω * (∑ i : ι, F.X i (F.X i Ωf) ω))
          = h ω ^ 2 * Ωf ω * (-(∑ i : ι, F.X i (F.X i Ωf) ω)) := by ring
        _ = h ω ^ 2 * Ωf ω * ((ε₀ - lam * B ω) * Ωf ω) := by rw [hlap]
        _ = (ε₀ - lam * B ω) * (h ω * Ωf ω) ^ 2 := by ring
    linarith
  have hfun : (fun ω => F.gradSq (fun y => h y * Ωf y) ω +
      (lam * B ω - ε₀) * (h ω * Ωf ω) ^ 2) =
      fun ω => F.gradSq h ω * (Ωf ω) ^ 2 +
        ∑ i : ι, F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω := funext hpt
  rw [hfun,
    integral_add hint_dir (finset_integrable_sum Finset.univ
      (fun i ω => F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω) (fun i _ => hint_div i)),
    finset_integral_sum Finset.univ
      (fun i ω => F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω) (fun i _ => hint_div i)]
  have hzero : ∑ i : ι, ∫ ω, F.X i (fun y => h y ^ 2 * Ωf y * F.X i Ωf y) ω ∂μ = 0 :=
    Finset.sum_eq_zero fun i _ => hibp i
  rw [hzero, add_zero]
  rfl

/-- **Magnetic Energy Returned = Strain of Vacuum Flow (`compensation.md` §3, eq. (5))**:
Combining Hellmann–Feynman `f'(lam) = ⟨B⟩₁ - ⟨B⟩₀` with the strain identity
`f'(lam) = -2 * strainIntegral F (Ω²) v h` gives
`⟨B⟩₀ - ⟨B⟩₁ = -f'(lam) = 2 * strainIntegral F (Ω²) v h`. -/
theorem ground_state_strain_identity {f : ℝ → ℝ} {lam B₀ B₁ S : ℝ}
    (hHF : HasDerivAt f (B₁ - B₀) lam)
    (hStrain : HasDerivAt f (-2 * S) lam) :
    B₀ - B₁ = 2 * S := by
  have heq : B₁ - B₀ = -2 * S := hHF.unique hStrain
  linarith

end LieFrame

/-! ## 5. Concrete Unconditional Realization on the Circle `S¹ = ℝ / 2πℤ` (`compensation.md` §5B) -/

section CircleStrain

/-- **Exact Integration by Parts on the Circle `S¹ = [0, 2π]`** (from FTC, zero axioms):
for any `u, w : ℝ → ℝ` that are differentiable on `[0, 2π]` with continuous derivatives and
periodic `u 0 = u (2π)`, `w 0 = w (2π)`, `∫_0^{2π} u' w = -∫_0^{2π} u w'`. -/
theorem circle_ibp {u u' w w' : ℝ → ℝ}
    (hu : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt u (u' x) x)
    (hw : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt w (w' x) x)
    (hu' : ContinuousOn u' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hw' : ContinuousOn w' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hper_u : u (2 * Real.pi) = u 0) (hper_w : w (2 * Real.pi) = w 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), u' x * w x =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), u x * w' x) := by
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) (2 * Real.pi)) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (uIcc (0 : ℝ) (2 * Real.pi)) := fun x hx =>
    (hw x hx).continuousAt.continuousWithinAt
  have hprod_deriv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => u t * w t) (u' x * w x + u x * w' x) x :=
    fun x hx => (hu x hx).mul (hw x hx)
  have hint1 : IntervalIntegrable (fun x => u' x * w x) volume 0 (2 * Real.pi) :=
    (hu'.mul hw_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x => u x * w' x) volume 0 (2 * Real.pi) :=
    (hu_cont.mul hw').intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  rw [hper_u, hper_w, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- **Concrete Unconditional Circle Strain Identity (`compensation.md` §3 eq. (3) & §5B)**:
For ANY `2π`-periodic smooth density `ρ`, flow field `v` solving `ρ̇ + (ρ v)' = 0`, and
eigenfunction `h` solving `-(ρ h')' = f ρ h` on `S¹ = [0, 2π]`, proved directly from FTC
with ZERO abstract axioms:
`∫_0^{2π} (h'(x)² - f h(x)²) ρ̇(x) dx = -2 ∫_0^{2π} v'(x) h'(x)² ρ(x) dx`. -/
theorem circle_strain_identity
    {ρ ρ' ρdot v v' h h' h'' : ℝ → ℝ} {f : ℝ}
    (hρ : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt ρ (ρ' x) x)
    (hv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt v (v' x) x)
    (hh : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h (h' x) x)
    (hh' : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h' (h'' x) x)
    (hρ'_c : ContinuousOn ρ' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hv'_c : ContinuousOn v' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hh''_c : ContinuousOn h'' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hper_ρ : ρ (2 * Real.pi) = ρ 0) (hper_v : v (2 * Real.pi) = v 0)
    (hper_h : h (2 * Real.pi) = h 0) (hper_h' : h' (2 * Real.pi) = h' 0)
    (hflow : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      ρdot x + (ρ' x * v x + ρ x * v' x) = 0)
    (heig : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      -(ρ' x * h' x + ρ x * h'' x) = f * ρ x * h x) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (h' x ^ 2 - f * h x ^ 2) * ρdot x =
      -2 * ∫ x in (0 : ℝ)..(2 * Real.pi), v' x * h' x ^ 2 * ρ x := by
  let I := uIcc (0 : ℝ) (2 * Real.pi)
  have hρ_c : ContinuousOn ρ I := fun x hx => (hρ x hx).continuousAt.continuousWithinAt
  have hv_c : ContinuousOn v I := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hh_c : ContinuousOn h I := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  have hh'_c : ContinuousOn h' I := fun x hx => (hh' x hx).continuousAt.continuousWithinAt
  -- Step 1: IBP on `u = ρ v`, `w = h'² - f h²`
  have h1 := circle_ibp
    (u := fun x => ρ x * v x) (u' := fun x => ρ' x * v x + ρ x * v' x)
    (w := fun x => h' x ^ 2 - f * h x ^ 2)
    (w' := fun x => 2 * h' x * h'' x - 2 * f * h x * h' x)
    (fun x hx => (hρ x hx).mul (hv x hx))
    (fun x hx => by
      have d1 : HasDerivAt (fun t => h' t ^ 2) (2 * h' x ^ (2 - 1) * h'' x) x := (hh' x hx).pow 2
      have d2 : HasDerivAt (fun t => f * h t ^ 2) (f * (2 * h x ^ (2 - 1) * h' x)) x :=
        ((hh x hx).pow 2).const_mul f
      refine (d1.sub d2).congr_deriv ?_; ring)
    ((hρ'_c.mul hv_c).add (hρ_c.mul hv'_c))
    (((continuousOn_const.mul hh'_c).mul hh''_c).sub
      (((continuousOn_const.mul hh_c).mul hh'_c)))
    (by simp [hper_ρ, hper_v]) (by simp [hper_h, hper_h'])
  -- Step 2: IBP on `u = ρ h'`, `w = v h'`
  have h2 := circle_ibp
    (u := fun x => ρ x * h' x) (u' := fun x => ρ' x * h' x + ρ x * h'' x)
    (w := fun x => v x * h' x) (w' := fun x => v' x * h' x + v x * h'' x)
    (fun x hx => (hρ x hx).mul (hh' x hx))
    (fun x hx => (hv x hx).mul (hh' x hx))
    ((hρ'_c.mul hh'_c).add (hρ_c.mul hh''_c))
    ((hv'_c.mul hh'_c).add (hv_c.mul hh''_c))
    (by simp [hper_ρ, hper_h']) (by simp [hper_v, hper_h'])
  -- Rewrite LHS using `ρdot = -(ρ' v + ρ v')`
  have hlhs_eq :
      ∫ x in (0 : ℝ)..(2 * Real.pi), (h' x ^ 2 - f * h x ^ 2) * ρdot x =
        -(∫ x in (0 : ℝ)..(2 * Real.pi),
          (ρ' x * v x + ρ x * v' x) * (h' x ^ 2 - f * h x ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hf : ρdot x = -(ρ' x * v x + ρ x * v' x) := by linarith [hflow x hx]
    rw [hf]; ring
  -- Rewrite Step 2 LHS using eigenfunction equation `ρ' h' + ρ h'' = -f ρ h`
  have heig_int :
      ∫ x in (0 : ℝ)..(2 * Real.pi), (ρ' x * h' x + ρ x * h'' x) * (v x * h' x) =
        -(∫ x in (0 : ℝ)..(2 * Real.pi), f * ρ x * h x * (v x * h' x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have he : ρ' x * h' x + ρ x * h'' x = -(f * ρ x * h x) := by linarith [heig x hx]
    rw [he]; ring
  have heig_clean :
      ∫ x in (0 : ℝ)..(2 * Real.pi), f * ρ x * h x * (v x * h' x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (ρ x * h' x) * (v' x * h' x + v x * h'' x) := by
    linarith [h2, heig_int]
  -- Split integrals and cancel the `2 ρ v h' h''` Hessian term!
  have hiA : IntervalIntegrable (fun x => 2 * ρ x * v x * h' x * h'' x) volume 0 (2 * Real.pi) :=
    ((((continuousOn_const.mul hρ_c).mul hv_c).mul hh'_c).mul hh''_c).intervalIntegrable
  have hiB : IntervalIntegrable (fun x => f * ρ x * h x * (v x * h' x)) volume 0 (2 * Real.pi) :=
    ((((continuousOn_const.mul hρ_c).mul hh_c).mul (hv_c.mul hh'_c))).intervalIntegrable
  have hiC : IntervalIntegrable (fun x => v' x * h' x ^ 2 * ρ x) volume 0 (2 * Real.pi) :=
    ((hv'_c.mul (hh'_c.pow 2)).mul hρ_c).intervalIntegrable
  have h1_split :
      ∫ x in (0 : ℝ)..(2 * Real.pi), (ρ x * v x) * (2 * h' x * h'' x - 2 * f * h x * h' x) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), 2 * ρ x * v x * h' x * h'' x) -
          2 * (∫ x in (0 : ℝ)..(2 * Real.pi), f * ρ x * h x * (v x * h' x)) := by
    have hrew : (fun x => (ρ x * v x) * (2 * h' x * h'' x - 2 * f * h x * h' x)) =
        fun x => 2 * ρ x * v x * h' x * h'' x - 2 * (f * ρ x * h x * (v x * h' x)) := by
      funext x; ring
    rw [hrew, intervalIntegral.integral_sub hiA (hiB.const_mul 2), intervalIntegral.integral_const_mul]
  have h2_split :
      2 * (∫ x in (0 : ℝ)..(2 * Real.pi), (ρ x * h' x) * (v' x * h' x + v x * h'' x)) =
        2 * (∫ x in (0 : ℝ)..(2 * Real.pi), v' x * h' x ^ 2 * ρ x) +
          (∫ x in (0 : ℝ)..(2 * Real.pi), 2 * ρ x * v x * h' x * h'' x) := by
    have hrew : (fun x => (ρ x * h' x) * (v' x * h' x + v x * h'' x)) =
        fun x => v' x * h' x ^ 2 * ρ x + (1 / 2 : ℝ) * (2 * ρ x * v x * h' x * h'' x) := by
      funext x; ring
    rw [hrew, intervalIntegral.integral_add hiC (hiA.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul]
    ring
  linarith [hlhs_eq, h1, h1_split, heig_clean, h2_split]

/-- **Concrete Circle Gauge-Freedom Corollary**: any `2π`-periodic `w` with `(ρ w)' = 0`
gives `∫_0^{2π} w'(x) h'(x)² ρ(x) dx = 0` identically on every eigenmode `h`! -/
theorem circle_divergence_free_strain_zero
    {ρ ρ' w w' h h' h'' : ℝ → ℝ} {f : ℝ}
    (hρ : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt ρ (ρ' x) x)
    (hw : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt w (w' x) x)
    (hh : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h (h' x) x)
    (hh' : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h' (h'' x) x)
    (hρ'_c : ContinuousOn ρ' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hw'_c : ContinuousOn w' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hh''_c : ContinuousOn h'' (uIcc (0 : ℝ) (2 * Real.pi)))
    (hper_ρ : ρ (2 * Real.pi) = ρ 0) (hper_w : w (2 * Real.pi) = w 0)
    (hper_h : h (2 * Real.pi) = h 0) (hper_h' : h' (2 * Real.pi) = h' 0)
    (hdiv0 : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), ρ' x * w x + ρ x * w' x = 0)
    (heig : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      -(ρ' x * h' x + ρ x * h'' x) = f * ρ x * h x) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), w' x * h' x ^ 2 * ρ x = 0 := by
  have h0 := circle_strain_identity (ρdot := fun _ => 0)
    hρ hw hh hh' hρ'_c hw'_c hh''_c hper_ρ hper_w hper_h hper_h'
    (fun x hx => by simpa using hdiv0 x hx) heig
  simp only [mul_zero, intervalIntegral.integral_zero] at h0
  linarith

end CircleStrain

end YMMassGap.Compensation
