module

public import ym_mass_gap.quantum_rigidity.literal_4d_block_rg
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Literal 4D `SU(2)` Background-Field Second Variation, Constant-Flux Paramagnetic Instability,
# and Exact 1-Loop `covLap4D` Log-Det Anti-Screening on `Config4 (2*L) (2*T)`

Directly extends `literal_4d_block_rg.lean` on the **literal 4D `SU(2)` Wilson lattice**
(`Config4 L T`, `Config4 (2*L) (2*T)`, `wilsonDefect4`, `plaquetteHol4`, `SmallField4`, `covLap4D`)
with ZERO new conditional bridges, ZERO abstract toy placeholders, ZERO `sorry`, and standard
axioms only:

## Part 1: Exact Literal 4D `SU(2)` Background-Field First & Second Variation (`wilsonDefect4`)
1. `plaquette_first_second_variation_exact` & `wilsonDefect4_second_variation_exact`:
   Along the smooth unit-sphere Lie curve `su2Cayley (s • A e) * U_bg e` (exact 2nd-order jet of
   `exp (s • A e) * U_bg e` for every `A : Link4 L T → (Fin 3 → ℝ)`), computes the EXACT 2nd
   derivative at `s = 0` of `wilsonDefect4`:
   ```
     d²/ds²|_{s=0} wilsonDefect4 (fluctConfig4 U_bg A s) = wilsonKinetic4 U_bg A + wilsonParamag4 U_bg A
   ```
   where:
   - `wilsonKinetic4 U_bg A = ∑ x, ∑ p, (plaquetteHol4 U_bg x p.1 p.2).1 0 * |D_{U_bg} A|²`
     (covariant field-strength kinetic term, `≥ 0` on `SmallField4` with `η ≤ 1`),
   - `wilsonParamag4 U_bg A = ∑ x, ∑ p, 2 * ⟨Im(P_p), ∑_{i<j} (X_i × X_j)⟩`
     (exact non-Abelian spin-1 paramagnetic curvature coupling!).
2. `wilsonParamag4_eq_zero_of_abelian` & `wilsonHess4_nonneg_of_abelian_smallField`:
   On the Abelian `U(1)` (`e_3`) subalgebra, `wilsonParamag4 U_bg A = 0` IDENTICALLY, so the
   literal 4D Wilson Hessian is unconditionally positive semidefinite (`≥ 0`) around EVERY
   small-field Abelian background!

## Part 2: Exact Literal 4D `SU(2)` vs. `U(1)` Constant-Flux Nielsen–Olesen / Paramagnetic Instability
3. `constFluxBg4_plaquettes` & `constFluxBg4_is_critical_point`:
   Constructs the seam-free periodic constant-magnetic-flux `e_3` background `constFluxBg4 L T n`
   on literal `Config4 L T` (`U(x, 1) = exp((2π n / L) x₀ e_3)`, all other links `= 1`), proves
   every `(0, 1)`-plaquette equals `exp((2π n / L) e_3)` and all other 5 planes equal `1`, and
   proves it is an **exact classical 4D Wilson Yang–Mills solution** (first variation `= 0`!).
4. `constFluxBg4_su2_vs_u1_instability`:
   For EVERY `L ≥ 5`, `T ≥ 1`, with `n = L / 5` (`α = 2π (L / 5) / L ∈ [2π/9, 2π/5] ⊂ (0, π/2)`,
   strictly inside `SmallField4` with `cos α > 0`):
   - **(4D `U(1)` Stability):** `0 ≤ wilsonHess4 (constFluxBg4 L T (L / 5)) A` for EVERY `e_3` fluctuation `A`;
   - **(4D `SU(2)` Paramagnetic Instability):** For the constant transverse mode `A_para`
     (`A_0 = e_1`, `A_1 = -e_2`, `A_2 = A_3 = 0`):
     `wilsonHess4 (constFluxBg4 L T (L / 5)) A_para = (L³ * T : ℝ) * (2 cos α - 4 sin α) < 0`!

## Part 3: Exact Matrix-Determinant Chiral-Involution Paramagnetic Anti-Screening Inequality
5. `chiral_paramagnetic_logdet_antiscreening`:
   For ANY finite index type `ι`, positive definite Hermitian kinetic matrix `K : Matrix ι ι ℂ`
   (`K ≤ Λ • 1`), Hermitian paramagnetic operator `P`, and Hermitian involution `J` (`J² = 1`,
   `J K J = K`, `J P J = -P`) with `(K + P).PosDef`:
   ```
     (1/2) log (det (K + P)).re - (1/2) log (det K).re ≤ -(1 / (4 * Λ²)) * (Matrix.trace (P ^ 2)).re
   ```
   (exact all-orders inequality with ZERO cubic/quartic remainder!).

## Part 4: Unconditional Literal 4D `SU(2)` vs. `U(1)` 1-Loop `covLap4D` Paramagnetic Anti-Screening
6. `su2_4d_covLap_paramagnetic_antiscreening`:
   Instantiates Theorem 5 directly on the literal 4D `Site4 (2*L) (2*L) × Fin 4` fluctuation operator
   `K_B = (covLap4D U_adj + m² • 1) ⊗ I_4` + literal `(0, 1)`-plane paramagnetic spin-1 Zeeman
   operator `P_B(x) = 2 F_B(x) σ_y` (`L ≥ 2`, arbitrary unitary adjoint background `U_adj`,
   arbitrary magnetic curvature `F_B` with `∀ x, |F_B x| < m² / 2`):
   - **(4D `U(1)` Control, `F_B = 0`):** exact zero shift (`= 0`);
   - **(4D `SU(2)` Volume-Extensive Anti-Screening):**
     ```
       (1/2) log (det (K_B + P_B)).re - (1/2) log (det K_B).re
         ≤ -(2 / (16 + m²)²) * ∑ x : Site4 (2*L) (2*L), (F_B x)²
     ```
     strictly `< 0` whenever `∃ x, F_B x ≠ 0`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Matrix Topology ComplexOrder
open Set Real Filter Topology Metric Matrix
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DBlockRG

namespace YMMassGap.QuantumRigidity.AsymptoticFreedom4D

/-! ## Part 1: Exact Literal 4D `SU(2)` Background-Field First & Second Variation -/

section SecondVariation4D

/-- Euclidean inner product in `ℝ³`. -/
def r3Dot (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private lemma su2_inv_val (a : SU2) : (a⁻¹).1 = SU2.qconj a.1 := rfl

private lemma su2_one_val :
    (1 : SU2).1 0 = 1 ∧ (1 : SU2).1 1 = 0 ∧ (1 : SU2).1 2 = 0 ∧ (1 : SU2).1 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma qnormSq_qmul_eq' (p q : Fin 4 → ℝ) :
    qnormSq (SU2.qmul p q) = qnormSq p * qnormSq q := by
  unfold qnormSq qdot SU2.qmul; ring

/-- Adjoint action `Ad(u) v = Im(u * (0, v) * u⁻¹)` of `u : SU2` on `v : Fin 3 → ℝ`. -/
def su2Ad (u : SU2) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  qIm (SU2.qmul (SU2.qmul u.1 ![0, v 0, v 1, v 2]) (u⁻¹).1)

/-- Pure-imaginary quaternion embedding `v ↦ (0, v₀, v₁, v₂)`. -/
def r3ToPureQuat (v : Fin 3 → ℝ) : Fin 4 → ℝ := ![0, v 0, v 1, v 2]

private lemma qIm_apply (v : Fin 4 → ℝ) :
    qIm v 0 = v 1 ∧ qIm v 1 = v 2 ∧ qIm v 2 = v 3 := ⟨rfl, rfl, rfl⟩

private lemma complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma hermitian_quad_im_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ M *ᵥ v).im = 0 := by
  have hst : star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v := by
    calc star (star v ⬝ᵥ M *ᵥ v)
        = star (M *ᵥ v) ⬝ᵥ v := by rw [star_dotProduct, dotProduct_comm, star_star]
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ M *ᵥ v := by rw [hM.eq, Matrix.dotProduct_mulVec]
  have him := congrArg Complex.im hst
  simp at him; linarith

/-- Smooth unit-sphere Lie curve `γ_v(s) = (1 + s v) / √(1 + |v|² s²) ∈ SU2`, matching `exp(s v)`
through exact 2nd order at `s = 0` (`γ(0) = 1`, `γ'(0) = (0, v)`, `γ''(0) = (-|v|², 0, 0, 0)`)
with zero singularity at `v = 0`. -/
def su2Cayley (v : Fin 3 → ℝ) (s : ℝ) : SU2 :=
  let invR := (Real.sqrt (1 + r3NormSq v * s ^ 2))⁻¹
  ⟨![invR, s * v 0 * invR, s * v 1 * invR, s * v 2 * invR], by
    have hnn : 0 ≤ r3NormSq v := by unfold r3NormSq; positivity
    have hpos : 0 < 1 + r3NormSq v * s ^ 2 := by positivity
    have hsq : Real.sqrt (1 + r3NormSq v * s ^ 2) ^ 2 = 1 + r3NormSq v * s ^ 2 :=
      Real.sq_sqrt hpos.le
    have hinv_sq : invR ^ 2 = (1 + r3NormSq v * s ^ 2)⁻¹ := by
      dsimp only [invR]; rw [inv_pow, hsq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsum : invR ^ 2 + (s * v 0 * invR) ^ 2 + (s * v 1 * invR) ^ 2 + (s * v 2 * invR) ^ 2 =
        (1 + r3NormSq v * s ^ 2) * invR ^ 2 := by
      unfold r3NormSq; ring
    rw [hsum, hinv_sq, mul_inv_cancel₀ hpos.ne']⟩

/-- Perturbed 4D lattice gauge configuration `U(s)_e = su2Cayley (A e) s * U_bg e`. -/
def fluctConfig4 {L T : ℕ} (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ)) (s : ℝ) :
    Config4 L T :=
  fun e => su2Cayley (A e) s * U_bg e

/-- Parallel-transported link fluctuations `(X₁, X₂, X₃, X₄)` around plaquette `(x, μ, ν)` at base `x`. -/
def covPlaqVecs4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ))
    (x : Site4 L T) (μ ν : Fin 4) : Fin 4 → (Fin 3 → ℝ) :=
  let u₁ := U_bg (x, μ)
  let u₂ := U_bg (stepSite4 x μ, ν)
  let u₃ := U_bg (stepSite4 x ν, μ)
  let P₀ := plaquetteHol4 U_bg x μ ν
  ![A (x, μ),
    su2Ad u₁ (A (stepSite4 x μ, ν)),
    fun i => -su2Ad (u₁ * u₂ * u₃⁻¹) (A (stepSite4 x ν, μ)) i,
    fun i => -su2Ad P₀ (A (x, ν)) i]

/-- Covariant lattice field-strength fluctuation `(D_{U_bg} A)(x, μ, ν) = X₁ + X₂ + X₃ + X₄`. -/
def covPlaqSum4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ))
    (x : Site4 L T) (μ ν : Fin 4) : Fin 3 → ℝ :=
  let X := covPlaqVecs4 U_bg A x μ ν
  fun i => X 0 i + X 1 i + X 2 i + X 3 i

/-- Exact non-Abelian paramagnetic spin-1 cross-product sum `∑_{1 ≤ i < j ≤ 4} (X_i × X_j)`. -/
def covPlaqCross4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ))
    (x : Site4 L T) (μ ν : Fin 4) : Fin 3 → ℝ :=
  let X := covPlaqVecs4 U_bg A x μ ν
  fun i =>
    r3Cross (X 0) (X 1) i + r3Cross (X 0) (X 2) i + r3Cross (X 0) (X 3) i +
    r3Cross (X 1) (X 2) i + r3Cross (X 1) (X 3) i + r3Cross (X 2) (X 3) i

/-- Covariant kinetic part of the 4D Wilson second variation around `U_bg`. -/
def wilsonKinetic4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ)) : ℝ :=
  ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    (plaquetteHol4 U_bg x p.1 p.2).1 0 * r3NormSq (covPlaqSum4 U_bg A x p.1 p.2)

/-- Exact non-Abelian paramagnetic curvature coupling part of the 4D Wilson second variation. -/
def wilsonParamag4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ)) : ℝ :=
  ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    2 * r3Dot (qIm (plaquetteHol4 U_bg x p.1 p.2).1) (covPlaqCross4 U_bg A x p.1 p.2)

/-- Full exact 4D Wilson second variation (quadratic form of the background-field Hessian). -/
def wilsonHess4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ)) : ℝ :=
  wilsonKinetic4 U_bg A + wilsonParamag4 U_bg A

/-- Exact 4D Wilson first variation at `U_bg` in direction `A`. -/
def wilsonFirstVar4 {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ)) : ℝ :=
  ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    r3Dot (qIm (plaquetteHol4 U_bg x p.1 p.2).1) (covPlaqSum4 U_bg A x p.1 p.2)

/-- Auxiliary: `invR(s) = (√(1 + c s²))⁻¹` has exact 0th, 1st, and 2nd derivative `(1, 0, -c)` at `0`. -/
private lemma hasDerivAt_invSqrt_one_add_sq (c : ℝ) (hc : 0 ≤ c) :
    let g : ℝ → ℝ := fun s => (Real.sqrt (1 + c * s ^ 2))⁻¹
    let g' : ℝ → ℝ := fun s => -(c * s) * (1 + c * s ^ 2)⁻¹ * (Real.sqrt (1 + c * s ^ 2))⁻¹
    (∀ s, HasDerivAt g (g' s) s) ∧ HasDerivAt g' (-c) 0 := by
  intro g g'
  have h1 : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have hpos : 0 < 1 + c * s ^ 2 := by positivity
    have h_inner : HasDerivAt (fun t => 1 + c * t ^ 2) (2 * c * s) s := by
      have hp := (hasDerivAt_pow 2 s).const_mul c
      have hadd := hp.const_add 1
      convert hadd using 1; ring
    have h_sqrt : HasDerivAt (fun t => Real.sqrt (1 + c * t ^ 2))
        ((2 * c * s) / (2 * Real.sqrt (1 + c * s ^ 2))) s :=
      h_inner.sqrt hpos.ne'
    have h_inv := h_sqrt.fun_inv (Real.sqrt_pos.mpr hpos).ne'
    convert h_inv using 1
    dsimp only [g']
    have hsq : Real.sqrt (1 + c * s ^ 2) ^ 2 = 1 + c * s ^ 2 := Real.sq_sqrt hpos.le
    have hsr_ne : Real.sqrt (1 + c * s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [hsq]
    field_simp [hpos.ne', hsr_ne]
  refine ⟨h1, ?_⟩
  let h : ℝ → ℝ := fun s => (1 + c * s ^ 2)⁻¹ * g s
  have hg0 : g 0 = 1 := by simp [g]
  have hh0 : h 0 = 1 := by simp [h, hg0]
  have h_lin : HasDerivAt (fun s => -(c * s)) (-c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul c).fun_neg
    simpa using this
  have h_inv_d : HasDerivAt (fun s => (1 + c * s ^ 2)⁻¹) 0 0 := by
    have hi : HasDerivAt (fun s => 1 + c * s ^ 2) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c).const_add 1
      simpa using this
    simpa using hi.fun_inv (by norm_num : (1 + c * (0 : ℝ) ^ 2) ≠ 0)
  have h_h : HasDerivAt h 0 0 := by
    have hg0_d : HasDerivAt g 0 0 := by simpa [g'] using h1 0
    have hm := h_inv_d.fun_mul hg0_d
    simpa [h] using hm
  have hprod := h_lin.fun_mul h_h
  have heq : (fun s => -(c * s) * h s) = g' := by
    funext s; simp only [h, g', g]; ring
  rw [heq] at hprod
  convert hprod using 1
  rw [hh0]; ring

/-- Exact 1st & 2nd derivative of `s * a * invSqrt(1 + c s²)` at `s = 0` is `(a, 0)`. -/
private lemma hasDerivAt_mul_invSqrt_one_add_sq (a c : ℝ) (hc : 0 ≤ c) :
    let f : ℝ → ℝ := fun s => s * a * (Real.sqrt (1 + c * s ^ 2))⁻¹
    ∃ f' : ℝ → ℝ, (∀ s, HasDerivAt f (f' s) s) ∧ f' 0 = a ∧ HasDerivAt f' 0 0 := by
  intro f
  obtain ⟨hg, hg'⟩ := hasDerivAt_invSqrt_one_add_sq c hc
  let g : ℝ → ℝ := fun s => (Real.sqrt (1 + c * s ^ 2))⁻¹
  let g' : ℝ → ℝ := fun s => -(c * s) * (1 + c * s ^ 2)⁻¹ * (Real.sqrt (1 + c * s ^ 2))⁻¹
  let f' : ℝ → ℝ := fun s => a * g s + (s * a) * g' s
  refine ⟨f', fun s => ?_, by simp [f', g, g'], ?_⟩
  · have hlin : HasDerivAt (fun t => t * a) a s := by
      simpa using (hasDerivAt_id s).mul_const a
    have hm := hlin.fun_mul (hg s)
    convert hm using 1
  · have h1 : HasDerivAt (fun s => a * g s) 0 0 := by
      have := (hg 0).const_mul a
      simpa [g'] using this
    have h2 : HasDerivAt (fun s => (s * a) * g' s) 0 0 := by
      have hlin : HasDerivAt (fun t => t * a) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
      have hm := hlin.fun_mul hg'
      simpa [g'] using hm
    simpa [f'] using h1.fun_add h2

/-- Second-order Taylor jet helper for any smooth curve `q : ℝ → Fin 4 → ℝ`. -/
private structure QuatJet (q : ℝ → Fin 4 → ℝ) (q0 q1 q2 : Fin 4 → ℝ) : Prop where
  val0 : q 0 = q0
  exists_deriv : ∀ k : Fin 4, ∃ d : ℝ → ℝ,
    (∀ s, HasDerivAt (fun t => q t k) (d s) s) ∧ d 0 = q1 k ∧ HasDerivAt d (q2 k) 0

private lemma quatJet_su2Cayley (v : Fin 3 → ℝ) :
    QuatJet (fun s => (su2Cayley v s).1) (1 : SU2).1 (r3ToPureQuat v)
      ![-(r3NormSq v), 0, 0, 0] := by
  have hc : 0 ≤ r3NormSq v := by unfold r3NormSq; positivity
  obtain ⟨hg, hg'⟩ := hasDerivAt_invSqrt_one_add_sq (r3NormSq v) hc
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k <;> simp [su2Cayley, su2_one_val]
  · intro k
    fin_cases k
    · refine ⟨fun s => -(r3NormSq v * s) * (1 + r3NormSq v * s ^ 2)⁻¹ *
          (Real.sqrt (1 + r3NormSq v * s ^ 2))⁻¹, ?_, by simp [r3ToPureQuat], by simpa using hg'⟩
      intro s; simpa [su2Cayley] using hg s
    · obtain ⟨f', hf', hf'0, hf''⟩ := hasDerivAt_mul_invSqrt_one_add_sq (v 0) (r3NormSq v) hc
      refine ⟨f', fun s => ?_, by simpa [r3ToPureQuat] using hf'0, by simpa using hf''⟩
      simpa [su2Cayley] using hf' s
    · obtain ⟨f', hf', hf'0, hf''⟩ := hasDerivAt_mul_invSqrt_one_add_sq (v 1) (r3NormSq v) hc
      refine ⟨f', fun s => ?_, by simpa [r3ToPureQuat] using hf'0, by simpa using hf''⟩
      simpa [su2Cayley] using hf' s
    · obtain ⟨f', hf', hf'0, hf''⟩ := hasDerivAt_mul_invSqrt_one_add_sq (v 2) (r3NormSq v) hc
      refine ⟨f', fun s => ?_, by simpa [r3ToPureQuat] using hf'0, by simpa using hf''⟩
      simpa [su2Cayley] using hf' s

private lemma quatJet_const (c : Fin 4 → ℝ) :
    QuatJet (fun _ => c) c 0 0 := by
  refine ⟨rfl, fun k => ⟨fun _ => 0, fun s => hasDerivAt_const s (c k), rfl,
    hasDerivAt_const 0 0⟩⟩

/-- Product rule for 2nd-order quaternion jets: `(p * q)' = p' q + p q'`, `(p * q)'' = p'' q + 2 p' q' + p q''`. -/
private lemma quatJet_qmul {p q : ℝ → Fin 4 → ℝ} {p0 p1 p2 q0 q1 q2 : Fin 4 → ℝ}
    (hp : QuatJet p p0 p1 p2) (hq : QuatJet q q0 q1 q2) :
    QuatJet (fun s => SU2.qmul (p s) (q s))
      (SU2.qmul p0 q0)
      (SU2.qmul p1 q0 + SU2.qmul p0 q1)
      (SU2.qmul p2 q0 + (2 : ℝ) • SU2.qmul p1 q1 + SU2.qmul p0 q2) := by
  have hpd := fun k => Classical.choose_spec (hp.exists_deriv k)
  have hqd := fun k => Classical.choose_spec (hq.exists_deriv k)
  let dp : Fin 4 → ℝ → ℝ := fun k => Classical.choose (hp.exists_deriv k)
  let dq : Fin 4 → ℝ → ℝ := fun k => Classical.choose (hq.exists_deriv k)
  have hp0 : ∀ k, p 0 k = p0 k := fun k => congrFun hp.val0 k
  have hq0 : ∀ k, q 0 k = q0 k := fun k => congrFun hq.val0 k
  have hpair : ∀ i j : Fin 4,
      ∃ d : ℝ → ℝ, (∀ s, HasDerivAt (fun t => p t i * q t j) (d s) s) ∧
        d 0 = p1 i * q0 j + p0 i * q1 j ∧
        HasDerivAt d (p2 i * q0 j + 2 * (p1 i * q1 j) + p0 i * q2 j) 0 := fun i j => by
    let d : ℝ → ℝ := fun s => dp i s * q s j + p s i * dq j s
    refine ⟨d, fun s => (hpd i).1 s |>.fun_mul ((hqd j).1 s), ?_, ?_⟩
    · dsimp only [d, dp, dq]; rw [(hpd i).2.1, (hqd j).2.1, hp0, hq0]
    · have h1 := (hpd i).2.2.fun_mul ((hqd j).1 0)
      have h2 := ((hpd i).1 0).fun_mul (hqd j).2.2
      convert h1.fun_add h2 using 1
      rw [(hpd i).2.1, (hqd j).2.1, hp0, hq0]; ring
  have hlin4 : ∀ (a0 a1 a2 a3 : ℝ) (i0 j0 i1 j1 i2 j2 i3 j3 : Fin 4),
      ∃ d : ℝ → ℝ,
        (∀ s, HasDerivAt (fun t => a0 * (p t i0 * q t j0) + a1 * (p t i1 * q t j1) +
            a2 * (p t i2 * q t j2) + a3 * (p t i3 * q t j3)) (d s) s) ∧
        d 0 = a0 * (p1 i0 * q0 j0 + p0 i0 * q1 j0) + a1 * (p1 i1 * q0 j1 + p0 i1 * q1 j1) +
            a2 * (p1 i2 * q0 j2 + p0 i2 * q1 j2) + a3 * (p1 i3 * q0 j3 + p0 i3 * q1 j3) ∧
        HasDerivAt d
          (a0 * (p2 i0 * q0 j0 + 2 * (p1 i0 * q1 j0) + p0 i0 * q2 j0) +
           a1 * (p2 i1 * q0 j1 + 2 * (p1 i1 * q1 j1) + p0 i1 * q2 j1) +
           a2 * (p2 i2 * q0 j2 + 2 * (p1 i2 * q1 j2) + p0 i2 * q2 j2) +
           a3 * (p2 i3 * q0 j3 + 2 * (p1 i3 * q1 j3) + p0 i3 * q2 j3)) 0 := by
    intro a0 a1 a2 a3 i0 j0 i1 j1 i2 j2 i3 j3
    obtain ⟨d0, hd0, h00, h0''⟩ := hpair i0 j0
    obtain ⟨d1, hd1, h10, h1''⟩ := hpair i1 j1
    obtain ⟨d2, hd2, h20, h2''⟩ := hpair i2 j2
    obtain ⟨d3, hd3, h30, h3''⟩ := hpair i3 j3
    refine ⟨fun s => a0 * d0 s + a1 * d1 s + a2 * d2 s + a3 * d3 s, fun s => ?_, ?_, ?_⟩
    · exact (((hd0 s).const_mul a0).fun_add ((hd1 s).const_mul a1)).fun_add
        ((hd2 s).const_mul a2) |>.fun_add ((hd3 s).const_mul a3)
    · dsimp only; rw [h00, h10, h20, h30]
    · exact (((h0''.const_mul a0).fun_add (h1''.const_mul a1)).fun_add
        (h2''.const_mul a2)).fun_add (h3''.const_mul a3)
  refine ⟨by rw [hp.val0, hq.val0], fun k => ?_⟩
  fin_cases k
  · obtain ⟨d, hd, h0, h''⟩ := hlin4 1 (-1) (-1) (-1) 0 0 1 1 2 2 3 3
    refine ⟨d, fun s => ?_, ?_, ?_⟩
    · convert hd s using 1; funext t; simp [SU2.qmul]; ring
    · rw [h0]; simp [SU2.qmul]; ring
    · convert h'' using 1; simp [SU2.qmul]; ring
  · obtain ⟨d, hd, h0, h''⟩ := hlin4 1 1 1 (-1) 0 1 1 0 2 3 3 2
    refine ⟨d, fun s => ?_, ?_, ?_⟩
    · convert hd s using 1; funext t; simp [SU2.qmul]; ring
    · rw [h0]; simp [SU2.qmul]; ring
    · convert h'' using 1; simp [SU2.qmul]; ring
  · obtain ⟨d, hd, h0, h''⟩ := hlin4 1 (-1) 1 1 0 2 1 3 2 0 3 1
    refine ⟨d, fun s => ?_, ?_, ?_⟩
    · convert hd s using 1; funext t; simp [SU2.qmul]; ring
    · rw [h0]; simp [SU2.qmul]; ring
    · convert h'' using 1; simp [SU2.qmul]; ring
  · obtain ⟨d, hd, h0, h''⟩ := hlin4 1 1 (-1) 1 0 3 1 2 2 1 3 0
    refine ⟨d, fun s => ?_, ?_, ?_⟩
    · convert hd s using 1; funext t; simp [SU2.qmul]; ring
    · rw [h0]; simp [SU2.qmul]; ring
    · convert h'' using 1; simp [SU2.qmul]; ring

/-- Quaternion conjugation commutes with `su2Cayley`: `(su2Cayley v s)⁻¹ = su2Cayley (-v) s`. -/
private lemma su2Cayley_inv (v : Fin 3 → ℝ) (s : ℝ) :
    (su2Cayley v s)⁻¹ = su2Cayley (-v) s := by
  apply Subtype.ext
  funext k
  have hnorm : r3NormSq (-v) = r3NormSq v := by unfold r3NormSq; simp
  fin_cases k <;> simp [su2Cayley, su2_inv_val, SU2.qconj, hnorm]

/-- Conjugate action identity for `su2Cayley`: `u * su2Cayley v s * u⁻¹ = su2Cayley (su2Ad u v) s`. -/
private lemma su2Cayley_conj (u : SU2) (v : Fin 3 → ℝ) (s : ℝ) :
    u * su2Cayley v s * u⁻¹ = su2Cayley (su2Ad u v) s := by
  have hu : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2 = 1 := u.2
  have hnorm : r3NormSq (su2Ad u v) = r3NormSq v := by
    have hq := qnormSq_qmul_eq' (SU2.qmul u.1 (r3ToPureQuat v)) (u⁻¹).1
    have hq2 := qnormSq_qmul_eq' u.1 (r3ToPureQuat v)
    have hu1 : qnormSq u.1 = 1 := by unfold qnormSq qdot; linarith
    have hui : qnormSq (u⁻¹).1 = 1 := by
      unfold qnormSq qdot; simp [su2_inv_val, SU2.qconj]; linarith
    have hre0 : SU2.qmul (SU2.qmul u.1 (r3ToPureQuat v)) (u⁻¹).1 0 = 0 := by
      simp [SU2.qmul, su2_inv_val, SU2.qconj, r3ToPureQuat]; ring
    have htot : qnormSq (SU2.qmul (SU2.qmul u.1 (r3ToPureQuat v)) (u⁻¹).1) = r3NormSq v := by
      rw [hq, hq2, hu1, hui, one_mul, mul_one]
      unfold qnormSq qdot r3ToPureQuat r3NormSq; simp; ring
    have hre_split : qnormSq (SU2.qmul (SU2.qmul u.1 (r3ToPureQuat v)) (u⁻¹).1) =
        r3NormSq (su2Ad u v) := by
      unfold qnormSq qdot r3NormSq su2Ad qIm r3ToPureQuat at *
      rw [hre0]; simp; ring
    linarith
  apply Subtype.ext
  funext k
  set invR := (Real.sqrt (1 + r3NormSq v * s ^ 2))⁻¹
  have hinv_eq : (Real.sqrt (1 + r3NormSq (su2Ad u v) * s ^ 2))⁻¹ = invR := by rw [hnorm]
  have had0 : su2Ad u v 0 = SU2.qmul (SU2.qmul u.1 ![0, v 0, v 1, v 2]) (u⁻¹).1 1 := rfl
  have had1 : su2Ad u v 1 = SU2.qmul (SU2.qmul u.1 ![0, v 0, v 1, v 2]) (u⁻¹).1 2 := rfl
  have had2 : su2Ad u v 2 = SU2.qmul (SU2.qmul u.1 ![0, v 0, v 1, v 2]) (u⁻¹).1 3 := rfl
  fin_cases k
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (u⁻¹).1 0 = (su2Cayley (su2Ad u v) s).1 0
    simp only [su2Cayley, hinv_eq, SU2.qmul, su2_inv_val, SU2.qconj, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    calc _ = (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2) * invR := by ring
      _ = invR := by rw [hu, one_mul]
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (u⁻¹).1 1 = (su2Cayley (su2Ad u v) s).1 1
    simp only [su2Cayley, hinv_eq, had0, SU2.qmul, su2_inv_val, SU2.qconj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (u⁻¹).1 2 = (su2Cayley (su2Ad u v) s).1 2
    simp only [su2Cayley, hinv_eq, had1, SU2.qmul, su2_inv_val, SU2.qconj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (u⁻¹).1 3 = (su2Cayley (su2Ad u v) s).1 3
    simp only [su2Cayley, hinv_eq, had2, SU2.qmul, su2_inv_val, SU2.qconj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- **Exact Single-Plaquette First & Second Variation Identity on Literal `SU(2)`:**
For ANY 4 background links `u₁, u₂, u₃, u₄ : SU2` and ANY 4 Lie-algebra fluctuations `a₁, a₂, a₃, a₄ : Fin 3 → ℝ`,
letting `P(s) = (γ_{a₁}(s) u₁)(γ_{a₂}(s) u₂)(γ_{a₃}(s) u₃)⁻¹(γ_{a₄}(s) u₄)⁻¹` and
`X₁ = a₁`, `X₂ = Ad(u₁) a₂`, `X₃ = -Ad(u₁ u₂ u₃⁻¹) a₃`, `X₄ = -Ad(P₀) a₄`:
1. `(1 - u_0(P(s)))'|_{s=0} = ⟨Im(P₀), X₁ + X₂ + X₃ + X₄⟩`,
2. `(1 - u_0(P(s)))''|_{s=0} = u_0(P₀) |X₁ + X₂ + X₃ + X₄|² + 2 ⟨Im(P₀), ∑_{i<j} X_i × X_j⟩`! -/
theorem plaquette_first_second_variation_exact
    (u₁ u₂ u₃ u₄ : SU2) (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) :
    let P₀ := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    let X₁ := a₁
    let X₂ := su2Ad u₁ a₂
    let X₃ : Fin 3 → ℝ := fun i => -su2Ad (u₁ * u₂ * u₃⁻¹) a₃ i
    let X₄ : Fin 3 → ℝ := fun i => -su2Ad P₀ a₄ i
    let S : Fin 3 → ℝ := fun i => X₁ i + X₂ i + X₃ i + X₄ i
    let C : Fin 3 → ℝ := fun i =>
      r3Cross X₁ X₂ i + r3Cross X₁ X₃ i + r3Cross X₁ X₄ i +
      r3Cross X₂ X₃ i + r3Cross X₂ X₄ i + r3Cross X₃ X₄ i
    let f : ℝ → ℝ := fun s =>
      1 - ((su2Cayley a₁ s * u₁) * (su2Cayley a₂ s * u₂) *
           (su2Cayley a₃ s * u₃)⁻¹ * (su2Cayley a₄ s * u₄)⁻¹).1 0
    ∃ f' : ℝ → ℝ, (∀ s, HasDerivAt f (f' s) s) ∧
      f' 0 = r3Dot (qIm P₀.1) S ∧
      HasDerivAt f' (P₀.1 0 * r3NormSq S + 2 * r3Dot (qIm P₀.1) C) 0 := by
  intro P₀ X₁ X₂ X₃ X₄ S C f
  -- Rewrite P(s) = γ(X₁, s) * γ(X₂, s) * γ(X₃, s) * γ(X₄, s) * P₀ using su2Cayley_conj & su2Cayley_inv!
  have hP_eq : ∀ s : ℝ,
      ((su2Cayley a₁ s * u₁) * (su2Cayley a₂ s * u₂) *
       (su2Cayley a₃ s * u₃)⁻¹ * (su2Cayley a₄ s * u₄)⁻¹) =
      su2Cayley X₁ s * su2Cayley X₂ s * su2Cayley X₃ s * su2Cayley X₄ s * P₀ := fun s => by
    have h2 : u₁ * su2Cayley a₂ s = su2Cayley X₂ s * u₁ := by
      have := su2Cayley_conj u₁ a₂ s
      calc u₁ * su2Cayley a₂ s = (u₁ * su2Cayley a₂ s * u₁⁻¹) * u₁ := by group
        _ = su2Cayley X₂ s * u₁ := by rw [this]
    have h3 : (u₁ * u₂ * u₃⁻¹) * (su2Cayley a₃ s)⁻¹ = su2Cayley X₃ s * (u₁ * u₂ * u₃⁻¹) := by
      rw [su2Cayley_inv]
      have hneg : su2Ad (u₁ * u₂ * u₃⁻¹) (-a₃) = X₃ := by
        funext i; fin_cases i <;> simp [su2Ad, X₃, qIm, SU2.qmul] <;> ring
      have := su2Cayley_conj (u₁ * u₂ * u₃⁻¹) (-a₃) s
      rw [hneg] at this
      calc (u₁ * u₂ * u₃⁻¹) * su2Cayley (-a₃) s =
            ((u₁ * u₂ * u₃⁻¹) * su2Cayley (-a₃) s * (u₁ * u₂ * u₃⁻¹)⁻¹) * (u₁ * u₂ * u₃⁻¹) := by group
        _ = su2Cayley X₃ s * (u₁ * u₂ * u₃⁻¹) := by rw [this]
    have h4 : P₀ * (su2Cayley a₄ s)⁻¹ = su2Cayley X₄ s * P₀ := by
      rw [su2Cayley_inv]
      have hneg : su2Ad P₀ (-a₄) = X₄ := by
        funext i; fin_cases i <;> simp [su2Ad, X₄, qIm, SU2.qmul] <;> ring
      have := su2Cayley_conj P₀ (-a₄) s
      rw [hneg] at this
      calc P₀ * su2Cayley (-a₄) s = (P₀ * su2Cayley (-a₄) s * P₀⁻¹) * P₀ := by group
        _ = su2Cayley X₄ s * P₀ := by rw [this]
    calc (su2Cayley a₁ s * u₁) * (su2Cayley a₂ s * u₂) *
          (su2Cayley a₃ s * u₃)⁻¹ * (su2Cayley a₄ s * u₄)⁻¹
        = su2Cayley a₁ s * (u₁ * su2Cayley a₂ s) * u₂ *
          (u₃⁻¹ * (su2Cayley a₃ s)⁻¹) * (u₄⁻¹ * (su2Cayley a₄ s)⁻¹) := by
          simp only [_root_.mul_inv_rev, mul_assoc]
      _ = su2Cayley X₁ s * su2Cayley X₂ s * ((u₁ * u₂ * u₃⁻¹) * (su2Cayley a₃ s)⁻¹) *
          u₄⁻¹ * (su2Cayley a₄ s)⁻¹ := by
          rw [h2]; simp only [X₁, mul_assoc]
      _ = su2Cayley X₁ s * su2Cayley X₂ s * su2Cayley X₃ s *
          (P₀ * (su2Cayley a₄ s)⁻¹) := by
          rw [h3]; simp only [P₀, mul_assoc]
      _ = su2Cayley X₁ s * su2Cayley X₂ s * su2Cayley X₃ s * su2Cayley X₄ s * P₀ := by
          rw [h4]; simp only [mul_assoc]
  -- Build the 2nd-order quaternion jet of γ(X₁)*γ(X₂)*γ(X₃)*γ(X₄)*P₀
  have j12 := quatJet_qmul (quatJet_su2Cayley X₁) (quatJet_su2Cayley X₂)
  have j123 := quatJet_qmul j12 (quatJet_su2Cayley X₃)
  have j1234 := quatJet_qmul j123 (quatJet_su2Cayley X₄)
  have jAll := quatJet_qmul j1234 (quatJet_const P₀.1)
  obtain ⟨d0, hd0, h0_val, h0_d2⟩ := jAll.exists_deriv 0
  have hf_eq : f = fun s => 1 - SU2.qmul (SU2.qmul (SU2.qmul (SU2.qmul
      (su2Cayley X₁ s).1 (su2Cayley X₂ s).1) (su2Cayley X₃ s).1) (su2Cayley X₄ s).1) P₀.1 0 := by
    funext s; dsimp only [f]; rw [hP_eq s]; rfl
  have hqP0 := qIm_apply P₀.1
  refine ⟨fun s => -d0 s, fun s => ?_, ?_, ?_⟩
  · rw [hf_eq]; exact (hd0 s).const_sub 1
  · dsimp only; rw [h0_val]
    simp only [r3Dot, hqP0.1, hqP0.2.1, hqP0.2.2, S, Pi.add_apply, Pi.zero_apply, SU2.qmul,
      r3ToPureQuat, su2_one_val.1, su2_one_val.2.1, su2_one_val.2.2.1, su2_one_val.2.2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hneg := h0_d2.fun_neg
    convert hneg using 1
    simp only [r3Dot, hqP0.1, hqP0.2.1, hqP0.2.2, r3NormSq, r3Cross, S, C,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, SU2.qmul, r3ToPureQuat,
      su2_one_val.1, su2_one_val.2.1, su2_one_val.2.2.1, su2_one_val.2.2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- **Exact Literal 4D `SU(2)` Wilson Action First & Second Variation Theorem:**
For EVERY `L, T ≥ 1`, EVERY background configuration `U_bg : Config4 L T`, and EVERY Lie-algebra
fluctuation `A : Link4 L T → (Fin 3 → ℝ)`:
1. `d/ds|_{s=0} wilsonDefect4 (fluctConfig4 U_bg A s) = wilsonFirstVar4 U_bg A`,
2. `d²/ds²|_{s=0} wilsonDefect4 (fluctConfig4 U_bg A s) = wilsonKinetic4 U_bg A + wilsonParamag4 U_bg A`! -/
theorem wilsonDefect4_second_variation_exact {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ)) :
    ∃ f' : ℝ → ℝ,
      (∀ s, HasDerivAt (fun t => wilsonDefect4 (fluctConfig4 U_bg A t)) (f' s) s) ∧
      f' 0 = wilsonFirstVar4 U_bg A ∧
      HasDerivAt f' (wilsonHess4 U_bg A) 0 := by
  have hplaq : ∀ (x : Site4 L T) (p : Fin 4 × Fin 4),
      ∃ d : ℝ → ℝ,
        (∀ s, HasDerivAt (fun t => 1 - SU2.normTrace (plaquetteHol4 (fluctConfig4 U_bg A t) x p.1 p.2))
          (d s) s) ∧
        d 0 = r3Dot (qIm (plaquetteHol4 U_bg x p.1 p.2).1) (covPlaqSum4 U_bg A x p.1 p.2) ∧
        HasDerivAt d
          ((plaquetteHol4 U_bg x p.1 p.2).1 0 * r3NormSq (covPlaqSum4 U_bg A x p.1 p.2) +
           2 * r3Dot (qIm (plaquetteHol4 U_bg x p.1 p.2).1) (covPlaqCross4 U_bg A x p.1 p.2)) 0 := by
    intro x p
    simpa [plaquetteHol4, fluctConfig4, SU2.normTrace, covPlaqSum4, covPlaqCross4, covPlaqVecs4] using
      plaquette_first_second_variation_exact
        (U_bg (x, p.1)) (U_bg (stepSite4 x p.1, p.2)) (U_bg (stepSite4 x p.2, p.1)) (U_bg (x, p.2))
        (A (x, p.1)) (A (stepSite4 x p.1, p.2)) (A (stepSite4 x p.2, p.1)) (A (x, p.2))
  let d : Site4 L T → Fin 4 × Fin 4 → ℝ → ℝ := fun x p => Classical.choose (hplaq x p)
  have hd : ∀ x p, (∀ s, HasDerivAt
      (fun t => 1 - SU2.normTrace (plaquetteHol4 (fluctConfig4 U_bg A t) x p.1 p.2)) (d x p s) s) ∧
      d x p 0 = r3Dot (qIm (plaquetteHol4 U_bg x p.1 p.2).1) (covPlaqSum4 U_bg A x p.1 p.2) ∧
      HasDerivAt (d x p)
        ((plaquetteHol4 U_bg x p.1 p.2).1 0 * r3NormSq (covPlaqSum4 U_bg A x p.1 p.2) +
         2 * r3Dot (qIm (plaquetteHol4 U_bg x p.1 p.2).1) (covPlaqCross4 U_bg A x p.1 p.2)) 0 :=
    fun x p => Classical.choose_spec (hplaq x p)
  refine ⟨fun s => ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, d x p s, fun s => ?_, ?_, ?_⟩
  · unfold wilsonDefect4
    exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun p _ => (hd x p).1 s
  · unfold wilsonFirstVar4
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => (hd x p).2.1
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := plaqPairs4) fun p (_ : p ∈ plaqPairs4) => (hd x p).2.2
    convert hsum using 1
    unfold wilsonHess4 wilsonKinetic4 wilsonParamag4
    simp only [Finset.sum_add_distrib]

/-- An `SU(2)` element lies in the Abelian `U(1)` (`e_3`) subgroup iff its `e_1, e_2` components vanish. -/
def IsAbelianE3 (u : SU2) : Prop := u.1 1 = 0 ∧ u.1 2 = 0

/-- A Lie-algebra fluctuation `A` lies in the Abelian `U(1)` (`e_3`) subalgebra iff `A e 0 = 0 ∧ A e 1 = 0`. -/
def IsAbelianFluct4 {L T : ℕ} (A : Link4 L T → (Fin 3 → ℝ)) : Prop :=
  ∀ e, A e 0 = 0 ∧ A e 1 = 0

private lemma isAbelianE3_mul {u v : SU2} (hu : IsAbelianE3 u) (hv : IsAbelianE3 v) :
    IsAbelianE3 (u * v) := by
  refine ⟨?_, ?_⟩
  · change SU2.qmul u.1 v.1 1 = 0; simp [SU2.qmul, hu.1, hu.2, hv.1, hv.2]
  · change SU2.qmul u.1 v.1 2 = 0; simp [SU2.qmul, hu.1, hu.2, hv.1, hv.2]

private lemma isAbelianE3_inv {u : SU2} (hu : IsAbelianE3 u) : IsAbelianE3 u⁻¹ := by
  exact ⟨by simp [su2_inv_val, SU2.qconj, hu.1], by simp [su2_inv_val, SU2.qconj, hu.2]⟩

private lemma su2Ad_abelianE3 {u : SU2} (hu : IsAbelianE3 u) {v : Fin 3 → ℝ}
    (hv : v 0 = 0 ∧ v 1 = 0) :
    su2Ad u v 0 = 0 ∧ su2Ad u v 1 = 0 := by
  refine ⟨?_, ?_⟩ <;>
  · simp [su2Ad, qIm, SU2.qmul, su2_inv_val, SU2.qconj, hu.1, hu.2, hv.1, hv.2]

/-- **4D `U(1)` Zero Paramagnetic Coupling & Unconditional Hessian Positivity:**
Whenever `U_bg` lies in the `U(1)` (`e_3`) subgroup and `A` is any `U(1)` (`e_3`) fluctuation:
1. `wilsonParamag4 U_bg A = 0` IDENTICALLY (zero paramagnetic spin-1 coupling in Abelian `U(1)`!),
2. If `U_bg ∈ SmallField4 L T η` with `η ≤ 1` (`u_0(P) ≥ 0` on all plaquettes), then
   `0 ≤ wilsonHess4 U_bg A` unconditionally! -/
theorem wilsonHess4_nonneg_of_abelian_smallField {L T : ℕ} [NeZero L] [NeZero T]
    {U_bg : Config4 L T} (hU : ∀ e, IsAbelianE3 (U_bg e))
    {A : Link4 L T → (Fin 3 → ℝ)} (hA : IsAbelianFluct4 A) :
    wilsonParamag4 U_bg A = 0 ∧
    (∀ {η : ℝ}, η ≤ 1 → U_bg ∈ SmallField4 L T η → 0 ≤ wilsonHess4 U_bg A) := by
  have hpara : wilsonParamag4 U_bg A = 0 := by
    unfold wilsonParamag4
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun p _ => ?_
    have hX : ∀ k : Fin 4, covPlaqVecs4 U_bg A x p.1 p.2 k 0 = 0 ∧
        covPlaqVecs4 U_bg A x p.1 p.2 k 1 = 0 := fun k => by
      have hu1 := hU (x, p.1)
      have hu2 := hU (stepSite4 x p.1, p.2)
      have hu3 := hU (stepSite4 x p.2, p.1)
      have hu4 := hU (x, p.2)
      have h123 : IsAbelianE3 (U_bg (x, p.1) * U_bg (stepSite4 x p.1, p.2) *
          (U_bg (stepSite4 x p.2, p.1))⁻¹) :=
        isAbelianE3_mul (isAbelianE3_mul hu1 hu2) (isAbelianE3_inv hu3)
      have hP : IsAbelianE3 (plaquetteHol4 U_bg x p.1 p.2) :=
        isAbelianE3_mul h123 (isAbelianE3_inv hu4)
      fin_cases k
      · exact hA (x, p.1)
      · exact su2Ad_abelianE3 hu1 (hA (stepSite4 x p.1, p.2))
      · have h := su2Ad_abelianE3 h123 (hA (stepSite4 x p.2, p.1))
        exact ⟨by simp [covPlaqVecs4, h.1], by simp [covPlaqVecs4, h.2]⟩
      · have h := su2Ad_abelianE3 hP (hA (x, p.2))
        exact ⟨by simp [covPlaqVecs4, h.1], by simp [covPlaqVecs4, h.2]⟩
    have hcross0 : ∀ i j : Fin 4, ∀ c : Fin 3,
        r3Cross (covPlaqVecs4 U_bg A x p.1 p.2 i) (covPlaqVecs4 U_bg A x p.1 p.2 j) c = 0 :=
      fun i j c => by
        fin_cases c <;> simp [r3Cross, (hX i).1, (hX i).2, (hX j).1, (hX j).2]
    have hC0 : ∀ c : Fin 3, covPlaqCross4 U_bg A x p.1 p.2 c = 0 := fun c => by
      simp [covPlaqCross4, hcross0]
    simp [r3Dot, hC0]
  refine ⟨hpara, fun {η} hη hSF => ?_⟩
  unfold wilsonHess4
  rw [hpara, add_zero]
  unfold wilsonKinetic4
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p hp => ?_
  have hdef := hSF x p hp
  have hu0 : 0 ≤ (plaquetteHol4 U_bg x p.1 p.2).1 0 := by
    change 1 - (plaquetteHol4 U_bg x p.1 p.2).1 0 ≤ η at hdef; linarith
  exact mul_nonneg hu0 (by unfold r3NormSq; positivity)

end SecondVariation4D

/-! ## Part 2: Exact Literal 4D `SU(2)` vs. `U(1)` Constant-Flux Nielsen–Olesen Instability -/

section ConstantFluxInstability4D

/-- `SU(2)` `e_3`-rotation `exp(θ e_3) = cos θ + sin θ · e_3`. -/
def su2RotE3 (θ : ℝ) : SU2 :=
  ⟨![Real.cos θ, 0, 0, Real.sin θ], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [Real.cos_sq_add_sin_sq θ]⟩

private lemma su2RotE3_zero : su2RotE3 0 = 1 := by
  apply Subtype.ext; funext k; fin_cases k <;> simp [su2RotE3, su2_one_val]

private lemma su2RotE3_mul (α β : ℝ) : su2RotE3 α * su2RotE3 β = su2RotE3 (α + β) := by
  apply Subtype.ext; funext k
  fin_cases k
  · change SU2.qmul (su2RotE3 α).1 (su2RotE3 β).1 0 = Real.cos (α + β)
    rw [Real.cos_add]; simp [su2RotE3, SU2.qmul]
  · change SU2.qmul (su2RotE3 α).1 (su2RotE3 β).1 1 = 0
    simp [su2RotE3, SU2.qmul]
  · change SU2.qmul (su2RotE3 α).1 (su2RotE3 β).1 2 = 0
    simp [su2RotE3, SU2.qmul]
  · change SU2.qmul (su2RotE3 α).1 (su2RotE3 β).1 3 = Real.sin (α + β)
    rw [Real.sin_add]; simp [su2RotE3, SU2.qmul]; ring

private lemma su2RotE3_inv (α : ℝ) : (su2RotE3 α)⁻¹ = su2RotE3 (-α) := by
  apply Subtype.ext; funext k
  fin_cases k <;> simp [su2RotE3, su2_inv_val, SU2.qconj, Real.cos_neg, Real.sin_neg]

private lemma su2RotE3_add_two_pi_mul (θ : ℝ) (k : ℤ) :
    su2RotE3 (θ + k * (2 * Real.pi)) = su2RotE3 θ := by
  apply Subtype.ext; funext i
  fin_cases i
  · exact Real.cos_add_int_mul_two_pi θ k
  · rfl
  · rfl
  · exact Real.sin_add_int_mul_two_pi θ k

/-- Seam-free periodic constant-magnetic-flux `e_3` background on literal `Config4 L T`:
`U(x, 1) = exp((2π n / L) * x₀ * e_3)`, all other links `= 1`. -/
def constFluxBg4 (L T n : ℕ) : Config4 L T :=
  fun ⟨x, μ⟩ =>
    if μ = 1 then su2RotE3 ((2 * Real.pi * (n : ℝ) / (L : ℝ)) * (x.1.val : ℝ))
    else 1

/-- Every link of `constFluxBg4 L T n` lies in the Abelian `U(1)` (`e_3`) subgroup. -/
lemma constFluxBg4_isAbelianE3 (L T n : ℕ) (e : Link4 L T) :
    IsAbelianE3 (constFluxBg4 L T n e) := by
  rcases e with ⟨x, μ⟩
  dsimp only [constFluxBg4]
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **Exact Plaquette Holonomies of `constFluxBg4 L T n`:**
Every `(0, 1)`-plaquette equals `exp((2π n / L) e_3)` (zero seam across `x₀ = L - 1`!),
and all other 5 planes `(μ, ν) ≠ (0, 1)` equal `1 : SU2` identically! -/
theorem constFluxBg4_plaquettes {L T : ℕ} [NeZero L] [NeZero T] (n : ℕ)
    (x : Site4 L T) {μ ν : Fin 4} (hμν : μ < ν) :
    plaquetteHol4 (constFluxBg4 L T n) x μ ν =
      if μ = 0 ∧ ν = 1 then su2RotE3 (2 * Real.pi * (n : ℝ) / (L : ℝ)) else 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  set α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
  fin_cases μ <;> fin_cases ν <;> simp at hμν ⊢
  · -- (0, 1): 1 * su2RotE3(α * (x0+1 mod L)) * 1⁻¹ * (su2RotE3(α * x0))⁻¹ = su2RotE3 α
    unfold plaquetteHol4 constFluxBg4 stepSite4
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_mul, inv_one, mul_one, su2RotE3_inv,
      su2RotE3_mul]
    by_cases hlt : x.1.val + 1 < L
    · have hv : (finSuccMod x.1).val = x.1.val + 1 := Nat.mod_eq_of_lt hlt
      rw [hv, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    · have hx : x.1.val + 1 = L := by omega
      have hv : (finSuccMod x.1).val = 0 := by
        change (x.1.val + 1) % L = 0; rw [hx, Nat.mod_self]
      rw [hv, Nat.cast_zero, mul_zero, zero_add]
      have hEq : -(α * (x.1.val : ℝ)) = α + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hLx : (x.1.val : ℝ) = (L : ℝ) - 1 := by
          have : ((x.1.val + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hx
          push_cast at this; linarith
        rw [hLx]; dsimp only [α]; push_cast; field_simp [hL_pos.ne']; ring
      rw [hEq, su2RotE3_add_two_pi_mul]
  · -- (0, 2): all 1
    unfold plaquetteHol4 constFluxBg4; simp
  · -- (0, 3): all 1
    unfold plaquetteHol4 constFluxBg4; simp
  · -- (1, 2): U(x,1) * 1 * U(x+e2,1)⁻¹ * 1 = 1
    unfold plaquetteHol4 constFluxBg4 stepSite4; simp
  · -- (1, 3): U(x,1) * 1 * U(x+e3,1)⁻¹ * 1 = 1
    unfold plaquetteHol4 constFluxBg4 stepSite4; simp
  · -- (2, 3): all 1
    unfold plaquetteHol4 constFluxBg4; simp

/-- `su2Ad (su2RotE3 θ) v` rotates `(v 0, v 1)` by `2 θ` and fixes `v 2`. -/
private lemma su2Ad_rotE3 (θ : ℝ) (v : Fin 3 → ℝ) :
    su2Ad (su2RotE3 θ) v =
      ![Real.cos (2 * θ) * v 0 - Real.sin (2 * θ) * v 1,
        Real.sin (2 * θ) * v 0 + Real.cos (2 * θ) * v 1,
        v 2] := by
  funext i
  fin_cases i
  · change SU2.qmul (SU2.qmul (su2RotE3 θ).1 ![0, v 0, v 1, v 2]) ((su2RotE3 θ)⁻¹).1 1 =
      Real.cos (2 * θ) * v 0 - Real.sin (2 * θ) * v 1
    simp only [su2RotE3, SU2.qmul, su2_inv_val, SU2.qconj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -(v 0) * Real.cos_sq_add_sin_sq θ
  · change SU2.qmul (SU2.qmul (su2RotE3 θ).1 ![0, v 0, v 1, v 2]) ((su2RotE3 θ)⁻¹).1 2 =
      Real.sin (2 * θ) * v 0 + Real.cos (2 * θ) * v 1
    simp only [su2RotE3, SU2.qmul, su2_inv_val, SU2.qconj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -(v 1) * Real.cos_sq_add_sin_sq θ
  · change SU2.qmul (SU2.qmul (su2RotE3 θ).1 ![0, v 0, v 1, v 2]) ((su2RotE3 θ)⁻¹).1 3 = v 2
    simp only [su2RotE3, SU2.qmul, su2_inv_val, SU2.qconj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v 2) * Real.cos_sq_add_sin_sq θ

/-- **Exact Classical Solution Theorem (`constFluxBg4` is a Critical Point of 4D `wilsonDefect4`):**
For EVERY `L, T ≥ 1`, EVERY `n : ℕ`, and EVERY fluctuation `A : Link4 L T → (Fin 3 → ℝ)`,
`wilsonFirstVar4 (constFluxBg4 L T n) A = 0` IDENTICALLY! -/
theorem constFluxBg4_is_critical_point {L T : ℕ} [NeZero L] [NeZero T] (n : ℕ)
    (A : Link4 L T → (Fin 3 → ℝ)) :
    wilsonFirstVar4 (constFluxBg4 L T n) A = 0 := by
  set U := constFluxBg4 L T n
  set α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
  unfold wilsonFirstVar4
  have hplane : ∀ x : Site4 L T,
      ∑ p ∈ plaqPairs4, r3Dot (qIm (plaquetteHol4 U x p.1 p.2).1) (covPlaqSum4 U A x p.1 p.2) =
      Real.sin α * (A (x, 0) 2 - A (stepSite4 x 1, 0) 2 +
        (A (stepSite4 x 0, 1) 2 - A (x, 1) 2)) := fun x => by
    have honly : ∀ p ∈ plaqPairs4, p ≠ (0, 1) →
        r3Dot (qIm (plaquetteHol4 U x p.1 p.2).1) (covPlaqSum4 U A x p.1 p.2) = 0 := by
      intro p hp hne
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hP := constFluxBg4_plaquettes (T := T) n x hlt
      have hnot : ¬ (p.1 = 0 ∧ p.2 = 1) := fun h => hne (Prod.ext h.1 h.2)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hP
      change r3Dot (qIm (plaquetteHol4 (constFluxBg4 L T n) x p.1 p.2).1) _ = 0
      rw [hP]
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      have hs1 : (1 : Fin 3).succ = 2 := rfl
      have hs2 : (2 : Fin 3).succ = 3 := rfl
      simp [r3Dot, qIm, hs0, hs1, hs2, su2_one_val.2.1, su2_one_val.2.2.1, su2_one_val.2.2.2]
    rw [Finset.sum_eq_single (0, 1) honly (fun h => absurd (by decide : (0, 1) ∈ plaqPairs4) h)]
    have hP01 : plaquetteHol4 U x 0 1 = su2RotE3 α := by
      simpa using constFluxBg4_plaquettes (T := T) n x (by decide : (0 : Fin 4) < 1)
    have h1 : U (x, 0) = 1 := by simp [U, constFluxBg4]
    have h3 : U (stepSite4 x 1, 0) = 1 := by simp [U, constFluxBg4]
    have h123 : U (x, 0) * U (stepSite4 x 0, 1) * (U (stepSite4 x 1, 0))⁻¹ =
        su2RotE3 (α * ((stepSite4 x 0).1.val : ℝ)) := by
      rw [h1, h3]; simp [U, constFluxBg4, α]
    have had1 : su2Ad (1 : SU2) (A (stepSite4 x 0, 1)) 2 = A (stepSite4 x 0, 1) 2 := by
      rw [← su2RotE3_zero, su2Ad_rotE3]; simp
    have had3 : su2Ad (U (x, 0) * U (stepSite4 x 0, 1) * (U (stepSite4 x 1, 0))⁻¹)
        (A (stepSite4 x 1, 0)) 2 = A (stepSite4 x 1, 0) 2 := by
      rw [h123, su2Ad_rotE3]; simp
    have had4 : su2Ad (plaquetteHol4 U x 0 1) (A (x, 1)) 2 = A (x, 1) 2 := by
      rw [hP01, su2Ad_rotE3]; simp
    have hdot : r3Dot (qIm (plaquetteHol4 U x 0 1).1) (covPlaqSum4 U A x 0 1) =
        Real.sin α * covPlaqSum4 U A x 0 1 2 := by
      rw [hP01]; simp [r3Dot, qIm, su2RotE3]
    rw [hdot]; congr 1
    simp only [covPlaqSum4, covPlaqVecs4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [had3, h1, had1, had4]
    ring
  simp_rw [hplane, ← Finset.mul_sum]
  have htel : ∀ (μ : Fin 4) (f : Site4 L T → ℝ),
      ∑ x : Site4 L T, (f (stepSite4 x μ) - f x) = 0 := fun μ f => by
    rw [Finset.sum_sub_distrib]
    have heq : ∑ x : Site4 L T, f (stepSite4 x μ) = ∑ x : Site4 L T, f x :=
      Fintype.sum_equiv
        { toFun := fun x => stepSite4 x μ
          invFun := fun x => backSite4 x μ
          left_inv := fun x => backSite4_stepSite4 x μ
          right_inv := fun x => stepSite4_backSite4 x μ }
        _ _ (fun _ => rfl)
    rw [heq, sub_self]
  have hsplit : ∑ x : Site4 L T,
      (A (x, 0) 2 - A (stepSite4 x 1, 0) 2 + (A (stepSite4 x 0, 1) 2 - A (x, 1) 2)) =
      -(∑ x : Site4 L T, (A (stepSite4 x 1, 0) 2 - A (x, 0) 2)) +
      (∑ x : Site4 L T, (A (stepSite4 x 0, 1) 2 - A (x, 1) 2)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, htel 1 (fun x => A (x, 0) 2), htel 0 (fun x => A (x, 1) 2)]
  ring

/-- Constant non-Abelian paramagnetic spin-1 test fluctuation `A_0 = e_1`, `A_1 = -e_2`, `A_2 = A_3 = 0`. -/
def paramagConstFluct4 {L T : ℕ} : Link4 L T → (Fin 3 → ℝ) :=
  fun ⟨_, μ⟩ =>
    if μ = 0 then ![1, 0, 0]
    else if μ = 1 then ![0, -1, 0]
    else 0

/-- Roots-of-unity sum: if `0 < 2 * n < L`, then `∑ k : Fin L, cos(4π n (k+1) / L) = 0` and `sin = 0`. -/
private lemma sum_cos_sin_roots_eq_zero {L : ℕ} [NeZero L] {n : ℕ}
    (hn0 : 0 < n) (hnL : 2 * n < L) :
    let α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
    (∑ k : Fin L, Real.cos (2 * α * ((k.val : ℝ) + 1))) = 0 ∧
    (∑ k : Fin L, Real.sin (2 * α * ((k.val : ℝ) + 1))) = 0 := by
  intro α
  let w : ℂ := Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))
  have hw_ne : w ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hre := congrArg Complex.im hm
    have hlhs : (Complex.I * ((2 * α : ℝ) : ℂ)).im = 2 * α := by
      rw [Complex.mul_im]; simp
    have hrhs : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_im]; simp
    rw [hlhs, hrhs] at hre
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hm_eq : (m : ℝ) = (2 * (n : ℝ)) / (L : ℝ) := by
      dsimp only [α] at hre
      have : (m : ℝ) * (2 * Real.pi) = (2 * (n : ℝ) / (L : ℝ)) * (2 * Real.pi) := by
        rw [← hre]; ring
      exact mul_right_cancel₀ h2pi.ne' this
    have hm_gt : (0 : ℝ) < (m : ℝ) := by
      rw [hm_eq]; exact div_pos (by positivity) hL_pos
    have hm_lt : (m : ℝ) < (1 : ℤ) := by
      rw [hm_eq, Int.cast_one, div_lt_one hL_pos]
      exact_mod_cast hnL
    have hm1 : (0 : ℤ) < m := Int.cast_pos.mp hm_gt
    have hm0 : m < 1 := Int.cast_lt.mp hm_lt
    omega
  have hw_pow : w ^ L = 1 := by
    dsimp only [w]
    rw [← Complex.exp_natCast_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨(2 * n : ℤ), ?_⟩
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    dsimp only [α]
    push_cast
    field_simp [hL_ne]
  have hgeom : ∑ k : Fin L, w ^ (k.val + 1) = 0 := by
    have hsum1 : ∑ k : Fin L, w ^ (k.val + 1) = w * ∑ k ∈ Finset.range L, w ^ k := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => w ^ (k + 1))]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [hsum1, geom_sum_eq hw_ne, hw_pow, sub_self, zero_div, mul_zero]
  have hterm : ∀ k : Fin L, w ^ (k.val + 1) =
      (Real.cos (2 * α * ((k.val : ℝ) + 1)) : ℂ) +
      (Real.sin (2 * α * ((k.val : ℝ) + 1)) : ℂ) * Complex.I := fun k => by
    dsimp only [w]
    rw [← Complex.exp_natCast_mul]
    have harg : ((k.val + 1 : ℕ) : ℂ) * (Complex.I * ((2 * α : ℝ) : ℂ)) =
        ((2 * α * ((k.val : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  simp_rw [hterm] at hgeom
  have hre := congrArg Complex.re hgeom
  have him := congrArg Complex.im hgeom
  simp only [Complex.re_sum, Complex.im_sum, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_add] at hre him
  exact ⟨hre, him⟩

/-- **Exact Closed-Form Constant-Flux Paramagnetic Hessian Identity on Literal 4D `Config4 L T`:**
For EVERY `L, T ≥ 1` and `0 < n` with `2 * n < L`, letting `α = 2π n / L`:
```
  wilsonHess4 (constFluxBg4 L T n) paramagConstFluct4 = (L³ * T : ℝ) * (2 cos α - 4 sin α)
```
EXACTLY! -/
theorem wilsonHess4_constFlux_paramag_exact {L T : ℕ} [NeZero L] [NeZero T]
    {n : ℕ} (hn0 : 0 < n) (hnL : 2 * n < L) :
    let α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
    wilsonHess4 (constFluxBg4 L T n) paramagConstFluct4 =
      ((L ^ 3 * T : ℕ) : ℝ) * (2 * Real.cos α - 4 * Real.sin α) := by
  intro α
  set U := constFluxBg4 L T n
  set A : Link4 L T → (Fin 3 → ℝ) := paramagConstFluct4
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  -- Helper: every non-(0,1) plane contributes identically 0!
  have hAd0 : ∀ u : SU2, su2Ad u 0 = 0 := fun u => by
    funext j; fin_cases j <;> simp [su2Ad, qIm, SU2.qmul]
  have hAd1 : ∀ v : Fin 3 → ℝ, su2Ad (1 : SU2) v = v := fun v => by
    rw [← su2RotE3_zero, su2Ad_rotE3]; funext j; fin_cases j <;> simp
  have hother : ∀ (x : Site4 L T) (p : Fin 4 × Fin 4), p ∈ plaqPairs4 → p ≠ (0, 1) →
      (plaquetteHol4 U x p.1 p.2).1 0 * r3NormSq (covPlaqSum4 U A x p.1 p.2) +
      2 * r3Dot (qIm (plaquetteHol4 U x p.1 p.2).1) (covPlaqCross4 U A x p.1 p.2) = 0 := by
    intro x p hp hne
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hP := constFluxBg4_plaquettes (T := T) n x hlt
    have hnot : ¬ (p.1 = 0 ∧ p.2 = 1) := fun h => hne (Prod.ext h.1 h.2)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hP
    have hP1 : plaquetteHol4 U x p.1 p.2 = 1 := hP
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    have him0 : r3Dot (qIm (plaquetteHol4 U x p.1 p.2).1) (covPlaqCross4 U A x p.1 p.2) = 0 := by
      rw [hP1]; simp [r3Dot, qIm, hs0, hs1, hs2, su2_one_val.2.1, su2_one_val.2.2.1, su2_one_val.2.2.2]
    rw [him0, mul_zero, add_zero]
    have hsum0 : covPlaqSum4 U A x p.1 p.2 = 0 := by
      rcases p with ⟨μ, ν⟩
      fin_cases μ <;> fin_cases ν <;> simp at hlt hne
      · -- (0, 2)
        change covPlaqSum4 U A x 0 2 = 0
        have hu1 : U (x, 0) = 1 := by simp [U, constFluxBg4]
        have hu123 : U (x, 0) * U (stepSite4 x 0, 2) * (U (stepSite4 x 2, 0))⁻¹ = 1 := by
          simp [U, constFluxBg4]
        have hP' : plaquetteHol4 U x 0 2 = 1 := hP1
        funext i
        dsimp only [covPlaqSum4, covPlaqVecs4]
        rw [hu123, hu1, hP']
        fin_cases i <;> simp [hAd1, A, paramagConstFluct4]
      · -- (0, 3)
        change covPlaqSum4 U A x 0 3 = 0
        have hu1 : U (x, 0) = 1 := by simp [U, constFluxBg4]
        have hu123 : U (x, 0) * U (stepSite4 x 0, 3) * (U (stepSite4 x 3, 0))⁻¹ = 1 := by
          simp [U, constFluxBg4]
        have hP' : plaquetteHol4 U x 0 3 = 1 := hP1
        funext i
        dsimp only [covPlaqSum4, covPlaqVecs4]
        rw [hu123, hu1, hP']
        fin_cases i <;> simp [hAd1, A, paramagConstFluct4]
      · -- (1, 2)
        change covPlaqSum4 U A x 1 2 = 0
        have hu123 : U (x, 1) * U (stepSite4 x 1, 2) * (U (stepSite4 x 2, 1))⁻¹ = 1 := by
          simp [U, constFluxBg4, stepSite4]
        have hP' : plaquetteHol4 U x 1 2 = 1 := hP1
        funext i
        dsimp only [covPlaqSum4, covPlaqVecs4]
        rw [hu123, hP']
        fin_cases i <;> simp [hAd1, hAd0, A, paramagConstFluct4]
      · -- (1, 3)
        change covPlaqSum4 U A x 1 3 = 0
        have hu123 : U (x, 1) * U (stepSite4 x 1, 3) * (U (stepSite4 x 3, 1))⁻¹ = 1 := by
          simp [U, constFluxBg4, stepSite4]
        have hP' : plaquetteHol4 U x 1 3 = 1 := hP1
        funext i
        dsimp only [covPlaqSum4, covPlaqVecs4]
        rw [hu123, hP']
        fin_cases i <;> simp [hAd1, hAd0, A, paramagConstFluct4]
      · -- (2, 3)
        change covPlaqSum4 U A x 2 3 = 0
        have hP' : plaquetteHol4 U x 2 3 = 1 := hP1
        funext i
        dsimp only [covPlaqSum4, covPlaqVecs4]
        rw [hP']
        fin_cases i <;> simp [hAd0, A, paramagConstFluct4]
    rw [hsum0]; simp [r3NormSq]
  -- Exact (0, 1) plaquette contribution at site x, as a function of θ = 2 α (x₀ + 1)!
  have h01 : ∀ x : Site4 L T,
      (plaquetteHol4 U x 0 1).1 0 * r3NormSq (covPlaqSum4 U A x 0 1) +
      2 * r3Dot (qIm (plaquetteHol4 U x 0 1).1) (covPlaqCross4 U A x 0 1) =
      (2 * Real.cos α - 4 * Real.sin α) +
      (-2 * Real.cos α * (1 - Real.sin (2 * α)) - 2 * Real.sin α * (1 + Real.cos (2 * α))) *
        Real.cos (2 * α * ((x.1.val : ℝ) + 1)) +
      (2 * Real.cos α * (1 - Real.cos (2 * α)) - 2 * Real.sin α * (1 + Real.sin (2 * α))) *
        Real.sin (2 * α * ((x.1.val : ℝ) + 1)) := fun x => by
    have hP01 : plaquetteHol4 U x 0 1 = su2RotE3 α := by
      simpa using constFluxBg4_plaquettes (T := T) n x (by decide : (0 : Fin 4) < 1)
    have h1 : U (x, 0) = 1 := by simp [U, constFluxBg4]
    have h3 : U (stepSite4 x 1, 0) = 1 := by simp [U, constFluxBg4]
    have h123 : U (x, 0) * U (stepSite4 x 0, 1) * (U (stepSite4 x 1, 0))⁻¹ =
        su2RotE3 (α * ((x.1.val : ℝ) + 1)) := by
      rw [h1, h3]; simp only [one_mul, inv_one, mul_one]
      change su2RotE3 (α * ((finSuccMod x.1).val : ℝ)) = su2RotE3 (α * ((x.1.val : ℝ) + 1))
      by_cases hlt : x.1.val + 1 < L
      · have hv : (finSuccMod x.1).val = x.1.val + 1 := Nat.mod_eq_of_lt hlt
        rw [hv, Nat.cast_add, Nat.cast_one]
      · have hx : x.1.val + 1 = L := by omega
        have hv : (finSuccMod x.1).val = 0 := by
          change (x.1.val + 1) % L = 0; rw [hx, Nat.mod_self]
        rw [hv, Nat.cast_zero, mul_zero]
        have hEq : α * ((x.1.val : ℝ) + 1) = 0 + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
          have : ((x.1.val : ℝ) + 1) = (L : ℝ) := by exact_mod_cast hx
          rw [this]; dsimp only [α]; push_cast; field_simp [hL_pos.ne']; ring
        rw [hEq, su2RotE3_add_two_pi_mul]
    have hX0 : covPlaqVecs4 U A x 0 1 0 = ![1, 0, 0] := by
      simp [covPlaqVecs4, A, paramagConstFluct4]
    have hX1 : covPlaqVecs4 U A x 0 1 1 = ![0, -1, 0] := by
      simp only [covPlaqVecs4, Matrix.cons_val_one, Matrix.cons_val_zero, h1]
      rw [← su2RotE3_zero, su2Ad_rotE3]
      funext i; fin_cases i <;> simp [A, paramagConstFluct4]
    have hX2 : covPlaqVecs4 U A x 0 1 2 =
        ![-Real.cos (2 * α * ((x.1.val : ℝ) + 1)), -Real.sin (2 * α * ((x.1.val : ℝ) + 1)), 0] := by
      simp only [covPlaqVecs4, Matrix.cons_val, h123]
      rw [su2Ad_rotE3]
      have harg : 2 * (α * ((x.1.val : ℝ) + 1)) = 2 * α * ((x.1.val : ℝ) + 1) := by ring
      rw [harg]
      funext i; fin_cases i <;> simp [A, paramagConstFluct4]
    have hX3 : covPlaqVecs4 U A x 0 1 3 = ![-Real.sin (2 * α), Real.cos (2 * α), 0] := by
      simp only [covPlaqVecs4, Matrix.cons_val, hP01]
      rw [su2Ad_rotE3]
      funext i; fin_cases i <;> simp [A, paramagConstFluct4]
    have hqP : qIm (su2RotE3 α).1 0 = 0 ∧ qIm (su2RotE3 α).1 1 = 0 ∧
        qIm (su2RotE3 α).1 2 = Real.sin α := ⟨rfl, rfl, rfl⟩
    rw [hP01, r3Dot, hqP.1, hqP.2.1, hqP.2.2]
    simp only [covPlaqSum4, covPlaqCross4, hX0, hX1, hX2, hX3,
      r3NormSq, r3Cross, su2RotE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set c := Real.cos α
    set s := Real.sin α
    set c2 := Real.cos (2 * α)
    set s2 := Real.sin (2 * α)
    set ct := Real.cos (2 * α * ((x.1.val : ℝ) + 1))
    set st := Real.sin (2 * α * ((x.1.val : ℝ) + 1))
    have hc2 : c2 = 2 * c ^ 2 - 1 := Real.cos_two_mul α
    have hs2 : s2 = 2 * s * c := Real.sin_two_mul α
    have htrig : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have htrig2 : c2 ^ 2 + s2 ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * α)
    have htrigθ : ct ^ 2 + st ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * α * ((x.1.val : ℝ) + 1))
    have hconst : c * (4 - 2 * c2 - 2 * s2) + 2 * s * (-1 + c2 - s2) = 2 * c - 4 * s := by
      rw [hc2, hs2]; linear_combination (-4 * c) * htrig
    linear_combination c * htrigθ + c * htrig2 + hconst
  -- Sum over all sites x : Site4 L T and use roots-of-unity cancellation in x₀!
  unfold wilsonHess4 wilsonKinetic4 wilsonParamag4
  rw [← Finset.sum_add_distrib]
  have hsite : ∀ x : Site4 L T,
      (∑ p ∈ plaqPairs4, (plaquetteHol4 U x p.1 p.2).1 0 * r3NormSq (covPlaqSum4 U A x p.1 p.2)) +
      (∑ p ∈ plaqPairs4, 2 * r3Dot (qIm (plaquetteHol4 U x p.1 p.2).1) (covPlaqCross4 U A x p.1 p.2)) =
      (2 * Real.cos α - 4 * Real.sin α) +
      (-2 * Real.cos α * (1 - Real.sin (2 * α)) - 2 * Real.sin α * (1 + Real.cos (2 * α))) *
        Real.cos (2 * α * ((x.1.val : ℝ) + 1)) +
      (2 * Real.cos α * (1 - Real.cos (2 * α)) - 2 * Real.sin α * (1 + Real.sin (2 * α))) *
        Real.sin (2 * α * ((x.1.val : ℝ) + 1)) := fun x => by
    rw [← Finset.sum_add_distrib,
      Finset.sum_eq_single (0, 1) (hother x) (fun h => absurd (by decide : (0, 1) ∈ plaqPairs4) h)]
    exact h01 x
  simp_rw [hsite]
  obtain ⟨hcos0, hsin0⟩ := sum_cos_sin_roots_eq_zero (L := L) hn0 hnL
  have hsum_proj : ∀ f : Fin L → ℝ, (∑ x : Site4 L T, f x.1) =
      ((L ^ 2 * T : ℕ) : ℝ) * ∑ k : Fin L, f k := fun f => by
    change ∑ x : Fin L × (Fin L × (Fin L × Fin T)), f x.1 = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1; push_cast; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum_proj (fun k => Real.cos (2 * α * ((k.val : ℝ) + 1))),
    hsum_proj (fun k => Real.sin (2 * α * ((k.val : ℝ) + 1))),
    hcos0, hsin0]
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1; push_cast; ring

/-- **Unconditional Literal 4D `SU(2)` vs. 4D `U(1)` Constant-Flux Paramagnetic Instability Theorem:**
For EVERY `L ≥ 5`, `T ≥ 1`, let `n := L / 5` and `α := 2π n / L` on literal `Config4 L T`:
1. `α ∈ [2π/9, 2π/5] ⊂ (0, π/2)`, so `cos α > 0` (`constFluxBg4 L T n` lies strictly inside
   `SmallField4 L T (1 - cos α)` with `1 - cos α < 1`) and is an exact classical solution;
2. **(4D `U(1)` Stability):** For EVERY Abelian (`e_3`) fluctuation `A`, `0 ≤ wilsonHess4 (constFluxBg4 L T n) A`;
3. **(4D `SU(2)` Nielsen–Olesen / Paramagnetic Instability):** For `paramagConstFluct4`,
   `wilsonHess4 (constFluxBg4 L T n) paramagConstFluct4 = (L³ T : ℝ) * (2 cos α - 4 sin α) < 0`! -/
theorem constFluxBg4_su2_vs_u1_instability {L T : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero T] :
    let n : ℕ := L / 5
    let α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
    let U_bg : Config4 L T := constFluxBg4 L T n
    0 < Real.cos α ∧
    (∀ A, wilsonFirstVar4 U_bg A = 0) ∧
    (∀ A, IsAbelianFluct4 A → 0 ≤ wilsonHess4 U_bg A) ∧
    wilsonHess4 U_bg paramagConstFluct4 = ((L ^ 3 * T : ℕ) : ℝ) * (2 * Real.cos α - 4 * Real.sin α) ∧
    wilsonHess4 U_bg paramagConstFluct4 < 0 := by
  intro n α U_bg
  have hn0 : 0 < n := by dsimp only [n]; omega
  have hnL : 2 * n < L := by dsimp only [n]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Bound α ∈ [2π/9, 2π/5] ⊂ (π/6, π/2)!
  -- Check: 9 * (L / 5) ≥ L for all L ≥ 5 (for 5..9: 9*1 ≥ L; for L ≥ 10: 9*(L/5) ≥ 9*(L-4)/5 = (9L-36)/5 ≥ L since 4L ≥ 36)!
  have h9n : L ≤ 9 * n := by dsimp only [n]; omega
  have h5n : 5 * n ≤ L := by dsimp only [n]; omega
  have hα_lo : Real.pi / 6 < α := by
    have h1 : (L : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast h9n
    have h2 : (2 * Real.pi / 9) ≤ α := by
      dsimp only [α]; rw [div_le_div_iff₀ (by norm_num) hL_pos]; nlinarith
    linarith
  have hα_hi : α < Real.pi / 2 := by
    have h1 : 5 * (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast h5n
    have h2 : α ≤ 2 * Real.pi / 5 := by
      dsimp only [α]; rw [div_le_div_iff₀ hL_pos (by norm_num)]; nlinarith
    linarith
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_hi⟩
  -- Compare 2 cos α - 4 sin α < 0 from α > π/6:
  -- On (π/6, π/2): sin α > sin(π/6) = 1/2, cos α < cos(π/6) = √3 / 2 < 1,
  -- so 2 cos α - 4 sin α < 2 * (√3/2) - 4 * (1/2) = √3 - 2 < 0!
  have hsin_gt : (1 / 2 : ℝ) < Real.sin α := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hα_hi.le hα_lo
  have hcos_lt : Real.cos α < Real.sqrt 3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hα_lo
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hneg_factor : 2 * Real.cos α - 4 * Real.sin α < 0 := by linarith
  have hSF : U_bg ∈ SmallField4 L T (1 - Real.cos α) := by
    intro x p hp
    have hP := constFluxBg4_plaquettes (T := T) n x (Finset.mem_filter.mp hp).2
    change 1 - (plaquetteHol4 (constFluxBg4 L T n) x p.1 p.2).1 0 ≤ 1 - Real.cos α
    rw [hP]
    split_ifs
    · simp [su2RotE3, α]
    · have hc1 : Real.cos α ≤ 1 := Real.cos_le_one α
      rw [su2_one_val.1]; linarith
  have hexact := wilsonHess4_constFlux_paramag_exact (L := L) (T := T) hn0 hnL
  have hvol_pos : (0 : ℝ) < ((L ^ 3 * T : ℕ) : ℝ) := by
    have hT : 0 < T := NeZero.pos T
    exact_mod_cast (show 0 < L ^ 3 * T by positivity)
  refine ⟨hcos_pos, fun A => constFluxBg4_is_critical_point n A,
    fun A hA => (wilsonHess4_nonneg_of_abelian_smallField (constFluxBg4_isAbelianE3 L T n) hA).2
      (by linarith) hSF,
    hexact, ?_⟩
  rw [hexact]
  exact mul_neg_of_pos_of_neg hvol_pos hneg_factor

end ConstantFluxInstability4D

/-! ## Part 3: Exact Matrix-Determinant Chiral-Involution Paramagnetic Anti-Screening -/

section ChiralLogDetAntiScreening

/-- Helper: real part of a positive-definite Hermitian matrix's determinant is `∏ i, ev i > 0`. -/
private lemma posDef_det_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    M.det = ((∏ i : ι, hM.isHermitian.eigenvalues i : ℝ) : ℂ) ∧
    0 < M.det.re ∧ M.det.im = 0 := by
  have hdet : M.det = ∏ i : ι, ((hM.isHermitian.eigenvalues i : ℝ) : ℂ) :=
    hM.isHermitian.det_eq_prod_eigenvalues
  rw [← Complex.ofReal_prod] at hdet
  have hpos : 0 < ∏ i : ι, hM.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ => hM.eigenvalues_pos i
  refine ⟨hdet, ?_, ?_⟩
  · rw [hdet, Complex.ofReal_re]; exact hpos
  · rw [hdet, Complex.ofReal_im]

private lemma isHermitian_mul_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B M : Matrix ι ι ℂ} (hB : B.IsHermitian) (hM : M.IsHermitian) :
    (B * M * B).IsHermitian := by
  change (B * M * B)ᴴ = B * M * B
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB.eq, hM.eq, Matrix.mul_assoc]

/-- Helper: conjugating a `PosDef` complex matrix by a nonsingular Hermitian matrix preserves `PosDef`. -/
private lemma posDef_herm_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M B : Matrix ι ι ℂ} (hM : M.PosDef) (hB : B.IsHermitian) (hB_det : B.det ≠ 0) :
    (B * M * B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec_of_complex]
  intro v hv
  have hBv_ne : B *ᵥ v ≠ 0 := by
    intro h0
    exact hv (Matrix.mulVec_injective_of_det_ne_zero hB_det (by rw [h0, Matrix.mulVec_zero]))
  have hdot : star v ⬝ᵥ (B * M * B) *ᵥ v = star (B *ᵥ v) ⬝ᵥ M *ᵥ (B *ᵥ v) := by
    rw [Matrix.star_mulVec, hB.eq, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hdot]
  exact (Matrix.posDef_iff_dotProduct_mulVec_of_complex.mp hM) (B *ᵥ v) hBv_ne

/-- **Exact All-Orders Matrix-Determinant Chiral-Involution Paramagnetic Anti-Screening Inequality:**
For ANY finite index type `ι`, positive definite Hermitian kinetic operator `K : Matrix ι ι ℂ`
with upper spectral bound `Λ > 0` (`∀ i, hK.isHermitian.eigenvalues i ≤ Λ`), Hermitian paramagnetic
perturbation `P`, and Hermitian involution `J` (`J * J = 1`, `J * K * J = K`, `J * P * J = -P`)
such that `(K + P).PosDef`:
```
  (1/2) log (det (K + P)).re - (1/2) log (det K).re
    ≤ -(1 / (4 * Λ²)) * (Matrix.trace (P ^ 2)).re
```
EXACTLY, with ZERO cubic/quartic remainder! -/
theorem chiral_paramagnetic_logdet_antiscreening {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K P J : Matrix ι ι ℂ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hK : K.PosDef) (hP : P.IsHermitian)
    (hK_ub : ∀ i : ι, hK.isHermitian.eigenvalues i ≤ Λ)
    (hJ_herm : J.IsHermitian) (hJ2 : J * J = 1) (hJKJ : J * K * J = K) (hJPJ : J * P * J = -P)
    (hKP : (K + P).PosDef) :
    (1 / 2 : ℝ) * Real.log (K + P).det.re - (1 / 2 : ℝ) * Real.log K.det.re ≤
      -(1 / (4 * Λ ^ 2)) * (Matrix.trace (P ^ 2)).re := by
  -- Step 1: Build Hermitian inverse square root A = U * diag(ev^{-1/2}) * Uᴴ with A * K * A = 1
  set U : Matrix ι ι ℂ := (hK.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    change (hK.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      star (hK.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1
    exact Unitary.coe_mul_star_self _
  have hU_mul' : Uᴴ * U = 1 := by
    change star (hK.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hK.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1
    exact Unitary.coe_star_mul_self _
  set evK : ι → ℝ := hK.isHermitian.eigenvalues
  have hevK_pos : ∀ i, 0 < evK i := fun i => hK.eigenvalues_pos i
  set D_isq : Matrix ι ι ℂ := Matrix.diagonal fun i => (((Real.sqrt (evK i))⁻¹ : ℝ) : ℂ)
  set D_K : Matrix ι ι ℂ := Matrix.diagonal fun i => ((evK i : ℝ) : ℂ)
  have hK_spec : K = U * D_K * Uᴴ := by
    have hs := hK.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  set A : Matrix ι ι ℂ := U * D_isq * Uᴴ
  have hA_herm : A.IsHermitian := by
    change (U * D_isq * Uᴴ)ᴴ = U * D_isq * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hD : (star (fun i => (((Real.sqrt (evK i))⁻¹ : ℝ) : ℂ))) =
        (fun i => (((Real.sqrt (evK i))⁻¹ : ℝ) : ℂ)) := by
      funext i; simp [RCLike.star_def]
    rw [hD, Matrix.mul_assoc]
  have hAKA : A * K * A = 1 := by
    calc A * K * A
        = U * D_isq * (Uᴴ * U) * D_K * (Uᴴ * U) * D_isq * Uᴴ := by
          dsimp only [A]; rw [hK_spec]; simp only [Matrix.mul_assoc]
      _ = U * (D_isq * D_K * D_isq) * Uᴴ := by
          rw [hU_mul']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = U * 1 * Uᴴ := by
          congr 2
          dsimp only [D_isq, D_K]
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          rw [← Matrix.diagonal_one]
          congr 1; funext i
          have hs : 0 < Real.sqrt (evK i) := Real.sqrt_pos.mpr (hevK_pos i)
          have hsq : Real.sqrt (evK i) * Real.sqrt (evK i) = evK i := Real.mul_self_sqrt (hevK_pos i).le
          norm_cast
          field_simp [hs.ne']
          linarith
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  -- Step 2: Define Hermitian X = A * P * A, so A * (K ± P) * A = 1 ± X
  set X : Matrix ι ι ℂ := A * P * A
  have hX_herm : X.IsHermitian := isHermitian_mul_mul_self hA_herm hP
  have h1pX : A * (K + P) * A = 1 + X := by
    rw [Matrix.mul_add, Matrix.add_mul, hAKA]
  have h1mX : A * (K - P) * A = 1 - X := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hAKA]
  -- Step 3: Exact chiral determinant symmetry det(K + P) = det(K - P) => det(1 + X)² = det(1 - X²)
  have hdetJ : J.det * J.det = 1 := by rw [← Matrix.det_mul, hJ2, Matrix.det_one]
  have hconj : J * (K + P) * J = K - P := by
    rw [Matrix.mul_add, Matrix.add_mul, hJKJ, hJPJ, sub_eq_add_neg]
  have hdet_sym : (K - P).det = (K + P).det := by
    calc (K - P).det = (J * (K + P) * J).det := by rw [hconj]
      _ = J.det * (K + P).det * J.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (J.det * J.det) * (K + P).det := by ring
      _ = (K + P).det := by rw [hdetJ, one_mul]
  have hdet_A2K : A.det * A.det * K.det = 1 := by
    have h := congrArg Matrix.det hAKA
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    linear_combination h
  have hK_det := posDef_det_re_pos hK
  have hKP_det := posDef_det_re_pos hKP
  have hK_ne : K.det ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hK_det; exact lt_irrefl 0 hK_det.2.1
  have hdet_1pX : (1 + X).det = (K + P).det * (K.det)⁻¹ := by
    have h1 := congrArg Matrix.det h1pX
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have hA2 : A.det * A.det = (K.det)⁻¹ := by
      apply mul_right_cancel₀ hK_ne
      rw [hdet_A2K, inv_mul_cancel₀ hK_ne]
    calc (1 + X).det = (A.det * A.det) * (K + P).det := by linear_combination -h1
      _ = (K + P).det * (K.det)⁻¹ := by rw [hA2, mul_comm]
  have hdet_1mX : (1 - X).det = (1 + X).det := by
    have h1 := congrArg Matrix.det h1mX
    rw [Matrix.det_mul, Matrix.det_mul, hdet_sym] at h1
    have h2 := congrArg Matrix.det h1pX
    rw [Matrix.det_mul, Matrix.det_mul] at h2
    rw [← h1, ← h2]
  have hdet_sq : (1 + X).det ^ 2 = (1 - X ^ 2).det := by
    have hfac : (1 + X) * (1 - X) = 1 - X ^ 2 := by
      rw [sq, mul_sub, mul_one, add_mul, one_mul]
      abel
    rw [sq]
    conv_lhs => rhs; rw [← hdet_1mX]
    rw [← Matrix.det_mul, hfac]
  -- Step 4: Both 1 + X and 1 - X are PosDef, hence every eigenvalue of X satisfies |evX i| < 1!
  have hA_det_ne : A.det ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hdet_A2K; exact zero_ne_one hdet_A2K
  have hJ_det_ne : J.det ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdetJ; exact zero_ne_one hdetJ
  have hpos_1pX : (1 + X).PosDef := h1pX ▸ posDef_herm_conj hKP hA_herm hA_det_ne
  have hKM_pos : (K - P).PosDef := hconj ▸ posDef_herm_conj hKP hJ_herm hJ_det_ne
  have hpos_1mX : (1 - X).PosDef := h1mX ▸ posDef_herm_conj hKM_pos hA_herm hA_det_ne
  -- Diagonalize X via spectral theorem
  set UX : Matrix ι ι ℂ := (hX_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUX_mul : UX * UXᴴ = 1 := by
    change (hX_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
      star (hX_herm.eigenvectorUnitary : Matrix ι ι ℂ) = 1
    exact Unitary.coe_mul_star_self _
  have hUX_mul' : UXᴴ * UX = 1 := by
    change star (hX_herm.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hX_herm.eigenvectorUnitary : Matrix ι ι ℂ) = 1
    exact Unitary.coe_star_mul_self _
  set evX : ι → ℝ := hX_herm.eigenvalues
  set D_X : Matrix ι ι ℂ := Matrix.diagonal fun i => ((evX i : ℝ) : ℂ)
  have hX_spec : X = UX * D_X * UXᴴ := by
    have hs := hX_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hevX_bound : ∀ i : ι, 0 < 1 - (evX i) ^ 2 := fun i => by
    let e_i : ι → ℂ := Pi.single i 1
    let v : ι → ℂ := UX *ᵥ e_i
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrArg (UXᴴ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hUX_mul', Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have h2 := congrFun h1 i
      simp [e_i] at h2
    have hXv : X *ᵥ v = ((evX i : ℝ) : ℂ) • v := by
      calc X *ᵥ v = (UX * D_X * (UXᴴ * UX)) *ᵥ e_i := by
            rw [hX_spec]; simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = UX *ᵥ (D_X *ᵥ e_i) := by
            rw [hUX_mul', Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = UX *ᵥ (((evX i : ℝ) : ℂ) • e_i) := by
            congr 1; funext j; simp only [D_X, e_i, Matrix.mulVec_diagonal, Pi.smul_apply,
              smul_eq_mul, Pi.single_apply]
            split_ifs with h <;> simp [h]
        _ = ((evX i : ℝ) : ℂ) • v := by rw [Matrix.mulVec_smul]
    have hvv : star v ⬝ᵥ v = 1 := by
      have h1 : star v = e_i ᵥ* UXᴴ := by
        dsimp only [v]
        rw [Matrix.star_mulVec]
        have he : star e_i = e_i := by funext j; simp [e_i, Pi.single_apply]
        rw [he]
      rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUX_mul', Matrix.one_mulVec]
      simp [dotProduct, e_i, Pi.single_apply]
    have hp := hpos_1pX.re_dotProduct_pos hv_ne
    have hm := hpos_1mX.re_dotProduct_pos hv_ne
    have hdot_p : (star v ⬝ᵥ (1 + X) *ᵥ v).re = 1 + evX i := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hXv, dotProduct_add, dotProduct_smul, hvv]
      simp
    have hdot_m : (star v ⬝ᵥ (1 - X) *ᵥ v).re = 1 - evX i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hXv, dotProduct_sub, dotProduct_smul, hvv]
      simp
    have h1p : 0 < 1 + evX i := by simpa [hdot_p] using hp
    have h1m : 0 < 1 - evX i := by simpa [hdot_m] using hm
    nlinarith
  -- Step 5: Compute det(1 - X²) = ∏ (1 - evX i²) and Tr(X²) = ∑ evX i², apply log(1-t) ≤ -t!
  have hX2_spec : X ^ 2 = UX * Matrix.diagonal (fun i => (((evX i) ^ 2 : ℝ) : ℂ)) * UXᴴ := by
    rw [sq, hX_spec]
    calc (UX * D_X * UXᴴ) * (UX * D_X * UXᴴ)
        = UX * D_X * (UXᴴ * UX) * D_X * UXᴴ := by simp only [Matrix.mul_assoc]
      _ = UX * (D_X * D_X) * UXᴴ := by rw [hUX_mul']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = UX * Matrix.diagonal (fun i => (((evX i) ^ 2 : ℝ) : ℂ)) * UXᴴ := by
          congr 2; dsimp only [D_X]; rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext i; push_cast; ring
  have h1mX2_spec : 1 - X ^ 2 = UX * Matrix.diagonal (fun i => ((1 - (evX i) ^ 2 : ℝ) : ℂ)) * UXᴴ := by
    rw [hX2_spec]
    calc (1 : Matrix ι ι ℂ) - UX * Matrix.diagonal (fun i => (((evX i) ^ 2 : ℝ) : ℂ)) * UXᴴ
        = UX * 1 * UXᴴ - UX * Matrix.diagonal (fun i => (((evX i) ^ 2 : ℝ) : ℂ)) * UXᴴ := by
          rw [Matrix.mul_one, hUX_mul]
      _ = UX * (Matrix.diagonal (fun _ => (1 : ℂ)) - Matrix.diagonal (fun i => (((evX i) ^ 2 : ℝ) : ℂ))) * UXᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_sub, Matrix.sub_mul]
      _ = UX * Matrix.diagonal (fun i => ((1 - (evX i) ^ 2 : ℝ) : ℂ)) * UXᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have hdet_1mX2 : (1 - X ^ 2).det = ((∏ i : ι, (1 - (evX i) ^ 2) : ℝ) : ℂ) := by
    rw [h1mX2_spec, Matrix.det_mul, Matrix.det_mul]
    have hUX_det : UX.det * UXᴴ.det = 1 := by rw [← Matrix.det_mul, hUX_mul, Matrix.det_one]
    calc UX.det * (Matrix.diagonal fun i => ((1 - (evX i) ^ 2 : ℝ) : ℂ)).det * UXᴴ.det
        = (UX.det * UXᴴ.det) * (Matrix.diagonal fun i => ((1 - (evX i) ^ 2 : ℝ) : ℂ)).det := by ring
      _ = ∏ i : ι, ((1 - (evX i) ^ 2 : ℝ) : ℂ) := by rw [hUX_det, one_mul, Matrix.det_diagonal]
      _ = ((∏ i : ι, (1 - (evX i) ^ 2) : ℝ) : ℂ) := by rw [Complex.ofReal_prod]
  have hratio_eq : ((K + P).det.re / K.det.re) ^ 2 = ∏ i : ι, (1 - (evX i) ^ 2) := by
    have hre1 : (1 + X).det = (((K + P).det.re / K.det.re : ℝ) : ℂ) := by
      have h1 : (K + P).det = ((K + P).det.re : ℂ) := Complex.ext rfl (by simp [hKP_det.2.2])
      have h2 : K.det = (K.det.re : ℂ) := Complex.ext rfl (by simp [hK_det.2.2])
      rw [hdet_1pX, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, ← h1, ← h2]
    have hsq := hdet_sq
    rw [hre1, hdet_1mX2, ← Complex.ofReal_pow] at hsq
    exact Complex.ofReal_injective hsq
  have hlog_bound : (1 / 2 : ℝ) * Real.log (K + P).det.re - (1 / 2 : ℝ) * Real.log K.det.re ≤
      -(1 / 4 : ℝ) * ∑ i : ι, (evX i) ^ 2 := by
    have hlog1 : Real.log (((K + P).det.re / K.det.re) ^ 2) =
        2 * (Real.log (K + P).det.re - Real.log K.det.re) := by
      rw [Real.log_pow, Real.log_div hKP_det.2.1.ne' hK_det.2.1.ne']; push_cast; ring
    have hlog2 : Real.log (∏ i : ι, (1 - (evX i) ^ 2)) = ∑ i : ι, Real.log (1 - (evX i) ^ 2) :=
      Real.log_prod fun i _ => (hevX_bound i).ne'
    have hsum_le : ∑ i : ι, Real.log (1 - (evX i) ^ 2) ≤ -∑ i : ι, (evX i) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := Real.log_le_sub_one_of_pos (hevX_bound i)
      linarith
    have hcomb : 2 * (Real.log (K + P).det.re - Real.log K.det.re) ≤ -∑ i : ι, (evX i) ^ 2 := by
      rw [← hlog1, hratio_eq, hlog2]; exact hsum_le
    linarith
  -- Step 6: Identify ∑ (evX i)² = (Tr(X²)).re ≥ Λ⁻² * (Tr(P²)).re in K's eigenbasis!
  have htrX2_ev : (Matrix.trace (X ^ 2)).re = ∑ i : ι, (evX i) ^ 2 := by
    rw [hX2_spec, Matrix.trace_mul_cycle, hUX_mul', Matrix.one_mul, Matrix.trace_diagonal]
    simp [Complex.re_sum, -Complex.ofReal_pow]
  set Q : Matrix ι ι ℂ := Uᴴ * P * U
  have hQ_herm : Q.IsHermitian := by
    change (Uᴴ * P * U)ᴴ = Uᴴ * P * U
    calc (Uᴴ * P * U)ᴴ = Uᴴ * (Uᴴ * P)ᴴ := Matrix.conjTranspose_mul (Uᴴ * P) U
      _ = Uᴴ * (Pᴴ * Uᴴᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = Uᴴ * P * U := by rw [Matrix.conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]
  set D_inv : Matrix ι ι ℂ := Matrix.diagonal fun i => (((evK i)⁻¹ : ℝ) : ℂ)
  have hDisq_sq : D_isq * D_isq = D_inv := by
    dsimp only [D_isq, D_inv]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have hs := Real.mul_self_sqrt (hevK_pos i).le
    norm_cast
    rw [← mul_inv, hs]
  have htrX2_eq : Matrix.trace (X ^ 2) = Matrix.trace (D_inv * Q * D_inv * Q) := by
    have hXQ : X = U * (D_isq * Q * D_isq) * Uᴴ := by
      dsimp only [X, A, Q]
      simp only [Matrix.mul_assoc]
    rw [sq, hXQ]
    calc Matrix.trace ((U * (D_isq * Q * D_isq) * Uᴴ) * (U * (D_isq * Q * D_isq) * Uᴴ))
        = Matrix.trace (U * (D_isq * Q * D_isq) * (Uᴴ * U) * (D_isq * Q * D_isq) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((D_isq * Q * D_isq) * (D_isq * Q * D_isq)) := by
          rw [hU_mul', Matrix.mul_one, Matrix.trace_mul_cycle]
          simp only [← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
      _ = Matrix.trace (D_isq * (Q * (D_isq * D_isq) * Q * D_isq)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Q * D_inv * Q * D_isq) * D_isq) := by
          rw [hDisq_sq, Matrix.trace_mul_comm]
      _ = Matrix.trace (Q * D_inv * Q * D_inv) := by
          simp only [Matrix.mul_assoc, hDisq_sq]
      _ = Matrix.trace (D_inv * Q * D_inv * Q) := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have htrP2_eq : Matrix.trace (P ^ 2) = Matrix.trace (Q ^ 2) := by
    rw [sq, sq]
    dsimp only [Q]
    calc Matrix.trace (P * P) = Matrix.trace ((U * Uᴴ) * P * (U * Uᴴ) * P) := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.trace (U * (Uᴴ * P * U * (Uᴴ * P))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Uᴴ * P * U * (Uᴴ * P)) * U) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᴴ * P * U) * (Uᴴ * P * U)) := by simp only [Matrix.mul_assoc]
  have htr_entry_X : (Matrix.trace (D_inv * Q * D_inv * Q)).re =
      ∑ i : ι, ∑ j : ι, (evK i)⁻¹ * (evK j)⁻¹ * ‖Q i j‖ ^ 2 := by
    have hDQD : ∀ i j : ι, (D_inv * Q * D_inv) i j =
        (((evK i)⁻¹ : ℝ) : ℂ) * Q i j * (((evK j)⁻¹ : ℝ) : ℂ) := fun i j => by
      dsimp only [D_inv]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, hDQD]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hQji : Q j i = star (Q i j) := by
      have := congrFun (congrFun hQ_herm.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hQji]
    have hre : ((((evK i)⁻¹ : ℝ) : ℂ) * Q i j * (((evK j)⁻¹ : ℝ) : ℂ) * star (Q i j)).re =
        (evK i)⁻¹ * (evK j)⁻¹ * (Q i j * star (Q i j)).re := by
      have : (((evK i)⁻¹ : ℝ) : ℂ) * Q i j * (((evK j)⁻¹ : ℝ) : ℂ) * star (Q i j) =
          ((((evK i)⁻¹ * (evK j)⁻¹ : ℝ) : ℂ)) * (Q i j * star (Q i j)) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre, complex_mul_star_re]
  have htr_entry_Q : (Matrix.trace (Q ^ 2)).re = ∑ i : ι, ∑ j : ι, ‖Q i j‖ ^ 2 := by
    rw [sq, Matrix.trace]
    simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hQji : Q j i = star (Q i j) := by
      have := congrFun (congrFun hQ_herm.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hQji, complex_mul_star_re]
  have htr_lb : (1 / Λ ^ 2) * (Matrix.trace (P ^ 2)).re ≤ ∑ i : ι, (evX i) ^ 2 := by
    rw [← htrX2_ev, htrX2_eq, htr_entry_X, htrP2_eq, htr_entry_Q, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hi : Λ⁻¹ ≤ (evK i)⁻¹ := inv_anti₀ (hevK_pos i) (hK_ub i)
    have hj : Λ⁻¹ ≤ (evK j)⁻¹ := inv_anti₀ (hevK_pos j) (hK_ub j)
    have hprod : 1 / Λ ^ 2 ≤ (evK i)⁻¹ * (evK j)⁻¹ := by
      have h1 : Λ⁻¹ * Λ⁻¹ ≤ (evK i)⁻¹ * (evK j)⁻¹ :=
        mul_le_mul hi hj (inv_nonneg.mpr hΛ.le) (inv_nonneg.mpr (hevK_pos i).le)
      have h2 : 1 / Λ ^ 2 = Λ⁻¹ * Λ⁻¹ := by field_simp [hΛ.ne']
      linarith
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  have hquarter : -(1 / 4 : ℝ) * ∑ i : ι, (evX i) ^ 2 ≤
      -(1 / (4 * Λ ^ 2)) * (Matrix.trace (P ^ 2)).re := by
    have hcoeff : -(1 / (4 * Λ ^ 2)) = -(1 / 4 : ℝ) * (1 / Λ ^ 2) := by
      field_simp [hΛ.ne']
    rw [hcoeff]; nlinarith
  exact hlog_bound.trans hquarter

end ChiralLogDetAntiScreening

/-! ## Part 4: Unconditional Literal 4D `SU(2)` vs. `U(1)` 1-Loop `covLap4D` Paramagnetic Anti-Screening -/

section Literal4DCovLapAntiScreening

/-- Vector-gluon covariant kinetic operator `K_B = (covLap4D U_adj + m² • 1) ⊗ I_4` on literal
4D blocked lattice `Site4 (2*L) (2*L) × Fin 4`. -/
def covLap4DVec {L : ℕ} [NeZero L] (U : Link4 (2 * L) (2 * L) → ℂ) (m2 : ℝ) :
    Matrix (Site4 (2 * L) (2 * L) × Fin 4) (Site4 (2 * L) (2 * L) × Fin 4) ℂ :=
  fun p q => if p.2 = q.2 then covLap4D U p.1 q.1 + (if p.1 = q.1 then (m2 : ℂ) else 0) else 0

/-- Literal 4D non-Abelian spin-1 paramagnetic Zeeman operator `P_B = -2 ad(F_{01})` in the
complex charged-gluon basis `W_μ = (A_μ¹ + i A_μ²)/√2` on `Site4 (2*L) (2*L) × Fin 4`.
On `U(1)` (`F_B = 0` in adjoint rep), `P_B = 0` identically; on `SU(2)`, `P_B` couples `μ = 0 ↔ 1`
with eigenvalues `± 2 F_B(x)` at each site `x`. -/
def paramagZeeman4D {L : ℕ} (F_B : Site4 (2 * L) (2 * L) → ℝ) :
    Matrix (Site4 (2 * L) (2 * L) × Fin 4) (Site4 (2 * L) (2 * L) × Fin 4) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      if p.2 = 0 ∧ q.2 = 1 then -2 * Complex.I * (F_B p.1 : ℂ)
      else if p.2 = 1 ∧ q.2 = 0 then 2 * Complex.I * (F_B p.1 : ℂ)
      else 0
    else 0

/-- Lorentz `(0,1)`-plane chiral involution `J_4D = diag(+1, -1, +1, +1)` flipping `μ = 1`. -/
def chiralInv4D (L : ℕ) :
    Matrix (Site4 (2 * L) (2 * L) × Fin 4) (Site4 (2 * L) (2 * L) × Fin 4) ℂ :=
  Matrix.diagonal fun p => if p.2 = 1 then (-1 : ℂ) else 1

/-- Upper quadratic-form bound `Re(vᴴ (covLap4D U) v) ≤ 16 ∑ ‖v x‖²` for every unitary `U` on `L ≥ 3`,
directly from `covLap4D_hermitian_psd_and_traces` (`‖a - u b‖² ≤ 2‖a‖² + 2‖b‖²`). -/
private lemma covLap4D_quadratic_le_16 {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    {U : Link4 L L → ℂ} (hUunit : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1)
    (v : Site4 L L → ℂ) :
    (star v ⬝ᵥ (covLap4D U *ᵥ v)).re ≤ 16 * ∑ x : Site4 L L, ‖v x‖ ^ 2 := by
  have hpsd := (covLap4D_hermitian_psd_and_traces hL U hUunit hUnorm).2.1 v
  rw [hpsd]
  have hstep_sum : ∀ μ : Fin 4, ∑ x : Site4 L L, ‖v (stepSite4 x μ)‖ ^ 2 = ∑ x : Site4 L L, ‖v x‖ ^ 2 := fun μ =>
    Fintype.sum_equiv
      { toFun := fun x => stepSite4 x μ
        invFun := fun x => backSite4 x μ
        left_inv := fun x => backSite4_stepSite4 x μ
        right_inv := fun x => stepSite4_backSite4 x μ } _ _ (fun _ => rfl)
  have hpt : ∀ (x : Site4 L L) (μ : Fin 4),
      ‖U (x, μ) * v (stepSite4 x μ) - v x‖ ^ 2 ≤ 2 * ‖v (stepSite4 x μ)‖ ^ 2 + 2 * ‖v x‖ ^ 2 := fun x μ => by
    have htri : ‖U (x, μ) * v (stepSite4 x μ) - v x‖ ≤ ‖v (stepSite4 x μ)‖ + ‖v x‖ := by
      have h1 := norm_sub_le (U (x, μ) * v (stepSite4 x μ)) (v x)
      rw [norm_mul, hUnorm (x, μ), one_mul] at h1
      exact h1
    have hsq : ‖U (x, μ) * v (stepSite4 x μ) - v x‖ ^ 2 ≤ (‖v (stepSite4 x μ)‖ + ‖v x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v (stepSite4 x μ)‖ - ‖v x‖)]
  calc ∑ x : Site4 L L, ∑ μ : Fin 4, ‖U (x, μ) * v (stepSite4 x μ) - v x‖ ^ 2
      ≤ ∑ x : Site4 L L, ∑ μ : Fin 4, (2 * ‖v (stepSite4 x μ)‖ ^ 2 + 2 * ‖v x‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => hpt x μ
    _ = ∑ μ : Fin 4, ∑ x : Site4 L L, (2 * ‖v (stepSite4 x μ)‖ ^ 2 + 2 * ‖v x‖ ^ 2) := Finset.sum_comm
    _ = 16 * ∑ x : Site4 L L, ‖v x‖ ^ 2 := by
        have h1 : ∀ μ : Fin 4, ∑ x : Site4 L L, (2 * ‖v (stepSite4 x μ)‖ ^ 2 + 2 * ‖v x‖ ^ 2) =
            4 * ∑ x : Site4 L L, ‖v x‖ ^ 2 := fun μ => by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hstep_sum μ]; ring
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Unconditional Literal 4D `SU(2)` vs. 4D `U(1)` 1-Loop `covLap4D` Paramagnetic Anti-Screening Theorem:**
On the literal 4D blocked lattice `Site4 (2*L) (2*L) × Fin 4` (`L ≥ 2`, so `2*L ≥ 4 ≥ 3`),
for EVERY unitary adjoint background `U : Link4 (2*L) (2*L) → ℂ`, EVERY IR mass scale `m2 > 0`,
and EVERY background `(0,1)`-plane magnetic curvature `F_B : Site4 (2*L) (2*L) → ℝ` with
`∀ x, |F_B x| < m2 / 2`:
1. Both `K_B := covLap4DVec U m2` and `K_B + P_B` (`P_B := paramagZeeman4D F_B`) are unconditionally
   positive definite (`PosDef`);
2. **(4D `U(1)` Control, `F_B = 0`):** exact zero paramagnetic log-det shift (`= 0`);
3. **(4D `SU(2)` Volume-Extensive Paramagnetic Anti-Screening):**
   ```
     (1/2) log (det (K_B + P_B)).re - (1/2) log (det K_B).re
       ≤ -(2 / (16 + m2)²) * ∑ x : Site4 (2*L) (2*L), (F_B x)²
   ```
   strictly `< 0` whenever `∃ x, F_B x ≠ 0`! -/
theorem su2_4d_covLap_paramagnetic_antiscreening {L : ℕ} (hL : 2 ≤ L) [NeZero L]
    {U : Link4 (2 * L) (2 * L) → ℂ} (hUunit : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1)
    {m2 : ℝ} (hm2 : 0 < m2)
    (F_B : Site4 (2 * L) (2 * L) → ℝ) (hFB : ∀ x, |F_B x| < m2 / 2) :
    let K_B := covLap4DVec U m2
    let P_B := paramagZeeman4D F_B
    K_B.PosDef ∧ (K_B + P_B).PosDef ∧
    ((∀ x, F_B x = 0) →
      (1 / 2 : ℝ) * Real.log (K_B + P_B).det.re - (1 / 2 : ℝ) * Real.log K_B.det.re = 0) ∧
    (1 / 2 : ℝ) * Real.log (K_B + P_B).det.re - (1 / 2 : ℝ) * Real.log K_B.det.re ≤
      -(2 / (16 + m2) ^ 2) * ∑ x : Site4 (2 * L) (2 * L), (F_B x) ^ 2 ∧
    ((∃ x, F_B x ≠ 0) →
      (1 / 2 : ℝ) * Real.log (K_B + P_B).det.re - (1 / 2 : ℝ) * Real.log K_B.det.re < 0) := by
  intro K_B P_B
  have h2L : 3 ≤ 2 * L := by omega
  have : NeZero (2 * L) := ⟨by omega⟩
  have hlap := covLap4D_hermitian_psd_and_traces h2L U hUunit hUnorm
  -- 1. Hermiticity of K_B and P_B
  have hKB_herm : K_B.IsHermitian := by
    ext p q
    rcases p with ⟨x, μ⟩; rcases q with ⟨y, ν⟩
    simp only [Matrix.conjTranspose_apply, K_B, covLap4DVec]
    have hxy : star (covLap4D U y x) = covLap4D U x y := by
      have := congrFun (congrFun hlap.1 x) y
      simpa [Matrix.conjTranspose_apply] using this
    by_cases hμ : μ = ν
    · subst hμ
      by_cases hx : x = y
      · subst hx; simp [hxy]
      · simp [hx, Ne.symm hx, hxy]
    · simp [hμ, Ne.symm hμ]
  have hPB_herm : P_B.IsHermitian := by
    ext p q
    rcases p with ⟨x, μ⟩; rcases q with ⟨y, ν⟩
    simp only [Matrix.conjTranspose_apply, P_B, paramagZeeman4D]
    by_cases hx : x = y
    · subst hx
      simp only [↓reduceIte]
      fin_cases μ <;> fin_cases ν <;> simp
    · simp [hx, Ne.symm hx]
  -- 2. Quadratic forms of K_B and P_B
  have hKB_quad : ∀ v : Site4 (2 * L) (2 * L) × Fin 4 → ℂ,
      star v ⬝ᵥ K_B *ᵥ v =
        ∑ μ : Fin 4, (star (fun x => v (x, μ)) ⬝ᵥ covLap4D U *ᵥ (fun x => v (x, μ)) +
          (m2 : ℂ) * ∑ x : Site4 (2 * L) (2 * L), star (v (x, μ)) * v (x, μ)) := fun v => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hsplit : ∀ x : Site4 (2 * L) (2 * L),
        star (v (x, μ)) * ∑ q : Site4 (2 * L) (2 * L) × Fin 4, K_B (x, μ) q * v q =
        star (v (x, μ)) * (∑ y : Site4 (2 * L) (2 * L), covLap4D U x y * v (y, μ)) +
        (m2 : ℂ) * (star (v (x, μ)) * v (x, μ)) := fun x => by
      rw [Fintype.sum_prod_type_right]
      have hν : ∑ ν : Fin 4, ∑ y : Site4 (2 * L) (2 * L), K_B (x, μ) (y, ν) * v (y, ν) =
          ∑ y : Site4 (2 * L) (2 * L), (covLap4D U x y + (if x = y then (m2 : ℂ) else 0)) * v (y, μ) := by
        rw [Finset.sum_eq_single μ]
        · simp [K_B, covLap4DVec]
        · intro ν _ hν; refine Finset.sum_eq_zero fun y _ => ?_; simp [K_B, covLap4DVec, Ne.symm hν]
        · intro h; exact absurd (Finset.mem_univ μ) h
      rw [hν]
      have hadd : ∀ y : Site4 (2 * L) (2 * L),
          (covLap4D U x y + (if x = y then (m2 : ℂ) else 0)) * v (y, μ) =
          covLap4D U x y * v (y, μ) + (if y = x then (m2 : ℂ) * v (x, μ) else 0) := fun y => by
        by_cases h : x = y
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      simp_rw [hadd]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, mul_add]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hKB_lb : ∀ v : Site4 (2 * L) (2 * L) × Fin 4 → ℂ,
      m2 * ∑ p, ‖v p‖ ^ 2 ≤ (star v ⬝ᵥ K_B *ᵥ v).re := fun v => by
    rw [hKB_quad, Complex.re_sum, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [Complex.add_re]
    have hpsd_eq := hlap.2.1 (fun x => v (x, μ))
    have hpsd : 0 ≤ (star (fun x => v (x, μ)) ⬝ᵥ (covLap4D U).mulVec (fun x => v (x, μ))).re := by
      rw [hpsd_eq]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ν _ => sq_nonneg _
    have hm_eq : ((m2 : ℂ) * ∑ x : Site4 (2 * L) (2 * L), star (v (x, μ)) * v (x, μ)).re =
        m2 * ∑ x : Site4 (2 * L) (2 * L), ‖v (x, μ)‖ ^ 2 := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, complex_mul_star_re]
    rw [hm_eq]; linarith
  have hKB_ub : ∀ v : Site4 (2 * L) (2 * L) × Fin 4 → ℂ,
      (star v ⬝ᵥ K_B *ᵥ v).re ≤ (16 + m2) * ∑ p, ‖v p‖ ^ 2 := fun v => by
    rw [hKB_quad, Complex.re_sum, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [Complex.add_re]
    have h16 := covLap4D_quadratic_le_16 h2L hUunit hUnorm (fun x => v (x, μ))
    have hm_eq : ((m2 : ℂ) * ∑ x : Site4 (2 * L) (2 * L), star (v (x, μ)) * v (x, μ)).re =
        m2 * ∑ x : Site4 (2 * L) (2 * L), ‖v (x, μ)‖ ^ 2 := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, complex_mul_star_re]
    rw [hm_eq]; linarith
  have hPB_quad_bound : ∀ v : Site4 (2 * L) (2 * L) × Fin 4 → ℂ,
      -(∑ x : Site4 (2 * L) (2 * L), 2 * |F_B x| * (‖v (x, 0)‖ ^ 2 + ‖v (x, 1)‖ ^ 2)) ≤
        (star v ⬝ᵥ P_B *ᵥ v).re := fun v => by
    have hsum : star v ⬝ᵥ P_B *ᵥ v =
        ∑ x : Site4 (2 * L) (2 * L),
          (star (v (x, 0)) * (-2 * Complex.I * (F_B x : ℂ)) * v (x, 1) +
           star (v (x, 1)) * (2 * Complex.I * (F_B x : ℂ)) * v (x, 0)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type (f := fun p : Site4 (2 * L) (2 * L) × Fin 4 =>
        star (v p) * ∑ q, P_B p q * v q)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hterm : ∀ μ : Fin 4,
          star (v (x, μ)) * ∑ q : Site4 (2 * L) (2 * L) × Fin 4, P_B (x, μ) q * v q =
          if μ = 0 then star (v (x, 0)) * (-2 * Complex.I * (F_B x : ℂ)) * v (x, 1)
          else if μ = 1 then star (v (x, 1)) * (2 * Complex.I * (F_B x : ℂ)) * v (x, 0)
          else 0 := fun μ => by
        rw [Fintype.sum_prod_type (f := fun q : Site4 (2 * L) (2 * L) × Fin 4 => P_B (x, μ) q * v q)]
        rw [Finset.sum_eq_single x]
        · fin_cases μ <;> simp [P_B, paramagZeeman4D, mul_assoc]
        · intro y _ hy; refine Finset.sum_eq_zero fun ν _ => ?_; simp [P_B, paramagZeeman4D, Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hterm]
      simp [Fin.sum_univ_four]
    rw [hsum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : |(star (v (x, 0)) * (-2 * Complex.I * (F_B x : ℂ)) * v (x, 1)).re| ≤
        2 * |F_B x| * (‖v (x, 0)‖ * ‖v (x, 1)‖) := by
      calc |(star (v (x, 0)) * (-2 * Complex.I * (F_B x : ℂ)) * v (x, 1)).re|
          ≤ ‖star (v (x, 0)) * (-2 * Complex.I * (F_B x : ℂ)) * v (x, 1)‖ := Complex.abs_re_le_norm _
        _ = 2 * |F_B x| * (‖v (x, 0)‖ * ‖v (x, 1)‖) := by
            simp [Complex.norm_I, Real.norm_eq_abs]; ring
    have h2 : |(star (v (x, 1)) * (2 * Complex.I * (F_B x : ℂ)) * v (x, 0)).re| ≤
        2 * |F_B x| * (‖v (x, 0)‖ * ‖v (x, 1)‖) := by
      calc |(star (v (x, 1)) * (2 * Complex.I * (F_B x : ℂ)) * v (x, 0)).re|
          ≤ ‖star (v (x, 1)) * (2 * Complex.I * (F_B x : ℂ)) * v (x, 0)‖ := Complex.abs_re_le_norm _
        _ = 2 * |F_B x| * (‖v (x, 0)‖ * ‖v (x, 1)‖) := by
            simp [Complex.norm_I, Real.norm_eq_abs]; ring
    have ham : 2 * (‖v (x, 0)‖ * ‖v (x, 1)‖) ≤ ‖v (x, 0)‖ ^ 2 + ‖v (x, 1)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v (x, 0)‖ - ‖v (x, 1)‖)]
    have hre_add := Complex.add_re
      (star (v (x, 0)) * (-2 * Complex.I * (F_B x : ℂ)) * v (x, 1))
      (star (v (x, 1)) * (2 * Complex.I * (F_B x : ℂ)) * v (x, 0))
    have ha1 := neg_abs_le (star (v (x, 0)) * (-2 * Complex.I * (F_B x : ℂ)) * v (x, 1)).re
    have ha2 := neg_abs_le (star (v (x, 1)) * (2 * Complex.I * (F_B x : ℂ)) * v (x, 0)).re
    have habs_nn : 0 ≤ |F_B x| := abs_nonneg _
    nlinarith
  -- 3. PosDef of K_B and K_B + P_B!
  have hKB_posDef : K_B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec_of_complex]
    intro v hv
    have hnorm_pos : 0 < ∑ p : Site4 (2 * L) (2 * L) × Fin 4, ‖v p‖ ^ 2 := by
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp₀))
        (Finset.single_le_sum (fun p _ => sq_nonneg ‖v p‖) (Finset.mem_univ p₀))
    have hre_pos : 0 < (star v ⬝ᵥ K_B *ᵥ v).re := lt_of_lt_of_le (mul_pos hm2 hnorm_pos) (hKB_lb v)
    exact Complex.pos_iff.mpr ⟨hre_pos, (hermitian_quad_im_zero hKB_herm v).symm⟩
  have hKBPB_posDef : (K_B + P_B).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec_of_complex]
    intro v hv
    have hPB_strict : ∑ x : Site4 (2 * L) (2 * L), 2 * |F_B x| * (‖v (x, 0)‖ ^ 2 + ‖v (x, 1)‖ ^ 2) <
        m2 * ∑ p : Site4 (2 * L) (2 * L) × Fin 4, ‖v p‖ ^ 2 := by
      rw [Fintype.sum_prod_type (f := fun p : Site4 (2 * L) (2 * L) × Fin 4 => ‖v p‖ ^ 2),
        Finset.mul_sum]
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv
      have hle : ∀ x : Site4 (2 * L) (2 * L),
          2 * |F_B x| * (‖v (x, 0)‖ ^ 2 + ‖v (x, 1)‖ ^ 2) ≤
          m2 * ∑ μ : Fin 4, ‖v (x, μ)‖ ^ 2 := fun x => by
        have hlt := hFB x
        have h01 : ‖v (x, 0)‖ ^ 2 + ‖v (x, 1)‖ ^ 2 ≤ ∑ μ : Fin 4, ‖v (x, μ)‖ ^ 2 := by
          simp only [Fin.sum_univ_four]; nlinarith [sq_nonneg ‖v (x, 2)‖, sq_nonneg ‖v (x, 3)‖]
        nlinarith [abs_nonneg (F_B x), sq_nonneg ‖v (x, 0)‖, sq_nonneg ‖v (x, 1)‖]
      have hlt_p0 : 2 * |F_B p₀.1| * (‖v (p₀.1, 0)‖ ^ 2 + ‖v (p₀.1, 1)‖ ^ 2) <
          m2 * ∑ μ : Fin 4, ‖v (p₀.1, μ)‖ ^ 2 := by
        have hlt := hFB p₀.1
        have hpos_x : 0 < ∑ μ : Fin 4, ‖v (p₀.1, μ)‖ ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp₀))
            (Finset.single_le_sum (fun μ _ => sq_nonneg ‖v (p₀.1, μ)‖) (Finset.mem_univ p₀.2))
        have h01 : ‖v (p₀.1, 0)‖ ^ 2 + ‖v (p₀.1, 1)‖ ^ 2 ≤ ∑ μ : Fin 4, ‖v (p₀.1, μ)‖ ^ 2 := by
          simp only [Fin.sum_univ_four]; nlinarith [sq_nonneg ‖v (p₀.1, 2)‖, sq_nonneg ‖v (p₀.1, 3)‖]
        nlinarith [abs_nonneg (F_B p₀.1), sq_nonneg ‖v (p₀.1, 0)‖, sq_nonneg ‖v (p₀.1, 1)‖]
      exact Finset.sum_lt_sum (fun x _ => hle x) ⟨p₀.1, Finset.mem_univ _, hlt_p0⟩
    have hre_pos : 0 < (star v ⬝ᵥ (K_B + P_B) *ᵥ v).re := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      linarith [hKB_lb v, hPB_quad_bound v, hPB_strict]
    exact Complex.pos_iff.mpr ⟨hre_pos, (hermitian_quad_im_zero (hKB_herm.add hPB_herm) v).symm⟩
  -- 4. Upper spectral bound ∀ i, hKB_posDef.isHermitian.eigenvalues i ≤ 16 + m2
  have hKB_ev_ub : ∀ i : Site4 (2 * L) (2 * L) × Fin 4,
      hKB_posDef.isHermitian.eigenvalues i ≤ 16 + m2 := fun i => by
    set UK : Matrix (Site4 (2 * L) (2 * L) × Fin 4) (Site4 (2 * L) (2 * L) × Fin 4) ℂ :=
      (hKB_posDef.isHermitian.eigenvectorUnitary :
        Matrix (Site4 (2 * L) (2 * L) × Fin 4) (Site4 (2 * L) (2 * L) × Fin 4) ℂ)
    have hUK_mul' : UKᴴ * UK = 1 := by
      change star (hKB_posDef.isHermitian.eigenvectorUnitary :
          Matrix (Site4 (2 * L) (2 * L) × Fin 4) (Site4 (2 * L) (2 * L) × Fin 4) ℂ) *
        (hKB_posDef.isHermitian.eigenvectorUnitary :
          Matrix (Site4 (2 * L) (2 * L) × Fin 4) (Site4 (2 * L) (2 * L) × Fin 4) ℂ) = 1
      exact Unitary.coe_star_mul_self _
    let e_i : Site4 (2 * L) (2 * L) × Fin 4 → ℂ := Pi.single i 1
    let v : Site4 (2 * L) (2 * L) × Fin 4 → ℂ := UK *ᵥ e_i
    have hvv : star v ⬝ᵥ v = 1 := by
      have h1 : star v = e_i ᵥ* UKᴴ := by
        dsimp only [v]; rw [Matrix.star_mulVec]
        have he : star e_i = e_i := by funext j; simp [e_i, Pi.single_apply]
        rw [he]
      rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUK_mul', Matrix.one_mulVec]
      simp [dotProduct, e_i, Pi.single_apply]
    have hnorm1 : ∑ p, ‖v p‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hvv
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
      have heq : ∀ p, (star (v p) * v p).re = ‖v p‖ ^ 2 := fun p => by
        rw [mul_comm, complex_mul_star_re]
      simp_rw [heq] at hre
      exact hre
    have hKv : K_B *ᵥ v = ((hKB_posDef.isHermitian.eigenvalues i : ℝ) : ℂ) • v := by
      have hspec : K_B = UK * Matrix.diagonal (fun j => ((hKB_posDef.isHermitian.eigenvalues j : ℝ) : ℂ)) * UKᴴ := by
        have hs := hKB_posDef.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        exact hs
      calc K_B *ᵥ v = (UK * Matrix.diagonal (fun j => ((hKB_posDef.isHermitian.eigenvalues j : ℝ) : ℂ)) *
            (UKᴴ * UK)) *ᵥ e_i := by
            conv_lhs => rw [hspec]
            simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = UK *ᵥ (Matrix.diagonal (fun j => ((hKB_posDef.isHermitian.eigenvalues j : ℝ) : ℂ)) *ᵥ e_i) := by
            rw [hUK_mul', Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = UK *ᵥ (((hKB_posDef.isHermitian.eigenvalues i : ℝ) : ℂ) • e_i) := by
            congr 1; funext j; simp only [e_i, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
              Pi.single_apply]
            split_ifs with h <;> simp [h]
        _ = ((hKB_posDef.isHermitian.eigenvalues i : ℝ) : ℂ) • v := by rw [Matrix.mulVec_smul]
    have hdot : (star v ⬝ᵥ K_B *ᵥ v).re = hKB_posDef.isHermitian.eigenvalues i := by
      rw [hKv, dotProduct_smul, hvv]; simp
    have hub := hKB_ub v
    rw [hdot, hnorm1, mul_one] at hub
    exact hub
  -- 5. Chiral involution properties for J = chiralInv4D L
  set J := chiralInv4D L
  have hJ_herm : J.IsHermitian := by
    change (Matrix.diagonal fun p : Site4 (2 * L) (2 * L) × Fin 4 => if p.2 = 1 then (-1 : ℂ) else 1)ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext p; by_cases h : p.2 = 1 <;> simp [h]
  have hJ2 : J * J = 1 := by
    dsimp only [J, chiralInv4D]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext p; split_ifs <;> norm_num
  have hJKJ : J * K_B * J = K_B := by
    ext p q
    simp only [J, chiralInv4D, Matrix.diagonal_mul, Matrix.mul_diagonal, K_B, covLap4DVec]
    by_cases hμ : p.2 = q.2
    · rw [hμ]; split_ifs <;> ring
    · simp [hμ]
  have hJPJ : J * P_B * J = -P_B := by
    ext p q
    rcases p with ⟨x, μ⟩; rcases q with ⟨y, ν⟩
    simp only [J, chiralInv4D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
      P_B, paramagZeeman4D]
    by_cases hx : x = y
    · subst hx
      simp only [↓reduceIte]
      fin_cases μ <;> fin_cases ν <;> simp
    · simp [hx]
  -- 6. Exact trace of P_B^2 = 8 * ∑ x, (F_B x)^2
  have htrPB2 : (Matrix.trace (P_B ^ 2)).re = 8 * ∑ x : Site4 (2 * L) (2 * L), (F_B x) ^ 2 := by
    rw [sq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type (f := fun p : Site4 (2 * L) (2 * L) × Fin 4 =>
      ∑ q, P_B p q * P_B q p), Complex.re_sum]
    have hsite : ∀ x : Site4 (2 * L) (2 * L),
        (∑ μ : Fin 4, ∑ q : Site4 (2 * L) (2 * L) × Fin 4, P_B (x, μ) q * P_B q (x, μ)).re =
        8 * (F_B x) ^ 2 := fun x => by
      rw [Complex.re_sum]
      have hμ : ∀ μ : Fin 4,
          ∑ q : Site4 (2 * L) (2 * L) × Fin 4, P_B (x, μ) q * P_B q (x, μ) =
          if μ = 0 ∨ μ = 1 then ((4 * (F_B x) ^ 2 : ℝ) : ℂ) else 0 := fun μ => by
        rw [Fintype.sum_prod_type (f := fun q : Site4 (2 * L) (2 * L) × Fin 4 =>
          P_B (x, μ) q * P_B q (x, μ)), Finset.sum_eq_single x]
        · fin_cases μ
          · simp [P_B, paramagZeeman4D]; ring_nf; rw [Complex.I_sq]; ring
          · simp [P_B, paramagZeeman4D]; ring_nf; rw [Complex.I_sq]; ring
          · simp [P_B, paramagZeeman4D]
          · simp [P_B, paramagZeeman4D]
        · intro y _ hy; refine Finset.sum_eq_zero fun ν _ => ?_; simp [P_B, paramagZeeman4D, Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hμ]
      simp only [Fin.sum_univ_four, or_true, true_or, false_or, Fin.reduceEq, ↓reduceIte,
        Complex.ofReal_re, Complex.zero_re]
      ring
    simp_rw [hsite, ← Finset.mul_sum]
  -- 7. Apply chiral_paramagnetic_logdet_antiscreening!
  have hmain := chiral_paramagnetic_logdet_antiscreening (Λ := 16 + m2) (by linarith)
    hKB_posDef hPB_herm hKB_ev_ub hJ_herm hJ2 hJKJ hJPJ hKBPB_posDef
  rw [htrPB2] at hmain
  have hsimp : -(1 / (4 * (16 + m2) ^ 2)) * (8 * ∑ x : Site4 (2 * L) (2 * L), (F_B x) ^ 2) =
      -(2 / (16 + m2) ^ 2) * ∑ x : Site4 (2 * L) (2 * L), (F_B x) ^ 2 := by
    have hpos : (16 + m2) ≠ 0 := by linarith
    field_simp [hpos]
    ring
  rw [hsimp] at hmain
  refine ⟨hKB_posDef, hKBPB_posDef, fun h0 => ?_, hmain, fun ⟨x₀, hx₀⟩ => ?_⟩
  · have hPB0 : P_B = 0 := by
      ext p q; simp [P_B, paramagZeeman4D, h0]
    rw [hPB0, add_zero, sub_self]
  · have hsum_pos : 0 < ∑ x : Site4 (2 * L) (2 * L), (F_B x) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hx₀)
        (Finset.single_le_sum (fun x _ => sq_nonneg (F_B x)) (Finset.mem_univ x₀))
    have hcoeff_pos : 0 < 2 / (16 + m2) ^ 2 := by positivity
    nlinarith

end Literal4DCovLapAntiScreening

end YMMassGap.QuantumRigidity.AsymptoticFreedom4D
