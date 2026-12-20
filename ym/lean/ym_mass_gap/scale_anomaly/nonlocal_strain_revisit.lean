module

public import ym_mass_gap.scale_anomaly.gromov_strain_audit
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Nonlocal & Stage-2 Coupling-Flow Strain Revisit

Formalizes the exact analytic theorems obtained on revisiting Thread 1
(`ym/notes/compensation.md` §6 and `ym/notes/scale-anomaly-shield.md` §2.6):

1. **Exact `SU(2)` Quaternion Stage-2 Casimir & GTG Commutator Identities (`§1`)**:
   - `su2_im_sq_casimir_split`: `|Im p|² = 3/4 - (1/4)(4 p₀² - 1)` (diagonal adjoint spin-1
     character `χ₁(W_p) = 4 p₀² - 1`, `-Δ = 32` on a 4-link plaquette).
   - `su2_im_dot_casimir_split`: `Im p · Im q = (3/4) Re(p q⁻¹) - (1/2) (Re(p q) + (1/2) Re(p q⁻¹))`
     (exact split of shared-link staple inner products into 6-link rectangle/chair `-Δ = 18` and
     traceless spin-1 figure-eight `-Δ = 26`).
   - `su2_commutator_eq_two_cross_sq`: `1 - Re(p q p⁻¹ q⁻¹) = 2 |Im p × Im q|²` (vanishing
     identically on commuting/Abelian pairs).
2. **Exact Multi-Eigenfunction Stage-2 Casimir–Wilson Inversion (`§2`)**:
   - `stage2_casimir_luscher_inversion`: Extends `two_stage_casimir_wilson_strain_split` when
     `|∇P|² = c₀ • 1 + ∑ k, a_k • O_k` with `lap C.X (O_k) = -(lam_k) • O_k` (`lam_k ≠ 0`),
     explicitly inverting Stage 2 via `u₁ = ∑ k, ((β * a_k) / (4 c_F lam_k)) • O_k` to isolate
     the cubic Stage-3 drift residual `β (⟨∇P, ∇u₁⟩ - ⟨⟨∇P, ∇u₁⟩⟩)`.
3. **Exact Non-Perturbative Integrated Wilson-Flow Continuity & All-`T` Schwinger–Dyson Identity (`§3`)**:
   - `integrated_wilson_flow_continuity_and_sd`: For `u_T` satisfying the exact gradient-flow
     semigroup telescoping identity `⟨∇P, ∇u_T⟩ = (1/β)(P_T - P)` (realized by
     `u_T(U) = (1/β) ∫₀ᵀ P(Φ_t(U)) dt`), proves:
     (i)   `-lieDiv C (∇u_T) = (P - P_T) - Δ u_T`,
     (ii)  exact all-`T` Schwinger–Dyson identity `avg (P_T - P) = -avg (Δ u_T)`,
     (iii) exact mode-averaged strain + IR-boundary + Laplacian-fluctuation split, and
     (iv)  exact zero-residual Gaussian corollary when `P_T` and `Δ u_T` are constants.
4. **Dynamic-Exponent `z = 2` Langevin Square-Root Mass Recovery & Corrected Horizontal Headroom (`§4`)**:
   - `langevin_sqrt_mass_recovery`: Combines `langevin_gap_bounds_transfer_susceptibility` with an
     IR smeared slice Dirichlet ratio `E_slice ≤ C β (1 - λ) D₀` to recover
     `1 - λ ≥ √(f_Lang / (C β))`.
   - `su2_langevin_horizontal_headroom`: Proves that for the true `z = 2` 4D Euclidean Langevin
     decay rate `2 c_N` (`f_Lang(β) ~ β e^{-2 c_N β}`), single-link local strain still fails for
     all `N ≥ 2` (`2 c_N < 24 / (N² - 1)`), while the global equivariant horizontal trace floor
     `8/3` on 4D `SU(2)` sits more than `50%` below `2 c₂ = 24 π² / 44` (contrast with the `0.93%`
     razor margin against `c₂` alone in `su2_horizontal_floor_razor_margin`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace BigOperators
open Set Real Filter Topology
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.WeakCouplingScaling
open YMMassGap.QuantumRigidity.CouplingFlowStrain

namespace YMMassGap.ScaleAnomaly

/-! ## 1. Exact `SU(2)` Quaternion Stage-2 Casimir & GTG Commutator Identities -/

section SU2QuaternionIdentities

/-- Real part `Re(p q)` of two quaternions `p, q : Fin 4 → ℝ`. -/
def qReMul (p q : Fin 4 → ℝ) : ℝ :=
  p 0 * q 0 - (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)

/-- Real part `Re(p q⁻¹)` of `p` times the conjugate of a unit quaternion `q`. -/
def qReMulConj (p q : Fin 4 → ℝ) : ℝ :=
  p 0 * q 0 + (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)

/-- Euclidean inner product of the imaginary 3-vectors `Im p · Im q`. -/
def qImDot (p q : Fin 4 → ℝ) : ℝ :=
  p 1 * q 1 + p 2 * q 2 + p 3 * q 3

/-- Squared norm of the 3D cross product `|Im p × Im q|²`. -/
def qImCrossSq (p q : Fin 4 → ℝ) : ℝ :=
  (p 2 * q 3 - p 3 * q 2) ^ 2 + (p 3 * q 1 - p 1 * q 3) ^ 2 + (p 1 * q 2 - p 2 * q 1) ^ 2

/-- Quaternion product `p * q` in `ℝ⁴`. -/
def qMul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Quaternion conjugate `p⁻¹` for unit `p`. -/
def qConj (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0, -p 1, -p 2, -p 3]

/-- **Diagonal Stage-2 Casimir Split (`su2_im_sq_casimir_split`)**:
For any unit quaternion `p ∈ S³` (`p₀² + |Im p|² = 1`),
`|Im p|² = 3/4 - (1/4) (4 p₀² - 1)`, decomposing the diagonal plaquette force squared into its
Haar mean `3/4` minus `(1/4)` times the exact spin-1 adjoint character `χ₁(p) = 4 p₀² - 1`. -/
theorem su2_im_sq_casimir_split (p : Fin 4 → ℝ)
    (hunit : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1) :
    qImDot p p = 3 / 4 - (1 / 4) * (4 * p 0 ^ 2 - 1) := by
  unfold qImDot
  linarith

/-- **Off-Diagonal Stage-2 Casimir Split (`su2_im_dot_casimir_split`)**:
For ANY two quaternions `p, q : Fin 4 → ℝ`,
`Im p · Im q = (3/4) Re(p q⁻¹) - (1/2) (Re(p q) + (1/2) Re(p q⁻¹))`.
For two plaquettes `p = S_a U_e`, `q = S_b U_e` sharing link `U_e`, this splits the staple force
cross-term identically into the 6-link rectangle/chair `Re(S_a S_b⁻¹)` (`-Δ = 18`) and the
traceless spin-1 shared-link figure-eight `Re(S_a U_e S_b U_e) + (1/2) Re(S_a S_b⁻¹)` (`-Δ = 26`). -/
theorem su2_im_dot_casimir_split (p q : Fin 4 → ℝ) :
    qImDot p q =
      (3 / 4) * qReMulConj p q - (1 / 2) * (qReMul p q + (1 / 2) * qReMulConj p q) := by
  unfold qImDot qReMul qReMulConj
  ring

/-- **Exact `SU(2)` GTG Group-Commutator Identity (`su2_commutator_eq_two_cross_sq`)**:
For any two unit quaternions `p, q ∈ S³`,
`1 - Re(p q p⁻¹ q⁻¹) = 2 |Im p × Im q|²`.
In particular, the GTG commutator density vanishes identically iff `Im p` and `Im q` are parallel
(and identically on every Abelian subgroup). -/
theorem su2_commutator_eq_two_cross_sq (p q : Fin 4 → ℝ)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1)
    (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    1 - (qMul (qMul p q) (qMul (qConj p) (qConj q))) 0 = 2 * qImCrossSq p q := by
  unfold qMul qConj qImCrossSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

end SU2QuaternionIdentities

/-! ## 2. Exact Multi-Eigenfunction Stage-2 Casimir–Wilson Inversion -/

section Stage2CasimirInversion

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- **Exact Stage-2 Casimir–Wilson Lüscher Inversion (`stage2_casimir_luscher_inversion`)**:
Extends `two_stage_casimir_wilson_strain_split`: when the Stage-2 force-balance source
`|∇P|² = c₀ • 1 + ∑ k : ι, a k • O k` decomposes into a finite sum of exact Laplacian
eigenfunctions `lap C.X (O k) = -(lam k • O k)` with `lam k ≠ 0` (such as `{O_adj (32),
P_rect (18), P_chair (18), T_rect (26), T_chair (26)}` on 4D `SU(2)`), the explicit
parameter-free Stage-2 potential
`u₁ = ∑ k, ((β * a k) / (4 * cF * lam k)) • O k`
eliminates the entire Stage-2 source identically and leaves ONLY the cubic Stage-3 drift
fluctuation `β (⟨∇P, ∇u₁⟩ - ⟨⟨∇P, ∇u₁⟩⟩)`. -/
theorem stage2_casimir_luscher_inversion {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {ι : Type*} [Fintype ι]
    {P : A} {β cF c₀ : ℝ} (hcF : cF ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hcasimir : lap C.X P = -((4 * cF) • P))
    (O : ι → A) (a lam : ι → ℝ)
    (hlam_ne : ∀ k : ι, lam k ≠ 0)
    (hO_eig : ∀ k : ι, lap C.X (O k) = -(lam k • O k))
    (hdecomp : grad C.X P P = c₀ • (1 : A) + ∑ k : ι, a k • O k) :
    let u₀ : A := (1 / (4 * cF)) • P
    let u₁ : A := ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • O k
    let v₀ : LieAxis Link d → A := fun i => C.X i u₀
    let v₁ : LieAxis Link d → A := fun i => C.X i u₁
    (-lieDiv C (fun i => v₀ i + v₁ i) =
      (P - C.avg P • (1 : A)) -
        β • (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A))) ∧
    ((4 * cF) * C.avg P = β * (c₀ + ∑ k : ι, a k * C.avg (O k))) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      C.avg ((grad C.X h h - f • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v₀ h - strainForm C v₁ h +
          β * C.avg ((grad C.X h h - f • (h * h)) *
            (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A)))) := by
  intro u₀ u₁ v₀ v₁
  have h4ne : 4 * cF ≠ 0 := mul_ne_zero (by norm_num) hcF
  -- Helper: `-lieDiv C (∇ u) = -lap C.X u - β • grad C.X P u` for any `u : A`.
  have hdiv_grad : ∀ u : A,
      -lieDiv C (fun i => C.X i u) = -lap C.X u - β • grad C.X P u := by
    intro u
    have hpos : lieDiv C (fun i => C.X i u) = lap C.X u + β • grad C.X P u := by
      unfold lieDiv lap grad
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hscore i]
      have h2 : (2 : ℝ) • (((β / 2) • C.X i P) * C.X i u) = β • (C.X i P * C.X i u) := by
        rw [smul_mul_assoc, smul_smul]
        congr 1; ring
      rw [h2]
    rw [hpos]; abel
  -- Helper: `C.avg (lieDiv C v) = 0` for any `v`.
  have havg_div_zero : ∀ v : LieAxis Link d → A, C.avg (lieDiv C v) = 0 := by
    intro v
    have hibp := lieDiv_ibp C (1 : A) v
    rw [one_mul] at hibp
    have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
      have h := C.product i 1 1; simpa using h
    simp [hX1] at hibp
    exact hibp
  -- Compute `-lap C.X u₀ = P`.
  have hlap_u0 : -lap C.X u₀ = P := by
    have h : lap C.X u₀ = (1 / (4 * cF)) • lap C.X P := by
      unfold lap u₀
      simp only [map_smul, Finset.smul_sum]
    rw [h, hcasimir, smul_neg, neg_neg, smul_smul,
      show (1 / (4 * cF)) * (4 * cF) = 1 by field_simp [h4ne], one_smul]
  -- Compute `grad C.X P u₀ = (1 / (4 * cF)) • grad C.X P P`.
  have hgrad_u0 : grad C.X P u₀ = (1 / (4 * cF)) • grad C.X P P := by
    unfold grad u₀
    simp only [map_smul, Algebra.mul_smul_comm, Finset.smul_sum]
  -- Compute `-lap C.X u₁ = (β / (4 * cF)) • ∑ k, a k • O k`.
  have hlap_u1 : -lap C.X u₁ = (β / (4 * cF)) • ∑ k : ι, a k • O k := by
    have hsum : lap C.X u₁ = ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • lap C.X (O k) := by
      unfold lap u₁
      have hXsum : ∀ i : LieAxis Link d,
          C.X i (C.X i (∑ k : ι, ((β * a k) / (4 * cF * lam k)) • O k)) =
          ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • C.X i (C.X i (O k)) := fun i => by
        simp only [map_sum, map_smul]
      simp_rw [hXsum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.smul_sum]
    rw [hsum]
    have hsimp : ∑ k : ι, ((β * a k) / (4 * cF * lam k)) • lap C.X (O k) =
        -((β / (4 * cF)) • ∑ k : ι, a k • O k) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hO_eig k, smul_neg, smul_smul, smul_smul]
      have hne := hlam_ne k
      congr 2
      field_simp [h4ne, hne]
    rw [hsimp, neg_neg]
  -- Compute `-lieDiv C (v₀ + v₁)`.
  have hsum_v : (fun i => v₀ i + v₁ i) = fun i => C.X i (u₀ + u₁) := by
    funext i; simp only [v₀, v₁, map_add]
  have hdiv_raw : -lieDiv C (fun i => v₀ i + v₁ i) =
      P - ((β * c₀) / (4 * cF)) • (1 : A) - β • grad C.X P u₁ := by
    have hlin_lap : lap C.X (u₀ + u₁) = lap C.X u₀ + lap C.X u₁ := by
      unfold lap; simp only [map_add, Finset.sum_add_distrib]
    have hlin_grad : grad C.X P (u₀ + u₁) = grad C.X P u₀ + grad C.X P u₁ := by
      unfold grad; simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [hsum_v, hdiv_grad (u₀ + u₁), hlin_lap, hlin_grad, smul_add]
    have hneg_add : -(lap C.X u₀ + lap C.X u₁) = (-lap C.X u₀) + (-lap C.X u₁) := by abel
    rw [hneg_add, hlap_u0, hlap_u1, hgrad_u0, hdecomp, smul_add, smul_add, smul_smul, smul_smul]
    have hcoeff : β * (1 / (4 * cF)) = β / (4 * cF) := by ring
    have hcoeff2 : (β / (4 * cF)) * c₀ = (β * c₀) / (4 * cF) := by ring
    simp only [smul_smul, hcoeff, hcoeff2]
    abel
  -- Take expectations of `hdiv_raw` to identify the constant term `((β * c₀) / (4 * cF))`.
  have havg_eq : C.avg P - (β * c₀) / (4 * cF) - β * C.avg (grad C.X P u₁) = 0 := by
    have h0 : C.avg (-lieDiv C (fun i => v₀ i + v₁ i)) = 0 := by
      rw [map_neg, havg_div_zero, neg_zero]
    rw [hdiv_raw, map_sub, map_sub, map_smul, map_smul, C.one, smul_eq_mul, smul_eq_mul, mul_one] at h0
    exact h0
  -- Also get the exact Schwinger–Dyson identity from Stage 1 + `hdecomp`.
  have hsd : (4 * cF) * C.avg P = β * (c₀ + ∑ k : ι, a k * C.avg (O k)) := by
    have h1 := (two_stage_casimir_wilson_strain_split hF hcF hscore hcasimir).2.1
    rw [hdecomp, map_add, map_smul, C.one, smul_eq_mul, mul_one, map_sum] at h1
    have hsum_avg : ∑ k : ι, C.avg (a k • O k) = ∑ k : ι, a k * C.avg (O k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hsum_avg] at h1
    exact h1
  -- Rewrite `-lieDiv C (v₀ + v₁)` with centered `P` and centered `grad C.X P u₁`.
  have hcont : -lieDiv C (fun i => v₀ i + v₁ i) =
      (P - C.avg P • (1 : A)) - β • (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A)) := by
    rw [hdiv_raw, smul_sub, smul_smul]
    have hc : (β * c₀) / (4 * cF) = C.avg P - β * C.avg (grad C.X P u₁) := by linarith
    rw [hc, sub_smul]
    abel
  refine ⟨hcont, hsd, fun {h f} heig => ?_⟩
  have hneg_cont : lieDiv C (fun i => v₀ i + v₁ i) =
      -((P - C.avg P • (1 : A)) - β • (grad C.X P u₁ - C.avg (grad C.X P u₁) • (1 : A))) := by
    have := congrArg Neg.neg hcont
    simpa using this
  have htot := lieFrame_coupling_flow_strain hF (fun i => v₀ i + v₁ i) heig hneg_cont
  have hstrain_add : strainForm C (fun i => v₀ i + v₁ i) h =
      strainForm C v₀ h + strainForm C v₁ h := by
    unfold strainForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]; congr 1; rw [map_add, map_add]; ring
  rw [mul_sub, map_sub, Algebra.mul_smul_comm, map_smul, smul_eq_mul, hstrain_add] at htot
  linarith

end Stage2CasimirInversion

/-! ## 3. Exact Non-Perturbative Integrated Wilson-Flow Continuity & All-`T` Schwinger–Dyson Identity -/

section IntegratedWilsonFlow

variable {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]

/-- **Exact Non-Perturbative Integrated Wilson-Flow Continuity & Schwinger–Dyson Theorem
(`integrated_wilson_flow_continuity_and_sd`)**:
For the integrated Wilson-flow potential `u_T(U) = (1 / β) ∫₀ᵀ P(Φ_t(U)) dt`, the gradient-flow
semigroup property `⟨∇P(U), ∇[P(Φ_t(U))]⟩ = |∇P(Φ_t(U))|² = d/dt P(Φ_t(U))` gives the exact
telescoping drift identity `grad C.X P u_T = (1 / β) • (P_T - P)` at EVERY configuration `U`.
From this single identity alone, with ZERO perturbative expansion:
1. **Exact Continuity Identity**: `-lieDiv C (∇u_T) = (P - P_T) - lap C.X u_T`;
2. **Exact All-`T` Schwinger–Dyson Identity**: `C.avg (P_T - P) = -C.avg (lap C.X u_T)`;
3. **Exact Mode-Averaged Strain Decomposition**: splits `-f'(β)` into `-strainForm C (∇u_T) h`
   plus ONLY the IR boundary fluctuation `(P_T - ⟨P_T⟩)` and the Laplacian fluctuation
   `(Δu_T - ⟨Δu_T⟩)` (which vanishes identically for every Gaussian measure!);
4. **Exact Zero-Residual Gaussian Corollary**: if `P_T = c_T • 1` and `lap C.X u_T = c_L • 1`
   are constants, then `∇u_T` solves `-lieDiv C (∇u_T) = P - ⟨P⟩ • 1` with ZERO residual! -/
theorem integrated_wilson_flow_continuity_and_sd {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {P P_T u_T : A} {β : ℝ} (hβ : β ≠ 0)
    (hscore : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (htelescope : grad C.X P u_T = (1 / β) • (P_T - P)) :
    let v_T : LieAxis Link d → A := fun i => C.X i u_T
    (-lieDiv C v_T = (P - P_T) - lap C.X u_T) ∧
    (C.avg (P_T - P) = -C.avg (lap C.X u_T)) ∧
    (∀ {h : A} {f : ℝ}, C.H h = f • h →
      C.avg ((grad C.X h h - f • (h * h)) * (P - C.avg P • (1 : A))) =
        -strainForm C v_T h +
        C.avg ((grad C.X h h - f • (h * h)) * (P_T - C.avg P_T • (1 : A))) +
        C.avg ((grad C.X h h - f • (h * h)) * (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A)))) ∧
    (∀ {c_T c_L : ℝ}, P_T = c_T • (1 : A) → lap C.X u_T = c_L • (1 : A) →
      -lieDiv C v_T = P - C.avg P • (1 : A)) := by
  intro v_T
  have hdiv : -lieDiv C v_T = (P - P_T) - lap C.X u_T := by
    have hpos : lieDiv C v_T = lap C.X u_T + β • grad C.X P u_T := by
      unfold lieDiv lap grad v_T
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hscore i]
      have h2 : (2 : ℝ) • (((β / 2) • C.X i P) * C.X i u_T) = β • (C.X i P * C.X i u_T) := by
        rw [smul_mul_assoc, smul_smul]; congr 1; ring
      rw [h2]
    rw [hpos, htelescope, smul_smul, show β * (1 / β) = 1 by field_simp [hβ], one_smul]
    abel
  have havg_div_zero : C.avg (lieDiv C v_T) = 0 := by
    have hibp := lieDiv_ibp C (1 : A) v_T
    rw [one_mul] at hibp
    have hX1 : ∀ i : LieAxis Link d, C.X i (1 : A) = 0 := fun i => by
      have h := C.product i 1 1; simpa using h
    simp [hX1] at hibp
    exact hibp
  have hsd : C.avg (P_T - P) = -C.avg (lap C.X u_T) := by
    have h0 : C.avg (-lieDiv C v_T) = 0 := by rw [map_neg, havg_div_zero, neg_zero]
    rw [hdiv, map_sub, map_sub] at h0
    rw [map_sub]
    linarith
  have havg_rel : C.avg P = C.avg P_T + C.avg (lap C.X u_T) := by
    rw [map_sub] at hsd; linarith
  have hcont_centered :
      lieDiv C v_T =
        -((P - C.avg P • (1 : A)) -
          (P_T - C.avg P_T • (1 : A)) -
          (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A))) := by
    have h1 : -lieDiv C v_T =
        (P - C.avg P • (1 : A)) -
        (P_T - C.avg P_T • (1 : A)) -
        (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A)) := by
      rw [hdiv, havg_rel, add_smul]
      abel
    have := congrArg Neg.neg h1
    simpa using this
  refine ⟨hdiv, hsd, fun {h f} heig => ?_, fun {c_T c_L} hPT hL => ?_⟩
  · have htot := lieFrame_coupling_flow_strain hF v_T heig hcont_centered
    rw [mul_sub, mul_sub, map_sub, map_sub] at htot
    linarith
  · have hcT : C.avg P_T = c_T := by rw [hPT, map_smul, C.one, smul_eq_mul, mul_one]
    have hcL : C.avg (lap C.X u_T) = c_L := by rw [hL, map_smul, C.one, smul_eq_mul, mul_one]
    have h1 : -lieDiv C v_T =
        (P - C.avg P • (1 : A)) -
        (P_T - C.avg P_T • (1 : A)) -
        (lap C.X u_T - C.avg (lap C.X u_T) • (1 : A)) := by
      rw [hdiv, havg_rel, add_smul]; abel
    rw [h1, hcT, hcL, hPT, hL, sub_self, sub_self, sub_zero, sub_zero]

end IntegratedWilsonFlow

/-! ## 4. Dynamic-Exponent `z = 2` Langevin Square-Root Recovery & Corrected Horizontal Headroom -/

section DynamicExponentZ2

/-- **Square-Root Transfer-Gap Recovery from 4D Langevin Poincaré Gap (`langevin_sqrt_mass_recovery`)**:
Combining `langevin_gap_bounds_transfer_susceptibility` (`f_Lang * ((1 + λ)/(1 - λ)) * D₀ ≤ E_slice`)
with an IR-smeared slice observable satisfying `E_slice ≤ C * β * (1 - λ) * D₀` (characteristic of
a `z = 2` massive field where `f_Lang ~ β m²` and `E_slice / D₀ ~ β m`) recovers the exact
square-root mass gap `√(f_Lang / (C * β)) ≤ 1 - λ` (matching `m ~ e^{-c_N β}` from
`f_Lang ~ β e^{-2 c_N β}`)! -/
theorem langevin_sqrt_mass_recovery
    {f_Lang lam D₀ E_slice C β : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD₀ : 0 < D₀)
    (hC : 0 < C) (hβ : 0 < β) (hf : 0 ≤ f_Lang)
    (hsusc : f_Lang * (((1 + lam) / (1 - lam)) * D₀) ≤ E_slice)
    (hIR : E_slice ≤ C * β * (1 - lam) * D₀) :
    Real.sqrt (f_Lang / (C * β)) ≤ 1 - lam := by
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1plam : 1 ≤ 1 + lam := by linarith
  have hstep1 : f_Lang * (1 / (1 - lam)) * D₀ ≤ C * β * (1 - lam) * D₀ := by
    have hlow : f_Lang * (1 / (1 - lam)) * D₀ ≤ f_Lang * (((1 + lam) / (1 - lam)) * D₀) := by
      have hfrac : 1 / (1 - lam) ≤ (1 + lam) / (1 - lam) :=
        div_le_div_of_nonneg_right h1plam h1mlam.le
      have hmul := mul_le_mul_of_nonneg_left hfrac hf
      have hmul2 := mul_le_mul_of_nonneg_right hmul hD₀.le
      simpa [mul_assoc] using hmul2
    exact hlow.trans (hsusc.trans hIR)
  have hcancelD : f_Lang * (1 / (1 - lam)) ≤ C * β * (1 - lam) :=
    le_of_mul_le_mul_right hstep1 hD₀
  have hsq : f_Lang / (C * β) ≤ (1 - lam) ^ 2 := by
    have hmul : f_Lang ≤ C * β * (1 - lam) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right hcancelD h1mlam.le
      have hlhs : f_Lang * (1 / (1 - lam)) * (1 - lam) = f_Lang := by field_simp [h1mlam.ne']
      rw [hlhs] at h2
      linarith
    exact (div_le_iff₀ (mul_pos hC hβ)).mpr (by linarith)
  exact (Real.sqrt_le_iff).mpr ⟨h1mlam.le, hsq⟩

/-- **Corrected 4D `SU(2)` Horizontal Trace-Floor Headroom Under `z = 2` Langevin Scaling
(`su2_langevin_horizontal_headroom`)**:
In 4D Euclidean Wilson theory (`f_Lang(β) ~ β e^{-2 c_N β}` with decay rate `2 c_N`),
1. Single-link local continuity flows STILL fail for every `N ≥ 2` (`2 c_N < 24 / (N² - 1)`);
2. For 4D `SU(2)`, the global equivariant horizontal trace floor `2 λ_hor = 8/3` sits strictly
   below HALF of the true `z = 2` Langevin ceiling `2 c₂ = 24 π² / 44 ≈ 5.3834` (providing
   `> 50%` headroom, in sharp contrast to the `0.93%` razor margin against `c₂` alone in
   `su2_horizontal_floor_razor_margin`). -/
theorem su2_langevin_horizontal_headroom :
    (∀ N : ℕ, 2 ≤ N → 2 * suNAsympRate N < (24 : ℝ) / ((N : ℝ) ^ 2 - 1)) ∧
    ((8 / 3 : ℝ) < (1 / 2) * (2 * suNAsympRate 2)) ∧
    ((2 * suNAsympRate 2 - (8 / 3 : ℝ)) / (2 * suNAsympRate 2) > 1 / 2) := by
  have hlocal : ∀ N : ℕ, 2 ≤ N → 2 * suNAsympRate N < (24 : ℝ) / ((N : ℝ) ^ 2 - 1) := by
    intro N hN
    have h := suN_local_flow_exceeds_asymp_rate hN
    have h24 : (24 : ℝ) / ((N : ℝ) ^ 2 - 1) = 2 * ((12 : ℝ) / ((N : ℝ) ^ 2 - 1)) := by ring
    linarith
  have hraz := su2_horizontal_floor_razor_margin.1
  have hc2_pos : 0 < suNAsympRate 2 := by
    unfold suNAsympRate; positivity
  refine ⟨hlocal, by linarith, ?_⟩
  rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
  linarith

end DynamicExponentZ2

end YMMassGap.ScaleAnomaly
