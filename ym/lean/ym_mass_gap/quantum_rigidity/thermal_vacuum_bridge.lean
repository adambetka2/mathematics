module

public import ym_mass_gap.quantum_rigidity.su_n_algebra
public import ym_mass_gap.quantum_rigidity.general_vacuum
public import ym_mass_gap.quantum_rigidity.reciprocal_rigidity
public import ym_mass_gap.quantum_rigidity.zn_flux_thermal
public import ym_mass_gap.final

/-!
# All-`SU(N)` 4D Schwinger–Dyson Non-Freezing Floor & Unified Thermal–Vacuum–Reciprocal Bridge

Connects the lattice Schwinger–Dyson mechanics, all-`SU(N)` `ℤ_N` paired-flux thermal
rigidity, general-`cA` vacuum balance, and 4D reciprocal flexibility–rigidity into one
unified architecture:

1. **Exact Unitary Defect Identity & `su(N)` Transverse Derivative Bound (`N ≥ 2`)**:
   - For every unitary matrix `U ∈ U(N)` (`Uᴴ U = I`, `U Uᴴ = I`), with Hermitian defect
     `A = I - (U + Uᴴ)/2` and anti-Hermitian part `U_ah = (U - Uᴴ)/2`:
     `2 • A - U_ahᴴ * U_ah = A * A` (pure algebraic identity, no eigenvalue decomposition).
   - Taking `Re Tr` gives `‖U_ah‖_HS² + ‖A‖_HS² = 2 (N - Re Tr U)`, hence
     `‖U_ah‖_HS² ≤ 2 (N - Re Tr U)`.
   - Contracting with the orthonormal `su(N)` basis `suNGen N hN` via `suN_completeness` gives
     `∑_a (Re Tr(T_a U))² = (1/2) (‖U_ah‖_HS² - (1/N) (Im Tr U_ah)²) ≤ N - Re Tr U`.
   - Summing over the 6 plaquettes touching a 4D link via Cauchy–Schwarz yields the exact
     pointwise 6-plaquette transverse bound:
     `∑_a (∑_{j : Fin 6} (1/N) Re Tr(T_a U_j))² ≤ (6/N) ∑_{j : Fin 6} (1 - (1/N) Re Tr U_j)`.
2. **All-`SU(N)` 4D Schwinger–Dyson Non-Freezing Floor & Thermal Corridor Formula**:
   - From the single-link 4D `SU(N)` Schwinger–Dyson identity `6 C_F w_avg = β Δ_N`
     (with `C_F = (N² - 1)/(2 N)`) and `Δ_N ≤ (36 / N) (1 - w_avg)`:
     `((N : ℝ)² - 1) / (12 * β + ((N : ℝ)² - 1)) ≤ 1 - w_avg` for all `N ≥ 2, β ≥ 0`,
     specializing to `1/(4β + 1)` (`SU(2)`), `2/(3β + 2)` (`SU(3)`), `5/(4β + 5)` (`SU(4)`),
     and converging in the 't Hooft large-`N` limit (`β = N² / λ`) to `λ / (12 + λ) > 0`.
   - Exact 4D `SU(N)` thermal corridor response formula:
     `486 * M⁴ * (w_M - w_{3M}) = (162 * N * β * M⁴ / (N² - 1)) * (Δ_M - Δ_{3M})`.
3. **Joint Vacuum–Thermal–Reciprocal Master Theorems**:
   - `joint_thermal_vacuum_rigidity`: passing `ℤ_N` sharp convex thermal rigidity
     (`cost ≤ 1/1000` at duration `τ`) simultaneously forces:
     (a) `log (125/32) / τ ≤ S.edge`,
     (b) general-`cA` vacuum balance survival `E.Survives (log (125/32) / τ)`,
     (c) finite reciprocal flexibility integral `∫_T^u relFlex S ≤ τ / log (125/32) - 1 / S.M T`
         with exact limit `1 / S.edge - 1 / S.M T`, and
     (d) strictly negative vacuum Hessian `E.split.vacuum n T < -(cA / 8) κ_n S.M T` for `cA > 0`.
   - `unified_four_route_mass_gap`: certifies `∃ m, Final.AtMass Q m ∧ δ ≤ m` whenever each
     centered probe in a total family `F : GeneralFamily cA Q.sector` passes ANY ONE of the
     four routes: (1) general-`cA` vacuum balance / prediction flexibility, (2) reciprocal
     flexibility `L¹` integrability, (3) 4D reciprocal trace-anomaly rigidity, or
     (4) all-`SU(N)` `ℤ_N` paired-flux sharp convex thermal rigidity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Complex Real Filter Topology Finset Matrix MeasureTheory Set
open YMMassGap.Bending YMMassGap.Vacuum YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.ZNFluxThermal
open Gromov.Quantum.FluxPair Gromov.Quantum.RigidityFeedback.FluxPairSharp
open Gromov.Quantum.RigidityFeedback.TraceFeedbackODE
open scoped Matrix

namespace YMMassGap.QuantumRigidity.ThermalVacuumBridge

/-! ## 1. Exact Unitary Defect Identity & `su(N)` Transverse Derivative Bound -/

/-- Hermitian plaquette defect `A(U) = I - (1/2) (U + Uᴴ)`. -/
def hermDefect {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) - ((1 / 2 : ℂ) • (U + Uᴴ))

/-- Anti-Hermitian part `U_ah = (1/2) (U - Uᴴ)`. -/
def antiHermPart {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (U - Uᴴ)

/-- Squared Hilbert–Schmidt norm `‖M‖_HS² = ∑_{i, j} ‖M i j‖²`. -/
def hsNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2

lemma hsNormSq_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ hsNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hermDefect_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    (hermDefect U)ᴴ = hermDefect U := by
  unfold hermDefect
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp
  rw [hhalf]

lemma antiHermPart_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    (antiHermPart U)ᴴ = -antiHermPart U := by
  unfold antiHermPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp
  rw [hhalf, ← smul_neg, neg_sub]

/-- **Exact Unitary Matrix Defect Identity** (valid for ALL `N ≥ 1` with no spectral theorem):
whenever `Uᴴ * U = 1` and `U * Uᴴ = 1`,
`2 • hermDefect U - (antiHermPart U)ᴴ * antiHermPart U = hermDefect U * hermDefect U`. -/
theorem unitary_defect_identity {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    (2 : ℂ) • hermDefect U - (antiHermPart U)ᴴ * antiHermPart U =
      hermDefect U * hermDefect U := by
  rw [antiHermPart_conjTranspose]
  unfold hermDefect antiHermPart
  simp only [smul_sub, smul_add, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hU1, hU2, Matrix.neg_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

lemma trace_conjTranspose_mul_self_re {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (Mᴴ * M)).re = hsNormSq M := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma trace_conjTranspose_mul_self_eq_hs {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (Mᴴ * M) = (hsNormSq M : ℂ) := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  push_cast; rfl

/-- **Exact Hilbert–Schmidt Conservation Identity for Unitary Matrices**:
`‖U_ah‖_HS² + ‖A‖_HS² = 2 (N - Re Tr U)`. -/
theorem unitary_hs_defect_eq {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    hsNormSq (antiHermPart U) + hsNormSq (hermDefect U) =
      2 * ((N : ℝ) - (Matrix.trace U).re) := by
  have hid := congrArg (fun M => (Matrix.trace M).re) (unitary_defect_identity U hU1 hU2)
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re] at hid
  rw [trace_conjTranspose_mul_self_re] at hid
  have hA2 : (Matrix.trace (hermDefect U * hermDefect U)).re = hsNormSq (hermDefect U) := by
    have hAeq : hermDefect U * hermDefect U = (hermDefect U)ᴴ * hermDefect U := by
      rw [hermDefect_conjTranspose]
    rw [hAeq]
    exact trace_conjTranspose_mul_self_re (hermDefect U)
  rw [hA2] at hid
  have htrA : ((2 : ℂ) • Matrix.trace (hermDefect U)).re = 2 * ((N : ℝ) - (Matrix.trace U).re) := by
    unfold hermDefect
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_conjTranspose, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.sub_re, Complex.natCast_re, Complex.add_re, Complex.star_def, Complex.conj_re]
    norm_num
    ring
  rw [htrA] at hid
  linarith

/-- **Unitary Anti-Hermitian Bound**: `‖U_ah‖_HS² ≤ 2 (N - Re Tr U)`. -/
theorem unitary_antiherm_hs_le_defect {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    hsNormSq (antiHermPart U) ≤ 2 * ((N : ℝ) - (Matrix.trace U).re) := by
  linarith [unitary_hs_defect_eq U hU1 hU2, hsNormSq_nonneg (hermDefect U)]

/-- **Exact `su(N)` Transverse Derivative Bound via `suN_completeness` (`N ≥ 2`)**:
for every unitary `U ∈ U(N)` and orthonormal `su(N)` basis `suNGen N hN`,
`∑_{a=1}^{N²-1} (Re Tr(T_a U))² ≤ (1/2) ‖U_ah‖_HS² ≤ N - Re Tr U`. -/
theorem suN_transverse_sq_le_defect {N : ℕ} (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    (∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U)).re) ^ 2) ≤
      (N : ℝ) - (Matrix.trace U).re := by
  let Y : Matrix (Fin N) (Fin N) ℂ := antiHermPart U
  have hYskew : Yᴴ = -Y := antiHermPart_conjTranspose U
  -- Step 1: `Re Tr(T_a U) = Re Tr(T_a Y)` because `T_a` is skew-Hermitian and `U - Y` is Hermitian.
  have hre_eq : ∀ a : Fin (N ^ 2 - 1),
      (Matrix.trace (suNGen N hN a * U)).re = (Matrix.trace (suNGen N hN a * Y)).re := by
    intro a
    let Hmat : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (U + Uᴴ)
    have hUsplit : U = Hmat + Y := by
      ext i j
      simp only [Hmat, Y, antiHermPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hHsymm : Hmatᴴ = Hmat := by
      simp only [Hmat, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm]
      have : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [this]
    have hHimag : (Matrix.trace (suNGen N hN a * Hmat)).re = 0 := by
      have hconj : star (Matrix.trace (suNGen N hN a * Hmat)) =
          -Matrix.trace (suNGen N hN a * Hmat) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hHsymm, suNGen_skewHerm,
          Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
      have hre := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    rw [hUsplit, Matrix.mul_add, Matrix.trace_add, Complex.add_re, hHimag, zero_add]
  -- Step 2: `Tr(T_a Y)` is purely real since both `T_a` and `Y` are skew-Hermitian.
  have hreal_tr : ∀ a : Fin (N ^ 2 - 1),
      ((Matrix.trace (suNGen N hN a * Y)).re : ℂ) = Matrix.trace (suNGen N hN a * Y) := by
    intro a
    have hconj : star (Matrix.trace (suNGen N hN a * Y)) = Matrix.trace (suNGen N hN a * Y) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hYskew, suNGen_skewHerm,
        neg_mul_neg, Matrix.trace_mul_comm]
    have him : (Matrix.trace (suNGen N hN a * Y)).im = 0 := by
      have h' := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h'
      linarith
    apply Complex.ext <;> simp [him]
  -- Step 3: Exact completeness identity `∑_a (Tr(T_a Y))² = -(1/2) (Tr(Y²) - (1/N) (Tr Y)²)`.
  have hcomp_complex :
      (∑ a : Fin (N ^ 2 - 1), (Matrix.trace (suNGen N hN a * Y)) ^ 2) =
        (-1 / 2 : ℂ) * (Matrix.trace (Y * Y) - (1 / (N : ℂ)) * (Matrix.trace Y) ^ 2) := by
    have hexp : (∑ a : Fin (N ^ 2 - 1), (Matrix.trace (suNGen N hN a * Y)) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (∑ a : Fin (N ^ 2 - 1), suNGen N hN a i j * suNGen N hN a k l) *
            (Y j i * Y l k) := by
      have hterm : ∀ a : Fin (N ^ 2 - 1),
          (Matrix.trace (suNGen N hN a * Y)) ^ 2 =
            ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              (suNGen N hN a i j * suNGen N hN a k l) * (Y j i * Y l k) := by
        intro a
        rw [sq]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
    rw [hexp]
    simp_rw [suN_completeness hN]
    have hsplit : ∀ i j k l : Fin N,
        ((-1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
          (1 / (N : ℂ)) * (if i = j ∧ k = l then (1 : ℂ) else 0))) * (Y j i * Y l k) =
        (-1 / 2 : ℂ) * ((if i = l ∧ j = k then Y j i * Y l k else 0) -
          (1 / (N : ℂ)) * (if i = j ∧ k = l then Y j i * Y l k else 0)) := by
      intro i j k l; split_ifs <;> ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    · -- First term: `∑ i j k l, (if i = l ∧ j = k then Y j i * Y l k else 0) = Tr(Y * Y)`.
      have h1 : ∀ i j : Fin N,
          (∑ k : Fin N, ∑ l : Fin N, if i = l ∧ j = k then Y j i * Y l k else 0) =
            Y j i * Y i j := by
        intro i j
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hl; simp [hl.symm]
          · simp
        · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk.symm]
        · simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    · -- Second term: `∑ i j k l, (if i = j ∧ k = l then Y j i * Y l k else 0) = (Tr Y)²`.
      congr 1
      have h2 : ∀ i : Fin N,
          (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, if i = j ∧ k = l then Y j i * Y l k else 0) =
            Y i i * Matrix.trace Y := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [true_and]
          have hinner : ∀ k : Fin N, (∑ l : Fin N, if k = l then Y i i * Y l k else 0) =
              Y i i * Y k k := by
            intro k
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hl; simp [hl.symm]
            · simp
          simp_rw [hinner, ← Finset.mul_sum]
          rfl
        · intro j _ hj
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp [hj.symm]
        · simp
      simp_rw [h2, ← Finset.sum_mul, sq]
      rfl
  -- Step 4: Take real parts using `Tr(Y * Y) = -Tr(Yᴴ * Y) = -hsNormSq Y` and `Re((Tr Y)²) = -(Im Tr Y)² ≤ 0`.
  have hYsq : Matrix.trace (Y * Y) = -(hsNormSq Y : ℂ) := by
    have : Y * Y = -(Yᴴ * Y) := by rw [hYskew, Matrix.neg_mul, neg_neg]
    rw [this, Matrix.trace_neg, trace_conjTranspose_mul_self_eq_hs]
  have hYtr_re : (Matrix.trace Y).re = 0 := by
    have hconj : star (Matrix.trace Y) = -Matrix.trace Y := by
      rw [← Matrix.trace_conjTranspose, hYskew, Matrix.trace_neg]
    have hre := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hsum_eq : (∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U)).re) ^ 2) =
      (1 / 2 : ℝ) * (hsNormSq Y - (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2) := by
    have hcast : ((∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U)).re) ^ 2 : ℝ) : ℂ) =
        ∑ a : Fin (N ^ 2 - 1), (Matrix.trace (suNGen N hN a * Y)) ^ 2 := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hre_eq a, hreal_tr a]
    have hre := congrArg Complex.re (hcast.trans hcomp_complex)
    rw [Complex.ofReal_re, hYsq] at hre
    have htrsq : (Matrix.trace Y) ^ 2 = -(((Matrix.trace Y).im ^ 2 : ℝ) : ℂ) := by
      have hz : Matrix.trace Y = ((Matrix.trace Y).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hYtr_re]
      conv_lhs => rw [hz]
      rw [mul_pow, Complex.I_sq]
      push_cast; ring
    rw [htrsq] at hre
    have hsimp : ((-1 / 2 : ℂ) * (-(hsNormSq Y : ℂ) -
        1 / (N : ℂ) * -(((Matrix.trace Y).im ^ 2 : ℝ) : ℂ))).re =
        (1 / 2 : ℝ) * (hsNormSq Y - (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2) := by
      have hcast2 : (-1 / 2 : ℂ) * (-(hsNormSq Y : ℂ) -
          1 / (N : ℂ) * -(((Matrix.trace Y).im ^ 2 : ℝ) : ℂ)) =
          (((1 / 2 : ℝ) * (hsNormSq Y - (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast2, Complex.ofReal_re]
    exact hre.trans hsimp
  rw [hsum_eq]
  have him_nonneg : 0 ≤ (1 / (N : ℝ)) * ((Matrix.trace Y).im) ^ 2 := by positivity
  have hhs := unitary_antiherm_hs_le_defect U hU1 hU2
  linarith

/-- **Pointwise 6-Plaquette 4D Transverse Bound for All `SU(N)` (`N ≥ 2`)**:
for ANY 6 unitary plaquette matrices `U : Fin 6 → U(N)` touching a link in 4D,
`∑_a (∑_{j : Fin 6} (1/N) Re Tr(T_a U_j))² ≤ (6/N) ∑_{j : Fin 6} (1 - (1/N) Re Tr U_j)`. -/
theorem suN_six_plaquette_transverse_bound {N : ℕ} (hN : 2 ≤ N)
    (U : Fin 6 → Matrix (Fin N) (Fin N) ℂ)
    (hU1 : ∀ j, (U j)ᴴ * U j = 1) (hU2 : ∀ j, U j * (U j)ᴴ = 1) :
    (∑ a : Fin (N ^ 2 - 1),
      (∑ j : Fin 6, (1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2) ≤
      (6 / (N : ℝ)) * ∑ j : Fin 6, (1 - (1 / (N : ℝ)) * (Matrix.trace (U j)).re) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- Cauchy–Schwarz on `Fin 6`: `(∑_{j : Fin 6} x_j)² ≤ 6 * ∑_{j : Fin 6} x_j²`.
  have hcs : ∀ x : Fin 6 → ℝ, (∑ j : Fin 6, x j) ^ 2 ≤ 6 * ∑ j : Fin 6, x j ^ 2 := by
    intro x
    have hnn : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : (∑ i : Fin 6, ∑ j : Fin 6, (x i - x j) ^ 2) =
        2 * (6 * (∑ j : Fin 6, x j ^ 2) - (∑ j : Fin 6, x j) ^ 2) := by
      simp only [Fin.sum_univ_six]; ring
    linarith
  calc
    (∑ a : Fin (N ^ 2 - 1),
        (∑ j : Fin 6, (1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2)
        ≤ ∑ a : Fin (N ^ 2 - 1),
            6 * ∑ j : Fin 6, ((1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2 :=
          Finset.sum_le_sum fun a _ => hcs _
    _ = 6 * (1 / (N : ℝ) ^ 2) *
          ∑ j : Fin 6, ∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U j)).re) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hpull : ∀ j : Fin 6,
              (∑ a : Fin (N ^ 2 - 1),
                ((1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2) =
              (1 / (N : ℝ) ^ 2) *
                ∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U j)).re) ^ 2 := by
            intro j
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          simp_rw [hpull, ← Finset.mul_sum]
          ring
    _ ≤ 6 * (1 / (N : ℝ) ^ 2) * ∑ j : Fin 6, ((N : ℝ) - (Matrix.trace (U j)).re) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun j _ => suN_transverse_sq_le_defect hN (U j) (hU1 j) (hU2 j)
    _ = (6 / (N : ℝ)) * ∑ j : Fin 6, (1 - (1 / (N : ℝ)) * (Matrix.trace (U j)).re) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hNpos.ne']

/-! ## 2. All-`SU(N)` 4D Schwinger–Dyson Non-Freezing Floor & Thermal Corridor Response -/

/-- **All-`SU(N)` 4D Schwinger–Dyson Non-Freezing Floor**:
for any `N ≥ 2`, `β ≥ 0`, mean plaquette `w_avg`, and transverse staple fluctuation `Δ_N`
obeying the 4D `SU(N)` single-link Schwinger–Dyson identity
`6 * ((N² - 1) / (2 N)) * w_avg = β * Δ_N` and the 6-plaquette bound
`Δ_N ≤ (36 / N) * (1 - w_avg)`, the average plaquette CANNOT freeze:
`((N : ℝ)² - 1) / (12 * β + ((N : ℝ)² - 1)) ≤ 1 - w_avg`. -/
theorem suN_4d_nonfreezing {N : ℕ} (hN : 2 ≤ N) {β w_avg Δ_N : ℝ} (hβ : 0 ≤ β)
    (hsd : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_avg = β * Δ_N)
    (hbd : Δ_N ≤ (36 / (N : ℝ)) * (1 - w_avg)) :
    ((N : ℝ) ^ 2 - 1) / (12 * β + ((N : ℝ) ^ 2 - 1)) ≤ 1 - w_avg := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hden : 0 < 12 * β + ((N : ℝ) ^ 2 - 1) := by linarith
  have hineq : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_avg ≤
      β * ((36 / (N : ℝ)) * (1 - w_avg)) := by
    rw [hsd]
    exact mul_le_mul_of_nonneg_left hbd hβ
  have hclear : 3 * ((N : ℝ) ^ 2 - 1) * w_avg ≤ 36 * β * (1 - w_avg) := by
    have hmul := mul_le_mul_of_nonneg_left hineq hNpos.le
    have hL : (N : ℝ) * (6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_avg) =
        3 * ((N : ℝ) ^ 2 - 1) * w_avg := by field_simp [hNpos.ne']; ring
    have hR : (N : ℝ) * (β * ((36 / (N : ℝ)) * (1 - w_avg))) =
        36 * β * (1 - w_avg) := by field_simp [hNpos.ne']
    linarith
  rw [div_le_iff₀ hden]
  linarith

/-- Explicit specializations of `suN_4d_nonfreezing` for `SU(2)`, `SU(3)`, and `SU(4)`:
`1 / (4 β + 1)`, `2 / (3 β + 2)`, and `5 / (4 β + 5)`. -/
theorem su2_su3_su4_nonfreezing_floors {β : ℝ} (hβ : 0 ≤ β) :
    (((2 : ℝ) ^ 2 - 1) / (12 * β + ((2 : ℝ) ^ 2 - 1)) = 1 / (4 * β + 1)) ∧
    (((3 : ℝ) ^ 2 - 1) / (12 * β + ((3 : ℝ) ^ 2 - 1)) = 2 / (3 * β + 2)) ∧
    (((4 : ℝ) ^ 2 - 1) / (12 * β + ((4 : ℝ) ^ 2 - 1)) = 5 / (4 * β + 5)) := by
  have h1 : 0 < 4 * β + 1 := by linarith
  have h2 : 0 < 3 * β + 2 := by linarith
  have h3 : 0 < 4 * β + 5 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h1.ne']; ring
  · field_simp [h2.ne']; ring
  · field_simp [h3.ne']; ring

/-- **'t Hooft Large-`N` Non-Freezing Survival**:
holding the 't Hooft coupling `λ = N² / β > 0` fixed (`β(N) = N² / λ`),
the 4D `SU(N)` non-freezing floor survives at the strictly positive planar value
`λ / (12 + λ) > 0` as `N → ∞`. -/
theorem thooft_large_N_nonfreezing {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ =>
      ((N : ℝ) ^ 2 - 1) / (12 * ((N : ℝ) ^ 2 / lam) + ((N : ℝ) ^ 2 - 1)))
      atTop (𝓝 (lam / (12 + lam))) := by
  have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [one_div] using hsq
  have hnum : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ) ^ 2) * lam) atTop (𝓝 ((1 - 0) * lam)) :=
    (tendsto_const_nhds.sub hinv).mul_const lam
  have hden : Tendsto (fun N : ℕ => 12 + (1 - 1 / (N : ℝ) ^ 2) * lam) atTop
      (𝓝 (12 + (1 - 0) * lam)) :=
    tendsto_const_nhds.add hnum
  have hquot := hnum.div hden (by linarith : (12 + (1 - 0) * lam) ≠ 0)
  rw [sub_zero, one_mul] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hd1 : 0 < 12 + (1 - 1 / (N : ℝ) ^ 2) * lam := by
    have h1 : 1 / (N : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hN1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith
  have hd2 : 0 < 12 * ((N : ℝ) ^ 2 / lam) + ((N : ℝ) ^ 2 - 1) := by positivity
  dsimp only [Pi.div_apply]
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  field_simp [hNpos.ne', hlam.ne']

/-- **Exact 4D `SU(N)` Thermal Corridor Response Formula**:
generalizes `su2_4d_response_eq_transverse_diff` from `SU(2)` to ALL `SU(N)` (`N ≥ 2`):
`486 * M⁴ * (w_M - w_{3M}) = (162 * N * β * M⁴ / (N² - 1)) * (Δ_M - Δ_{3M})`. -/
theorem suN_4d_corridor_response {N : ℕ} (hN : 2 ≤ N) {β M w_M w_3M Δ_M Δ_3M : ℝ}
    (hsd_M : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_M = β * Δ_M)
    (hsd_3M : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_3M = β * Δ_3M) :
    486 * M ^ 4 * (w_M - w_3M) =
      (162 * (N : ℝ) * β * M ^ 4 / ((N : ℝ) ^ 2 - 1)) * (Δ_M - Δ_3M) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hwM : w_M = ((N : ℝ) * β / (3 * ((N : ℝ) ^ 2 - 1))) * Δ_M := by
    have hmul := congrArg (· * ((N : ℝ) / (3 * ((N : ℝ) ^ 2 - 1)))) hsd_M
    have hL : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_M *
        ((N : ℝ) / (3 * ((N : ℝ) ^ 2 - 1))) = w_M := by
      field_simp [hNpos.ne', hN1.ne']; ring
    have hR : β * Δ_M * ((N : ℝ) / (3 * ((N : ℝ) ^ 2 - 1))) =
        ((N : ℝ) * β / (3 * ((N : ℝ) ^ 2 - 1))) * Δ_M := by ring
    linarith
  have hw3M : w_3M = ((N : ℝ) * β / (3 * ((N : ℝ) ^ 2 - 1))) * Δ_3M := by
    have hmul := congrArg (· * ((N : ℝ) / (3 * ((N : ℝ) ^ 2 - 1)))) hsd_3M
    have hL : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_3M *
        ((N : ℝ) / (3 * ((N : ℝ) ^ 2 - 1))) = w_3M := by
      field_simp [hNpos.ne', hN1.ne']; ring
    have hR : β * Δ_3M * ((N : ℝ) / (3 * ((N : ℝ) ^ 2 - 1))) =
        ((N : ℝ) * β / (3 * ((N : ℝ) ^ 2 - 1))) * Δ_3M := by ring
    linarith
  rw [hwM, hw3M]
  field_simp [hN1.ne']
  ring

/-! ## 3. Joint Vacuum–Thermal–Reciprocal Rigidity Master Theorems -/

/-- **Joint Vacuum–Thermal–Reciprocal Rigidity Master Theorem**:
for ANY gauge group Casimir `cA` (`SU(2)`, `SU(3)`, `SU(4)`, general `SU(N)`),
if an excited continuum probe `E : GeneralExperiment cA S` has its spectral edge controlled
by a sharp `ℤ_N` paired-flux `ConvexLaw` passing `cost ≤ 1/1000` at physical duration `τ > 0`,
then ALL FOUR consequences hold simultaneously:
1. Quantitative spectral edge bound `δ := log (125 / 32) / τ ≤ S.edge`,
2. General-`cA` vacuum balance survival `E.Survives δ`,
3. Finite reciprocal flexibility integral on every `[T, ∞)` (`S.cut < T`):
   `∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ 1 / δ - 1 / S.M T`, with exact limit `1 / S.edge - 1 / S.M T`,
4. Strictly negative vacuum Hessian divergence `E.split.vacuum n T < -(cA / 8) * (E.κ n * S.M T)`
   for every non-Abelian group (`cA > 0`) as `E.κ n → +∞`. -/
theorem joint_thermal_vacuum_rigidity {cA : ℝ} {S : Spectrum}
    (E : GeneralExperiment cA S) (live : S.Excited)
    {Nbox Rbox : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw Nbox Rbox c)
    {t₀ m : ℕ} (ht₀ : 3 ≤ t₀) (hm : 3 * t₀ ≤ m) (hcost : cost Nbox Rbox t₀ ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (htime : t₀ * a ≤ τ)
    (htrace : ∀ s : ℕ, 3 ≤ s → Real.exp (-a * S.edge) ^ s ≤ Nbox m m m s - 1 + Rbox m m m s) :
    let δ : ℝ := Real.log (125 / 32) / τ
    δ ≤ S.edge ∧
    E.Survives δ ∧
    (∀ T : ℝ, S.cut < T →
      (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ 1 / δ - 1 / S.M T) ∧
      Tendsto (fun u => ∫ t in T..u, relFlex S t) atTop (𝓝 (1 / S.edge - 1 / S.M T))) ∧
    (0 < cA → Tendsto E.κ atTop atTop → ∀ T : ℝ, S.cut < T →
      ∀ᶠ n in atTop, E.split.vacuum n T < -(cA / 8) * (E.κ n * S.M T)) := by
  dsimp only
  have hlog : 0 < Real.log (125 / 32) := Real.log_pos (by norm_num)
  have hδ_pos : 0 < Real.log (125 / 32) / τ := div_pos hlog hτ
  have hedge : Real.log (125 / 32) / τ ≤ S.edge :=
    hLaw.physical_sharp ht₀ hm hcost ha htime S.nonneg htrace
  have hedge_pos : 0 < S.edge := lt_of_lt_of_le hδ_pos hedge
  refine ⟨hedge, (E.survives_iff live).mpr hedge, ?_, ?_⟩
  · intro T hT
    refine ⟨fun u hu => ?_, reciprocal_integral_tendsto live hT hedge_pos⟩
    rw [← reciprocal_conservation_law live hT hu]
    have hle : Real.log (125 / 32) / τ ≤ S.M u := hedge.trans (S.le_mean (lt_of_lt_of_le hT hu))
    have hinv : 1 / S.M u ≤ 1 / (Real.log (125 / 32) / τ) :=
      one_div_le_one_div_of_le hδ_pos hle
    linarith
  · intro hcA hk T hT
    exact E.split.vacuum_negative E.refinement hcA hT (M_pos_of_excited live hT) hk

/-- **Unified Four-Route Continuum Mass-Gap Certification Theorem**:
On any continuum theory `Q` with a total general-`cA` probe family `F : GeneralFamily cA Q.sector`,
if EVERY nontrivial centered probe passes AT LEAST ONE of the four routes at uniform scale `δ > 0`:
1. **Route 1 (General-`cA` Vacuum Balance)**: `(F.read x hx h).Survives δ`,
2. **Route 2 (Reciprocal Flexibility `L¹`)**: `∫_T^u relFlex S ≤ I` with `δ ≤ (1 / S.M T + I)⁻¹`,
3. **Route 3 (4D Reciprocal Trace-Anomaly Rigidity)**: `TraceFeedbackData` realizing `S.D`
   with `∫_T^u F / A² ≤ I_A` and `δ ≤ (5/3) (A(T) / T) / (1 + (A(T) / T) I_A)`,
4. **Route 4 (All-`SU(N)` `ℤ_N` Paired-Flux Thermal Rigidity)**: `ConvexLaw` passing
   `cost ≤ 1/1000` at duration `τ` with `δ ≤ log (125/32) / τ`,
then `YMMassGap.Final.AtMass Q m` holds for some mass gap `m ≥ δ > 0`. -/
theorem unified_four_route_mass_gap
    {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hcert : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := detector Q.sector h
      let E := F.read x hx h
      E.Survives δ ∨
      (∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
        (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧ δ ≤ (1 / S.M T + I)⁻¹) ∨
      (∃ (D C X J Fm : ℝ → ℝ) (T₀ T I_A : ℝ),
        S.cut ≤ T₀ ∧ (∀ t > T₀, D t = S.D t) ∧ TraceFeedbackData D C X J T₀ ∧
        T₀ < T ∧ 0 < TraceFeedbackData.A D C T ∧ 0 ≤ I_A ∧
        (∀ t ≥ T, TraceFeedbackData.L D C X J t ≤ Fm t) ∧
        (∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
          IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
            TraceFeedbackData.A D C t ^ 2) volume T u ∧
          IntervalIntegrable (fun t => Fm t / TraceFeedbackData.A D C t ^ 2) volume T u ∧
          ∫ t in T..u, Fm t / TraceFeedbackData.A D C t ^ 2 ≤ I_A) ∧
        (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
          TraceFeedbackData.Y D C J t - 6) ∧
        δ ≤ (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
              (1 + (TraceFeedbackData.A D C T / T) * I_A)) ∨
      (∃ (Nbox Rbox : Boxes) (c : ℕ → ℕ → ℕ → ℝ) (t₀ m : ℕ) (a τ : ℝ),
        ConvexLaw Nbox Rbox c ∧ 3 ≤ t₀ ∧ 3 * t₀ ≤ m ∧ cost Nbox Rbox t₀ ≤ 1 / 1000 ∧
        0 < a ∧ 0 < τ ∧ t₀ * a ≤ τ ∧
        (∀ s : ℕ, 3 ≤ s → Real.exp (-a * S.edge) ^ s ≤ Nbox m m m s - 1 + Rbox m m m s) ∧
        δ ≤ Real.log (125 / 32) / τ)) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  refine YMMassGap.Final.from_vacuum Q F.toSU2Normalized hδ fun x hx h => ?_
  have live := YMMassGap.Vacuum.excited Q.sector h
  rcases hcert x hx h with h1 | h2 | h3 | h4
  · exact ((F.toSU2Normalized.read x hx h).survives_iff live).mpr
      (((F.read x hx h).survives_iff live).mp h1)
  · obtain ⟨T, I, hT, hI, hbdd, hδle⟩ := h2
    have hedge := (reciprocal_gap_lower live hT hI hbdd).2
    exact ((F.toSU2Normalized.read x hx h).survives_iff live).mpr (hδle.trans hedge)
  · obtain ⟨D, C, X, J, Fm, T₀, T, I_A, hcut, hDeq, hTF, hT₀, hAT, hI, hFge, hInt, hrel, hδle⟩ := h3
    have hedge := (trace_reciprocal_implies_general_survives (F.read x hx h) live
      hcut hDeq hTF hT₀ hAT hI hFge hInt hrel).1
    exact ((F.toSU2Normalized.read x hx h).survives_iff live).mpr (hδle.trans hedge)
  · obtain ⟨Nbox, Rbox, c, t₀, m, a, τ, hLaw, ht₀, hm, hcost, ha, hτ, htime, htrace, hδle⟩ := h4
    have hedge := (joint_thermal_vacuum_rigidity (F.read x hx h) live
      hLaw ht₀ hm hcost ha hτ htime htrace).1
    exact ((F.toSU2Normalized.read x hx h).survives_iff live).mpr (hδle.trans hedge)

end YMMassGap.QuantumRigidity.ThermalVacuumBridge
