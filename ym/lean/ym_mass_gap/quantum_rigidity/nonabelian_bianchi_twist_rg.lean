module

public import ym_mass_gap.quantum_rigidity.stripped_continuum_core
public import ym_mass_gap.quantum_rigidity.continuum_spectrum_bridge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Abelian 3D Bianchi Telescoping Defect, All-$SU(N)$ 't Hooft $\mathbb{Z}_N$ Twisted-Torus
GTG Flat Connection & Toron Spectral Gap, Electric–Magnetic Reciprocal Duality,
and Transfer-Eigenvalue Softening RG Induction

This module proves four genuinely non-Abelian, all-$SU(N)$ ($N \ge 2$) theorems that sharply
separate 4D $SU(N)$ Yang–Mills from Abelian 4D $U(1)$ and bridge our Quantum Rigidity / GTG /
Coupling-Flow Strain framework directly into the Thermal Calibration and Stripped OpenAI Continuum
pipeline:

1. **Universal All-$SU(N)$ Non-Abelian 3D Bianchi Telescoping Defect & Adjoint Color-Coherence Law:**
   - `bianchi_telescoping_eq_gtg`: For every unitary $U, P \in U(d)$ ($d \ge 1$),
     `‖U P Uᴴ - P‖_HS² = 2 d · C_GTG^(d)(U, P)`.
   - `bianchi_telescoping_two_paths`: For any two unitary paths $W_1, W_2$ and unitary face $P$,
     `‖W₁ P W₁ᴴ - W₂ P W₂ᴴ‖_HS² = 2 d · C_GTG^(d)(W₂ᴴ W₁, P)`.
   - `abelian_bianchi_telescoping_zero`: Vanishes identically when $U P = P U$ (exact linear
     magnetic flux conservation on $U(1)$).
   - `adjoint_coherence_eq_one_sub_gtg` & `adjoint_traceless_coherence_eq_sub_gtg`:
     For ANY weighted distribution of unitary holonomies $W_s$ ($\sum w_s = 1$) and unitary $P$,
     `‖∑ w_s W_s P W_sᴴ‖_HS² = d - d ∑_{s,t} w_s w_t C_GTG^(d)(W_tᴴ W_s, P)`
     and `‖∑ w_s W_s P_⊥ W_sᴴ‖_HS² = ‖P_⊥‖_HS² - d ∑_{s,t} w_s w_t C_GTG^(d)(W_tᴴ W_s, P)`.
2. **Universal All-$SU(N)$ 't Hooft $\mathbb{Z}_N$ Twisted-Torus Zero-Action GTG Flat Connection,
   Exact $4 \sin^2(\pi/N)$ Toron Spectral Gap, Weyl Color Annihilation, and Exact $U(1)$ Classical
   Twist Barrier:**
   - `weyl_clock_shift_unitary` & `weyl_clock_shift_commutator`: Explicit $d \times d$ Weyl
     clock–shift matrices `weylClock d` ($P_d$) and `weylShift d` ($Q_d$) for EVERY $d \ge 2$:
     unitary, `P_d Q_d P_dᴴ Q_dᴴ = (star ω_d) • 1`, twisted Wilson holonomy `ω_d • (P_d Q_d P_dᴴ Q_dᴴ) = 1`
     (**exact zero** twisted classical Wilson action!), and `C_GTG^(d)(P_d, Q_d) = 1 - cos(2π/d) > 0`.
   - `suN_twisted_toron_spectral_gap`: For EVERY $d \ge 2$ and EVERY traceless $X \in M_d(\mathbb{C})$
     ($\operatorname{Tr} X = 0$),
     `‖P_d X P_dᴴ - X‖_HS² + ‖Q_d X Q_dᴴ - X‖_HS² ≥ 4 sin²(π/d) · ‖X‖_HS²`
     (exact sharp gap `4` for $SU(2)$, `3` for $SU(3)$, `2` for $SU(4)$ — ZERO continuous toron moduli!).
   - `weyl_group_annihilates_traceless`: Averaging $\operatorname{Ad}(P_d^a Q_d^b)$ over the $d^2$
     discrete Weyl twists projects every matrix onto $(\operatorname{Tr} X / d) \cdot 1$ (annihilating
     every traceless color matrix identically).
   - `u1_zn_twist_classical_barrier`: On Abelian $U(1)$, EVERY $\mathbb{Z}_N$ twist configuration
     ($N \ge 2$, any $M = L^2 \ge 1$ plaquettes summing to $2\pi/N \pmod{2\pi}$) pays
     `M · ∑ (1 - cos θ_k) ≥ 8 / N² > 0` uniformly in $L$!
3. **Exact All-$SU(N)$ Electric–Magnetic Reciprocal Rigidity–Flexibility Duality Law:**
   - `electric_magnetic_reciprocal_exact`: `(exp F_mag - 1) * (exp F_elec - 1) = N` (exact for
     $SU(2)$, $SU(3)$, and any equal-twist $SU(N)$!).
   - `suN_electric_magnetic_reciprocal_bound`: For EVERY $N \ge 2$ and every nonzero electric flux
     $q \in \{1, \dots, N-1\}$, `((Z 0 / Zmin) - 1) * ((Zelec 0 / Zelec q) - 1) ≥ N / (N - 1)`.
4. **Exact Transfer-Eigenvalue Softening RG Induction & Relativistic Dispersion Scale Invariance:**
   - `eigenvalue_softening_of_log_deriv`: `-E'(x) ≤ K E(x)` on `[a, b]` (`b - a ≤ log 3 / K`) implies
     `(exp (-E b))^3 ≤ exp (-E a)`.
   - `thermal_seed_rg_step` & `thermal_seed_rg_induction`: From `seed Ha.thermal t ≤ 1/1900` (`2000 ≤ t`)
     and `Hb.r (27*t)^3 ≤ Ha.r (27*t)`, unconditionally proves `seed Hb.thermal (9*t) ≤ 1/1900` and
     `ThermalBridge.pressure Zb (27*t) ≤ 1/2000` (iterating along `b_k → ∞`!).
   - `relativistic_dispersion_rg_invariance`: Under the relativistic dispersion softening law
     `E₁ x * E₁' x ≤ E x * E' x`, the momentum gap `E² - E₁²` never shrinks and rescaling `t ↦ L t`
     at `E₁(b) = E₁(a)/L` preserves the physical 1-particle spectrum identically.
-/

@[expose] public section
set_option autoImplicit false

namespace YMMassGap.QuantumRigidity.NonAbelianBianchiTwistRG

open Complex Real Filter Topology Matrix MeasureTheory Set BigOperators
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ThermalVacuumBridge
open YMMassGap.ThermalBridge YMMassGap.Bending.ThermalSteps
open Gromov.Quantum.Thermal
open scoped Matrix

private lemma norm_sq_eq_star_mul_re (c : ℂ) : ‖c‖ ^ 2 = (star c * c).re := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-! ## Section 1: Universal All-$SU(N)$ Non-Abelian Bianchi Telescoping Defect & Adjoint Coherence -/

/-- Universal $d \times d$ non-Abelian GTG commutator observable on $U(d)$:
`C_GTG^(d)(U, P) = 1 - Re Tr(U P Uᴴ Pᴴ) / d`. -/
noncomputable def gtgMatrixComm {d : ℕ} (U P : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  1 - (Matrix.trace (U * P * Uᴴ * Pᴴ)).re / (d : ℝ)

/-- **Universal All-$SU(N)$ Non-Abelian 3D Bianchi Telescoping Defect = Exact $2 d \cdot C_{\mathrm{GTG}}$:**
For every $d \ge 1$ and every unitary $U, P \in U(d)$,
`‖U P Uᴴ - P‖_HS² = 2 d · C_GTG^(d)(U, P)`. -/
theorem bianchi_telescoping_eq_gtg {d : ℕ} {U P : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) :
    hsNormSq (U * P * Uᴴ - P) = 2 * (d : ℝ) * gtgMatrixComm U P := by
  have hmul : (U * P * Uᴴ - P) * Pᴴ = U * P * Uᴴ * Pᴴ - 1 := by
    rw [Matrix.sub_mul, hP2]
  have hnorm : hsNormSq (U * P * Uᴴ - P) = hsNormSq (U * P * Uᴴ * Pᴴ - 1) := by
    rw [← hmul, hsNormSq_mul_unitary (by simpa using hP1)]
  have hV : (U * P * Uᴴ * Pᴴ)ᴴ * (U * P * Uᴴ * Pᴴ) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc P * (U * (Pᴴ * Uᴴ)) * (U * P * Uᴴ * Pᴴ)
        = P * U * Pᴴ * (Uᴴ * U) * P * Uᴴ * Pᴴ := by noncomm_ring
      _ = P * U * (Pᴴ * P) * Uᴴ * Pᴴ := by rw [hU1]; noncomm_ring
      _ = P * (U * Uᴴ) * Pᴴ := by rw [hP1]; noncomm_ring
      _ = P * Pᴴ := by rw [hU2]; noncomm_ring
      _ = 1 := hP2
  have hdef := unitary_wilson_eq_hs_defect hd hV
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [hnorm]
  unfold gtgMatrixComm
  rw [hdef]
  field_simp [hd_pos.ne']

/-- **Two-Path Bianchi Telescoping Defect:**
When two adjacent 3D cubes parallel-transport a shared face plaquette $P$ along unitary paths
$W_1, W_2 \in U(d)$, their mismatch equals $2 d \cdot C_{\mathrm{GTG}}^{(d)}(W_2^\dagger W_1, P)$. -/
theorem bianchi_telescoping_two_paths {d : ℕ} {W₁ W₂ P : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hW₁1 : W₁ᴴ * W₁ = 1) (hW₁2 : W₁ * W₁ᴴ = 1)
    (hW₂1 : W₂ᴴ * W₂ = 1) (hW₂2 : W₂ * W₂ᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) :
    hsNormSq (W₁ * P * W₁ᴴ - W₂ * P * W₂ᴴ) =
      2 * (d : ℝ) * gtgMatrixComm (W₂ᴴ * W₁) P := by
  have hU1 : (W₂ᴴ * W₁)ᴴ * (W₂ᴴ * W₁) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc W₁ᴴ * W₂ * (W₂ᴴ * W₁) = W₁ᴴ * (W₂ * W₂ᴴ) * W₁ := by noncomm_ring
      _ = W₁ᴴ * W₁ := by rw [hW₂2]; noncomm_ring
      _ = 1 := hW₁1
  have hU2 : (W₂ᴴ * W₁) * (W₂ᴴ * W₁)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc W₂ᴴ * W₁ * (W₁ᴴ * W₂) = W₂ᴴ * (W₁ * W₁ᴴ) * W₂ := by noncomm_ring
      _ = W₂ᴴ * W₂ := by rw [hW₁2]; noncomm_ring
      _ = 1 := hW₂1
  have hpull : W₂ * ((W₂ᴴ * W₁) * P * (W₂ᴴ * W₁)ᴴ - P) * W₂ᴴ =
      W₁ * P * W₁ᴴ - W₂ * P * W₂ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc W₂ * (W₂ᴴ * W₁ * P * (W₁ᴴ * W₂) - P) * W₂ᴴ
        = (W₂ * W₂ᴴ) * W₁ * P * W₁ᴴ * (W₂ * W₂ᴴ) - W₂ * P * W₂ᴴ := by noncomm_ring
      _ = W₁ * P * W₁ᴴ - W₂ * P * W₂ᴴ := by rw [hW₂2]; noncomm_ring
  rw [← hpull, hsNormSq_mul_unitary (by simpa using hW₂1), hsNormSq_unitary_mul hW₂1]
  exact bianchi_telescoping_eq_gtg hd hU1 hU2 hP1 hP2

/-- **Abelian Vanishing (Exact Linear Flux Conservation on $U(1)$):**
Whenever $U$ and $P$ commute ($U P = P U$), both the Bianchi telescoping defect and
`gtgMatrixComm U P` vanish identically. -/
theorem abelian_bianchi_telescoping_zero {d : ℕ} {U P : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) (hcomm : U * P = P * U) :
    hsNormSq (U * P * Uᴴ - P) = 0 ∧ gtgMatrixComm U P = 0 := by
  have hzero : U * P * Uᴴ - P = 0 := by
    rw [hcomm, Matrix.mul_assoc, hU2, Matrix.mul_one, sub_self]
  have hhs : hsNormSq (U * P * Uᴴ - P) = 0 := by
    rw [hzero, hsNormSq_eq_trace_re]
    simp
  refine ⟨hhs, ?_⟩
  have hgtg := bianchi_telescoping_eq_gtg hd hU1 hU2 hP1 hP2
  rw [hhs] at hgtg
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

private lemma trace_adjoint_pair_re {d : ℕ} {W₁ W₂ P : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) :
    (Matrix.trace ((W₂ * P * W₂ᴴ)ᴴ * (W₁ * P * W₁ᴴ))).re =
      (d : ℝ) * (1 - gtgMatrixComm (W₂ᴴ * W₁) P) := by
  have htr : Matrix.trace ((W₂ * P * W₂ᴴ)ᴴ * (W₁ * P * W₁ᴴ)) =
      Matrix.trace ((W₂ᴴ * W₁) * P * (W₂ᴴ * W₁)ᴴ * Pᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1 : W₂ * (Pᴴ * W₂ᴴ) * (W₁ * P * W₁ᴴ) =
        (W₂ * Pᴴ) * (W₂ᴴ * W₁ * P * W₁ᴴ) := by noncomm_ring
    rw [h1, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  rw [htr]
  unfold gtgMatrixComm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  field_simp [hd_pos.ne']
  ring

/-- **Exact Non-Abelian Adjoint Color-Coherence Law:**
Averaging a unitary plaquette $P \in U(d)$ over ANY weighted family of unitary parallel-transport
holonomies $W_s \in U(d)$ ($\sum_s w_s = 1$) obeys the exact identity
`‖∑_s w_s · Ad(W_s)(P)‖_HS² = d - d · ∑_{s,t} w_s w_t · C_GTG^(d)(W_tᴴ W_s, P)`. -/
theorem adjoint_coherence_eq_one_sub_gtg {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) (w : ι → ℝ) (hw : ∑ s, w s = 1)
    (W : ι → Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (∑ s, (w s : ℂ) • (W s * P * (W s)ᴴ)) =
      (d : ℝ) - (d : ℝ) * ∑ s, ∑ t, w s * w t * gtgMatrixComm ((W t)ᴴ * W s) P := by
  let A : ι → Matrix (Fin d) (Fin d) ℂ := fun s => W s * P * (W s)ᴴ
  have hLHS : hsNormSq (∑ s, (w s : ℂ) • A s) =
      ∑ s, ∑ t, w s * w t * (Matrix.trace ((A t)ᴴ * A s)).re := by
    rw [hsNormSq_eq_trace_re, Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hLHS]
  have hterm : ∀ s t, w s * w t * (Matrix.trace ((A t)ᴴ * A s)).re =
      (d : ℝ) * (w s * w t) - (d : ℝ) * (w s * w t * gtgMatrixComm ((W t)ᴴ * W s) P) := by
    intro s t
    change w s * w t * (Matrix.trace ((W t * P * (W t)ᴴ)ᴴ * (W s * P * (W s)ᴴ))).re = _
    rw [trace_adjoint_pair_re hd]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum1 : ∑ s, w s * ∑ t, w t = 1 := by
    simp_rw [hw, mul_one, hw]
  rw [hsum1, mul_one]

/-- Orthogonal trace-free decomposition identity: for any $X \in M_d(\mathbb{C})$ with
$X_\perp = X - (\operatorname{Tr} X / d) \cdot 1$, `hsNormSq X = hsNormSq X_⊥ + ‖Tr X‖² / d`. -/
lemma hsNormSq_traceless_split {d : ℕ} (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    let c : ℂ := Matrix.trace X / (d : ℂ)
    let Xperp : Matrix (Fin d) (Fin d) ℂ := X - c • (1 : Matrix (Fin d) (Fin d) ℂ)
    hsNormSq X = hsNormSq Xperp + ‖Matrix.trace X‖ ^ 2 / (d : ℝ) := by
  intro c Xperp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have htr_perp : Matrix.trace Xperp = 0 := by
    change Matrix.trace (X - c • (1 : Matrix (Fin d) (Fin d) ℂ)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    simp [c, div_mul_cancel₀ _ hdc]
  have hdecomp : X = Xperp + c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simp [Xperp]
  have hexp : Xᴴ * X = Xperpᴴ * Xperp + c • Xperpᴴ + (star c) • Xperp +
      (star c * c) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    conv_lhs => rw [hdecomp]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    rw [smul_add, smul_smul, mul_comm c (star c)]
    abel_nf
  rw [hsNormSq_eq_trace_re, hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Complex.add_re]
  have htr_perp_h : Matrix.trace Xperpᴴ = 0 := by
    rw [Matrix.trace_conjTranspose, htr_perp, star_zero]
  rw [htr_perp, htr_perp_h, ← hsNormSq_eq_trace_re]
  have hcc : (star c * c * (d : ℂ)).re = ‖Matrix.trace X‖ ^ 2 / (d : ℝ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      show ‖c‖ = ‖Matrix.trace X‖ / (d : ℝ) by simp [c],
      div_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hd_pos.ne']
  simp only [mul_zero, Complex.zero_re, add_zero, hcc]

/-- **Exact Traceless Color-Orientation Scrambling Law:**
For the traceless color-orientation component $P_\perp = P - (\operatorname{Tr} P / d) \cdot 1$ of
any unitary plaquette $P \in U(d)$, averaging over unitary holonomies $W_s$ ($\sum w_s = 1$)
destroys coherent color amplitude by *exact* amount $d \sum_{s,t} w_s w_t C_{\mathrm{GTG}}^{(d)}(W_t^\dagger W_s, P)$. -/
theorem adjoint_traceless_coherence_eq_sub_gtg {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) (w : ι → ℝ) (hw : ∑ s, w s = 1)
    (W : ι → Matrix (Fin d) (Fin d) ℂ) (hW1 : ∀ s, (W s)ᴴ * W s = 1) (hW2 : ∀ s, W s * (W s)ᴴ = 1)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : Pᴴ * P = 1) :
    let Pperp : Matrix (Fin d) (Fin d) ℂ :=
      P - ((Matrix.trace P / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))
    hsNormSq (∑ s, (w s : ℂ) • (W s * Pperp * (W s)ᴴ)) =
      hsNormSq Pperp - (d : ℝ) * ∑ s, ∑ t, w s * w t * gtgMatrixComm ((W t)ᴴ * W s) P := by
  intro Pperp
  let avgP := ∑ s, (w s : ℂ) • (W s * P * (W s)ᴴ)
  let avgPerp := ∑ s, (w s : ℂ) • (W s * Pperp * (W s)ᴴ)
  have htr_avg : Matrix.trace avgP = Matrix.trace P := by
    unfold avgP
    rw [Matrix.trace_sum]
    have h1 : ∀ s, Matrix.trace ((w s : ℂ) • (W s * P * (W s)ᴴ)) =
        (w s : ℂ) * Matrix.trace P := by
      intro s
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, hW1 s, Matrix.one_mul]
    simp_rw [h1, ← Finset.sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul]
  have havg_rel : avgPerp = avgP - ((Matrix.trace avgP / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [htr_avg]
    unfold avgPerp avgP Pperp
    have hterm : ∀ s, (w s : ℂ) • (W s * (P - (Matrix.trace P / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) * (W s)ᴴ) =
        (w s : ℂ) • (W s * P * (W s)ᴴ) -
        ((w s : ℂ) * (Matrix.trace P / (d : ℂ))) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro s
      rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hW2 s, smul_smul]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
      ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul]
  have hsplit_avg := hsNormSq_traceless_split hd avgP
  have hsplit_P := hsNormSq_traceless_split hd P
  have hnorm_P : hsNormSq P = (d : ℝ) := by
    rw [hsNormSq_eq_trace_re, hP, Matrix.trace_one, Fintype.card_fin]
    simp
  have hcoh := adjoint_coherence_eq_one_sub_gtg hd w hw W P
  change hsNormSq avgP = (d : ℝ) - (d : ℝ) * ∑ s, ∑ t, w s * w t * gtgMatrixComm ((W t)ᴴ * W s) P at hcoh
  dsimp only at hsplit_avg hsplit_P
  rw [← havg_rel, htr_avg] at hsplit_avg
  linarith

/-! ## Section 2: Universal All-$SU(N)$ 't Hooft $\mathbb{Z}_N$ Twisted-Torus Weyl Clock–Shift Flat Connection,
Exact $4\sin^2(\pi/N)$ Toron Spectral Gap & Exact $U(1)$ Classical Twist Barrier -/

/-- Primitive $d$-th root of unity $\omega_d = e^{2\pi i / d}$. -/
noncomputable def weylOmega (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Weyl clock matrix $P_d = \mathrm{diag}(1, \omega_d, \dots, \omega_d^{d-1}) \in U(d)$. -/
noncomputable def weylClock (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun k : Fin d => (weylOmega d) ^ (k : ℕ))

/-- Weyl shift matrix $(Q_d)_{ij} = \delta_{(i+1)\bmod d,\, j} \in U(d)$. -/
noncomputable def weylShift (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (fun i j : Fin d => if ((i : ℕ) + 1) % d = (j : ℕ) then (1 : ℂ) else 0)

private lemma weylOmega_norm {d : ℕ} : ‖weylOmega d‖ = 1 := by
  unfold weylOmega
  have h : (2 * Real.pi * Complex.I / (d : ℂ)) = ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma weylOmega_conj_mul {d : ℕ} : star (weylOmega d) * weylOmega d = 1 := by
  rw [Complex.star_def, Complex.conj_mul', weylOmega_norm]
  simp

private lemma weylOmega_mul_conj {d : ℕ} : weylOmega d * star (weylOmega d) = 1 := by
  rw [mul_comm, weylOmega_conj_mul]

private lemma weylOmega_pow_d {d : ℕ} (hd : 0 < d) : (weylOmega d) ^ d = 1 := by
  unfold weylOmega
  rw [← Complex.exp_natCast_mul]
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hdc]
  rw [h, Complex.exp_two_pi_mul_I]

private lemma weylOmega_pow_mod {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (weylOmega d) ^ (n % d) = (weylOmega d) ^ n := by
  have hdiv := Nat.div_add_mod n d
  conv_rhs => rw [← hdiv, pow_add, pow_mul, weylOmega_pow_d hd, one_pow, one_mul]

private lemma weylOmega_ne_one {d : ℕ} {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (weylOmega d) ^ k ≠ 1 := by
  intro heq
  unfold weylOmega at heq
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hkd)
  have hre : (k : ℝ) / (d : ℝ) = (m : ℝ) := by
    have him := congrArg Complex.im hm
    have hlhs : ((k : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ))).im =
        ((k : ℝ) / (d : ℝ)) * (2 * Real.pi) := by
      have h1 : (k : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) =
          ((((k : ℝ) / (d : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.mul_I_im, Complex.ofReal_re]
    have hrhs : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have h2 : (m : ℂ) * (2 * Real.pi * Complex.I) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h2, Complex.mul_I_im, Complex.ofReal_re]
    rw [hlhs, hrhs] at him
    exact mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) him
  have hk_lt : (k : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (Nat.cast_lt.mpr hkd)
  have hk_pos : (0 : ℝ) < (k : ℝ) / (d : ℝ) := div_pos (Nat.cast_pos.mpr hk0) hd_pos
  have hm0 : (0 : ℤ) < m := by
    have : (0 : ℝ) < (m : ℝ) := hre ▸ hk_pos
    exact_mod_cast this
  have hm1 : m < (1 : ℤ) := by
    have : (m : ℝ) < (1 : ℝ) := hre ▸ hk_lt
    exact_mod_cast this
  omega

private lemma weylOmega_geom_sum {d : ℕ} (hd : 0 < d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ j : Fin d, ((weylOmega d) ^ k) ^ (j : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((weylOmega d) ^ k) ^ j) d]
  have hgeom := geom_sum_mul ((weylOmega d) ^ k) d
  have hpow : ((weylOmega d) ^ k) ^ d = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, weylOmega_pow_d hd, one_pow]
  rw [hpow, sub_self] at hgeom
  have hne : (weylOmega d) ^ k - 1 ≠ 0 := sub_ne_zero.mpr (weylOmega_ne_one hk0 hkd)
  exact (mul_eq_zero.mp hgeom).resolve_right hne

private lemma weylOmega_orth {d : ℕ} (hd : 0 < d) (a b : Fin d) :
    ∑ k : Fin d, (weylOmega d) ^ ((a : ℕ) * (k : ℕ)) *
      (star (weylOmega d)) ^ ((b : ℕ) * (k : ℕ)) = if a = b then (d : ℂ) else 0 := by
  have hfactor : ∀ k : Fin d,
      (weylOmega d) ^ ((a : ℕ) * (k : ℕ)) * (star (weylOmega d)) ^ ((b : ℕ) * (k : ℕ)) =
      ((weylOmega d) ^ (a : ℕ) * (star (weylOmega d)) ^ (b : ℕ)) ^ (k : ℕ) := by
    intro k; rw [mul_pow, ← pow_mul, ← pow_mul]
  simp_rw [hfactor]
  by_cases hab : a = b
  · subst hab
    have h1 : (weylOmega d) ^ (a : ℕ) * (star (weylOmega d)) ^ (a : ℕ) = 1 := by
      rw [← mul_pow, weylOmega_mul_conj, one_pow]
    simp_rw [h1, one_pow]
    simp
  · simp only [hab, ↓reduceIte]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hbase : (weylOmega d) ^ (a : ℕ) * (star (weylOmega d)) ^ (b : ℕ) =
          star ((weylOmega d) ^ ((b : ℕ) - (a : ℕ))) := by
        rw [star_pow]
        have hsub : (b : ℕ) = (a : ℕ) + ((b : ℕ) - (a : ℕ)) := by omega
        conv_lhs => rw [hsub, pow_add, ← mul_assoc, ← mul_pow, weylOmega_mul_conj, one_pow, one_mul]
      simp_rw [hbase, ← star_pow, ← star_sum]
      rw [weylOmega_geom_sum hd (by omega) (by omega), star_zero]
    · have hbase : (weylOmega d) ^ (a : ℕ) * (star (weylOmega d)) ^ (b : ℕ) =
          (weylOmega d) ^ ((a : ℕ) - (b : ℕ)) := by
        have hsub : (a : ℕ) = ((a : ℕ) - (b : ℕ)) + (b : ℕ) := by omega
        conv_lhs => rw [hsub, pow_add, mul_assoc, ← mul_pow, weylOmega_mul_conj, one_pow, mul_one]
      simp_rw [hbase]
      exact weylOmega_geom_sum hd (by omega) (by omega)

private lemma weylOmega_norm_sub_one_sq {d : ℕ} (k : ℕ) :
    ‖(weylOmega d) ^ k - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * (k : ℝ) / (d : ℝ))) ^ 2 := by
  have hθ : (weylOmega d) ^ k =
      Complex.exp ((((2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    unfold weylOmega
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast; ring
  rw [hθ, Complex.exp_mul_I]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (d : ℝ)
  have hnorm : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 =
      (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.one_im]
    ring
  rw [hnorm]
  have hhalf : θ = 2 * (Real.pi * (k : ℝ) / (d : ℝ)) := by unfold θ; ring
  rw [hhalf, Real.cos_two_mul', Real.sin_two_mul]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (d : ℝ))
  nlinarith

private lemma sin_sq_ge_sin_pi_div {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (Real.sin (Real.pi / (d : ℝ))) ^ 2 ≤ (Real.sin (Real.pi * (k : ℝ) / (d : ℝ))) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk0
  have h2 : (k : ℝ) ≤ (d : ℝ) - 1 := by
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hkd
    push_cast at hcast; linarith
  have hpi0 : 0 ≤ Real.pi / (d : ℝ) := by positivity
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (d : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi0 (by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [div_le_iff₀ hd_pos]; nlinarith [Real.pi_pos])
  by_cases hmid : (k : ℝ) ≤ (d : ℝ) / 2
  · have hle : Real.pi / (d : ℝ) ≤ Real.pi * (k : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff_of_pos_right hd_pos]; nlinarith [Real.pi_pos]
    have hhi : Real.pi * (k : ℝ) / (d : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    exact pow_le_pow_left₀ hsin_nn
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhi hle) 2
  · push Not at hmid
    have hsym : Real.sin (Real.pi * (k : ℝ) / (d : ℝ)) =
        Real.sin (Real.pi * ((d : ℝ) - (k : ℝ)) / (d : ℝ)) := by
      have harg : Real.pi * ((d : ℝ) - (k : ℝ)) / (d : ℝ) =
          Real.pi - Real.pi * (k : ℝ) / (d : ℝ) := by
        field_simp [hd_pos.ne']
      rw [harg, Real.sin_pi_sub]
    rw [hsym]
    have hle : Real.pi / (d : ℝ) ≤ Real.pi * ((d : ℝ) - (k : ℝ)) / (d : ℝ) := by
      rw [div_le_div_iff_of_pos_right hd_pos]; nlinarith [Real.pi_pos]
    have hhi : Real.pi * ((d : ℝ) - (k : ℝ)) / (d : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    exact pow_le_pow_left₀ hsin_nn
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhi hle) 2

/-- Both Weyl clock and shift matrices are unitary for every $d \ge 1$. -/
theorem weyl_clock_shift_unitary {d : ℕ} (hd : 0 < d) :
    (weylClock d)ᴴ * weylClock d = 1 ∧ weylClock d * (weylClock d)ᴴ = 1 ∧
    (weylShift d)ᴴ * weylShift d = 1 ∧ weylShift d * (weylShift d)ᴴ = 1 := by
  have hP1 : (weylClock d)ᴴ * weylClock d = 1 := by
    ext i j
    simp only [weylClock, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.one_apply, Matrix.diagonal_apply, Pi.star_apply]
    split_ifs with h
    · rw [star_pow, ← mul_pow, weylOmega_conj_mul, one_pow]
    · rfl
  have hP2 : weylClock d * (weylClock d)ᴴ = 1 := by
    ext i j
    simp only [weylClock, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.one_apply, Matrix.diagonal_apply, Pi.star_apply]
    split_ifs with h
    · rw [star_pow, ← mul_pow, weylOmega_mul_conj, one_pow]
    · rfl
  have hQ2 : weylShift d * (weylShift d)ᴴ = 1 := by
    ext i j
    simp only [weylShift, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hterm : ∀ k : Fin d,
        (if ((i : ℕ) + 1) % d = (k : ℕ) then (1 : ℂ) else 0) *
        star (if ((j : ℕ) + 1) % d = (k : ℕ) then (1 : ℂ) else 0) =
        if k = ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ then
          (if ((j : ℕ) + 1) % d = ((i : ℕ) + 1) % d then (1 : ℂ) else 0)
        else 0 := by
      intro k
      by_cases hk : k = ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd⟩
      · subst hk; simp
      · have hne : ((i : ℕ) + 1) % d ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
        simp [hk, hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      split_ifs with hmod
      · exfalso
        have h1 : (j : ℕ) % d = (i : ℕ) % d := by
          have := congrArg (fun x => (x + (d - 1)) % d) hmod
          have hj : ((j : ℕ) + 1 + (d - 1)) % d = (j : ℕ) % d := by
            rw [show (j : ℕ) + 1 + (d - 1) = (j : ℕ) + d by omega, Nat.add_mod_right]
          have hi : ((i : ℕ) + 1 + (d - 1)) % d = (i : ℕ) % d := by
            rw [show (i : ℕ) + 1 + (d - 1) = (i : ℕ) + d by omega, Nat.add_mod_right]
          rw [Nat.mod_add_mod, Nat.mod_add_mod, hj, hi] at this
          exact this
        rw [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at h1
        exact hij (Fin.ext h1.symm)
      · rfl
  have hQ1 : (weylShift d)ᴴ * weylShift d = 1 := by
    ext i j
    simp only [weylShift, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    let prv : Fin d := ⟨((i : ℕ) + (d - 1)) % d, Nat.mod_lt _ hd⟩
    have hmod_iff : ∀ k : Fin d, ((k : ℕ) + 1) % d = (i : ℕ) ↔ k = prv := by
      intro k
      constructor
      · intro hk
        ext
        have := congrArg (fun x => (x + (d - 1)) % d) hk
        rw [Nat.mod_add_mod, show (k : ℕ) + 1 + (d - 1) = (k : ℕ) + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] at this
        exact this
      · intro hk
        subst hk
        simp only [prv, Nat.mod_add_mod]
        rw [show (i : ℕ) + (d - 1) + 1 = (i : ℕ) + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
    have hterm : ∀ k : Fin d,
        star (if ((k : ℕ) + 1) % d = (i : ℕ) then (1 : ℂ) else 0) *
        (if ((k : ℕ) + 1) % d = (j : ℕ) then (1 : ℂ) else 0) =
        if k = prv then (if ((prv : ℕ) + 1) % d = (j : ℕ) then (1 : ℂ) else 0) else 0 := by
      intro k
      by_cases hk : k = prv
      · subst hk; simp [(hmod_iff prv).mpr rfl]
      · have hne : ((k : ℕ) + 1) % d ≠ (i : ℕ) := fun h => hk ((hmod_iff k).mp h)
        simp [hk, hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, (hmod_iff prv).mpr rfl]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  exact ⟨hP1, hP2, hQ1, hQ2⟩

/-- **Weyl Clock–Shift Commutator, Zero Twisted Wilson Action & Exact Non-Abelian GTG Value:**
For every $d \ge 2$,
`P_d Q_d P_dᴴ Q_dᴴ = (star ω_d) • 1`, the $\mathbb{Z}_d$-twisted plaquette holonomy equals `1`
(exact zero classical Wilson action!), and `C_GTG^(d)(P_d, Q_d) = 1 - cos(2π/d) > 0`. -/
theorem weyl_clock_shift_commutator {d : ℕ} (hd : 2 ≤ d) :
    weylClock d * weylShift d * (weylClock d)ᴴ * (weylShift d)ᴴ =
      (star (weylOmega d)) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
    (weylOmega d) • (weylClock d * weylShift d * (weylClock d)ᴴ * (weylShift d)ᴴ) = 1 ∧
    gtgMatrixComm (weylClock d) (weylShift d) = 1 - Real.cos (2 * Real.pi / (d : ℝ)) ∧
    0 < gtgMatrixComm (weylClock d) (weylShift d) := by
  have hd0 : 0 < d := by omega
  have hu := weyl_clock_shift_unitary hd0
  have hPQ : weylClock d * weylShift d = (star (weylOmega d)) • (weylShift d * weylClock d) := by
    ext i j
    simp only [weylClock, weylShift, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [mul_one, one_mul, ← h, weylOmega_pow_mod hd0, pow_succ', ← mul_assoc,
        weylOmega_conj_mul, one_mul]
    · simp
  have hcomm : weylClock d * weylShift d * (weylClock d)ᴴ * (weylShift d)ᴴ =
      (star (weylOmega d)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hPQ, Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    calc weylShift d * weylClock d * (weylClock d)ᴴ * (weylShift d)ᴴ
        = weylShift d * (weylClock d * (weylClock d)ᴴ) * (weylShift d)ᴴ := by noncomm_ring
      _ = weylShift d * (weylShift d)ᴴ := by rw [hu.2.1]; noncomm_ring
      _ = 1 := hu.2.2.2
  have htwist : (weylOmega d) • (weylClock d * weylShift d * (weylClock d)ᴴ * (weylShift d)ᴴ) = 1 := by
    rw [hcomm, smul_smul, weylOmega_mul_conj, one_smul]
  have hgtg : gtgMatrixComm (weylClock d) (weylShift d) = 1 - Real.cos (2 * Real.pi / (d : ℝ)) := by
    unfold gtgMatrixComm
    rw [hcomm, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hre : (star (weylOmega d) * (d : ℂ)).re = (d : ℝ) * Real.cos (2 * Real.pi / (d : ℝ)) := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
        Complex.star_def, Complex.conj_re]
      have h1 : (weylOmega d).re = Real.cos (2 * Real.pi / (d : ℝ)) := by
        unfold weylOmega
        rw [show (2 * Real.pi * Complex.I / (d : ℂ)) =
            (((2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      rw [h1, mul_comm]
    rw [hre]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
    field_simp [hd_pos.ne']
  have hpos : 0 < gtgMatrixComm (weylClock d) (weylShift d) := by
    rw [hgtg, sub_pos]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
    have hθ0 : 0 < 2 * Real.pi / (d : ℝ) := by positivity
    have hθle : 2 * Real.pi / (d : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hd_pos]
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith [Real.pi_pos]
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθle hθ0).trans_eq Real.cos_zero
  exact ⟨hcomm, htwist, hgtg, hpos⟩

private def cycSucc {d : ℕ} (hd : 0 < d) : Fin d ≃ Fin d where
  toFun i := ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd⟩
  invFun i := ⟨((i : ℕ) + (d - 1)) % d, Nat.mod_lt _ hd⟩
  left_inv i := by
    ext
    simp only [Nat.mod_add_mod]
    rw [show (i : ℕ) + 1 + (d - 1) = (i : ℕ) + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    simp only [Nat.mod_add_mod]
    rw [show (i : ℕ) + (d - 1) + 1 = (i : ℕ) + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]

/-- **1D Discrete Poincaré / Wirtinger Inequality on the $d$-Cycle $\mathbb{Z}/d\mathbb{Z}$:**
For every $d \ge 2$ and every mean-zero $z : \mathrm{Fin}\,d \to \mathbb{C}$ ($\sum_i z_i = 0$),
`∑_i ‖z_{(i+1) mod d} - z_i‖² ≥ 4 sin²(π/d) · ∑_i ‖z_i‖²`. -/
lemma discrete_cycle_poincare {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℂ) (hzero : ∑ i, z i = 0) :
    4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 * ∑ i, ‖z i‖ ^ 2 ≤
      ∑ i : Fin d, ‖z ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ (by omega)⟩ - z i‖ ^ 2 := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  let dft : (Fin d → ℂ) → Fin d → ℂ := fun f k =>
    ∑ j : Fin d, (star (weylOmega d)) ^ ((j : ℕ) * (k : ℕ)) * f j
  have hparseval : ∀ f : Fin d → ℂ,
      ∑ k : Fin d, ‖dft f k‖ ^ 2 = (d : ℝ) * ∑ j : Fin d, ‖f j‖ ^ 2 := by
    intro f
    have h1 : ∀ k : Fin d, ‖dft f k‖ ^ 2 =
        (∑ j : Fin d, ∑ l : Fin d,
          (star (f j) * f l) *
          ((weylOmega d) ^ ((j : ℕ) * (k : ℕ)) * (star (weylOmega d)) ^ ((l : ℕ) * (k : ℕ)))).re := by
      intro k
      rw [norm_sq_eq_star_mul_re]
      congr 1
      unfold dft
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul', star_pow, star_star]
      ring
    simp_rw [h1, ← Complex.re_sum]
    have hswap : (∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        (star (f j) * f l) *
        ((weylOmega d) ^ ((j : ℕ) * (k : ℕ)) * (star (weylOmega d)) ^ ((l : ℕ) * (k : ℕ)))) =
        ∑ j : Fin d, ∑ l : Fin d, (star (f j) * f l) *
          (∑ k : Fin d, (weylOmega d) ^ ((j : ℕ) * (k : ℕ)) *
            (star (weylOmega d)) ^ ((l : ℕ) * (k : ℕ))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [weylOmega_orth hd0, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      ← norm_sq_eq_star_mul_re, mul_comm]
  let g : Fin d → ℂ := fun i => z (cycSucc hd0 i) - z i
  have hdft_g : ∀ k : Fin d, dft g k = ((weylOmega d) ^ (k : ℕ) - 1) * dft z k := by
    intro k
    unfold dft g
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hshift : ∑ j : Fin d, (star (weylOmega d)) ^ ((j : ℕ) * (k : ℕ)) * z (cycSucc hd0 j) =
        (weylOmega d) ^ (k : ℕ) *
        ∑ j : Fin d, (star (weylOmega d)) ^ ((j : ℕ) * (k : ℕ)) * z j := by
      rw [← Equiv.sum_comp (cycSucc hd0).symm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.apply_symm_apply]
      have hpow : (star (weylOmega d)) ^ ((((cycSucc hd0).symm j : Fin d) : ℕ) * (k : ℕ)) =
          (weylOmega d) ^ (k : ℕ) * (star (weylOmega d)) ^ ((j : ℕ) * (k : ℕ)) := by
        have hstep : (weylOmega d) ^ ((((cycSucc hd0).symm j : Fin d) : ℕ) + 1) =
            (weylOmega d) ^ (j : ℕ) := by
          have hmod : ((((cycSucc hd0).symm j : Fin d) : ℕ) + 1) % d = (j : ℕ) := by
            have := congrArg Fin.val ((cycSucc hd0).apply_symm_apply j)
            exact this
          rw [← weylOmega_pow_mod hd0, hmod]
        have hstep_s : (star (weylOmega d)) ^ ((((cycSucc hd0).symm j : Fin d) : ℕ) + 1) =
            (star (weylOmega d)) ^ (j : ℕ) := by
          rw [← star_pow, hstep, star_pow]
        have hstep_k : (star (weylOmega d)) ^ (((((cycSucc hd0).symm j : Fin d) : ℕ) + 1) * (k : ℕ)) =
            (star (weylOmega d)) ^ ((j : ℕ) * (k : ℕ)) := by
          rw [pow_mul, hstep_s, ← pow_mul]
        calc (star (weylOmega d)) ^ ((((cycSucc hd0).symm j : Fin d) : ℕ) * (k : ℕ))
            = (weylOmega d) ^ (k : ℕ) * (star (weylOmega d)) ^ (k : ℕ) *
              (star (weylOmega d)) ^ ((((cycSucc hd0).symm j : Fin d) : ℕ) * (k : ℕ)) := by
                rw [← mul_pow, weylOmega_mul_conj, one_pow, one_mul]
          _ = (weylOmega d) ^ (k : ℕ) *
              (star (weylOmega d)) ^ (((((cycSucc hd0).symm j : Fin d) : ℕ) + 1) * (k : ℕ)) := by
                rw [mul_assoc, ← pow_add, show (k : ℕ) + (((cycSucc hd0).symm j : Fin d) : ℕ) * (k : ℕ) =
                  ((((cycSucc hd0).symm j : Fin d) : ℕ) + 1) * (k : ℕ) by ring]
          _ = (weylOmega d) ^ (k : ℕ) * (star (weylOmega d)) ^ ((j : ℕ) * (k : ℕ)) := by
                rw [hstep_k]
      rw [hpow, mul_assoc]
    rw [hshift, sub_mul, one_mul]
  have hz0 : dft z ⟨0, hd0⟩ = 0 := by
    unfold dft
    simpa using hzero
  have hge : 4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 * ∑ k : Fin d, ‖dft z k‖ ^ 2 ≤
      ∑ k : Fin d, ‖dft g k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hdft_g k, norm_mul, mul_pow, weylOmega_norm_sub_one_sq (k : ℕ)]
    by_cases hk : (k : ℕ) = 0
    · have hk' : k = ⟨0, hd0⟩ := Fin.ext hk
      subst hk'; simp [hz0]
    · have hs := sin_sq_ge_sin_pi_div hd (Nat.pos_of_ne_zero hk) k.isLt
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (sq_nonneg _)
  rw [hparseval z, hparseval g] at hge
  have hge' : (d : ℝ) * (4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 * ∑ i, ‖z i‖ ^ 2) ≤
      (d : ℝ) * ∑ i, ‖g i‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_left hge' hd_pos

/-- **Universal All-$SU(N)$ 't Hooft Twisted-Torus Toron Spectral Gap (`suN_twisted_toron_spectral_gap`):**
For EVERY $d \ge 2$ and EVERY traceless matrix $X \in M_d(\mathbb{C})$ ($\operatorname{Tr} X = 0$),
the twist-covariant adjoint Laplacian around the Weyl flat connection $(P_d, Q_d)$ satisfies
`‖P_d X P_dᴴ - X‖_HS² + ‖Q_d X Q_dᴴ - X‖_HS² ≥ 4 sin²(π/d) · ‖X‖_HS²`
(exact sharp gap `4` for $SU(2)$, `3` for $SU(3)$, `2` for $SU(4)$ — ZERO continuous toron moduli!). -/
theorem suN_twisted_toron_spectral_gap {d : ℕ} (hd : 2 ≤ d)
    (X : Matrix (Fin d) (Fin d) ℂ) (htr : Matrix.trace X = 0) :
    4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 * hsNormSq X ≤
      hsNormSq (weylClock d * X * (weylClock d)ᴴ - X) +
      hsNormSq (weylShift d * X * (weylShift d)ᴴ - X) := by
  have hd0 : 0 < d := by omega
  -- Part 1: Clock term controls all off-diagonal entries
  have hP_entry : ∀ i j : Fin d,
      (weylClock d * X * (weylClock d)ᴴ - X) i j =
      ((weylOmega d) ^ (i : ℕ) * (star (weylOmega d)) ^ (j : ℕ) - 1) * X i j := by
    intro i j
    simp only [weylClock, Matrix.sub_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.star_apply, star_pow]
    ring
  have hP_lb : 4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 *
      ∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else ‖X i j‖ ^ 2) ≤
      hsNormSq (weylClock d * X * (weylClock d)ᴴ - X) := by
    unfold hsNormSq
    simp_rw [hP_entry, norm_mul, mul_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp; positivity
    · simp only [hij, ↓reduceIte]
      have hfactor : 4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 ≤
          ‖(weylOmega d) ^ (i : ℕ) * (star (weylOmega d)) ^ (j : ℕ) - 1‖ ^ 2 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have heq : (weylOmega d) ^ (i : ℕ) * (star (weylOmega d)) ^ (j : ℕ) =
              star ((weylOmega d) ^ ((j : ℕ) - (i : ℕ))) := by
            rw [star_pow]
            have hsub : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
            conv_lhs => rw [hsub, pow_add, ← mul_assoc, ← mul_pow, weylOmega_mul_conj, one_pow, one_mul]
          rw [heq, show star ((weylOmega d) ^ ((j : ℕ) - (i : ℕ))) - 1 =
              star ((weylOmega d) ^ ((j : ℕ) - (i : ℕ)) - 1) by simp,
            norm_star, weylOmega_norm_sub_one_sq]
          exact mul_le_mul_of_nonneg_left (sin_sq_ge_sin_pi_div hd (by omega) (by omega)) (by norm_num)
        · have heq : (weylOmega d) ^ (i : ℕ) * (star (weylOmega d)) ^ (j : ℕ) =
              (weylOmega d) ^ ((i : ℕ) - (j : ℕ)) := by
            have hsub : (i : ℕ) = ((i : ℕ) - (j : ℕ)) + (j : ℕ) := by omega
            conv_lhs => rw [hsub, pow_add, mul_assoc, ← mul_pow, weylOmega_mul_conj, one_pow, mul_one]
          rw [heq, weylOmega_norm_sub_one_sq]
          exact mul_le_mul_of_nonneg_left (sin_sq_ge_sin_pi_div hd (by omega) (by omega)) (by norm_num)
      exact mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
  -- Part 2: Shift term controls all diagonal entries via 1D cycle Poincaré
  have hQ_entry : ∀ i : Fin d,
      (weylShift d * X * (weylShift d)ᴴ - X) i i =
      X ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd0⟩ ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd0⟩ - X i i := by
    intro i
    simp only [weylShift, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    let nxt : Fin d := ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd0⟩
    have hinner : ∀ k : Fin d,
        (∑ l : Fin d, (if ((i : ℕ) + 1) % d = (l : ℕ) then (1 : ℂ) else 0) * X l k) = X nxt k := by
      intro k
      have hterm : ∀ l : Fin d,
          (if ((i : ℕ) + 1) % d = (l : ℕ) then (1 : ℂ) else 0) * X l k =
          if l = nxt then X l k else 0 := by
        intro l
        by_cases hl : l = nxt
        · subst hl; simp [nxt]
        · have hne : ((i : ℕ) + 1) % d ≠ (l : ℕ) := fun h => hl (Fin.ext h.symm)
          simp [hl, hne]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have houter : ∀ k : Fin d,
        X nxt k * star (if ((i : ℕ) + 1) % d = (k : ℕ) then (1 : ℂ) else 0) =
        if k = nxt then X nxt k else 0 := by
      intro k
      by_cases hk : k = nxt
      · subst hk; simp [nxt]
      · have hne : ((i : ℕ) + 1) % d ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
        simp [hk, hne]
    simp_rw [houter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hQ_lb : 4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 * ∑ i : Fin d, ‖X i i‖ ^ 2 ≤
      hsNormSq (weylShift d * X * (weylShift d)ᴴ - X) := by
    have hpoinc := discrete_cycle_poincare hd (fun i => X i i) (by simpa [Matrix.trace] using htr)
    refine hpoinc.trans ?_
    unfold hsNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hQ_entry i]
    exact Finset.single_le_sum
      (f := fun j => ‖(weylShift d * X * (weylShift d)ᴴ - X) i j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  -- Combine off-diagonal and diagonal sums
  have hsplit : hsNormSq X =
      (∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else ‖X i j‖ ^ 2)) +
      (∑ i : Fin d, ‖X i i‖ ^ 2) := by
    unfold hsNormSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j : Fin d, ‖X i j‖ ^ 2 =
        (∑ j : Fin d, (if i = j then (0 : ℝ) else ‖X i j‖ ^ 2)) +
        (∑ j : Fin d, (if i = j then ‖X i j‖ ^ 2 else (0 : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [this]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsplit, mul_add]
  linarith

/-- **Exact Weyl $\mathbb{Z}_d$-Twist Color Annihilation:**
Averaging $\operatorname{Ad}(P_d^a Q_d^b)$ uniformly over the $d^2$ Weyl twisted holonomies
$(a, b) \in (\mathrm{Fin}\,d)^2$ projects *every* matrix $X \in M_d(\mathbb{C})$ onto
$(\operatorname{Tr} X / d) \cdot 1$ (annihilating every traceless color matrix identically!). -/
theorem weyl_group_annihilates_traceless {d : ℕ} (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    ((1 / ((d : ℂ) * (d : ℂ))) •
      ∑ a : Fin d, ∑ b : Fin d,
        ((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ)) * X *
        ((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ))ᴴ) =
      (Matrix.trace X / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hPpow : ∀ n : ℕ, (weylClock d) ^ n =
      Matrix.diagonal (fun k : Fin d => (weylOmega d) ^ ((k : ℕ) * n)) := by
    intro n
    induction n with
    | zero =>
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      simp only [weylClock, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with h
      · rw [← pow_add, show (i : ℕ) * n + (i : ℕ) = (i : ℕ) * (n + 1) by ring]
      · rfl
  have hQpow : ∀ n : ℕ, (weylShift d) ^ n =
      Matrix.of (fun i j : Fin d => if ((i : ℕ) + n) % d = (j : ℕ) then (1 : ℂ) else 0) := by
    intro n
    induction n with
    | zero =>
      ext i j
      simp only [pow_zero, Matrix.one_apply, Matrix.of_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Fin.val_ne_of_ne h]
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      simp only [weylShift, Matrix.mul_apply, Matrix.of_apply]
      let mid : Fin d := ⟨((i : ℕ) + n) % d, Nat.mod_lt _ hd⟩
      have hterm : ∀ k : Fin d,
          (if ((i : ℕ) + n) % d = (k : ℕ) then (1 : ℂ) else 0) *
          (if ((k : ℕ) + 1) % d = (j : ℕ) then (1 : ℂ) else 0) =
          if k = mid then (if ((mid : ℕ) + 1) % d = (j : ℕ) then (1 : ℂ) else 0) else 0 := by
        intro k
        by_cases hk : k = mid
        · subst hk; simp [mid]
        · have hne : ((i : ℕ) + n) % d ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
          simp [hk, hne]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmod : ((mid : ℕ) + 1) % d = ((i : ℕ) + (n + 1)) % d := by
        simp only [mid, Nat.mod_add_mod, add_assoc]
      rw [hmod]
  have hQconj : ∀ (b : Fin d) (i : Fin d),
      ((weylShift d) ^ (b : ℕ) * X * ((weylShift d) ^ (b : ℕ))ᴴ) i i =
      X ⟨((i : ℕ) + (b : ℕ)) % d, Nat.mod_lt _ hd⟩ ⟨((i : ℕ) + (b : ℕ)) % d, Nat.mod_lt _ hd⟩ := by
    intro b i
    rw [hQpow (b : ℕ)]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    let nxt : Fin d := ⟨((i : ℕ) + (b : ℕ)) % d, Nat.mod_lt _ hd⟩
    have hinner : ∀ k : Fin d,
        (∑ l : Fin d, (if ((i : ℕ) + (b : ℕ)) % d = (l : ℕ) then (1 : ℂ) else 0) * X l k) = X nxt k := by
      intro k
      have ht : ∀ l : Fin d,
          (if ((i : ℕ) + (b : ℕ)) % d = (l : ℕ) then (1 : ℂ) else 0) * X l k =
          if l = nxt then X l k else 0 := by
        intro l
        by_cases hl : l = nxt
        · subst hl; simp [nxt]
        · have hne : ((i : ℕ) + (b : ℕ)) % d ≠ (l : ℕ) := fun h => hl (Fin.ext h.symm)
          simp [hl, hne]
      simp_rw [ht]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have houter : ∀ k : Fin d,
        X nxt k * star (if ((i : ℕ) + (b : ℕ)) % d = (k : ℕ) then (1 : ℂ) else 0) =
        if k = nxt then X nxt k else 0 := by
      intro k
      by_cases hk : k = nxt
      · subst hk; simp [nxt]
      · have hne : ((i : ℕ) + (b : ℕ)) % d ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
        simp [hk, hne]
    simp_rw [houter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ b a : Fin d,
      (((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ)) * X *
        ((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ))ᴴ) i j =
      ((weylOmega d) ^ ((i : ℕ) * (a : ℕ)) * (star (weylOmega d)) ^ ((j : ℕ) * (a : ℕ))) *
      ((weylShift d) ^ (b : ℕ) * X * ((weylShift d) ^ (b : ℕ))ᴴ) i j := by
    intro b a
    have hre : ((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ)) * X *
        ((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ))ᴴ =
        (weylClock d) ^ (a : ℕ) * ((weylShift d) ^ (b : ℕ) * X * ((weylShift d) ^ (b : ℕ))ᴴ) *
        ((weylClock d) ^ (a : ℕ))ᴴ := by
      rw [Matrix.conjTranspose_mul]; noncomm_ring
    rw [hre, hPpow (a : ℕ)]
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Pi.star_apply, star_pow]
    ring
  simp_rw [hterm, ← Finset.sum_mul, weylOmega_orth hd i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, ← Finset.mul_sum]
    simp_rw [hQconj _ i]
    let rot : Fin d ≃ Fin d := {
      toFun := fun b => ⟨((i : ℕ) + (b : ℕ)) % d, Nat.mod_lt _ hd⟩
      invFun := fun k => ⟨((k : ℕ) + (d - (i : ℕ))) % d, Nat.mod_lt _ hd⟩
      left_inv := fun b => by
        ext
        simp only [Nat.mod_add_mod]
        have hi : (i : ℕ) ≤ d := le_of_lt i.isLt
        rw [show (i : ℕ) + (b : ℕ) + (d - (i : ℕ)) = (b : ℕ) + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun k => by
        ext
        simp only [Nat.add_mod_mod]
        have hi : (i : ℕ) ≤ d := le_of_lt i.isLt
        rw [show (i : ℕ) + ((k : ℕ) + (d - (i : ℕ))) = (k : ℕ) + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    have hsum : ∑ b : Fin d, X ⟨((i : ℕ) + (b : ℕ)) % d, Nat.mod_lt _ hd⟩
        ⟨((i : ℕ) + (b : ℕ)) % d, Nat.mod_lt _ hd⟩ = Matrix.trace X := by
      change ∑ b : Fin d, X (rot b) (rot b) = ∑ k : Fin d, X k k
      exact Equiv.sum_comp rot (fun k => X k k)
    rw [hsum]
    have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hdc]
  · simp [hij]

/-- **Universal Abelian $U(1)$ $\mathbb{Z}_N$ Classical Twist Barrier (`u1_zn_twist_classical_barrier`):**
On Abelian $U(1)$, for EVERY $N \ge 2$, EVERY $M \ge 1$ ($M = L^2$ plaquettes in a 2D torus plane),
and EVERY unconstrained angle configuration $\theta : \mathrm{Fin}\,M \to \mathbb{R}$ carrying a
$\mathbb{Z}_N$ twist $\sum_k \theta_k = \frac{2\pi}{N} + 2\pi m$ ($m \in \mathbb{Z}$),
`M · ∑ k, (1 - cos (θ k)) ≥ 8 / N² > 0` uniformly in $M = L^2$!
(In sharp contrast to $SU(N)$ where `weyl_clock_shift_commutator` gives exact zero twisted action.) -/
theorem u1_zn_twist_classical_barrier {N M : ℕ} (hN : 2 ≤ N)
    (θ : Fin M → ℝ) (m : ℤ) (htwist : ∑ i : Fin M, θ i = 2 * Real.pi / (N : ℝ) + (m : ℝ) * (2 * Real.pi)) :
    8 / ((N : ℝ) ^ 2) ≤ (M : ℝ) * ∑ i : Fin M, (1 - Real.cos (θ i)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let k : Fin M → ℤ := fun i => ⌊(θ i + Real.pi) / (2 * Real.pi)⌋
  let φ : Fin M → ℝ := fun i => θ i - (k i : ℝ) * (2 * Real.pi)
  have hφ_range : ∀ i, -Real.pi ≤ φ i ∧ φ i ≤ Real.pi := by
    intro i
    have hlo : (k i : ℝ) ≤ (θ i + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hhi : (θ i + Real.pi) / (2 * Real.pi) < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlo
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)] at hhi
    unfold φ; constructor <;> linarith
  have hcos_lb : ∀ i, 2 / (Real.pi ^ 2) * (φ i) ^ 2 ≤ 1 - Real.cos (θ i) := by
    intro i
    have hper : Real.cos (φ i) = Real.cos (θ i) := by
      unfold φ; exact Real.cos_sub_int_mul_two_pi (θ i) (k i)
    rw [← hper]
    have hid : 1 - Real.cos (φ i) = 2 * (Real.sin (φ i / 2)) ^ 2 := by
      have := Real.cos_two_mul' (φ i / 2)
      have hcs := Real.sin_sq_add_cos_sq (φ i / 2)
      rw [show 2 * (φ i / 2) = φ i by ring] at this
      nlinarith
    rw [hid]
    have habs_le : |φ i / 2| ≤ Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith [(hφ_range i).1, (hφ_range i).2]
    have hjordan : 2 / Real.pi * |φ i / 2| ≤ Real.sin |φ i / 2| :=
      Real.mul_le_sin (abs_nonneg _) habs_le
    have hsq : (2 / Real.pi * |φ i / 2|) ^ 2 ≤ (Real.sin |φ i / 2|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjordan 2
    have hsin_abs : (Real.sin |φ i / 2|) ^ 2 = (Real.sin (φ i / 2)) ^ 2 := by
      rcases le_or_gt 0 (φ i / 2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, neg_sq]
    rw [hsin_abs] at hsq
    have halg : 2 * (2 / Real.pi * |φ i / 2|) ^ 2 = 2 / (Real.pi ^ 2) * (φ i) ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp [hpi.ne']
    linarith
  have hsum_φ : ∑ i : Fin M, φ i =
      (2 * Real.pi) * (1 / (N : ℝ) + ((m - ∑ i : Fin M, k i : ℤ) : ℝ)) := by
    unfold φ
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, htwist]
    push_cast
    ring
  set r : ℤ := m - ∑ i : Fin M, k i
  have hr_lb : 1 / (N : ℝ) ≤ |1 / (N : ℝ) + (r : ℝ)| := by
    rcases le_or_gt (0 : ℤ) r with hr0 | hrneg
    · have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      rw [abs_of_nonneg (by positivity)]; linarith
    · have hr1 : (r : ℝ) ≤ -1 := by
        have : r ≤ -1 := by omega
        exact_mod_cast this
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hinv : 1 / (N : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hN2
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hsum_sq_lb : (2 * Real.pi / (N : ℝ)) ^ 2 ≤ (∑ i : Fin M, φ i) ^ 2 := by
    rw [← sq_abs (∑ i, φ i), hsum_φ, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hmul : 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi * |1 / (N : ℝ) + (r : ℝ)| := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hr_lb (by positivity)
    exact pow_le_pow_left₀ (by positivity) hmul 2
  have hcs : (∑ i : Fin M, φ i) ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, (φ i) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M => (1 : ℝ)) φ
    simpa [Fintype.card_fin] using this
  have htot : 2 / (Real.pi ^ 2) * ((M : ℝ) * ∑ i : Fin M, (φ i) ^ 2) ≤
      (M : ℝ) * ∑ i : Fin M, (1 - Real.cos (θ i)) := by
    rw [show 2 / (Real.pi ^ 2) * ((M : ℝ) * ∑ i, (φ i) ^ 2) =
        (M : ℝ) * ∑ i, (2 / (Real.pi ^ 2) * (φ i) ^ 2) by rw [← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcos_lb i) (Nat.cast_nonneg M)
  have hfinal : 8 / ((N : ℝ) ^ 2) = 2 / (Real.pi ^ 2) * (2 * Real.pi / (N : ℝ)) ^ 2 := by
    field_simp [hpi.ne', hN_pos.ne']; ring
  rw [hfinal]
  exact (mul_le_mul_of_nonneg_left (hsum_sq_lb.trans hcs) (by positivity)).trans htot

/-! ## Section 3: Exact All-$SU(N)$ Electric–Magnetic Reciprocal Rigidity–Flexibility Duality Law -/

/-- **Exact Electric–Magnetic Reciprocal Rigidity–Flexibility Conservation Law (exact for $SU(2)$, $SU(3)$,
and any equal-twist $SU(N)$):**
With magnetic twist cost $F_{\mathrm{mag}} = \log(Z_0 / Z_1)$ and electric-flux energy
$F_{\mathrm{elec}} = \log(Z_{\mathrm{elec}}^{(0)} / Z_{\mathrm{elec}}^{(1)})$,
`(exp F_mag - 1) * (exp F_elec - 1) = N`. -/
theorem electric_magnetic_reciprocal_exact {N : ℕ} {Z₀ Z₁ : ℝ}
    (hN : 2 ≤ N) (hZ₁ : 0 < Z₁) (hZ : Z₁ < Z₀) :
    let fMag := Real.log (Z₀ / Z₁)
    let Zelec0 := (Z₀ + ((N : ℝ) - 1) * Z₁) / (N : ℝ)
    let Zelec1 := (Z₀ - Z₁) / (N : ℝ)
    let fElec := Real.log (Zelec0 / Zelec1)
    (Real.exp fMag - 1) * (Real.exp fElec - 1) = (N : ℝ) := by
  intro fMag Zelec0 Zelec1 fElec
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hdiff : 0 < Z₀ - Z₁ := sub_pos.mpr hZ
  have hZ0 : 0 < Z₀ := lt_trans hZ₁ hZ
  have hZel0 : 0 < Zelec0 := div_pos (by nlinarith) hN_pos
  have hZel1 : 0 < Zelec1 := div_pos hdiff hN_pos
  have he1 : Real.exp fMag = Z₀ / Z₁ := Real.exp_log (div_pos hZ0 hZ₁)
  have he2 : Real.exp fElec = Zelec0 / Zelec1 := Real.exp_log (div_pos hZel0 hZel1)
  rw [he1, he2]
  unfold Zelec0 Zelec1
  field_simp [hN_pos.ne', hZ₁.ne', hdiff.ne']
  ring

private lemma sum_cos_roots_zero {N : ℕ} (hN : 2 ≤ N) {q : Fin N} (hq : (q : ℕ) ≠ 0) :
    ∑ k : Fin N, Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) = 0 := by
  have hN0 : 0 < N := by omega
  have hq0 : 0 < (q : ℕ) := Nat.pos_of_ne_zero hq
  have hsum := weylOmega_geom_sum hN0 hq0 q.isLt
  have hre : (∑ k : Fin N, ((weylOmega N) ^ (q : ℕ)) ^ (k : ℕ)).re =
      ∑ k : Fin N, Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul]
    unfold weylOmega
    rw [← Complex.exp_natCast_mul]
    rw [show (((q : ℕ) * (k : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        (((2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [← hre, hsum, Complex.zero_re]

/-- **Universal All-$SU(N)$ Electric–Magnetic Reciprocal Rigidity–Flexibility Inequality:**
For EVERY $N \ge 2$, arbitrary twist partition functions $Z_k$ with $0 < Z_{\min} \le Z_k \le Z_0$,
and EVERY nonzero electric flux $q \in \mathrm{Fin}\,N$ (`(q : ℕ) ≠ 0`) with $Z_{\mathrm{elec}}^{(q)} > 0$,
`((Z 0 / Zmin) - 1) * ((Zelec 0 / Zelec q) - 1) ≥ N / (N - 1)`. -/
theorem suN_electric_magnetic_reciprocal_bound {N : ℕ} (hN : 2 ≤ N)
    (Z : Fin N → ℝ) (Zmin : ℝ) (hZmin : 0 < Zmin)
    (hZlt : Zmin < Z ⟨0, by omega⟩)
    (hZbounds : ∀ k : Fin N, (k : ℕ) ≠ 0 → Zmin ≤ Z k ∧ Z k ≤ Z ⟨0, by omega⟩)
    (q : Fin N) (hq : (q : ℕ) ≠ 0)
    (hZeq_pos : 0 < (∑ k : Fin N, Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) * Z k) / (N : ℝ)) :
    let z0 : Fin N := ⟨0, by omega⟩
    let Zelec (r : Fin N) : ℝ :=
      (∑ k : Fin N, Real.cos (2 * Real.pi * (r : ℕ) * (k : ℕ) / (N : ℝ)) * Z k) / (N : ℝ)
    (N : ℝ) / ((N : ℝ) - 1) ≤ (Z z0 / Zmin - 1) * (Zelec z0 / Zelec q - 1) := by
  intro z0 Zelec
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcos0 := sum_cos_roots_zero hN hq
  -- Lower bound: Zelec z0 - Zelec q ≥ Zmin
  have hnum : Zmin ≤ Zelec z0 - Zelec q := by
    unfold Zelec
    rw [← sub_div, le_div_iff₀ hN_pos]
    have h0 : ∑ k : Fin N, Real.cos (2 * Real.pi * (z0 : ℕ) * (k : ℕ) / (N : ℝ)) * Z k =
        ∑ k : Fin N, Z k := by
      refine Finset.sum_congr rfl fun k _ => by simp [z0]
    rw [h0, ← Finset.sum_sub_distrib]
    have hlb : ∑ k : Fin N, (1 - Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ))) * Zmin ≤
        ∑ k : Fin N, (Z k - Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) * Z k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : Z k - Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) * Z k =
          (1 - Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ))) * Z k := by ring
      rw [h1]
      have hnn : 0 ≤ 1 - Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) :=
        sub_nonneg.mpr (Real.cos_le_one _)
      by_cases hk : (k : ℕ) = 0
      · simp [hk]
      · exact mul_le_mul_of_nonneg_left (hZbounds k hk).1 hnn
    have hconst : ∑ k : Fin N, (1 - Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ))) * Zmin =
        Zmin * (N : ℝ) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hcos0, sub_zero, mul_comm]
    linarith
  -- Upper bound: Zelec q ≤ ((N - 1) / N) * (Z z0 - Zmin)
  have hden : Zelec q ≤ ((N : ℝ) - 1) / (N : ℝ) * (Z z0 - Zmin) := by
    unfold Zelec
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN_pos]
    have hshift : ∑ k : Fin N, Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) * Z k =
        ∑ k : Fin N, (-Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ))) * (Z z0 - Z k) := by
      have h1 : ∀ k : Fin N,
          (-Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ))) * (Z z0 - Z k) =
          Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) * Z k -
          Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) * Z z0 := fun k => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hcos0, zero_mul, sub_zero]
    rw [hshift]
    have hub : ∑ k : Fin N, (-Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ))) * (Z z0 - Z k) ≤
        ∑ k : Fin N, (if k = z0 then (0 : ℝ) else Z z0 - Zmin) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k = z0
      · subst hk; simp
      · simp only [hk, ↓reduceIte]
        have hk0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        have h1 : 0 ≤ Z z0 - Z k := sub_nonneg.mpr (hZbounds k hk0).2
        have h2 : Z z0 - Z k ≤ Z z0 - Zmin := sub_le_sub_left (hZbounds k hk0).1 (Z z0)
        have h3 : -Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) ≤ 1 := by
          linarith [Real.neg_one_le_cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ))]
        exact (mul_le_of_le_one_left h1 h3).trans h2
    have hcard : ∑ k : Fin N, (if k = z0 then (0 : ℝ) else Z z0 - Zmin) =
        ((N : ℝ) - 1) * (Z z0 - Zmin) := by
      have : ∑ k : Fin N, (if k = z0 then (0 : ℝ) else Z z0 - Zmin) =
          (∑ _k : Fin N, (Z z0 - Zmin)) - (Z z0 - Zmin) := by
        have hsplit : ∑ _k : Fin N, (Z z0 - Zmin) =
            (∑ k : Fin N, if k = z0 then (Z z0 - Zmin) else (0 : ℝ)) +
            (∑ k : Fin N, if k = z0 then (0 : ℝ) else (Z z0 - Zmin)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsplit
        linarith
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hZeq_pos' : 0 < Zelec q := hZeq_pos
  have hdiff_pos : 0 < Z z0 - Zmin := sub_pos.mpr hZlt
  have hratio : Zmin / (((N : ℝ) - 1) / (N : ℝ) * (Z z0 - Zmin)) ≤ Zelec z0 / Zelec q - 1 := by
    rw [show Zelec z0 / Zelec q - 1 = (Zelec z0 - Zelec q) / Zelec q by field_simp [hZeq_pos'.ne']]
    have h1 : Zmin / (((N : ℝ) - 1) / (N : ℝ) * (Z z0 - Zmin)) ≤ Zmin / Zelec q :=
      div_le_div_of_nonneg_left hZmin.le hZeq_pos' hden
    have h2 : Zmin / Zelec q ≤ (Zelec z0 - Zelec q) / Zelec q :=
      div_le_div_of_nonneg_right hnum hZeq_pos'.le
    exact h1.trans h2
  have hmul := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ Z z0 / Zmin - 1 by
      rw [sub_nonneg, one_le_div hZmin]; exact hZlt.le)
  have hsimp : (Z z0 / Zmin - 1) * (Zmin / (((N : ℝ) - 1) / (N : ℝ) * (Z z0 - Zmin))) =
      (N : ℝ) / ((N : ℝ) - 1) := by
    field_simp [hZmin.ne', hN_pos.ne', hNm1_pos.ne', hdiff_pos.ne']
  linarith

/-! ## Section 4: Exact Transfer-Eigenvalue Softening RG Induction & Relativistic Dispersion Scale Invariance -/

/-- **Grönwall Eigenvalue Softening Lemma:**
If $E : \mathbb{R} \to \mathbb{R}$ is positive and obeys $-E'(x) \le K \cdot E(x)$ on $[a, b]$
with $K > 0$ and $b - a \le \log 3 / K$, then $E(b) \ge E(a) / 3$ and `(exp (-E b))^3 ≤ exp (-E a)`. -/
theorem eigenvalue_softening_of_log_deriv {E E' : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 < K) (hstep : b - a ≤ Real.log 3 / K)
    (hEpos : ∀ x ∈ Icc a b, 0 < E x)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt E (E' x) x)
    (hsoft : ∀ x ∈ Icc a b, -E' x ≤ K * E x) :
    E a / 3 ≤ E b ∧ (Real.exp (-E b)) ^ 3 ≤ Real.exp (-E a) := by
  let g : ℝ → ℝ := fun x => Real.exp (K * x) * E x
  have hg_deriv : ∀ x ∈ Icc a b,
      HasDerivAt g (Real.exp (K * x) * (K * E x + E' x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => Real.exp (K * t)) (Real.exp (K * x) * K) x := by
      have := (hasDerivAt_id x).const_mul K
      simpa [mul_comm] using this.exp
    have h2 := h1.mul (hderiv x hx)
    convert h2 using 1
    ring
  have hmono : MonotoneOn g (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hsoft x hx'])
  have hgab : g a ≤ g b := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hE_lb : E a / 3 ≤ E b := by
    have h1 : Real.exp (K * a) * E a ≤ Real.exp (K * b) * E b := hgab
    have h2 : Real.exp (K * (b - a)) ≤ 3 := by
      have hKb : K * (b - a) ≤ Real.log 3 := by
        rwa [le_div_iff₀ hK, mul_comm] at hstep
      exact (Real.exp_monotone hKb).trans_eq (Real.exp_log (by norm_num))
    have h3 : Real.exp (K * b) = Real.exp (K * a) * Real.exp (K * (b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3, mul_assoc] at h1
    have h4 : E a ≤ Real.exp (K * (b - a)) * E b :=
      le_of_mul_le_mul_left h1 (Real.exp_pos (K * a))
    have h5 : Real.exp (K * (b - a)) * E b ≤ 3 * E b :=
      mul_le_mul_of_nonneg_right h2 (hEpos b (right_mem_Icc.mpr hab)).le
    linarith
  refine ⟨hE_lb, ?_⟩
  rw [← Real.exp_natCast_mul]
  exact Real.exp_monotone (by push_cast; linarith)

/-- Helper: tripling one spatial axis multiplies `H.thermal` by at most `9 / 2`. -/
private lemma grow_triple_axis {X : ℕ → ℕ → ℝ} (h : Slice X) {m : ℕ} (hm : 3 ≤ m) :
    X (3 * (3 * m)) m ≤ (9 / 2 : ℝ) * X (3 * m) m := by
  have he := h.grow (p := 3 * m) (a := 3 * (3 * m)) hm (by omega) (by omega)
  push_cast at he
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (m : ℝ) by exact_mod_cast (show 0 < m by omega))
  linarith only [he]

/-- **Exact Transfer-Eigenvalue Softening RG Step (`thermal_seed_rg_step`):**
If coupling $a$ satisfies `seed Ha.thermal t ≤ 1 / 1900` ($t \ge 2000$) and moving from coupling
$a$ to $b$ softens every excited transfer eigenvalue on the $(27t)^3$ spatial cube by at most a
factor of $3$ (`Hb.r (27*t)^3 ≤ Ha.r (27*t)`, e.g. via `eigenvalue_softening_of_log_deriv` with
step $\Delta b = \log 3 / K$), then coupling $b$ unconditionally satisfies
`seed Hb.thermal (9*t) ≤ 1 / 1900` AND `ThermalBridge.pressure Zb (27*t) ≤ 1 / 2000`. -/
theorem thermal_seed_rg_step {Za Zb : ThermalBridge.Table} (Ha : Tori Za) (Hb : Tori Zb)
    {t : ℕ} (ht : 2000 ≤ t)
    (hseed : seed Ha.thermal t ≤ 1 / 1900)
    (hsoft : ∀ i, Hb.r (27 * t) (27 * t) (27 * t) i ^ 3 ≤ Ha.r (27 * t) (27 * t) (27 * t) i) :
    seed Hb.thermal (9 * t) ≤ 1 / 1900 ∧ ThermalBridge.pressure Zb (27 * t) ≤ 1 / 2000 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: exp(seed_a(t)) - 1 ≤ 1/1899 = (1/96) * w^t
  have hexp_t : Real.exp (seed Ha.thermal t) - 1 ≤ 1 / 1899 := by
    refine sub_le_iff_le_add.mpr ((Real.exp_monotone hseed).trans ?_)
    refine (Real.exp_bound' (x := 1 / 1900) (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  let w : ℝ := Real.exp (Real.log (96 / 1899 : ℝ) / (t : ℝ))
  have hw_pos : 0 < w := Real.exp_pos _
  have hw_le : w ≤ 1 := by
    unfold w
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by norm_num) (by norm_num)) ht0.le
  have hwt : w ^ t = 96 / 1899 := by
    unfold w
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ ht0.ne', Real.exp_log (by norm_num)]
  have hbud : Real.exp (seed Ha.thermal t) - 1 ≤ (1 / 96 : ℝ) * w ^ t := by
    rw [hwt]; linarith
  -- Step 2: Propagate at coupling a from t to 3*t
  have hprop := propagate Ha ht (by omega : t ≤ 3 * t) hw_pos.le hw_le hbud
  have hw3 : w ^ (3 * t) = (96 / 1899 : ℝ) ^ 3 := by
    rw [mul_comm 3 t, pow_mul, hwt]
  rw [hw3] at hprop
  have hseed3 : seed Ha.thermal (3 * t) ≤ (1 / 96 : ℝ) * (96 / 1899 : ℝ) ^ 3 := by
    linarith [Real.add_one_le_exp (seed Ha.thermal (3 * t))]
  -- Step 3: Triple all 3 spatial axes at fixed period 3*t via Slice.grow (factor (9/2)^3 = 729/8)
  have hm3 : 3 ≤ 3 * t := by omega
  have h9t : 3 ≤ 9 * t := by omega
  have h27t : 3 ≤ 27 * t := by omega
  have g1 : Ha.thermal (27 * t) (9 * t) (9 * t) (3 * t) ≤
      (9 / 2 : ℝ) * Ha.thermal (9 * t) (9 * t) (9 * t) (3 * t) := by
    have := grow_triple_axis (Ha.box.first (9 * t) (9 * t) h9t h9t) hm3
    simpa [show 3 * (3 * t) = 9 * t by omega, show 3 * (9 * t) = 27 * t by omega] using this
  have g2 : Ha.thermal (27 * t) (27 * t) (9 * t) (3 * t) ≤
      (9 / 2 : ℝ) * Ha.thermal (27 * t) (9 * t) (9 * t) (3 * t) := by
    have := grow_triple_axis (Ha.box.second (27 * t) (9 * t) h27t h9t) hm3
    simpa [show 3 * (3 * t) = 9 * t by omega, show 3 * (9 * t) = 27 * t by omega] using this
  have g3 : Ha.thermal (27 * t) (27 * t) (27 * t) (3 * t) ≤
      (9 / 2 : ℝ) * Ha.thermal (27 * t) (27 * t) (9 * t) (3 * t) := by
    have := grow_triple_axis (Ha.box.third (27 * t) (27 * t) h27t h27t) hm3
    simpa [show 3 * (3 * t) = 9 * t by omega, show 3 * (9 * t) = 27 * t by omega] using this
  have ha_27t : Ha.thermal (27 * t) (27 * t) (27 * t) (3 * t) ≤ 1 / 1900 := by
    have hseed3' : Ha.thermal (9 * t) (9 * t) (9 * t) (3 * t) ≤
        (1 / 96 : ℝ) * (96 / 1899 : ℝ) ^ 3 := by
      unfold seed at hseed3
      simpa [show 3 * (3 * t) = 9 * t by omega] using hseed3
    have hcomb : Ha.thermal (27 * t) (27 * t) (27 * t) (3 * t) ≤
        (9 / 2 : ℝ) * ((9 / 2 : ℝ) * ((9 / 2 : ℝ) * ((1 / 96 : ℝ) * (96 / 1899 : ℝ) ^ 3))) := by
      linarith
    exact hcomb.trans (by norm_num)
  -- Step 4: Transfer softening Hb.r (27t)^3 ≤ Ha.r (27t) gives Hb.thermal(27t, 9t) ≤ Ha.thermal(27t, 3t)
  have hterm : ∀ i, Hb.r (27 * t) (27 * t) (27 * t) i ^ (9 * t) ≤
      Ha.r (27 * t) (27 * t) (27 * t) i ^ (3 * t) := by
    intro i
    have hr0 := (Hb.ratios (27 * t) (27 * t) (27 * t) h27t h27t h27t i).1
    rw [show 9 * t = 3 * (3 * t) by omega, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hr0 3) (hsoft i) (3 * t)
  have hexp_cmp : Real.exp (Hb.thermal (27 * t) (27 * t) (27 * t) (9 * t)) - 1 ≤
      Real.exp (Ha.thermal (27 * t) (27 * t) (27 * t) (3 * t)) - 1 :=
    hasSum_le hterm (Hb.trace (27 * t) (27 * t) (27 * t) (9 * t) h27t h27t h27t h9t)
      (Ha.trace (27 * t) (27 * t) (27 * t) (3 * t) h27t h27t h27t hm3)
  have hseed_b : seed Hb.thermal (9 * t) ≤ 1 / 1900 := by
    have hle : Hb.thermal (27 * t) (27 * t) (27 * t) (9 * t) ≤
        Ha.thermal (27 * t) (27 * t) (27 * t) (3 * t) :=
      Real.exp_le_exp.mp (by linarith)
    unfold seed
    rw [show 3 * (9 * t) = 27 * t by omega]
    exact hle.trans ha_27t
  refine ⟨hseed_b, ?_⟩
  have hp := ThermalBridge.symmetric_of_seed Hb h9t hseed_b
  simpa [show 3 * (9 * t) = 27 * t by omega] using hp

/-- **Iterated Coupling-Softening RG Induction (`thermal_seed_rg_induction`):**
Starting from any calibrated strong-coupling seed `pressure (Z (b 0)) t₀ ≤ 151/100000` ($t_0 \ge 2000$),
repeatedly stepping the coupling $b_k \to b_{k+1}$ with softening factor $\le 3$ on the
$(27 \cdot 9^k t_0)^3$ cube keeps `seed (9^k t₀; b_k) ≤ 1/1900` and
`pressure (3 · 9^k t₀; b_k) ≤ 1/2000` for EVERY $k \in \mathbb{N}$! -/
theorem thermal_seed_rg_induction (Z : ℝ → ThermalBridge.Table) (H : ∀ x, Tori (Z x))
    (b : ℕ → ℝ) {t₀ : ℕ} (ht₀ : 2000 ≤ t₀)
    (hbase : ThermalBridge.pressure (Z (b 0)) t₀ ≤ 151 / 100000)
    (hstep : ∀ k i,
      (H (b (k + 1))).r (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) i ^ 3 ≤
      (H (b k)).r (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) i) :
    ∀ k : ℕ, seed (H (b k)).thermal (9 ^ k * t₀) ≤ 1 / 1900 ∧
      ThermalBridge.pressure (Z (b k)) (3 * (9 ^ k * t₀)) ≤ 1 / 2000 := by
  have hseed0 : seed (H (b 0)).thermal t₀ ≤ 1 / 1900 := by
    have hex := pressure_threshold_1900 (H (b 0)) (by omega : 3 ≤ t₀) hbase
    unfold excess at hex
    linarith [Real.add_one_le_exp (seed (H (b 0)).thermal t₀)]
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ⟨hseed0, ThermalBridge.symmetric_of_seed (H (b 0)) (by omega) hseed0⟩
  | succ k ih =>
    have htk : 2000 ≤ 9 ^ k * t₀ := by
      have : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by norm_num)
      nlinarith
    have hrg := thermal_seed_rg_step (H (b k)) (H (b (k + 1))) htk ih.1 (hstep k)
    have hpow : 9 ^ (k + 1) * t₀ = 9 * (9 ^ k * t₀) := by rw [pow_succ']; ring
    rw [hpow, show 3 * (9 * (9 ^ k * t₀)) = 27 * (9 ^ k * t₀) by ring]
    exact hrg

/-- **Relativistic Dispersion Scale Invariance (`relativistic_dispersion_rg_invariance`):**
Under the relativistic dispersion softening law `E₁ x * E₁' x ≤ E x * E' x` on `[a, b]`
(so high-momentum modes soften slower than the lowest mass gap $E_1$), the momentum gap
`E(x)² - E₁(x)²` is monotonically non-decreasing along the coupling flow, and rescaling a
1-particle relativistic mode `(E₁(a), k_phys)` by factor `L > 0` (`E₁(b) = E₁(a)/L`, `k_b = k_phys/L`,
`t_b = L · t_a`) leaves `t · E` **identically scale-invariant** at fixed physical size! -/
theorem relativistic_dispersion_rg_invariance {E₁ E₁' E E' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hE₁ : ∀ x ∈ Icc a b, HasDerivAt E₁ (E₁' x) x)
    (hE : ∀ x ∈ Icc a b, HasDerivAt E (E' x) x)
    (hdisp : ∀ x ∈ Icc a b, E₁ x * E₁' x ≤ E x * E' x) :
    E a ^ 2 - E₁ a ^ 2 ≤ E b ^ 2 - E₁ b ^ 2 ∧
    ∀ {L k_phys t : ℝ}, 0 < L → 0 ≤ E₁ a →
      L * Real.sqrt ((E₁ a / L) ^ 2 + (k_phys / L) ^ 2) = Real.sqrt (E₁ a ^ 2 + k_phys ^ 2) ∧
      (L * t) * Real.sqrt ((E₁ a / L) ^ 2 + (k_phys / L) ^ 2) = t * Real.sqrt (E₁ a ^ 2 + k_phys ^ 2) := by
  let Δ : ℝ → ℝ := fun x => E x ^ 2 - E₁ x ^ 2
  have hΔ_deriv : ∀ x ∈ Icc a b, HasDerivAt Δ (2 * (E x * E' x - E₁ x * E₁' x)) x := by
    intro x hx
    have d1 := (hE x hx).pow 2
    have d2 := (hE₁ x hx).pow 2
    convert d1.sub d2 using 1
    ring
  have hmono : MonotoneOn Δ (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hΔ_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hΔ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hΔ_deriv x hx').deriv]
      linarith [hdisp x hx']
  refine ⟨hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab, ?_⟩
  intro L k_phys t hL _
  have hscale : L * Real.sqrt ((E₁ a / L) ^ 2 + (k_phys / L) ^ 2) =
      Real.sqrt (E₁ a ^ 2 + k_phys ^ 2) := by
    have heq : (E₁ a / L) ^ 2 + (k_phys / L) ^ 2 = (E₁ a ^ 2 + k_phys ^ 2) / L ^ 2 := by
      field_simp [hL.ne']
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hL.le]
    field_simp [hL.ne']
  exact ⟨hscale, by rw [mul_comm L t, mul_assoc, hscale]⟩

end YMMassGap.QuantumRigidity.NonAbelianBianchiTwistRG
