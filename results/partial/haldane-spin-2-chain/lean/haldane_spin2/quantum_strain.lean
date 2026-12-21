module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantum Operator-Valued Dressed Coupling-Flow Strain & Discrete Doob Strain

Generalizes `ym/lean/ym_mass_gap/compensation/strain.lean` (bi-invariant Lie-frame Dirichlet
strain) and `ym/lean/ym_mass_gap/scale_anomaly/nonlocal_strain_revisit.lean` (Integrated Wilson
Flow) to **arbitrary quantum spin Hamiltonians** `H(λ)` on complex Hilbert spaces, together with
the **exact discrete Doob-transformed Dirichlet strain identity** for stoquastic spin chains
(such as the spin-2 Heisenberg + single-ion anisotropy bridge `H^(2)(J_z, D)`).

Main theorems:
1. `commutator_eigen_expectation_zero`: for any bounded self-adjoint `H, A` and eigenvector `ψ`,
   `⟪ψ, i [A, H] ψ⟫ = 0` identically.
2. `quantum_dressed_strain_identity`: along differentiable normalized eigenbranches `ψ₀, ψ₁` of
   `H(λ)` and ANY bounded self-adjoint flow generator `A`, defining the dressed strain operator
   `R_A = H' + i [A, H] - E₀' I`,
   `HasDerivAt Δ (⟪ψ₁, R_A ψ₁⟫.re) λ` and `⟪ψ₀, R_A ψ₀⟫.re = 0`.
3. `quantum_continuity_iff_vacuum_annihilation`:
   `(H - E₀ I)(ψ₀' + i A ψ₀) = 0 ↔ R_A ψ₀ = 0`,
   identifying `R_A ψ₀ = 0` as the exact quantum continuity equation (exact operator analogue of
   `ρ̇ + div(ρ v) = 0`).
4. `quantum_strain_gauge_freedom`: adding any self-adjoint `W` preserving the ground-state ray
   (`W ψ₀ = α • ψ₀`) preserves `R_A ψ₀ = 0` and leaves `⟪ψ₁, R_A ψ₁⟫` identically unchanged.
5. `quantum_envelope_strain_bounds`: even at eigenvalue crossings without differentiability of
   `ψ₁`, the fixed-vector Rayleigh bound gives `Δ'_R ≤ S ≤ Δ'_L`.
6. `quantum_one_sided_strain_gap_bound`: one-sided stretching `-(c(λ) Δ(λ)) ≤ Δ'(λ)`
   propagates `Δ(λ₁) exp(-(Γ(λ₂) - Γ(λ₁))) ≤ Δ(λ₂)` (no upper bound needed!).
7. `quantum_iwf_eigenbasis_telescoping`: exact energy-eigenbasis telescoping of the finite-`T`
   Quantum Integrated Flow `V - i [A_T, H] = F_T(V)`, preserving all diagonals (`ρ̂(0) = 1`) and
   suppressing UV transitions by `ρ̂(E_m - E_n)`.
8. `discrete_doob_dirichlet_eq` & `discrete_doob_strain_identity`: exact frustration-free
   Dirichlet form and discrete Doob strain identity for finite stoquastic spin chains.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace BigOperators ComplexConjugate
open Set Filter Topology Finset MeasureTheory

namespace HaldaneSpin2.QuantumStrain

/-! ## 1. Complex-Hilbert Quantum Dressed Coupling-Flow Strain -/

section ComplexHilbertStrain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded self-adjointness predicate `⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ`. -/
def IsHermitianOp (T : H →L[ℂ] H) : Prop :=
  ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ

/-- Hermitian commutator `i [A, B] := i • (A ∘ B - B ∘ A)`. -/
def iComm (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  Complex.I • (A.comp B - B.comp A)

/-- Dressed strain operator `R_A := H' + i [A, H] - E₀' I`. -/
def dressedStrain (H_op H' A : H →L[ℂ] H) (E₀' : ℝ) : H →L[ℂ] H :=
  H' + iComm A H_op - (E₀' : ℂ) • ContinuousLinearMap.id ℂ H

private lemma iComm_apply (A B : H →L[ℂ] H) (x : H) :
    iComm A B x = Complex.I • (A (B x) - B (A x)) := rfl

private lemma dressedStrain_apply (H_op H' A : H →L[ℂ] H) (E₀' : ℝ) (x : H) :
    dressedStrain H_op H' A E₀' x = H' x + iComm A H_op x - (E₀' : ℂ) • x := rfl

/-- `i [A, B]` is self-adjoint whenever `A` and `B` are self-adjoint. -/
theorem isHermitian_iComm {A B : H →L[ℂ] H}
    (hA : IsHermitianOp A) (hB : IsHermitianOp B) :
    IsHermitianOp (iComm A B) := by
  intro x y
  rw [iComm_apply, iComm_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, Complex.conj_I]
  rw [hA (B x) y, hB x (A y), hB (A x) y, hA x (B y)]
  ring

/-- **Exact Eigenstate Commutator Vanishing**: for any self-adjoint `H_op, A` and any
eigenvector `H_op ψ = (E : ℂ) • ψ`, `⟪ψ, i [A, H_op] ψ⟫_ℂ = 0` identically! -/
theorem commutator_eigen_expectation_zero {H_op A : H →L[ℂ] H} {ψ : H} {E : ℝ}
    (hH : IsHermitianOp H_op) (heig : H_op ψ = (E : ℂ) • ψ) :
    ⟪ψ, iComm A H_op ψ⟫_ℂ = 0 := by
  rw [iComm_apply, inner_smul_right, inner_sub_right]
  have h1 : ⟪ψ, A (H_op ψ)⟫_ℂ = (E : ℂ) * ⟪ψ, A ψ⟫_ℂ := by
    rw [heig, map_smul, inner_smul_right]
  have h2 : ⟪ψ, H_op (A ψ)⟫_ℂ = (E : ℂ) * ⟪ψ, A ψ⟫_ℂ := by
    rw [← hH ψ (A ψ), heig, inner_smul_left, Complex.conj_ofReal]
  rw [h1, h2, sub_self, mul_zero]

/-- A normalized eigenbranch of a family of bounded operators on a complex Hilbert space. -/
structure QBranch (Fam : ℝ → H →L[ℂ] H) where
  vec : ℝ → H
  level : ℝ → ℝ
  unit : ∀ t, ‖vec t‖ = 1
  eigen : ∀ t, Fam t (vec t) = (level t : ℂ) • vec t

/-- The energy level equals the complex expectation value. -/
theorem QBranch.level_eq {Fam : ℝ → H →L[ℂ] H} (S : QBranch Fam) (t : ℝ) :
    (S.level t : ℂ) = ⟪S.vec t, Fam t (S.vec t)⟫_ℂ := by
  rw [S.eigen t, inner_smul_right, inner_self_eq_norm_sq_to_K, S.unit]
  simp

/-- Complex-Hilbert Hellmann–Feynman theorem for a differentiable normalized eigenbranch. -/
theorem QBranch.hellmann_feynman {Fam : ℝ → H →L[ℂ] H} (S : QBranch Fam)
    {t : ℝ} {Fam' : H →L[ℂ] H} {v' : H}
    (hH : IsHermitianOp (Fam t))
    (hFam : HasDerivAt Fam Fam' t)
    (hv : HasDerivAt S.vec v' t) :
    HasDerivAt S.level (⟪S.vec t, Fam' (S.vec t)⟫_ℂ).re t := by
  -- Convert `Fam : ℝ → (H →L[ℂ] H)` to `ℝ → (H →L[ℝ] H)` via the continuous linear map `restrictScalarsL`
  let rMap : (H →L[ℂ] H) →L[ℝ] (H →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.restrictScalars ℝ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun T => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (fun x => T.le_opNorm x))
  have hFamR : HasDerivAt (fun u => (Fam u).restrictScalars ℝ) (Fam'.restrictScalars ℝ) t :=
    rMap.hasFDerivAt.comp_hasDerivAt t hFam
  have hFv : HasDerivAt (fun u => Fam u (S.vec u)) (Fam' (S.vec t) + Fam t v') t :=
    hFamR.clm_apply hv
  have h1 : HasDerivAt (fun u => ⟪S.vec u, Fam u (S.vec u)⟫_ℂ)
      (⟪S.vec t, Fam' (S.vec t) + Fam t v'⟫_ℂ + ⟪v', Fam t (S.vec t)⟫_ℂ) t :=
    HasDerivAt.inner ℂ hv hFv
  have h0 : HasDerivAt (fun u => ⟪S.vec u, S.vec u⟫_ℂ)
      (⟪S.vec t, v'⟫_ℂ + ⟪v', S.vec t⟫_ℂ) t :=
    HasDerivAt.inner ℂ hv hv
  have hconst : (fun u => ⟪S.vec u, S.vec u⟫_ℂ) = fun _ => (1 : ℂ) := by
    funext u
    rw [inner_self_eq_norm_sq_to_K, S.unit]
    simp
  rw [hconst] at h0
  have hz : ⟪S.vec t, v'⟫_ℂ + ⟪v', S.vec t⟫_ℂ = 0 := h0.unique (hasDerivAt_const t (1 : ℂ))
  have hre1 : HasDerivAt (fun u => (⟪S.vec u, Fam u (S.vec u)⟫_ℂ).re)
      (⟪S.vec t, Fam' (S.vec t) + Fam t v'⟫_ℂ + ⟪v', Fam t (S.vec t)⟫_ℂ).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hlevel : (fun u => (⟪S.vec u, Fam u (S.vec u)⟫_ℂ).re) = S.level := by
    funext u
    rw [← S.level_eq u, Complex.ofReal_re]
  rw [hlevel] at hre1
  refine hre1.congr_deriv ?_
  have he1 : ⟪S.vec t, Fam t v'⟫_ℂ = (S.level t : ℂ) * ⟪S.vec t, v'⟫_ℂ := by
    rw [← hH (S.vec t) v', S.eigen t, inner_smul_left, Complex.conj_ofReal]
  have he2 : ⟪v', Fam t (S.vec t)⟫_ℂ = (S.level t : ℂ) * ⟪v', S.vec t⟫_ℂ := by
    rw [S.eigen t, inner_smul_right]
  have hsum : ⟪S.vec t, Fam' (S.vec t) + Fam t v'⟫_ℂ + ⟪v', Fam t (S.vec t)⟫_ℂ =
      ⟪S.vec t, Fam' (S.vec t)⟫_ℂ := by
    rw [inner_add_right, he1, he2]
    calc ⟪S.vec t, Fam' (S.vec t)⟫_ℂ + (S.level t : ℂ) * ⟪S.vec t, v'⟫_ℂ +
          (S.level t : ℂ) * ⟪v', S.vec t⟫_ℂ
        = ⟪S.vec t, Fam' (S.vec t)⟫_ℂ + (S.level t : ℂ) * (⟪S.vec t, v'⟫_ℂ + ⟪v', S.vec t⟫_ℂ) := by
            ring
      _ = ⟪S.vec t, Fam' (S.vec t)⟫_ℂ := by rw [hz, mul_zero, add_zero]
  rw [hsum]

/-- **Main Quantum Dressed Coupling-Flow Strain Identity**:
For ANY smooth self-adjoint family `Fam(λ)` with differentiable eigenbranches `S₀, S₁`,
spectral gap `Δ(λ) = S₁.level λ - S₀.level λ`, and ANY bounded Hermitian flow generator `A`,
the dressed strain operator `R_A = Fam' + i[A, Fam(λ)] - E₀' I` satisfies:
`(⟪ψ₀, R_A ψ₀⟫_ℂ).re = 0` and `HasDerivAt Δ (⟪ψ₁, R_A ψ₁⟫_ℂ).re λ`! -/
theorem quantum_dressed_strain_identity {Fam : ℝ → H →L[ℂ] H}
    (S₀ S₁ : QBranch Fam) {lam : ℝ} {Fam' A : H →L[ℂ] H} {v₀' v₁' : H}
    (hH : IsHermitianOp (Fam lam))
    (hFam : HasDerivAt Fam Fam' lam)
    (hv₀ : HasDerivAt S₀.vec v₀' lam)
    (hv₁ : HasDerivAt S₁.vec v₁' lam) :
    let E₀' : ℝ := (⟪S₀.vec lam, Fam' (S₀.vec lam)⟫_ℂ).re
    let R_A : H →L[ℂ] H := dressedStrain (Fam lam) Fam' A E₀'
    (⟪S₀.vec lam, R_A (S₀.vec lam)⟫_ℂ).re = 0 ∧
    HasDerivAt (fun u => S₁.level u - S₀.level u)
      (⟪S₁.vec lam, R_A (S₁.vec lam)⟫_ℂ).re lam := by
  intro E₀' R_A
  have h0_comm := commutator_eigen_expectation_zero (A := A) hH (S₀.eigen lam)
  have h1_comm := commutator_eigen_expectation_zero (A := A) hH (S₁.eigen lam)
  have h0_self : ⟪S₀.vec lam, S₀.vec lam⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, S₀.unit]; simp
  have h1_self : ⟪S₁.vec lam, S₁.vec lam⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, S₁.unit]; simp
  have hR0 : (⟪S₀.vec lam, R_A (S₀.vec lam)⟫_ℂ).re = 0 := by
    dsimp only [R_A]
    rw [dressedStrain_apply, inner_sub_right, inner_add_right, inner_smul_right,
      h0_comm, h0_self, add_zero, mul_one, Complex.sub_re, Complex.ofReal_re]
    dsimp only [E₀']
    ring
  have hR1 : (⟪S₁.vec lam, R_A (S₁.vec lam)⟫_ℂ).re =
      (⟪S₁.vec lam, Fam' (S₁.vec lam)⟫_ℂ).re - (⟪S₀.vec lam, Fam' (S₀.vec lam)⟫_ℂ).re := by
    dsimp only [R_A]
    rw [dressedStrain_apply, inner_sub_right, inner_add_right, inner_smul_right,
      h1_comm, h1_self, add_zero, mul_one, Complex.sub_re, Complex.ofReal_re]
  refine ⟨hR0, ?_⟩
  have hd0 := S₀.hellmann_feynman hH hFam hv₀
  have hd1 := S₁.hellmann_feynman hH hFam hv₁
  rw [hR1]
  exact hd1.sub hd0

/-- **Exact Quantum Continuity-Annihilation Equivalence**:
Differentiating the ground-state Schrödinger equation `Fam(λ) ψ₀(λ) = E₀(λ) ψ₀(λ)` gives
`Fam' ψ₀ + (Fam(λ) - E₀ I) ψ₀' = E₀' ψ₀`. Therefore, a Hermitian generator `A` satisfies the
exact quantum continuity equation `(Fam(λ) - E₀ I)(ψ₀' + i A ψ₀) = 0` IF AND ONLY IF its
dressed strain operator annihilates the ground state: `R_A ψ₀ = 0`! -/
theorem quantum_continuity_iff_vacuum_annihilation {H_op H' A : H →L[ℂ] H}
    {ψ₀ ψ₀' : H} {E₀ E₀' : ℝ}
    (heig : H_op ψ₀ = (E₀ : ℂ) • ψ₀)
    (hdiff : H' ψ₀ + H_op ψ₀' = (E₀' : ℂ) • ψ₀ + (E₀ : ℂ) • ψ₀') :
    let H₀ := H_op - (E₀ : ℂ) • ContinuousLinearMap.id ℂ H
    H₀ (ψ₀' + Complex.I • A ψ₀) = 0 ↔
      dressedStrain H_op H' A E₀' ψ₀ = 0 := by
  intro H₀
  have hH₀_apply : ∀ x : H, H₀ x = H_op x - (E₀ : ℂ) • x := fun _ => rfl
  have hcomm_act : iComm A H_op ψ₀ = -(H₀ (Complex.I • A ψ₀)) := by
    rw [iComm_apply, hH₀_apply, heig, map_smul, map_smul, smul_sub, smul_smul, smul_smul,
      mul_comm Complex.I (E₀ : ℂ), ← smul_smul]
    abel
  have hdiff_H₀ : H' ψ₀ - (E₀' : ℂ) • ψ₀ = -(H₀ ψ₀') := by
    rw [hH₀_apply]
    have h1 : H' ψ₀ - (E₀' : ℂ) • ψ₀ = (E₀ : ℂ) • ψ₀' - H_op ψ₀' := by
      have hsub := congrArg (fun z => z - (E₀' : ℂ) • ψ₀ - H_op ψ₀') hdiff
      calc H' ψ₀ - (E₀' : ℂ) • ψ₀
          = H' ψ₀ + H_op ψ₀' - (E₀' : ℂ) • ψ₀ - H_op ψ₀' := by abel
        _ = (E₀' : ℂ) • ψ₀ + (E₀ : ℂ) • ψ₀' - (E₀' : ℂ) • ψ₀ - H_op ψ₀' := hsub
        _ = (E₀ : ℂ) • ψ₀' - H_op ψ₀' := by abel
    rw [h1]; abel
  have hsum_eq : dressedStrain H_op H' A E₀' ψ₀ = -(H₀ (ψ₀' + Complex.I • A ψ₀)) := by
    rw [dressedStrain_apply, map_add]
    have hrew : H' ψ₀ + iComm A H_op ψ₀ - (E₀' : ℂ) • ψ₀ =
        (H' ψ₀ - (E₀' : ℂ) • ψ₀) + iComm A H_op ψ₀ := by abel
    rw [hrew, hdiff_H₀, hcomm_act]
    abel
  rw [hsum_eq, neg_eq_zero]

/-- **Exact Operator Gauge Freedom**:
Shifting the flow generator `A ↦ A + W` by ANY bounded operator `W` preserving the ground-state
ray (`W ψ₀ = α • ψ₀`, exact quantum analogue of a `ν`-divergence-free vector field `w` in
`compensation/strain.lean`!) preserves `R_A ψ₀ = 0` AND leaves `⟪ψ₁, R_A ψ₁⟫_ℂ` identically
unchanged on every excited eigenstate `ψ₁`! -/
theorem quantum_strain_gauge_freedom {H_op H' A W : H →L[ℂ] H}
    {ψ₀ ψ₁ : H} {E₀ E₁ E₀' : ℝ} {α : ℂ}
    (hH : IsHermitianOp H_op)
    (heig₀ : H_op ψ₀ = (E₀ : ℂ) • ψ₀)
    (heig₁ : H_op ψ₁ = (E₁ : ℂ) • ψ₁)
    (hW : W ψ₀ = α • ψ₀) :
    dressedStrain H_op H' (A + W) E₀' ψ₀ = dressedStrain H_op H' A E₀' ψ₀ ∧
    ⟪ψ₁, dressedStrain H_op H' (A + W) E₀' ψ₁⟫_ℂ =
      ⟪ψ₁, dressedStrain H_op H' A E₀' ψ₁⟫_ℂ := by
  have hiComm_add : ∀ x : H, iComm (A + W) H_op x = iComm A H_op x + iComm W H_op x := by
    intro x
    rw [iComm_apply, iComm_apply, iComm_apply]
    have h1 : (A + W) (H_op x) = A (H_op x) + W (H_op x) := rfl
    have h2 : H_op ((A + W) x) = H_op (A x) + H_op (W x) := map_add H_op (A x) (W x)
    rw [h1, h2, ← smul_add]
    congr 1
    abel
  have hW_comm0 : iComm W H_op ψ₀ = 0 := by
    rw [iComm_apply, heig₀, map_smul, hW, map_smul, heig₀,
      smul_smul, smul_smul, mul_comm, sub_self, smul_zero]
  have hW_comm1 : ⟪ψ₁, iComm W H_op ψ₁⟫_ℂ = 0 :=
    commutator_eigen_expectation_zero (A := W) hH heig₁
  constructor
  · rw [dressedStrain_apply, dressedStrain_apply, hiComm_add ψ₀, hW_comm0, add_zero]
  · rw [dressedStrain_apply, dressedStrain_apply, hiComm_add ψ₁,
      inner_sub_right, inner_sub_right, inner_add_right, inner_add_right, inner_add_right,
      hW_comm1, add_zero]

/-- **Non-Differentiable Level-Crossing Quantum Envelope Bounds**:
Even at eigenvalue crossings where the lowest excited branch `ψ₁(λ)` is NOT differentiable,
fix any excited minimizer `ψ₁` at `λ₀` with `‖ψ₁‖ = 1`, `⟪ψ₀(λ₀), ψ₁⟫ = 0`, and let
`q(u) = (N u - E₀ u) / (1 - |ov u|²)` be the exact projected Rayleigh quotient of the fixed
state `ψ₁` orthogonalized against `ψ₀(u)`. Because `ov λ₀ = 0`, `|ov u|²` has ZERO derivative
at `λ₀`, so:
1. `HasDerivAt q S λ₀`,
2. Every right derivative of `Δ` satisfies `Δ'_R ≤ S`,
3. Every left derivative of `Δ` satisfies `S ≤ Δ'_L`! -/
theorem quantum_envelope_strain_bounds {Δ N E₀ : ℝ → ℝ} {ov : ℝ → ℂ} {lam₀ S : ℝ}
    (hN0 : N lam₀ - E₀ lam₀ = Δ lam₀) (hov0 : ov lam₀ = 0)
    (hray : ∀ u, 0 < 1 - ‖ov u‖ ^ 2 → Δ u ≤ (N u - E₀ u) / (1 - ‖ov u‖ ^ 2))
    {N' E₀' : ℝ} {ov' : ℂ}
    (hdN : HasDerivAt N N' lam₀) (hdE₀ : HasDerivAt E₀ E₀' lam₀)
    (hdov : HasDerivAt ov ov' lam₀)
    (hS : N' - E₀' = S) :
    HasDerivAt (fun u => (N u - E₀ u) / (1 - ‖ov u‖ ^ 2)) S lam₀ ∧
    (∀ Δ'_R : ℝ, HasDerivWithinAt Δ Δ'_R (Ici lam₀) lam₀ → Δ'_R ≤ S) ∧
    (∀ Δ'_L : ℝ, HasDerivWithinAt Δ Δ'_L (Iic lam₀) lam₀ → S ≤ Δ'_L) := by
  let V : ℝ → ℝ := fun u => 1 - ‖ov u‖ ^ 2
  have hnorm_sq : (fun u => ‖ov u‖ ^ 2) = fun u => (ov u).re ^ 2 + (ov u).im ^ 2 := by
    funext u
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd_re : HasDerivAt (fun u => (ov u).re) ov'.re lam₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt lam₀ hdov
  have hd_im : HasDerivAt (fun u => (ov u).im) ov'.im lam₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt lam₀ hdov
  have hd_ovsq : HasDerivAt (fun u => ‖ov u‖ ^ 2) 0 lam₀ := by
    rw [hnorm_sq]
    have h1 := (hd_re.pow 2).add (hd_im.pow 2)
    refine h1.congr_deriv ?_
    simp [hov0]
  have hdV : HasDerivAt V 0 lam₀ := by
    have h1 : HasDerivAt (fun u => (1 : ℝ) - ‖ov u‖ ^ 2) (0 - 0) lam₀ :=
      (hasDerivAt_const lam₀ (1 : ℝ)).sub hd_ovsq
    simpa [V] using h1
  have hV0 : V lam₀ = 1 := by simp [V, hov0]
  have hdNum : HasDerivAt (fun u => N u - E₀ u) S lam₀ := by
    rw [← hS]; exact hdN.sub hdE₀
  have hdq : HasDerivAt (fun u => (N u - E₀ u) / V u) S lam₀ := by
    have hq := hdNum.div hdV (by rw [hV0]; norm_num)
    refine hq.congr_deriv ?_
    rw [hV0]; ring
  have hV_ev : ∀ᶠ u in 𝓝 lam₀, 0 < V u :=
    hdV.continuousAt.eventually (lt_mem_nhds (by rw [hV0]; norm_num))
  have hq0 : (N lam₀ - E₀ lam₀) / V lam₀ = Δ lam₀ := by rw [hV0, hN0, div_one]
  refine ⟨hdq, ?_, ?_⟩
  · intro Δ'_R hd
    by_contra hlt
    push Not at hlt
    have hdiff : HasDerivWithinAt (fun u => Δ u - (N u - E₀ u) / V u) (Δ'_R - S) (Ici lam₀) lam₀ :=
      hd.sub hdq.hasDerivWithinAt
    have hpos : 0 < Δ'_R - S := by linarith
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
    have hset : Ici lam₀ \ {lam₀} = Ioi lam₀ := by ext x; simp [lt_iff_le_and_ne]
    rw [hset] at hslope
    have hev_pos : ∀ᶠ u in 𝓝[>] lam₀,
        0 < (u - lam₀)⁻¹ * ((Δ u - (N u - E₀ u) / V u) - (Δ lam₀ - (N lam₀ - E₀ lam₀) / V lam₀)) := by
      simpa [slope, vsub_eq_sub, smul_eq_mul] using hslope.eventually (lt_mem_nhds hpos)
    have hV_right : ∀ᶠ u in 𝓝[>] lam₀, 0 < V u := hV_ev.filter_mono nhdsWithin_le_nhds
    have hself : ∀ᶠ u in 𝓝[>] lam₀, lam₀ < u := self_mem_nhdsWithin
    obtain ⟨u, hu_gt, hu_V, hu_slope⟩ := (hself.and (hV_right.and hev_pos)).exists
    have hle : Δ u ≤ (N u - E₀ u) / V u := hray u hu_V
    have hneg : (u - lam₀)⁻¹ * ((Δ u - (N u - E₀ u) / V u) - (Δ lam₀ - (N lam₀ - E₀ lam₀) / V lam₀)) ≤ 0 := by
      rw [hq0, sub_self, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr hu_gt).le)
        (sub_nonpos.mpr hle)
    linarith
  · intro Δ'_L hd
    by_contra hlt
    push Not at hlt
    have hdiff : HasDerivWithinAt (fun u => (N u - E₀ u) / V u - Δ u) (S - Δ'_L) (Iic lam₀) lam₀ :=
      hdq.hasDerivWithinAt.sub hd
    have hpos : 0 < S - Δ'_L := by linarith
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
    have hset : Iic lam₀ \ {lam₀} = Iio lam₀ := by ext x; simp [lt_iff_le_and_ne]
    rw [hset] at hslope
    have hev_pos : ∀ᶠ u in 𝓝[<] lam₀,
        0 < (u - lam₀)⁻¹ * (((N u - E₀ u) / V u - Δ u) - ((N lam₀ - E₀ lam₀) / V lam₀ - Δ lam₀)) := by
      simpa [slope, vsub_eq_sub, smul_eq_mul] using hslope.eventually (lt_mem_nhds hpos)
    have hV_left : ∀ᶠ u in 𝓝[<] lam₀, 0 < V u := hV_ev.filter_mono nhdsWithin_le_nhds
    have hself : ∀ᶠ u in 𝓝[<] lam₀, u < lam₀ := self_mem_nhdsWithin
    obtain ⟨u, hu_lt, hu_V, hu_slope⟩ := (hself.and (hV_left.and hev_pos)).exists
    have hle : Δ u ≤ (N u - E₀ u) / V u := hray u hu_V
    have hnonpos : (u - lam₀)⁻¹ * (((N u - E₀ u) / V u - Δ u) - ((N lam₀ - E₀ lam₀) / V lam₀ - Δ lam₀)) ≤ 0 := by
      rw [hq0, sub_self, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_neg.mpr hu_lt).le)
        (sub_nonneg.mpr hle)
    linarith

/-- **One-Sided Quantum Operator Stretching Propagation**:
If the dressed strain satisfies the ONE-SIDED lower bound `-(c t * Δ t) ≤ Δ' t` (NO upper bound
on `Δ'`, NO curvature condition!), then `Δ lam₁ * exp(-(Γ lam₂ - Γ lam₁)) ≤ Δ lam₂`. -/
theorem quantum_one_sided_strain_gap_bound {Δ Δ' Γ c : ℝ → ℝ} {lam₁ lam₂ : ℝ} (h12 : lam₁ ≤ lam₂)
    (dΔ : ∀ t ∈ Icc lam₁ lam₂, HasDerivAt Δ (Δ' t) t)
    (dΓ : ∀ t ∈ Icc lam₁ lam₂, HasDerivAt Γ (c t) t)
    (hstretch : ∀ t ∈ Icc lam₁ lam₂, -(c t * Δ t) ≤ Δ' t) :
    Δ lam₁ * Real.exp (-(Γ lam₂ - Γ lam₁)) ≤ Δ lam₂ := by
  have hg : ∀ t ∈ Icc lam₁ lam₂, HasDerivAt (fun u => Δ u * Real.exp (Γ u))
      (Δ' t * Real.exp (Γ t) + Δ t * (Real.exp (Γ t) * c t)) t := fun t ht =>
    (dΔ t ht).mul (dΓ t ht).exp
  have mono : MonotoneOn (fun u => Δ u * Real.exp (Γ u)) (Icc lam₁ lam₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc lam₁ lam₂)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg t ht').deriv]
      have he := Real.exp_pos (Γ t)
      nlinarith [mul_nonneg he.le (sub_nonneg.2 (hstretch t ht'))]
  have h := mono (left_mem_Icc.2 h12) (right_mem_Icc.2 h12) h12
  have e : Real.exp (-(Γ lam₂ - Γ lam₁)) = Real.exp (Γ lam₁) * Real.exp (-Γ lam₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have e' : Real.exp (Γ lam₂) * Real.exp (-Γ lam₂) = 1 := by
    rw [← Real.exp_add]; simp
  calc Δ lam₁ * Real.exp (-(Γ lam₂ - Γ lam₁))
      = Δ lam₁ * Real.exp (Γ lam₁) * Real.exp (-Γ lam₂) := by rw [e]; ring
    _ ≤ Δ lam₂ * Real.exp (Γ lam₂) * Real.exp (-Γ lam₂) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Δ lam₂ := by rw [mul_assoc, e', mul_one]

end ComplexHilbertStrain

/-! ## 2. Exact Finite-T Quantum Integrated Flow (Quantum IWF) Energy-Basis Telescoping -/

section QuantumIWF

/-- **Exact Quantum Integrated Flow (Quantum IWF) Eigenbasis Telescoping**:
For any smooth window `W : ℝ → ℝ` on `[0, T]` with `W 0 = 1`, `W T = 0`, and density
`ρ = -W'` (i.e. `HasDerivAt W (-ρ t) t`), the energy-eigenbasis commutator factor
`i (E_n - E_m) · (i ∫_0^T W(t) sin((E_m - E_n) t) dt)` telescopes identically to
`1 - ∫_0^T ρ(t) cos((E_m - E_n) t) dt` for EVERY transition frequency `ω = E_m - E_n`!
Hence `V - i[A_T, H] = F_T(V)` preserves every diagonal (`ω = 0`, `ρ̂(0) = 1`) while multiplying
every off-diagonal transition `⟨m|V|n⟩` by the UV-suppressing Fourier filter `ρ̂(E_m - E_n)`. -/
theorem quantum_iwf_eigenbasis_telescoping {T : ℝ} {W ρ : ℝ → ℝ} (ω : ℝ)
    (hW : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt W (-ρ t) t)
    (hρ_c : ContinuousOn ρ (uIcc (0 : ℝ) T))
    (hW0 : W 0 = 1) (hWT : W T = 0) :
    1 - ω * (∫ t in (0 : ℝ)..T, W t * Real.sin (ω * t)) =
      ∫ t in (0 : ℝ)..T, ρ t * Real.cos (ω * t) := by
  have hW_c : ContinuousOn W (uIcc (0 : ℝ) T) := fun t ht =>
    (hW t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s => W s * Real.cos (ω * s))
        (-ρ t * Real.cos (ω * t) - ω * (W t * Real.sin (ω * t))) t := by
    intro t ht
    have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
      have hlin : HasDerivAt (fun s => ω * s) ω t := by
        simpa using (hasDerivAt_id' t).const_mul ω
      exact (Real.hasDerivAt_cos (ω * t)).comp t hlin
    have hmul := (hW t ht).mul hcos
    refine hmul.congr_deriv ?_
    ring
  have hint1 : IntervalIntegrable (fun t => ρ t * Real.cos (ω * t)) volume 0 T :=
    (hρ_c.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => W t * Real.sin (ω * t)) volume 0 T :=
    (hW_c.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
  have hint1_neg : IntervalIntegrable (fun t => -(ρ t * Real.cos (ω * t))) volume 0 T :=
    hint1.neg
  have hint2_mul : IntervalIntegrable (fun t => ω * (W t * Real.sin (ω * t))) volume 0 T :=
    hint2.const_mul ω
  have hint_all : IntervalIntegrable
      (fun t => -ρ t * Real.cos (ω * t) - ω * (W t * Real.sin (ω * t))) volume 0 T := by
    have hrew : (fun t => -ρ t * Real.cos (ω * t) - ω * (W t * Real.sin (ω * t))) =
        fun t => -(ρ t * Real.cos (ω * t)) - ω * (W t * Real.sin (ω * t)) := by
      funext t; ring
    rw [hrew]
    exact hint1_neg.sub hint2_mul
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_all
  have hrew2 : (fun t => -ρ t * Real.cos (ω * t) - ω * (W t * Real.sin (ω * t))) =
      fun t => -(ρ t * Real.cos (ω * t)) - ω * (W t * Real.sin (ω * t)) := by
    funext t; ring
  rw [hrew2, intervalIntegral.integral_sub hint1_neg hint2_mul,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    hW0, hWT, mul_zero, Real.cos_zero, mul_one, zero_mul, zero_sub] at hftc
  linarith

end QuantumIWF

/-! ## 3. Exact Discrete Doob-Stoquastic Dirichlet & Strain Identities -/

section DiscreteDoobStrain

variable {X : Type*} [Fintype X]

/-- **Exact Discrete Ground-State Dirichlet Transformation (`discrete_doob_dirichlet_eq`)**:
For ANY finite stoquastic Hamiltonian `H` (`H x y = -W x y` for `x ≠ y`, `W x y = W y x ≥ 0`)
with strictly positive ground state `Ω x > 0` (`∑_y H x y Ω y = E₀ Ω x`), setting `ψ x = h x * Ω x`
transforms the **frustrated** quantum excitation energy `⟨ψ, (H - E₀) ψ⟩` into a **100%
frustration-free** reversible Markov Dirichlet form:
`∑_x ψ x * (∑_y H x y * ψ y - E₀ * ψ x) = (1/2) ∑_x ∑_y W x y * Ω x * Ω y * (h x - h y)²`! -/
theorem discrete_doob_dirichlet_eq (Hmat W : X → X → ℝ) (Ω h : X → ℝ) (E₀ : ℝ)
    (hW_sym : ∀ x y, W x y = W y x)
    (hoff : ∀ x y, x ≠ y → Hmat x y = -W x y)
    (hgs : ∀ x, ∑ y : X, Hmat x y * Ω y = E₀ * Ω x) :
    ∑ x : X, (h x * Ω x) * (∑ y : X, Hmat x y * (h y * Ω y) - E₀ * (h x * Ω x)) =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, W x y * Ω x * Ω y * (h x - h y) ^ 2 := by
  classical
  have hrow : ∀ x : X,
      ∑ y : X, Hmat x y * (h y * Ω y) - E₀ * (h x * Ω x) =
        ∑ y : X, W x y * Ω y * (h x - h y) := by
    intro x
    have hE : E₀ * (h x * Ω x) = h x * (∑ y : X, Hmat x y * Ω y) := by
      rw [hgs x]; ring
    rw [hE, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; ring
    · rw [hoff x y hxy]; ring
  simp_rw [hrow]
  have hA : ∑ x : X, (h x * Ω x) * (∑ y : X, W x y * Ω y * (h x - h y)) =
      ∑ x : X, ∑ y : X, W x y * Ω x * Ω y * h x * (h x - h y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hB : ∑ x : X, ∑ y : X, W x y * Ω x * Ω y * h x * (h x - h y) =
      ∑ x : X, ∑ y : X, W x y * Ω x * Ω y * (-h y) * (h x - h y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hW_sym y x]; ring
  have hC :
      (∑ x : X, ∑ y : X, W x y * Ω x * Ω y * h x * (h x - h y)) +
        (∑ x : X, ∑ y : X, W x y * Ω x * Ω y * (-h y) * (h x - h y)) =
        ∑ x : X, ∑ y : X, W x y * Ω x * Ω y * (h x - h y) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hA]
  linarith

/-- **Exact Discrete Doob Coupling-Flow Strain Identity (`discrete_doob_strain_identity`)**:
For ANY symmetric conductance matrix `c x y = W x y * Ω x * Ω y`, normalized Dirichlet
eigenfunction `h` (`∑_y c x y (h x - h y) = Δ * ρ x * h x`), and log-ground-state derivative
`ℓ̇ = ∂_λ log Ω` (keeping off-diagonal jump rates `W` fixed, as in `H^(2)(J_z, D)` for both
`J_z` and `D` flows!), the two edge-weighted terms cancel the extensive `ℓ̇ x + ℓ̇ y` part
identically, yielding the exact intensive-bond-difference strain identity:
`(1/2) ∑ c x y (ℓ̇ x + ℓ̇ y) (h x - h y)² - 2 Δ ∑ ρ x ℓ̇ x h x² = -(1/2) ∑ c x y (ℓ̇ x - ℓ̇ y) (h x² - h y²)`! -/
theorem discrete_doob_strain_identity (c : X → X → ℝ) (ρ h ldot : X → ℝ) (Δ : ℝ)
    (hc_sym : ∀ x y, c x y = c y x)
    (heig : ∀ x, ∑ y : X, c x y * (h x - h y) = Δ * ρ x * h x) :
    (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, c x y * (ldot x + ldot y) * (h x - h y) ^ 2 -
      2 * Δ * ∑ x : X, ρ x * ldot x * h x ^ 2 =
      -(1 / 2 : ℝ) * ∑ x : X, ∑ y : X, c x y * (ldot x - ldot y) * (h x ^ 2 - h y ^ 2) := by
  have htest : Δ * ∑ x : X, ρ x * ldot x * h x ^ 2 =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, c x y * (ldot x * h x - ldot y * h y) * (h x - h y) := by
    have h1 : Δ * ∑ x : X, ρ x * ldot x * h x ^ 2 =
        ∑ x : X, (ldot x * h x) * (∑ y : X, c x y * (h x - h y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [heig x]; ring
    have h2 : ∑ x : X, (ldot x * h x) * (∑ y : X, c x y * (h x - h y)) =
        ∑ x : X, ∑ y : X, c x y * (ldot x * h x) * (h x - h y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have h3 : ∑ x : X, ∑ y : X, c x y * (ldot x * h x) * (h x - h y) =
        ∑ x : X, ∑ y : X, c x y * (-(ldot y * h y)) * (h x - h y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hc_sym y x]; ring
    have h4 :
        (∑ x : X, ∑ y : X, c x y * (ldot x * h x) * (h x - h y)) +
          (∑ x : X, ∑ y : X, c x y * (-(ldot y * h y)) * (h x - h y)) =
          ∑ x : X, ∑ y : X, c x y * (ldot x * h x - ldot y * h y) * (h x - h y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, h2]
    linarith
  have h2test : 2 * Δ * ∑ x : X, ρ x * ldot x * h x ^ 2 =
      ∑ x : X, ∑ y : X, c x y * (ldot x * h x - ldot y * h y) * (h x - h y) := by
    linarith
  rw [h2test]
  have hcombine :
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, c x y * (ldot x + ldot y) * (h x - h y) ^ 2 -
        ∑ x : X, ∑ y : X, c x y * (ldot x * h x - ldot y * h y) * (h x - h y) =
        ∑ x : X, ∑ y : X,
          (-(1 / 2 : ℝ)) * (c x y * (ldot x - ldot y) * (h x ^ 2 - h y ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hcombine]
  simp_rw [← Finset.mul_sum]

end DiscreteDoobStrain

end HaldaneSpin2.QuantumStrain
