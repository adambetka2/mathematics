module

public import Gromov.Quantum.Experiment
public import Gromov.Quantum.Fibres

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Gromov.Quantum.Fibres
open scoped ContDiff Manifold InnerProductSpace MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Topology Set Filter Targets Rigidity Lifting Unification Freedom InnerProductSpace
open Matrix
variable {n q d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X : M → R q} {a : M} {D : Set M} {Y : Time → Fibre n X a}

def compression (Y : Time → Fibre n X a) (τ : Fin d → Time)
    (f : (M → R q) → ℂ) : Mat (Fin d) :=
  diagonal (fun i => f (Y (τ i)).val)

theorem compression_eq (τ : Fin d → Time) {f : (M → R q) → ℂ} (hf : Reading n a f) :
    compression Y τ f = f X • (1 : Mat (Fin d)) := by
  have he (i : Fin d) : f (Y (τ i)).val = f X :=
    hf _ _ (fun c x hx => ((Y (τ i)).property.1 c x hx trivial).2) (Y (τ i)).property.2
  ext i j
  simp [compression, diagonal_apply, he, Matrix.one_apply]

def intrinsic (Y : Time → Fibre n X a) (τ : Fin d → Time) :
    Variation (Fin d) →ₗ[ℝ] ({f : (M → R q) → ℂ // Reading n a f} → ℝ) :=
  LinearMap.pi fun f => readout (compression Y τ f.val)

theorem intrinsic_zero (τ : Fin d → Time) :
    intrinsic Y τ = 0 := by
  apply LinearMap.ext
  intro x
  funext f
  change (compression Y τ f.val * matrix _ x).trace.re = 0
  rw [compression_eq τ f.property, smul_mul_assoc, one_mul, trace_smul, traceless,
    smul_zero, Complex.zero_re]

theorem PathCode.permanent (h : PathCode n X a D Y) (d : ℕ) {J : Type*} :
    ∃ τ : Fin d → Time, Orthonormal ℂ (fun i => ket (Y (τ i))) ∧
      ∀ (U : J → unitary (Mat (Fin d))) (E : Variation (Fin d) →ₗ[ℝ] ℝ), E ≠ 0 →
        ∃ x, BlindLine (Y := List J → {f : (M → R q) → ℂ // Reading n a f} → ℝ)
          (Prolongation.allReadout (K := ℝ) (V := ↥(Variation (Fin d)))
            (intrinsic Y τ) (fun i => conjugate (U i))) E x := by
  obtain ⟨τ, hτ⟩ := h.finite d
  refine ⟨τ, hτ, fun U E hn => ?_⟩
  rw [blind_iff]
  intro le
  apply hn
  apply LinearMap.ext
  intro x
  apply LinearMap.mem_ker.mp
  apply le
  rw [Prolongation.mem_allReadout (K := ℝ) (V := ↥(Variation (Fin d)))
    (intrinsic Y τ) (fun i => conjugate (U i))]
  intro w
  rw [intrinsic_zero, LinearMap.zero_apply]

end Gromov.Quantum.Fibres
