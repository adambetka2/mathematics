import Gromov.Quantum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Gromov.Quantum YMMassGap
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder RealInnerProductSpace

example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Mat ι} (h : State ρ) (hp : ρ.PosDef)
    (m : ℕ) (A : Variation ι →ₗ[ℝ] (Fin m → ℝ)) (H : Mat ι) :
    (∀ x, State (ρ + matrix ι x) → A x = 0 → readout H x = 0) ↔
      ∃ B : (Fin m → ℝ) →ₗ[ℝ] ℝ, B.comp A = readout H :=
  recovery (Y := Fin m → ℝ) h hp A (readout H)

open Commutant.Qubit Boundary in
example {δ M : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1 / 2) :
    (∃ d : ℝ → ℝ, ∀ ρ : Q, 0 ≤ ρ ∧ ρ.trace = 1 → (ρ 1 1).re ≤ δ →
      |(X * ρ).trace.re - d (ρ 1 1).re| ≤ M) ↔ 2 * Real.sqrt (δ * (1 - δ)) ≤ M :=
  sharp hd hu

example (S : ContinuousOSSystem) {m τ ε : ℝ} (hm : 0 < m) (ht : 0 < τ)
    (he : 0 ≤ ε) (he' : ε < 1) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m ↔
      ∀ x : OSContHilbert S, ⟪x, osContVac S⟫ = 0 →
        ∃ y : OSContHilbert S,
          (1 - Real.exp (-m * τ)) * ‖y‖ ≤ (1 - ε) * ‖x‖ ∧
          ‖x - (y - osContSemigroup S τ y)‖ ≤ ε * ‖x‖ :=
  Transfer.continuous_iff_repairs S hm ht he he'

end

namespace Gromov.Quantum
open scoped ContDiff Manifold
open Targets Rigidity Lifting Unification Fibres
set_option backward.isDefEq.respectTransparency false in
example {n q : ℕ} {M J : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [T2Space M] [Nontrivial M] [ConnectedSpace M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, R n) ∞ M] (hn : 0 < n) (hq : slots n < q)
    (hi : ∃ X : M → R q, Immersion n X) :
    Typically n fun X : M → R q => ∀ (a : M) (D : Set M), IsOpen D → D.Nonempty → a ∉ D →
      ∃ Y : Time → Fibre n X a, PathCode n X a D Y ∧
        ∀ d : ℕ, ∃ τ : Fin d → Time, Orthonormal ℂ (fun i => ket (Y (τ i))) ∧
          ∀ (U : J → unitary (Quantum.Mat (Fin d))) (E : Variation (Fin d) →ₗ[ℝ] ℝ), E ≠ 0 →
            ∃ x, BlindLine (Y := List J → {f : (M → R q) → ℂ // Reading n a f} → ℝ)
              (Prolongation.allReadout (K := ℝ) (V := ↥(Variation (Fin d)))
                (intrinsic Y τ) (fun i => conjugate (U i))) E x := by
  obtain ⟨W, hw, hc⟩ := (Fibres.dichotomy hn (by omega) hq.ne' hi).2.mpr hq
  refine ⟨W, hw, fun X hx a D ho hD ha => ?_⟩
  obtain ⟨Y, hY⟩ := hc X hx a D ho hD ha
  exact ⟨Y, hY, fun d => hY.permanent d⟩
end Gromov.Quantum

open Gromov.Quantum YMMassGap
open scoped RealInnerProductSpace

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} (B : Transfer.Block T Ω) {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    (∀ x y : H, ⟪x,Ω⟫ = 0 → ⟪y,Ω⟫ = 0 → ‖x‖ = ‖y‖ → ⟪x,y⟫ = 0 →
      2 * s * ⟪x,y - T y⟫ ≤ (1-s^2) * ⟪x,x - T x⟫) ↔
    (∀ x y : H, ⟪x,Ω⟫ = 0 → ⟪y,Ω⟫ = 0 → ‖x‖ = ‖y‖ →
      s^2 * ⟪y,y - T y⟫ ≤ ⟪x,x - T x⟫) :=
  VacuumJet.slope_iff_ratio B hs hu

example {g2 L τ s : ℝ} (hg : 0 < g2) (hL : 0 < L)
    (ht : 0 < τ) (hs : 0 < s) (hu : s < 1) :
    let S := ym2DCylinderOS g2 L hg hL
    let T := osContSemigroup S τ
    (∀ x y : OSContHilbert S, ⟪x,osContVac S⟫ = 0 → ⟪y,osContVac S⟫ = 0 →
      ‖x‖ = ‖y‖ → ⟪x,y⟫ = 0 →
      2 * s * ⟪x,y - T y⟫ ≤ (1-s^2) * ⟪x,x - T x⟫) ↔
      s^2 ≤ 1 - Real.exp (-((3/8 : ℝ)*g2*L)*τ) :=
  VacuumJet.cylinder hg hL ht hs hu

example {β : ℝ} (hβ : 0 < β ∧ β < 1/72) :
    ∃ R, Transfer.ReducedInverse (osTransfer (wilson4DInfiniteOS β hβ))
      (osVac (wilson4DInfiniteOS β hβ)) R ∧ ‖R‖ ≤ (1 - 18*β)⁻¹ :=
  Transfer.wilson4D_inverse_sharp hβ

example {β s : ℝ} (hβ : 0 < β ∧ β < 1/72) (hs : 0 < s) (hu : s < 1) (h : s^2 ≤ 1 - 18*β) :
    VacuumJet.Slope (osTransfer (wilson4DInfiniteOS β hβ))
      (osVac (wilson4DInfiniteOS β hβ)) s :=
  VacuumJet.wilson_sharp hβ hs hu h

example (H₀ H₁ H₂ H₃ : YMMassGap.SU2) :
    2 / 3 < max (NeutralPurity.qAddNormSq (H₁ * H₂) (H₂ * H₁))
      (max (NeutralPurity.qAddNormSq (H₀ * H₃) (H₃ * H₀))
        (max (NeutralPurity.qSubNormSq (H₀ * H₁) (H₁ * H₀))
             (NeutralPurity.qSubNormSq (H₀ * H₂) (H₂ * H₀)))) :=
  NeutralPurity.opposite_twist_floor H₀ H₁ H₂ H₃

example {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ B, 0 < NeutralPurity.cylTwist x B) ∧
    (∀ m e, 0 < FluxPair.sector FluxPair.Binary.w (NeutralPurity.cylTwist x) m e) ∧
    FluxPair.sector FluxPair.Binary.w (NeutralPurity.cylTwist x) (false, false, false) (false, false, false) = 1 ∧
    (NeutralPurity.cylTwist x ((true, false, false), (false, false, false)) -
     NeutralPurity.cylTwist x ((true, false, false), (true, false, false))) / 2 = x ^ 2 * (1 + x) ^ 2 ∧
    NeutralPurity.diagTrace (NeutralPurity.cylTwist x) = (1 + x ^ 2) ^ 3 ∧
    (x = Real.sqrt 2 - 1 → ∀ B, NeutralPurity.cylTwist x (FluxPair.Binary.swap B) = NeutralPurity.cylTwist x B) :=
  NeutralPurity.single_cylinder_counterexample hx0 hx1
