import ym_mass_gap.rotation_shear.dgtg_clover_invariants

/-!
Independent statement audit for `ym_mass_gap.rotation_shear.dgtg_clover_invariants`.
Restates the public `MetricLieAlg`, 3D Color-Gram, 4D `SU(2)` lattice `dGTG`, `U(1)`-nullity,
and Gaussian-twin separation theorems as `example`s to confirm exact signatures and domains.
-/
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.RotationShear
open scoped YMMassGap.AxisContinuum

example : lieTripleVol su2 (eVec 0) (eVec 1) (eVec 2) = 1 :=
  su2_lieTripleVol_basis

example : lieTripleVol su3 (eVec 0) (eVec 1) (eVec 2) = 1 :=
  su3_lieTripleVol_basis

example (E B : Fin 3 → Vec 8)
    (hB : ∀ i : Fin 3, ∃ a b : ℝ, B i = a • eVec 2 + b • eVec 7) (k : Fin 3) :
    lieTripleVol su3 (B 0) (B 1) (B 2) = 0 ∧ lieGTGShear su3 E B k = 0 :=
  su3_cartan_invariants_zero E B hB k

example (B : Fin 3 → Vec 3) :
    0 ≤ (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 2 ∧
    27 * (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 4 ≤ (colorGramSigma2 B) ^ 3 ∧
    3 * colorGramSigma2 B ≤ (colorGramTr B) ^ 2 ∧
    27 * (lieTripleVol su2 (B 0) (B 1) (B 2)) ^ 2 ≤ (colorGramTr B) ^ 3 :=
  colorGram_hadamard_hierarchy B

example {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (k : Fin 3)
    (γ : List (Fin 4 × Bool)) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    su2ColorFrameVol (gaugeTransform4 g U) x = su2ColorFrameVol U x ∧
    su2CloverGTGShear (gaugeTransform4 g U) x k = su2CloverGTGShear U x k ∧
    su2TransportedComm (gaugeTransform4 g U) x γ μ₁ ν₁ μ₂ ν₂ =
      su2TransportedComm U x γ μ₁ ν₁ μ₂ ν₂ :=
  ⟨su2ColorFrameVol_gauge_invariant g U x,
   su2CloverGTGShear_gauge_invariant g U x k,
   su2TransportedComm_gauge_invariant g U x γ μ₁ ν₁ μ₂ ν₂⟩

example (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (x : Site4 L T) (k : Fin 3) :
    wilsonExpect4 L T β (fun U => su2CloverGTGShear U x k) = 0 :=
  wilson4D_cloverGTGShear_expect_zero L T β x k

example {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T) :
    su2ColorFrameVol (linkSpaceReflect0 (siteCenterReflect x.1) U) x =
      su2ColorFrameVol U x :=
  su2ColorFrameVol_spaceReflect0_even U x

example {L T : ℕ} [NeZero L] [NeZero T]
    {n : Vec 3} {U : Config4 L T} (hU : ∀ e, InAbelianAxis n (U e))
    (x : Site4 L T) (k : Fin 3) (γ : List (Fin 4 × Bool)) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    su2ColorFrameVol U x = 0 ∧
    su2CloverGTGShear U x k = 0 ∧
    su2TransportedComm U x γ μ₁ ν₁ μ₂ ν₂ = 0 :=
  abelian_dgtg_invariants_zero hU x k γ μ₁ ν₁ μ₂ ν₂

example :
    ∃ (n : Vec 3) (U : Config4 3 3) (x : Site4 3 3),
      (∀ e, InAbelianAxis n (U e)) ∧
      su2CloverGTGShear U x 0 = 0 ∧
      su2ColorFrameVol U x = 0 ∧
      su2CloverShear U x 0 ≠ 0 :=
  exists_abelian_cloverShear_ne_zero

example {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (e : Ω ≃ᵐ Ω) (hsym : MeasurePreserving e μ μ)
    {F Q : Ω → ℝ} (hF : ∀ x, F (e x) = -F x) (hQ : ∀ x, Q (e x) = Q x) :
    ∫ x, F x * Q x ∂μ = 0 :=
  odd_degree_zero_symmetric_corr e hsym hF hQ
