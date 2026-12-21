import ym_mass_gap.quantum_rigidity.dgtg_bianchi_and_slab_bridge

/-!
Independent statement audit for `ym_mass_gap.quantum_rigidity.dgtg_bianchi_and_slab_bridge`.
Restates every public theorem as an `example` verifying exact quantifier order, domains,
signs, and non-circularity directly against `GTGDynamics.Packed`, `GTGDynamics.Hit`,
`Gromov.Quantum.GTG.SlabReflect`, and `YMMassGap.Config4`.
-/
noncomputable section
set_option autoImplicit false

open Finset Filter Topology Real
open Gromov.Physics Gromov.Physics.YangMills
open Gromov.Quantum.Transfer Gromov.Quantum.GTG
open YMMassGap YMMassGap.RotationShear YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.DGTGBianchiBridge
open scoped BigOperators RealInnerProductSpace

example {q₁ q₂ q₃ : SU2} (hclosed : q₁ * q₂ * q₃ = 1) :
    let c₁ := SU2.normTrace q₁
    let c₂ := SU2.normTrace q₂
    let v₁ := su2Im q₁
    let v₂ := su2Im q₂
    let v₃ := su2Im q₃
    let abel := (1 - c₂) • v₁ + (1 - c₁) • v₂
    let comm := su2Bracket v₁ v₂
    euclInner (v₁ + v₂ + v₃) (v₁ + v₂ + v₃) =
      euclInner abel abel + euclInner comm comm :=
  su2_pythagorean_bianchi hclosed

example {q₁ q₂ q₃ : SU2} (hclosed : q₁ * q₂ * q₃ = 1) :
    euclInner (su2Bracket (su2Im q₁) (su2Im q₂)) (su2Bracket (su2Im q₁) (su2Im q₂)) ≤
      euclInner (su2Im q₁ + su2Im q₂ + su2Im q₃) (su2Im q₁ + su2Im q₂ + su2Im q₃) :=
  su2_bianchi_ge_commutator hclosed

example {q₁ q₂ q₃ : SU2} (hclosed : q₁ * q₂ * q₃ = 1) (ε : ℝ) :
    ((0 ≤ SU2.normTrace q₁ ∧ 0 ≤ SU2.normTrace q₂ ∧
      euclInner (su2Im q₁) (su2Im q₁) ≤ ε ^ 2 ∧
      euclInner (su2Im q₂) (su2Im q₂) ≤ ε ^ 2 ∧
      (∃ n : Vec 3, InAbelianAxis n q₁ ∧ InAbelianAxis n q₂)) →
      euclInner (su2Im q₁ + su2Im q₂ + su2Im q₃) (su2Im q₁ + su2Im q₂ + su2Im q₃) ≤ 4 * ε ^ 6) ∧
    ((euclInner (su2Im q₁) (su2Im q₂) = 0 ∧
      euclInner (su2Im q₁) (su2Im q₁) = ε ^ 2 ∧
      euclInner (su2Im q₂) (su2Im q₂) = ε ^ 2) →
      ε ^ 4 ≤ euclInner (su2Im q₁ + su2Im q₂ + su2Im q₃) (su2Im q₁ + su2Im q₂ + su2Im q₃)) :=
  su2_bianchi_abelian_vs_nonabelian hclosed ε

example {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T)
    (p₁ p₂ : List (Fin 4 × Bool)) (hp₁ : pathEnd4 x p₁ = x) (hp₂ : pathEnd4 x p₂ = x) :
    let P₁ := fun V : Config4 L T => wilsonLoopHol4 V x p₁
    let P₂ := fun V : Config4 L T => wilsonLoopHol4 V x p₂
    let P₃ := fun V : Config4 L T => (P₁ V * P₂ V)⁻¹
    let bianchi := fun V : Config4 L T =>
      euclInner (su2Im (P₁ V) + su2Im (P₂ V) + su2Im (P₃ V))
                (su2Im (P₁ V) + su2Im (P₂ V) + su2Im (P₃ V))
    bianchi (gaugeTransform4 g U) = bianchi U ∧
    euclInner (su2Bracket (su2Im (P₁ U)) (su2Im (P₂ U)))
              (su2Bracket (su2Im (P₁ U)) (su2Im (P₂ U))) ≤ bianchi U :=
  lattice_loop_bianchi_gauge_invariant_and_ge_comm g U x p₁ p₂ hp₁ hp₂

example {I : Type*} {l : Filter I} {D : ℕ → ℝ}
    {c p ε : ℝ} (hc : 0 < c) (he : 0 < ε) (hlt : ε < 1)
    (pos : ∀ n, 0 ≤ D n) (mono : Antitone D)
    (convex : ∀ n, D (n + 1) ^ 2 ≤ D n * D (n + 2))
    (hlow : ∀ n : ℕ, c / ((n : ℝ) + 1) ^ p ≤ D n) :
    ¬ (∀ m : ℕ, ∃ n ≥ m, GTGDynamics.Hit l ε (D n) (D (n + 2))) :=
  powerlaw_escapes_gtg_hit hc he hlt pos mono convex hlow

example {D : ℕ → ℝ} {c p : ℝ} (hc : 0 < c)
    (pos : ∀ n, 0 < D n) (mono : Antitone D)
    (convex : ∀ n, D (n + 1) ^ 2 ≤ D n * D (n + 2))
    (hlow : ∀ n : ℕ, c / ((n : ℝ) + 1) ^ p ≤ D n) :
    Tendsto (fun n : ℕ => (D n - D (n + 2)) / D n) atTop (𝓝 0) :=
  powerlaw_odd_slab_ratio_tendsto_zero hc pos mono convex hlow

example {C t₀ : ℝ} (hC : 0 < C) (ht₀ : 0 < t₀) (p h : ℕ) :
    let D : ℕ → ℝ := fun n => C / ((n : ℝ) + t₀) ^ p
    (∀ n : ℕ, (D n - D (n + 2 * h)) / D (n + 2 * h) =
      (1 + (2 * (h : ℝ)) / ((n : ℝ) + t₀)) ^ p - 1) ∧
    Tendsto (fun n : ℕ => (D n - D (n + 2 * h)) / D (n + 2 * h)) atTop (𝓝 0) :=
  exact_powerlaw_odd_slab_asymp hC ht₀ p h

example {C m : ℝ} (hC : 0 < C) (hm : 0 < m) {h : ℕ} (hh : 1 ≤ h) :
    let D : ℕ → ℝ := fun n => C * Real.exp (-m * (n : ℝ))
    0 < Real.exp (2 * m * (h : ℝ)) - 1 ∧
    0 < 1 - Real.exp (-(2 * m * (h : ℝ))) ∧
    (∀ n : ℕ, (D n - D (n + 2 * h)) / D (n + 2 * h) = Real.exp (2 * m * (h : ℝ)) - 1) ∧
    (∀ n : ℕ, (D n - D (n + 2 * h)) / D n = 1 - Real.exp (-(2 * m * (h : ℝ)))) :=
  massive_odd_slab_plateau hC hm hh

example {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →L[ℝ] H} (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (E : Gromov.Quantum.Transfer.Edge (T.comp T) K) (R : SlabReflect E)
    {g : H} (hcontr : ‖T g‖ ≤ ‖g‖)
    {r : ℕ} (f : Fin r → H) {A ε L : ℝ} (hL : 0 < L)
    (hrows : ∀ i : Fin r, ∑ j : Fin r, 2 * |dirichlet T (f i) (f j)| ≤ L)
    (hcap : ε * A ≤ 2 * (∑ i : Fin r, (dirichlet T (f i) g) ^ 2) / L) :
    GTGDynamics.Packed A (‖g‖ ^ 2 - ‖T g‖ ^ 2) ε :=
  packed_of_twoSlice_diff symm E R hcontr f hL hrows hcap

example {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →L[ℝ] H} (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (E : Gromov.Quantum.Transfer.Edge (T.comp T) K) (R : SlabReflect E)
    {g : H} (hcontr : ‖T g‖ ≤ ‖g‖)
    {V : ℕ → Submodule ℝ H} (nested : Monotone V)
    {N m : ℕ} {z u : ℕ → Fin m → H}
    (loc : ∀ n i, z n i ∈ V (n + 1))
    (mem : ∀ n i, u n i ∈ V n)
    (orth : ∀ n i, ∀ v ∈ V n, dirichlet T (z n i - u n i) v = 0)
    {A ε L : ℝ} (hL : 0 < L)
    (hrows : ∀ n < N, ∀ i : Fin m,
      ∑ k : Fin m, 2 * |dirichlet T (z n i - u n i) (z n k - u n k)| ≤ L)
    (hcap : ε * A ≤
      2 * (∑ n : Fin N, ∑ i : Fin m, (dirichlet T (z n i - u n i) g) ^ 2) / L) :
    GTGDynamics.Packed A (‖g‖ ^ 2 - ‖T g‖ ^ 2) ε :=
  packed_of_multiscale_dirichlet symm E R hcontr nested loc mem orth hL hrows hcap
