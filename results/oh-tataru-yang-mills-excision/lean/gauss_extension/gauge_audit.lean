import gauss_extension.gauge_and_connection

open MeasureTheory Metric Set Wave3.Gauss
open scoped RealInnerProductSpace ContDiff

/-!
# Audit for `gauss_extension.gauge_and_connection`

Verifies exact theorem signatures and confirms that every exported theorem depends ONLY
on the standard Lean foundations `[propext, Classical.choice, Quot.sound]`.
-/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- 1. Canonical Linear Minimal-Norm Solution Operator (`canonical_radial_solver`)
example {Ω : Set X} {R : ℝ} {A : Wave3.Gauss.Field E}
    (ho : Exterior Ω) (hR : 0 < R) (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω)) :
    let T := canonicalRadialOp hR hi
    ‖T‖ ≤ 1 ∧
    ∀ (h : X → E) (hh : MemLp (weight R • h) 2 (volume.restrict Ω)),
      let u := T (hh.toLp _)
      u ∈ (LinearMap.range (Dmap hi)).topologicalClosure ∧
      ‖u‖ ≤ ‖hh.toLp _‖ ∧
      Solves Ω R A h u ∧
      ∀ d : Lp E 2 (volume.restrict Ω), Solves Ω R A h d →
        ‖d‖ ^ 2 = ‖u‖ ^ 2 + ‖d - u‖ ^ 2 ∧
        ‖u‖ ≤ ‖d‖ ∧
        (‖d‖ ≤ ‖u‖ → d = u) ∧
        (d ∈ (LinearMap.range (Dmap hi)).topologicalClosure → d = u) :=
  canonical_radial_solver ho hR ha hi

-- 2. Negative-Sobolev / Dual-Hardy Source Solver (`dual_source_solver`)
example {Ω : Set X} {R : ℝ} {A : Wave3.Gauss.Field E}
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (Λ : tests E →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ φ : tests E, |Λ φ| ≤ C * ‖Dmap hi φ‖) :
    let u := dualRadialSolution hi Λ
    u ∈ (LinearMap.range (Dmap hi)).topologicalClosure ∧
    ‖u‖ ≤ C ∧
    SolvesDual Ω R A Λ u ∧
    ∀ d : Lp E 2 (volume.restrict Ω), SolvesDual Ω R A Λ d →
      ‖d‖ ^ 2 = ‖u‖ ^ 2 + ‖d - u‖ ^ 2 ∧
      ‖u‖ ≤ ‖d‖ ∧
      (‖d‖ ≤ ‖u‖ → d = u) ∧
      (d ∈ (LinearMap.range (Dmap hi)).topologicalClosure → d = u) :=
  dual_source_solver hi Λ hC hΛ

-- 3. Exact Gauge Equivariance (`canonical_solver_gauge_equivariant` & electric extension)
example {g : Gauge E} (hg : SmoothGauge g)
    {Ω : Set X} {R : ℝ} {A : Wave3.Gauss.Field E} (ho : Exterior Ω) (hR : 0 < R) (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict Ω))
    (hi_g : ∀ φ : X → E, Test φ → MemLp (radial R (gaugeConn g A) φ) 2 (volume.restrict Ω))
    (v : Lp E 2 (volume.restrict Ω)) :
    canonicalRadialOp hR hi_g (gaugeLp hg (volume.restrict Ω) v) =
      gaugeLp hg (volume.restrict Ω) (canonicalRadialOp hR hi v) :=
  canonical_solver_gauge_equivariant hg ho hR ha hi hi_g v

example {g : Gauge E} (hg : SmoothGauge g) {R : ℝ} (hR : 0 < R) {A : Wave3.Gauss.Field E}
    (ha : Skew A)
    (hi : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ))
    (hi_g : ∀ φ : X → E, Test φ →
      MemLp (radial R (gaugeConn g A) φ) 2 (volume.restrict (ball (0 : X) (2 * R))ᶜ))
    (U : Electric E) (hU : MemLp U 2 (volume.restrict (shell R))) :
    canonicalElectricExtension R hR hi_g (gaugeElectric g U) (memLp_gaugeElectric hg hU) =ᵐ[volume]
      gaugeElectric g (canonicalElectricExtension R hR hi U hU) :=
  canonical_electric_extension_gauge_equivariant hg hR ha hi hi_g U hU

-- 4. Exterior Connection + Electric Pair Extension (`annular_pair_extension`)
example :
    ∃ K : ℝ, 0 < K ∧
      ∀ (R : ℝ), 0 < R →
      ∀ (A : Wave3.Gauss.Field E), LocallySquareOn A (shell R) → SkewOn A (shell R) →
      ∀ (U : Electric E) (hU : MemLp U 2 (volume.restrict (shell R))),
        GaussOn A U (shell R) →
        ∃ (A_ext : Wave3.Gauss.Field E) (V : Electric E) (hV : MemLp V 2 volume),
          Skew A_ext ∧
          LocallySquareOn A_ext (out R) ∧
          EqOn A_ext A (out R ∩ ball 0 (2 * R)) ∧
          (∀ x, (7 / 2 : ℝ) * R ≤ ‖x‖ → A_ext x = 0) ∧
          ‖hV.toLp _‖ ≤ K * ‖hU.toLp _‖ ∧
          EqOn V U (out R ∩ ball 0 (2 * R)) ∧
          GaussOn A_ext V (out R) :=
  annular_pair_extension

#print axioms Wave3.Gauss.canonical_radial_solver
#print axioms Wave3.Gauss.dual_source_solver
#print axioms Wave3.Gauss.dualRadialSolution_add
#print axioms Wave3.Gauss.dualRadialSolution_smul
#print axioms Wave3.Gauss.weighted_source_dual_bound
#print axioms Wave3.Gauss.gaugeConn_skew
#print axioms Wave3.Gauss.gaugeConn_locallySquare
#print axioms Wave3.Gauss.covDeriv_gauge_equivariant
#print axioms Wave3.Gauss.radial_gauge_equivariant
#print axioms Wave3.Gauss.pairing_gauge_equivariant
#print axioms Wave3.Gauss.gaussOn_gauge_iff
#print axioms Wave3.Gauss.hardy_gauge_invariant
#print axioms Wave3.Gauss.canonical_solver_gauge_equivariant
#print axioms Wave3.Gauss.canonical_solver_gauge_equivariant_ae
#print axioms Wave3.Gauss.canonical_electric_extension_gauge_equivariant
#print axioms Wave3.Gauss.connExt_skew
#print axioms Wave3.Gauss.connExt_locallySquareOn
#print axioms Wave3.Gauss.connExt_contDiffOn
#print axioms Wave3.Gauss.annular_pair_extension
