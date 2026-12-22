module

public import MassGap.Final.Boxes
public import MassGap.ClayTrack.GroupCurvature
public import MassGap.ClayTrack.PolymerCluster
public import MassGap.ClayTrack.GeneralGroupRigidity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Topology Filter Metric
open YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.ClayTrack

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance clayBorelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance clayBorelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

theorem clay_gauge_strong_coupling_foundation (g : Gauge) (D : Action g.G)
    {M : ℝ} (hM_pos : 0 < M) (hM : D.Bound M) :
    (3 ≤ g.d ∧ g.ca / 4 < lichnerowiczGap g ∧ 0 < afBetaSlope g ∧ hkCurvatureDrift g < 0) ∧
    (∀ n : ℕ, ZeroFree (Action.none g.G) D (Torus.haar g.G)
      (1 / (24000 * M)) (1 / (24000 * M)) n) ∧
    (∀ b : ℝ, 0 ≤ b → b ≤ strongCouplingRadius M →
      Test (table (D.at b) (Torus.haar g.G)) 3 ∧
      ∃ f : ℝ, Tendsto (remainder (D.at b) (Torus.haar g.G) f) atTop (𝓝 0) ∧
        ∀ n : ℕ, 9 ≤ n →
          |remainder (D.at b) (Torus.haar g.G) f n| ≤ 27 / 2 * ThermalBridge.fade 3 n) := by
  obtain ⟨hd, hlich, _, haf, hdrift⟩ := gauge_universal_nonabelian_invariants g
  refine ⟨⟨hd, hlich, haf, hdrift⟩, ?_, ?_⟩
  · exact sharp_zero_free_start D hM_pos hM (Torus.haar g.G)
  · exact strong_coupling_rigid_start D hM_pos hM

theorem clay_adjoint_strong_coupling_foundation (g : Gauge) :
    ∃ M : ℝ, 1 ≤ M ∧
      (3 ≤ g.d ∧ g.ca / 4 < lichnerowiczGap g ∧ 0 < afBetaSlope g ∧ hkCurvatureDrift g < 0) ∧
      (∀ n : ℕ, ZeroFree (Action.none g.G) (Torus.Lie.adjoint g) (Torus.haar g.G)
        (1 / (24000 * M)) (1 / (24000 * M)) n) ∧
      (∀ b : ℝ, 0 ≤ b → b ≤ strongCouplingRadius M →
        Test (table ((Torus.Lie.adjoint g).at b) (Torus.haar g.G)) 3) := by
  obtain ⟨M, hM1, hM⟩ := (Torus.Lie.adjoint g).bounded
  have hM_pos : 0 < M := one_pos.trans_le hM1
  obtain ⟨hgeom, hzf, hrig⟩ := clay_gauge_strong_coupling_foundation g (Torus.Lie.adjoint g) hM_pos hM
  exact ⟨M, hM1, hgeom, hzf, fun b hb0 hble => (hrig b hb0 hble).1⟩

def clayCutoffOfLadder (g : Gauge) (D : Action g.G) {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, Torus.reading D (Torus.haar g.G) k z ≤ 3 / 2000 →
      groupResponse D (Torus.haar g.G) k z ≤ C)
    {b a : ℝ} (hb : b ∈ Icc 0 B) (ha : 0 < a)
    {m n : ℕ} (hm : 1000 * b * C < m) (hn : 3 * rung m ≤ n) :
    Torus.Cutoff (Torus.haar g.G) where
  A := D.at b
  t := rung m
  n := n
  a := a
  ha := ha
  ht := rung_ge m
  hn := hn
  test := general_group_length_bound D hC marginal hb hm

theorem clay_mass_of_general_ladder {g : Gauge} {R : Reference g} (Q : Theory R)
    (D : Action g.G) {C : ℝ} (hC : 0 < C)
    (b B a : ℕ → ℝ) (m n : ℕ → ℕ)
    (hb : ∀ k, b k ∈ Icc 0 (B k)) (ha : ∀ k, 0 < a k)
    (hm : ∀ k, 1000 * b k * C < m k) (hn : ∀ k, 3 * rung (m k) ≤ n k)
    (marginal : ∀ k j : ℕ, ∀ z ∈ Icc 0 (B k), Torus.reading D (Torus.haar g.G) j z ≤ 3 / 2000 →
      groupResponse D (Torus.haar g.G) j z ≤ C)
    {s τ : ℝ}
    (hMatch : Torus.Match Q.sector (Final.tests Q)
      (fun k => clayCutoffOfLadder g D hC (marginal k) (hb k) (ha k) (hm k) (hn k)) s τ) :
    ∃ mass : ℝ, Final.AtMass Q mass ∧ Real.log (125 / 98) / τ ≤ mass :=
  Final.from_boxes Q hMatch

inductive UniversalGroupCompletion {g : Gauge} {R : Reference g} (Q : Theory R) : Prop

  | via_strip (S : Torus.Family (Torus.haar g.G)) (hS : S.Stable)
      (ℓ : ℝ) (hℓ : 0 < ℓ)
      (hMatch : ∀ (R₀ : ℝ), 0 < R₀ →
        ∃ (r : ℝ) (hr : 0 < r), R₀ ≤ r ∧
          ∀ (k₀ : ℕ) (test : ∀ k, Test (table (S.A (Real.log (rung (k + k₀) / r))) (Torus.haar g.G))
            (rung (k + k₀))),
          ∃ (n : ℕ → ℕ) (hn : ∀ k, 3 * rung (k + k₀) ≤ n k) (s : ℝ),
            Nonempty (Torus.Match Q.sector (Final.tests Q) (S.cutoff hr hℓ k₀ test n hn) s (2 * ℓ * r)))

  | via_paths (r a C ℓ : ℝ) (t₀ : ℕ)
      (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1) (hC : 0 < C) (h₀ : 3 ≤ t₀)
      (hMatch : ∀ (t : ℕ) (ht : 3 ≤ t),
        ∃ (D : Torus.Blocked (Torus.haar g.G) r a C ℓ t₀),
          ∀ (test : ∀ i, Test (table (D.A i) (Torus.haar g.G)) (D.m i * t)),
          ∃ (n : ℕ → ℕ) (hn : ∀ i, 3 * (D.m i * t) ≤ n i) (s : ℝ),
            Nonempty (Torus.Match Q.sector (Final.tests Q) (D.cutoff ht test n hn) s (2 * ℓ * t)))

  | via_ladder (D : Action g.G) (C : ℝ) (hC : 0 < C)
      (b B a : ℕ → ℝ) (m n : ℕ → ℕ)
      (hb : ∀ k, b k ∈ Icc 0 (B k)) (ha : ∀ k, 0 < a k)
      (hm : ∀ k, 1000 * b k * C < m k) (hn : ∀ k, 3 * rung (m k) ≤ n k)
      (marginal : ∀ k j : ℕ, ∀ z ∈ Icc 0 (B k), Torus.reading D (Torus.haar g.G) j z ≤ 3 / 2000 →
        groupResponse D (Torus.haar g.G) j z ≤ C)
      (s τ : ℝ)
      (hMatch : Nonempty (Torus.Match Q.sector (Final.tests Q)
        (fun k => clayCutoffOfLadder g D hC (marginal k) (hb k) (ha k) (hm k) (hn k)) s τ))

theorem clay_problem_three_tracks (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ Q : Theory (tables g), UniversalGroupCompletion Q) :
    Final.Problem tables := by
  refine Final.problem_of_boxes tables present fun g => ?_
  obtain ⟨Q, hcomp⟩ := build g
  rcases hcomp with
    ⟨S, hS, ℓ, hℓ, hMatch⟩ |
    ⟨r, a, C, ℓ, t₀, hr, ha, ha', hC, h₀, hMatch⟩ |
    ⟨D, C, hC, b, B, a, m, n, hb, ha, hm, hn, marginal, s, τ, hMatch⟩
  ·
    obtain ⟨R₀, hR₀, htests⟩ := hS.tests
    obtain ⟨r, hr, hRle, hM⟩ := hMatch R₀ hR₀
    obtain ⟨k₀, test⟩ := htests r hRle
    obtain ⟨n, hn, s, hM'⟩ := hM k₀ test
    exact ⟨Q, S.cutoff hr hℓ k₀ test n hn, s, 2 * ℓ * r, hM'⟩
  ·
    obtain ⟨t, ht, hblock⟩ := Torus.blocked_passes (Torus.haar g.G) (ℓ := ℓ) hr ha ha' hC h₀
    obtain ⟨D, hM⟩ := hMatch t ht
    obtain ⟨n, hn, s, hM'⟩ := hM (hblock D)
    exact ⟨Q, D.cutoff ht (hblock D) n hn, s, 2 * ℓ * t, hM'⟩
  ·
    exact ⟨Q, fun k => clayCutoffOfLadder g D hC (marginal k) (hb k) (ha k) (hm k) (hn k),
      s, τ, hMatch⟩

end YMMassGap.ClayTrack
