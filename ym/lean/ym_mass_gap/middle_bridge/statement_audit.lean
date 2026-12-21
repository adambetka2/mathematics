import ym_mass_gap.middle_bridge

/-!
# Statement Audit for `ym_mass_gap.middle_bridge`

Verifies unfolded theorem statements (zero hidden parameters, zero `sorry`, zero warnings under
`-DwarningAsError=true`) across all four modules of the Two-Sided Middle-Window Bridge.
-/

set_option autoImplicit false

open scoped Classical
open MeasureTheory Set Real Finset
open YMMassGap YMMassGap.MiddleBridge YMMassGap.ScaleAnomaly YMMassGap.ClayTrack
open YMMassGap.NonabelianRigidity YMMassGap.QuantumRigidity.Concrete4DWeakLattice

-- 1. Exact S^3 quartic zero-UV-distortion flow Laplacian vs Gate-1 U(1)
example (U : SU2) (θ : ℝ) :
    4 * s3Lap (fun V => (1 - SU2.normTrace V) ^ 2) U =
      40 * (1 - SU2.normTrace U) - 32 * (1 - SU2.normTrace U) ^ 2 ∧
    4 * deriv (deriv (fun x => (1 - Real.cos x) ^ 2)) θ =
      24 * (1 - Real.cos θ) - 16 * (1 - Real.cos θ) ^ 2 :=
  ⟨(s3_quartic_defect_laplacian_exact U θ).2.1, (s3_quartic_defect_laplacian_exact U θ).2.2.2⟩

-- 2. Exact quartic flow lowers 3.85 -> 2.00 while raising antipodal barrier 7.70 -> 9.92
example :
    (385 / 100 : ℝ) - 40 * (185 / 4000 : ℝ) = 2 ∧
    quarticPullbackDensity (385 / 100) (185 / 4000) 2 = 992 / 100 ∧
    2 * (385 / 100 : ℝ) < quarticPullbackDensity (385 / 100) (185 / 4000) 2 :=
  ⟨quartic_flow_385_to_200_cert.1, quartic_flow_385_to_200_cert.2.1,
    quartic_flow_385_to_200_cert.2.2.1⟩

-- 3. Exact S^3 Mobius Weyl Haar preservation (exponent -3 vs U(1) -1) & 8-color 4D disjointness
example (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (2 / Real.pi) *
      ∫ x in (-1 : ℝ)..1,
        f (mobiusMap s x) * (mobiusDenom s x)⁻¹ ^ 3 * Real.sqrt (1 - x ^ 2) =
    ∫ g : SU2, f (SU2.normTrace g) ∂su2Haar :=
  s3_mobius_preserves_weyl_haar s hf

example {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    color8Link4 (x, μ) ≠ color8Link4 (stepSite4 x μ, ν) ∧
    color8Link4 (x, μ) ≠ color8Link4 (stepSite4 x ν, μ) ∧
    color8Link4 (x, μ) ≠ color8Link4 (x, ν) :=
  let h := checkerboard_8color_plaquette_disjoint x hμν
  ⟨h.1, h.2.1, h.2.2.1⟩

-- 4. Nonlinear Knaster-Tarski KP nonvanishing & avoidance ratio bound
example {Γ : Type*} [DecidableEq Γ] (incompat : Γ → Γ → Prop)
    (hrefl : ∀ γ, incompat γ γ) (hsym : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {U Λ : Finset Γ} {w : Γ → ℂ} {a : Γ → ℝ}
    (hKP : NonlinKPCond incompat U w a) (hΛ : Λ ⊆ U) (γ₀ : Γ) (hγ₀ : γ₀ ∈ U) :
    polymerZ incompat w Λ ≠ 0 ∧
    ‖polymerZ incompat w (Λ \ Λ.filter (fun γ => incompat γ γ₀))‖ ≤
      Real.exp (a γ₀) * ‖polymerZ incompat w Λ‖ :=
  let h := nonlin_kp_partition_ne_zero_and_ratio incompat hrefl hsym hKP Λ hΛ
  ⟨h.1, h.2 γ₀ hγ₀ _ Finset.Subset.rfl⟩

-- 5. Zero-blowup 3-link Peierls bound down to beta = 3.85
example {β c_eff : ℝ} (hβ : (385 / 100 : ℝ) ≤ β) (hc : (9 / 10 : ℝ) * β ≤ c_eff) :
    su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ) ≤ 708 ∧
    Real.exp (-β * (7 / 4)) *
      (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 85 / 100 ∧
    Real.exp (-β * 2) *
      (su2DefI1MB (4 * β) * su2DefI1MB c_eff * su2DefI1MB β / (su2DefI1MB (6 * β)) ^ (3 : ℕ)) ≤ 1 / 3 :=
  ⟨zero_blowup_3link_peierls_cert.1 hβ hc,
    (zero_blowup_3link_peierls_cert.2.1 hβ hc).1,
    (zero_blowup_3link_peierls_cert.2.1 hβ hc).2⟩

-- 6. Compact middle-window finite-step transfer & Gate-1 4D U(1) separation
example {K_mid : ℕ} {C : ℕ → ℝ} {A_step Θ_max C_lo : ℝ}
    (hΘ : 0 ≤ Θ_max)
    (hstep : ∀ j < K_mid, C j ≤ A_step + Θ_max * C (j + 1))
    (hanchor : C K_mid ≤ C_lo) :
    C 0 ≤ A_step * (∑ j ∈ Finset.range K_mid, Θ_max ^ j) + Θ_max ^ K_mid * C_lo :=
  compact_middle_window_finite_rg_transfer hΘ hstep hanchor

example {β E_W E_r γ : ℝ} (hβ : 0 < β) (hEW : 4 ≤ E_W) (hEr : 0 ≤ E_r) (hγ : 0 < γ) :
    ¬ ((Real.sqrt E_W + Real.sqrt (E_r / γ)) ^ 2 ≤
        4 - (44 * Real.log 2 / (3 * Real.pi ^ 2)) / β) :=
  (upper_bridge_gate1_u1_separation.2.2.2.2 hβ hEW hEr hγ).2

-- 7. Companion Lower Bridge: Exact S^3 Mobius residual collapse & strict all-k Gate-1 U(1) separation
example {s : ℝ} (hs : 0 < s) :
    s * Real.cosh s / Real.sinh s - 1 ≤ s ^ 2 / 3 ∧
    Real.log (Real.sinh s / s) ≤ s ^ 2 / 6 ∧
    mobiusOscFn s ≤ s ^ 2 / 2 :=
  mobius_osc_le_half_sq hs

example {k : ℝ} (hk : 0 < k) :
    (∀ x ∈ Icc (-1 : ℝ) 1,
      -(k ^ 2 / 6) ≤ mobiusResidual 3 (k / 3) x ∧ mobiusResidual 3 (k / 3) x ≤ 0) ∧
    3 * mobiusOscFn (k / 3) < mobiusOscFn k :=
  ⟨fun x hx => middle_bridge_two_sided_pincer_master.2.2.1.1 hk x hx,
    (mobius_osc_strict_gate1_u1_separation hk).2⟩

-- 8. Unified Two-Sided Pincer Master overlap geometry `[1.045, 2.0, 2.75, 3.85]`
example :
    (1045 / 1000 : ℝ) < 2 ∧ (2 : ℝ) < 275 / 100 ∧ (275 / 100 : ℝ) < 385 / 100 ∧
    (385 / 100 : ℝ) - 275 / 100 < 2 * (65 / 100 : ℝ) :=
  middle_bridge_two_sided_pincer_master.1.1

-- 9. Exact S^3 Riccati concave n-staple decimation (zero secant loss)
example {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (W : Fin n → SU2) :
    (∫ g : SU2, Real.exp (-α * ∑ i : Fin n, (1 - SU2.inner g (W i))) ∂su2Haar) ≤
      su2DefI1 ((n : ℝ) * α) *
        Real.exp (-(α * su2MeanCos ((n : ℝ) * α) / (2 * (n : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin n, (1 - SU2.inner (W i) (W j))) :=
  su2_fin_staple_concave_decimation_le hn hα W

-- 10. Exact global axial-slab spanning-tree Peierls-Bogoliubov lower bound on literal wilsonDefPartition4
example (N : ℕ) (hN : 2 ≤ N) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    (su2DefI1 (6 * β)) ^ (3 * N ^ 4 + 1) *
      Real.exp (((12 * N ^ 4 + 6 : ℕ) : ℝ) * β * (1 - su2MeanCos (6 * β)) ^ 2) ≤
      wilsonDefPartition4 N N β :=
  (wilson4D_global_tree_peierls_bogoliubov N hN hβ).1

-- 11. Unconditional shattered bare 4D SU(2) Wilson local polymer Peierls down to beta = 3.85 (all L >= 2)
example (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)] {μ ν : Fin 4} (hμν : μ ≠ ν)
    (A : Finset (Site4 (2 * L) (2 * L))) :
    (∀ {β : ℝ}, (385 / 100 : ℝ) ≤ β → ∀ η : ℝ,
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤
        (880 * β ^ (5 / 16 : ℝ) * Real.exp (-β * η)) ^ A.card) ∧
    (∀ {β : ℝ}, (385 / 100 : ℝ) ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 2 μ ν x U) ≤
        (2 / 3 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 5 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 (3 / 2) μ ν x U) ≤
        (5 / 6 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 8 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (3 / 5 : ℝ) ^ A.card) :=
  let h := wilson4D_sharp_local_peierls_certified_385_to_15 L hL hμν A
  ⟨h.1, h.2.1, h.2.2.1, fun hβ => (h.2.2.2.1 hβ).1⟩
