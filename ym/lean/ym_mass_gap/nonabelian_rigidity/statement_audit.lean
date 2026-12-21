import ym_mass_gap.nonabelian_rigidity

noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory YMMassGap YMMassGap.NonabelianRigidity
open scoped BigOperators RealInnerProductSpace

section Pillar1_IRCFT

example {z : ℝ} (hz : 0 < z) : ShellFisher.VShell z < 6 :=
  ShellFisher.VShell_lt_six hz

example {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    ∃ ε > 0, ∀ t ∈ Set.Icc T₁ T₂,
      0 < IRCFTObstruction.swA ε t ∧
      IRCFTObstruction.swL ε t < 0 ∧
      IRCFTObstruction.swVm6 ε t < 0 :=
  IRCFTObstruction.seiberg_witten_finite_time_trap hT₁ hT

example {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    (∀ c < IRCFTObstruction.swA ε T, ∃ t > T, c < IRCFTObstruction.swL ε t) ∧
    (∀ c < IRCFTObstruction.swXbar ε T, ∃ t > T, c < IRCFTObstruction.swVm6 ε t) :=
  IRCFTObstruction.seiberg_witten_L_spike hε hT

end Pillar1_IRCFT

section Pillar2_SU2SpectralGap

example {κ varH meanH : ℝ} (hκ : 0 ≤ κ)
    (hpoin : SU2SpectralGap.su2GapLower κ * varH ≤ 1 - varH - meanH ^ 2) :
    Real.sqrt (varH / SU2SpectralGap.su2GapLower κ) ≤ 1 / (2 * Real.sqrt 3) ∧
    Real.sqrt (varH / SU2SpectralGap.su2GapLower κ) ≤
      4 / Real.sqrt ((7 + 3 * κ) * (11 + 3 * κ)) :=
  SU2SpectralGap.su2_interaction_ratio_le hκ hpoin

example {κ : ℝ} (hκ : 0 ≤ κ) :
    2 - κ < SU2SpectralGap.su2GapLower κ ∧
    (2 ≤ κ → 2 - κ ≤ 0 ∧ 3 < SU2SpectralGap.su2GapLower κ) :=
  SU2SpectralGap.su2_beats_bakry_emery hκ

end Pillar2_SU2SpectralGap

section Pillar3_Wilson4D_And_RG

example (a b c : SU2) {ξ η : Fin 4 → ℝ} (hξ : euclidSq ξ ≤ 1) (hη : euclidSq η ≤ 1) :
    |SU2.qmul (SU2.qmul a.1 ξ) (SU2.qmul b.1 (SU2.qmul η c.1)) 0| ≤ 1 :=
  su2_plaquette_mixed_hessian_le a b c hξ hη

example {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : GlauberL2System E H) {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1)
    (hC_row : ∀ e, ∑ d : E, S.C e d ≤ γ) (x : H) :
    S.var x ≤ (1 / (S.ρ * (1 - γ))) * ∑ e : E, (S.gNorm e x) ^ 2 :=
  S.glauber_poincare_uniform hγ_nn hγ_lt hC_row x

example {L T : ℕ} [NeZero L] [NeZero T]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9)
    (S : GlauberL2System (Link4 L T) H) (hρ : S.ρ = 3)
    (hC : ∀ e f, S.C e f = wilson4DMatrix (su2Coeff β / 4) e f) (x : H) :
    S.var x ≤ (1 / (3 * (1 - 3 * Real.sqrt 3 * β))) * ∑ e : Link4 L T, (S.gNorm e x) ^ 2 :=
  wilson4D_su2_poincare_uniform hβ0 hβ1 S hρ hC x

example {β : ℝ} (hβ : Feedback.Good β) :
    Feedback.rate β < su2Rate4D β :=
  su2Rate4D_gt_feedback_rate hβ

example :
    (1 / 72 : ℝ) < 1 / 18 ∧
    (1 / 18 : ℝ) < Real.sqrt 2 / 18 ∧
    Real.sqrt 2 / 18 < 1 / 12 ∧
    (1 / 12 : ℝ) < 19 / 100 ∧
    (19 / 100 : ℝ) < Real.sqrt 3 / 9 ∧
    Real.sqrt 3 / 9 < 247 / 1000 ∧
    (247 / 1000 : ℝ) < Real.sqrt 3 / 7 ∧
    Real.sqrt 3 / 7 < Real.sqrt 3 / 6 ∧
    Real.sqrt 3 / 6 < Real.sqrt 3 / 4 ∧
    (Real.sqrt 3 / 9) / (Real.sqrt 2 / 18) = Real.sqrt 6 ∧
    (Real.sqrt 3 / 9) / (1 / 18 : ℝ) = 2 * Real.sqrt 3 ∧
    (Real.sqrt 3 / 9) / (1 / 12 : ℝ) = 4 * Real.sqrt 3 / 3 :=
  su2_threshold_hierarchy

example {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    {r : ℕ → ℕ} {β_eff : ℕ → ℝ} {β_target ℓ_star : ℝ}
    (hβt_pos : 0 < β_target) (hβt_lt : β_target < Real.sqrt 3 / 9)
    (hℓ_pos : 0 < ℓ_star)
    (hβ_pos : ∀ k, 0 < β_eff k) (hβ_le : ∀ k, β_eff k ≤ β_target)
    (hPhysScale : ∀ k, ((2 : ℝ) ^ (r k)) * a k ≤ ℓ_star)
    (hBlockedGap : ∀ k, ∀ x : OSHilbert (D k), ⟪x, osVac (D k)⟫ = 0 →
      ⟪x, (osTransfer (D k))^[2 ^ (r k)] x⟫ ≤
        Real.exp (-(su2Rate4D (β_eff k))) * ‖x‖ ^ 2) :
    0 < su2Rate4D β_target / ℓ_star ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (su2Rate4D β_target / ℓ_star) :=
  multiscale_rg_continuum_mass_gap hScale hβt_pos hβt_lt hℓ_pos hβ_pos hβ_le hPhysScale hBlockedGap

example {κ : ℝ} (hκ : 0 < κ) (φ : ℝ) :
    Real.sqrt (su2CPerp κ * (Real.cos φ ^ 2 * su2IFull κ + Real.sin φ ^ 2 * su2CPerp κ)) ≤
      su2CPerp κ ∧
    su2CPerp κ < 1 / 4 :=
  su2_b4_beckmann_all_angle_le_quarter hκ φ

example {κ x : ℝ} (hκ : 0 < κ) (hx1 : -1 < x) (hx2 : x < 1) :
    1 - su2MeanCos κ ≤ su2TildeA κ x ∧ su2TildeA κ x ≤ 1 - su2MeanCos κ * x :=
  su2TildeA_enclosure hκ hx1 hx2

example :
    (∫ x in (-1 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2)) / su2Z1 0 = 1 / 4 ∧
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) / su2Z1 0 = 3 / 4 ∧
    (1 / 4 : ℝ) / Real.sqrt (3 / 4) = 1 / (2 * Real.sqrt 3) ∧
    (1 / 4 : ℝ) < 1 / (2 * Real.sqrt 3) :=
  su2_l2_vs_chordal_w1_separation

example {L T : ℕ} [NeZero L] [NeZero T]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 2 / 9)
    (S : GlauberW1System (Link4 L T) H) (hρ : S.ρ = 3)
    (hC : ∀ e f, S.C e f = wilson4DMatrix (su2ChordalCoeff β / 4) e f)
    (x : H) :
    S.var x ≤ (1 / su2ChordalPoincareGap4D β) * ∑ e : Link4 L T, (S.gNorm e x) ^ 2 :=
  wilson4D_su2_chordal_poincare_uniform hβ0 hβ1 S hρ hC x

example {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 2 / 7)
    (S : GlauberW1System E H) (hρ : S.ρ = 3)
    (hRow : ∀ e : E, ∑ d : E, S.C e d ≤ 14 * su2ChordalCoeff β)
    (x : H) :
    S.var x ≤ (1 / (3 * (1 - 7 * β / 2))) * ∑ e : E, (S.gNorm e x) ^ 2 :=
  temporal_gauge_4d_su2_chordal_poincare_uniform hβ0 hβ1 S hρ hRow x

example {L T : ℕ} [NeZero L] [NeZero T]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 2 / 9)
    (S : GlauberW1System (Link4 L T) H) (hρ : S.ρ = 3)
    (hC : ∀ e f, S.C e f = wilson4DMatrix (su2ChordalCoeff β / 4) e f)
    (A B : Finset (Link4 L T)) {R k : ℕ}
    (ha : ∀ e ∈ A, Feedback.dist e.1.2.2.2 ≤ R)
    (hd : ∀ e ∈ B, k ≤ Feedback.dist e.1.2.2.2)
    (F G : H)
    (hF_supp : ∀ e, e ∉ A → S.lip e F = 0)
    (hG_dep : ∀ e, e ∉ B → S.cond e G = G) :
    |S.cov F G| ≤
      (Feedback.cap (su2ChordalCoeff β) R / Real.sqrt (su2ChordalPoincareGap4D β)) *
        (∑ e ∈ A, S.lip e F) * ‖S.center G‖ * Real.exp (-(su2ChordalRate4D β) * (k : ℝ)) :=
  wilson4D_su2_chordal_cov_decay hβ0 hβ1 S hρ hC A B ha hd F G hF_supp hG_dep

example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 2 / 7) :
    0 < 14 * su2ChordalCoeff β ∧ 14 * su2ChordalCoeff β < 1 :=
  temporal_gauge_4d_su2_chordal_contraction hβ0 hβ1

example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9) :
    su2Rate4D β < su2ChordalRate4D β :=
  su2ChordalRate4D_gt_su2Rate4D hβ0 hβ1

example {κ : ℝ} (hκ : 0 < κ) :
    κ / Real.sqrt (16 + (4 / 3) * κ ^ 2) ≤ su2MeanCos κ :=
  su2MeanCos_cubic_lower hκ

example {s : ℝ} (hs : 0 < s) :
    HasDerivAt su2Psi (su2Psi1 s) s ∧
    HasDerivAt su2Psi1 (su2Psi2 s) s ∧
    HasDerivAt su2Psi2 (su2Psi3 s) s :=
  ⟨hasDerivAt_su2Psi hs, hasDerivAt_su2Psi1 hs, hasDerivAt_su2Psi2 hs⟩

example {s : ℝ} (hs : 0 < s) :
    (0 < su2Psi1 s ∧ su2Psi1 s ≤ 1 / 8) ∧
    (-(1 / 192) ≤ su2Psi2 s ∧ su2Psi2 s ≤ 0) ∧
    (-(1 / 3072) ≤ su2Psi3 s ∧ su2Psi3 s ≤ 1 / 1152) ∧
    |su2Psi3 s| ≤ 1 / 1152 :=
  ⟨su2Psi1_bounds hs, su2Psi2_bounds hs, su2Psi3_bounds hs, abs_su2Psi3_le hs⟩

example {s h2 d_par d_perp : ℝ}
    (hs : 0 < s) (hh0 : 0 ≤ h2) (hhs : h2 ≤ s) (hd : d_par ^ 2 + d_perp ^ 2 = 1) :
    (su2Psi1 s + 2 * h2 * su2Psi2 s) ^ 2 * d_par ^ 2 + (su2Psi1 s) ^ 2 * d_perp ^ 2 ≤
      (su2Psi1 s) ^ 2 ∧
    (su2Psi1 s) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
  su2_opposite_sign_cancellation hs hh0 hhs hd

example {β s s₀ : ℝ} (hs : 0 ≤ s) (hs₀ : 0 ≤ s₀) (hdiff : |s - s₀| ≤ 10 * β ^ 2) :
    -(25 / 96 : ℝ) * β ^ 4 ≤ su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ∧
    su2Psi s - su2Psi s₀ - su2Psi1 s₀ * (s - s₀) ≤ 0 :=
  su2Psi_vmf_oscillation_bound hs hs₀ hdiff

example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 73 / 200) :
    su2Block5Contraction β < 1 :=
  su2Block5Contraction_lt_one_at_73_200 hβ0 hβ1

example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) :
    su2Block7Contraction β < 1 :=
  su2Block7Contraction_lt_one_at_31_100 hβ0 hβ1

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T) (e₀ : Link4 L T) :
    ∀ a ∈ parallelSatellites6 e₀, ∀ b ∈ parallelSatellites6 e₀,
      a ≠ b → Disjoint (incidentPlaqs4 a) (incidentPlaqs4 b) :=
  parallelSatellites6_pairwise_noninteracting hL hT e₀

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T) (e₀ : Link4 L T) :
    (incidentPlaqs4 e₀ \ (parallelSatellites6 e₀).biUnion incidentPlaqs4).card = 0 ∧
    (∑ a ∈ parallelSatellites6 e₀,
      ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
        (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).card) = 90 ∧
    (∑ a ∈ parallelSatellites6 e₀,
      ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
        (plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).card) = 12 ∧
    (∀ b ∈ block7Links e₀, ∀ qp ∈ incidentPlaqs4 b, ∀ f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2,
      torusDist f.1.2.2.2 e₀.1.2.2.2 ≤ 2) :=
  block7_exact_combinatorics hL hT e₀

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T) {e₀ : Link4 L T}
    (hsp : e₀.2 ≠ 3) :
    (∑ qp ∈ (incidentPlaqs4 e₀ \ (parallelSatellites4 e₀).biUnion incidentPlaqs4),
      ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀}).filter fun f => f.2 ≠ 3).card) = 2 ∧
    (∑ a ∈ parallelSatellites4 e₀,
      ∑ qp ∈ (incidentPlaqs4 a \ incidentPlaqs4 e₀),
        ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {a}).filter fun f => f.2 ≠ 3).card) = 44 ∧
    (∑ a ∈ parallelSatellites4 e₀,
      ∑ qp ∈ (incidentPlaqs4 a ∩ incidentPlaqs4 e₀),
        ((plaqLinks4 qp.1 qp.2.1 qp.2.2 \ {e₀, a}).filter fun f => f.2 ≠ 3).card) = 8 ∧
    (∀ b ∈ block5Links e₀, ∀ qp ∈ incidentPlaqs4 b, ∀ f ∈ plaqLinks4 qp.1 qp.2.1 qp.2.2,
      torusDist f.1.2.2.2 e₀.1.2.2.2 ≤ 1) :=
  block5_exact_temporal_gauge_combinatorics hL hT hsp

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) (hD_nn : 0 ≤ D_max)
    (B : Finset (Link4 L T)) (hB : B.Nonempty)
    (C_blk : Link4 L T → Link4 L T → ℝ) (hC_nn : ∀ e f, 0 ≤ C_blk e f)
    (hC_supp : ∀ e f, 2 < torusDist e.1.2.2.2 f.1.2.2.2 → C_blk e f = 0)
    (hC_row : ∀ e, ∑ f : Link4 L T, C_blk e f ≤ su2Block7Contraction β)
    (Δ : Link4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : Link4 L T, C_blk e f * Δ f) :
    0 < Real.log (1 / su2Block7Contraction β) / 2 ∧
    (∀ e : Link4 L T, Δ e ≤ D_max * (su2Block7Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e / 2)) ∧
    (∀ e : Link4 L T, Δ e ≤ (D_max / su2Block7Contraction β) *
      Real.exp (-(Real.log (1 / su2Block7Contraction β) / 2) *
        (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e : ℝ))) :=
  isotropic_4d_su2_block7_exponential_decay hL hT hβ0 hβ1 hD_nn B hB C_blk hC_nn hC_supp
    hC_row Δ hΔ_nn hΔ_bd hDLR

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 73 / 200) (hD_nn : 0 ≤ D_max)
    (B : Finset (SpatialLink4 L T)) (hB : B.Nonempty)
    (C_blk : SpatialLink4 L T → SpatialLink4 L T → ℝ) (hC_nn : ∀ e f, 0 ≤ C_blk e f)
    (hC_supp : ∀ e f, 1 < torusDist e.1.1.2.2.2 f.1.1.2.2.2 → C_blk e f = 0)
    (hC_row : ∀ e, ∑ f : SpatialLink4 L T, C_blk e f ≤ su2Block5Contraction β)
    (Δ : SpatialLink4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : SpatialLink4 L T, C_blk e f * Δ f) :
    0 < Real.log (1 / su2Block5Contraction β) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ D_max * (su2Block5Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e)) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ (D_max / su2Block5Contraction β) *
      Real.exp (-(Real.log (1 / su2Block5Contraction β)) *
        (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e : ℝ))) :=
  temporal_gauge_4d_su2_block5_exponential_decay hL hT hβ0 hβ1 hD_nn B hB C_blk hC_nn hC_supp
    hC_row Δ hΔ_nn hΔ_bd hDLR

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ e₀ f : Link4 L T, 0 ≤ su2Block7Matrix β e₀ f) ∧
    (∀ e₀ f : Link4 L T, f ∈ block7Links e₀ → su2Block7Matrix β e₀ f = 0) ∧
    (∀ e₀ f : Link4 L T, 2 < torusDist e₀.1.2.2.2 f.1.2.2.2 → su2Block7Matrix β e₀ f = 0) ∧
    (∀ e₀ : Link4 L T, ∑ f : Link4 L T, su2Block7Matrix β e₀ f = su2Block7Contraction β) :=
  su2Block7Matrix_props hL hT hβ

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ e₀ f : SpatialLink4 L T, 0 ≤ su2Block5Matrix β e₀ f) ∧
    (∀ e₀ f : SpatialLink4 L T, f.1 ∈ block5Links e₀.1 → su2Block5Matrix β e₀ f = 0) ∧
    (∀ e₀ f : SpatialLink4 L T, 1 < torusDist e₀.1.1.2.2.2 f.1.1.2.2.2 → su2Block5Matrix β e₀ f = 0) ∧
    (∀ e₀ : SpatialLink4 L T, ∑ f : SpatialLink4 L T, su2Block5Matrix β e₀ f = su2Block5Contraction β) :=
  su2Block5Matrix_props hL hT hβ

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 31 / 100) (hD_nn : 0 ≤ D_max)
    (B : Finset (Link4 L T)) (hB : B.Nonempty)
    (Δ : Link4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : Link4 L T, su2Block7Matrix β e f * Δ f) :
    0 < Real.log (1 / su2Block7Contraction β) / 2 ∧
    (∀ e : Link4 L T, Δ e ≤ D_max * (su2Block7Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e / 2)) ∧
    (∀ e : Link4 L T, Δ e ≤ (D_max / su2Block7Contraction β) *
      Real.exp (-(Real.log (1 / su2Block7Contraction β) / 2) *
        (distToFinset (fun u v => torusDist u.1.2.2.2 v.1.2.2.2) B hB e : ℝ))) :=
  isotropic_4d_su2_block7_concrete_decay hL hT hβ0 hβ1 hD_nn B hB Δ hΔ_nn hΔ_bd hDLR

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 4 ≤ L) (hT : 4 ≤ T)
    {β D_max : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 73 / 200) (hD_nn : 0 ≤ D_max)
    (B : Finset (SpatialLink4 L T)) (hB : B.Nonempty)
    (Δ : SpatialLink4 L T → ℝ) (hΔ_nn : ∀ e, 0 ≤ Δ e) (hΔ_bd : ∀ e, Δ e ≤ D_max)
    (hDLR : ∀ e, 0 < distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e →
      Δ e ≤ ∑ f : SpatialLink4 L T, su2Block5Matrix β e f * Δ f) :
    0 < Real.log (1 / su2Block5Contraction β) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ D_max * (su2Block5Contraction β) ^
      (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e)) ∧
    (∀ e : SpatialLink4 L T, Δ e ≤ (D_max / su2Block5Contraction β) *
      Real.exp (-(Real.log (1 / su2Block5Contraction β)) *
        (distToFinset (fun u v => torusDist u.1.1.2.2.2 v.1.1.2.2.2) B hB e : ℝ))) :=
  temporal_gauge_4d_su2_block5_concrete_decay hL hT hβ0 hβ1 hD_nn B hB Δ hΔ_nn hΔ_bd hDLR

example :
    ((1 / 32 : ℝ) / (1 / 192) = 6) ∧
    ((1 / 2 : ℝ) / (1 / 4) = 2) ∧
    ((1 / 4 : ℝ) / (1 / 8) = 2) ∧
    (1 < u1Block7Contraction (4 / 25)) ∧
    (1 < u1Block7Contraction (19 / 100)) ∧
    (1 < u1Block5Contraction (19 / 100)) ∧
    ((19 / 100 : ℝ) < 101 / 100) ∧
    (su2Block7Contraction (31 / 100) < 1) ∧
    (su2Block5Contraction (73 / 200) < 1) :=
  u1_parallel_block_breaks_well_below_coulomb

end Pillar3_Wilson4D_And_RG
