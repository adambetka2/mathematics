import MassGap.Assembly

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Gromov.Quantum.Transfer
open scoped ContDiff RealInnerProductSpace
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Final
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum YMMassGap.SelfRotor
open YMMassGap.Vacuum.Assembly YMMassGap.SelfRotor.Assembly
open YMMassGap.ContinuumTarget.Assembly YMMassGap.Assembly

example {S : Spectrum} {t h : ℝ} (P : Vacuum.Prediction S t)
    (ht : S.cut < t) (hh : 0 < h) (hM : 0 < S.M t) :
    h ^ 2 * (second S t / S.D t) ^ 2 /
      (3 * (S.M t + 2 * h * (second S t / S.D t) + h ^ 2 * (third S t / S.D t))) ≤
      S.M t - P.rate h :=
  Prediction.gap_lower P ht hh hM

example {S : Spectrum} (live : S.Excited)
    (E : Experiment S) {t : ℝ} (p : ∀ n, Vacuum.Prediction (E.cutoff n) t)
    {spacing : ℕ → ℝ} {δ α : ℝ} (ht : S.cut < t) (hα : 0 < α)
    (hk : Tendsto E.κ atTop atTop)
    (hsched : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ E.κ n / 2 ∧ α ≤ E.κ n * spacing n ^ 2)
    (hfreq : ∃ᶠ n in atTop,
      0 ≤ E.split.bend n t + E.split.vacuum n t + (E.κ n / 2 - δ) * (p n).rate (spacing n)) :
    let s := second S t / S.N t
    δ ≤ s - (α / 6) * s ^ 2 ∧ s - (α / 6) * s ^ 2 ≤ 3 / (2 * α) :=
  prediction_time_quadratic_bound live E p ht hα hk hsched hfreq

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (test : F.PredictionTest p spacing δ)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0) :
    let Γ := (Vacuum.detector S h).edge
    δ ≤ Γ - (α / 6) * Γ ^ 2 ∧ Γ - (α / 6) * Γ ^ 2 ≤ 3 / (2 * α) :=
  PredictionTest.quadratic_bound F p hα hk hα_ev test hx h

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (test : F.PredictionTest p spacing δ)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0) :
    (Vacuum.detector S h).edge < 6 / α :=
  PredictionTest.edge_lt_of_pos F p hδ hα hk hα_ev test hx h

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (hunb : ∀ M : ℝ, ∃ x, ∃ _ : x ∈ F.probes, ∃ h : S.center x ≠ 0,
      M ≤ (Vacuum.detector S h).edge) :
    ¬ F.PredictionTest p spacing δ :=
  PredictionTest.no_unbounded_probes F p hδ hα hk hα_ev hunb

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions)
    {spacing : ℕ → ℝ} (δ : ℝ)
    (hk : Tendsto F.κ atTop atTop)
    (hdiv : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop atTop)
    (hex : ∃ x ∈ F.probes, S.center x ≠ 0) :
    ¬ F.PredictionTest p spacing δ :=
  PredictionTest.not_of_divergent F p δ hk hdiv hex

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ δ' : ℝ}
    (hsurv : F.Survives δ) (hδ'_nn : 0 ≤ δ') (hδ' : δ' < δ)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2)
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop (𝓝 0)) :
    F.PredictionTest p spacing δ' :=
  PredictionTest.of_survives_of_linear_zero F p hsurv hδ'_nn hδ' hpos hlin

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S)
    {spacing : ℕ → ℝ} (δ : ℝ)
    (h0 : Tendsto spacing atTop (𝓝 0))
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop atTop)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0)
    (hvar : ∀ᶠ t : ℝ in atTop,
      (Vacuum.detector S h).M t ^ 2 <
        second (Vacuum.detector S h) t / (Vacuum.detector S h).D t) :
    ¬ F.PredictionTest (adversarialPredictions F) spacing δ :=
  PredictionTest.not_of_adversarial_linear_divergent F δ h0 hlin hx h hvar

example {d : ℕ} (L : MetricLieAlg d) {cA : ℝ} (hcA : HasAdjointCasimir L cA) (v : Vec d) :
    (∑ i : Fin d, ∑ j : Fin d, (euclInner (L.bracket (eVec i) (eVec j)) v) ^ 2) / 4 =
      cA / 4 * euclInner v v :=
  adjoint_commutator_norm_sq_quarter L hcA v

example (v : Vec 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, (euclInner (su2.bracket (eVec i) (eVec j)) v) ^ 2) / 4 =
      (1 / 2 : ℝ) * euclInner v v :=
  su2_commutator_norm_sq_quarter v

example (v : Vec 8) :
    (∑ i : Fin 8, ∑ j : Fin 8, (euclInner (YMMassGap.su3.bracket (eVec i) (eVec j)) v) ^ 2) / 4 =
      (3 / 4 : ℝ) * euclInner v v :=
  su3_commutator_norm_sq_quarter v

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : Fin 5 → E) (m₂ m₃ : Fin 5 → ℝ)
    (hgauss : v 0 = -(∑ r : Fin 5, u r))
    (hm₂ : ∀ i, 0 < m₂ i) (hm₂0 : m₂ 0 = 1) (hbudget₂ : ∑ i : Fin 4, m₂ i.succ ≤ 5)
    (hm₃ : ∀ r, 0 < m₃ r) (hbudget₃ : ∑ r : Fin 5, m₃ r ≤ 7) :
    ‖∑ i : Fin 5, v i‖ ^ 2 ≤
      (47 / 8 : ℝ) * ((∑ i : Fin 5, ‖v i‖ ^ 2 / m₂ i) + ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r) :=
  three_layer_step_seven v u m₂ m₃ hgauss hm₂ hm₂0 hbudget₂ hm₃ hbudget₃

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : Fin 5 → E) (m₂ m₃ : Fin 5 → ℝ)
    (hgauss : v 0 = -(∑ r : Fin 5, u r))
    (hm₂ : ∀ i, 0 < m₂ i) (hm₂0 : m₂ 0 = 1) (hbudget₂ : ∑ i : Fin 4, m₂ i.succ ≤ 5)
    (hm₃ : ∀ r, 0 < m₃ r) (hbudget₃ : ∑ r : Fin 5, m₃ r ≤ 6) :
    ‖∑ i : Fin 5, v i‖ ^ 2 ≤
      (41 / 7 : ℝ) * ((∑ i : Fin 5, ‖v i‖ ^ 2 / m₂ i) + ∑ r : Fin 5, ‖u r‖ ^ 2 / m₃ r) :=
  three_layer_step_six v u m₂ m₃ hgauss hm₂ hm₂0 hbudget₂ hm₃ hbudget₃

example {S : Spectrum} {E : Experiment S}
    (G : Vacuum.Geometry E) (live : S.Excited) {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (hk : Tendsto E.κ atTop atTop)
    (htight : ∀ n t, S.cut < t → G.incident n t ≤ γ * G.disjoint n t)
    (δ : ℝ) :
    ¬ G.Test δ :=
  Geometry.obstructed_of_tighter_outer G live hγ0 hγ6 hk htight δ

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (G : F.Blocks)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (hk : Tendsto F.κ atTop atTop)
    (htight : ∀ x hx h n t, 0 < t → (G x hx h).incident n t ≤ γ * (G x hx h).disjoint n t)
    (hex : ∃ v : H, S.center v ≠ 0) (δ : ℝ) :
    ¬ F.GaussTest G δ :=
  Family.gauss_obstructed F G hγ0 hγ6 hk htight hex δ

example {A : ℕ → Spectrum} {S : Spectrum} {κ : ℕ → ℝ} {cA γ t : ℝ}
    (R : Refinement A S) (B : SplitG A κ cA)
    (live : S.Excited) (ht : S.cut < t) (hk : Tendsto κ atTop atTop)
    (hgauss : ∀ n, ((γ + 1) / (6 * γ)) * cA * κ n * (A n).M t ≤ B.bend n t)
    {r : ℝ} (hr : -(((γ + 1) / (6 * γ)) * cA) < r) :
    ∀ᶠ n in atTop,
      ((cA / 4) * κ n * (A n).M t + B.vacuum n t) / (κ n * (A n).M t) < r :=
  SplitG.bakry_emery_obstructed R B live ht hk hgauss hr

example {A : ℕ → Spectrum} {S : Spectrum} {κ : ℕ → ℝ} {cA t : ℝ}
    (R : Refinement A S) (B : SplitG A κ cA)
    (live : S.Excited) (ht : S.cut < t) (hcA : 0 < cA) (hk : Tendsto κ atTop atTop)
    (hgauss : ∀ n, (55 / 282 : ℝ) * cA * κ n * (A n).M t ≤ B.bend n t) :
    ∀ᶠ n in atTop,
      ((cA / 4) * κ n * (A n).M t + B.vacuum n t) / (κ n * (A n).M t) < -(55 / 564 : ℝ) * cA :=
  SplitG.bakry_emery_negative_seven R B live ht hcA hk hgauss

example {S : Spectrum} (E : Experiment S) (χ : ℕ → ℝ → ℝ)
    (hχ : ∀ n t, (E.cutoff n).cut < t → 0 ≤ E.split.bend n t + χ n t) (δ : ℝ) :
    (Experiment.mk E.cutoff E.κ E.refinement (shiftSplit E.split χ hχ)).Survives δ ↔
      E.Survives δ :=
  shiftSplit_survives_iff E χ hχ δ

example {A : ℕ → Spectrum} {S : Spectrum} {κ : ℕ → ℝ} {cA t : ℝ}
    (R : Refinement A S) (B : SplitG A κ cA)
    (ht : S.cut < t) (hcA : 0 < cA) (hM : 0 < S.M t) (hk : Tendsto κ atTop atTop) :
    ∀ᶠ n in atTop, B.vacuum n t < -((cA / 8) * κ n * S.M t) :=
  orbit_vacuum_negative R B ht hcA hM hk

example (d_sp : ℕ) (hd : 0 < d_sp) :
    (-1 : ℝ) + 2 / (d_sp : ℝ) = 0 ↔ d_sp = 2 :=
  submersion_uv_coeff_zero_iff d_sp hd

example {K : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    SelfRotor.Matches K c ↔ Tendsto K atTop (𝓝 c) :=
  matches_iff_tendsto hc

example {a : ℕ → ℝ} {x : ℝ} :
    SelfRotor.Seen a x ↔ Tendsto a atTop (𝓝 x) :=
  seen_iff_tendsto

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} {d : ℝ} (hd : 0 ≤ d) :
    (∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ a : ℕ → ℝ, SelfRotor.Seen a ⟪y, A x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d) ↔ ‖A‖ ≤ d :=
  odd_test_iff_opNorm hd

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) (x : H) (Δ : ℝ) :
    SelfRotor.Drops (fun t _ => SelfRotor.diag S x t) Δ ↔ S.Sparse x Δ :=
  drops_exact_iff_sparse S x Δ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y z v w : H) (mag : ℝ) (ward : ⟪y, w⟫ + ⟪z, v⟫ = 8 * mag) :
    ⟪y, v⟫ - mag = adjointPair y z v w :=
  adjoint_energy y z v w mag ward

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} (F : Fields g S) :
    ∃ A : H2 →L[ℂ] H, LocallyTotal A ∧
      ∀ k : ℕ, ∃ (c : ℝ) (w : H), 0 < c ∧ w ∈ states F.Φ F.vacuum ∧ A (e2 k) = (c : ℂ) • w :=
  exists_baire_locallyTotal F

example : ∃ U : Set H2, Dense U ∧
    (∀ u ∈ U, ∃ Δ : ℝ, 0 < Δ ∧ gap0Sector.Sparse (gap0Sector.center u) Δ) ∧
    ∀ Δ : ℝ, ¬ gap0Sector.HasGap Δ :=
  gap0Sector_dense_meagre_sparse

example : ∃ (A : H2 → H2), Continuous A ∧ ¬ IsMeagre (Set.univ : Set H2) ∧
    (∀ u : H2, gap0Sector.Sparse (gap0Sector.center (A u)) 1) ∧
    ∀ Δ : ℝ, ¬ gap0Sector.HasGap Δ :=
  gap0Sector_not_locallyTotal_counterexample

example : ∃ P : Set H2, Dense (Submodule.span ℂ P : Set H2) ∧
    (∀ y ∈ P, Periods.loss gap0Sector y 1 (0 + 1) ≤
      Real.exp (-(1 / 2 : ℝ) * 1) * Periods.loss gap0Sector y 1 0) ∧
    ∀ Δ : ℝ, ¬ gap0Sector.HasGap Δ :=
  gap0Sector_dense_span_periods_counterexample

example : ∃ f : ℕ → ℕ × ℕ → ℝ,
    (∀ n k : ℕ, ∑ j ∈ Finset.range n, f j (k, k) = 0) ∧ ¬ Axis.CutoffMean f :=
  cutoffMean_diagonal_counterexample

example : ∃ (D : ℕ → ℕ) (Z : ThermalBridge.Run) (k A : ℕ) (β : ℕ → ℕ → ℝ) (Φ v : ℝ → ℝ) (B C : ℝ),
    ThermalBridge.Wilson.Calibrated D Z k A β Φ v B C ∧
      (∀ p N, β p N = 0) ∧ (∀ p N a b c d, Z p N a b c d = 0) :=
  trivial_calibrated_zero

example (g : Gauge) :
    ∃ (count : ℕ → ℕ) (output : (d : ℕ) → Fin (count d) → g.Label),
      (∀ d j, (output d j).dim = d) ∧
      (∀ (A : g.Label), ∃ c : (d : ℕ) → Fin (count d) → ℝ,
        ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x, A.val (g.jet P x) =
          ∑ d ∈ Finset.range (A.dim + 1), ∑ j, c d j * (output d j).val (g.jet P x)) :=
  exists_finite_label_span g

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    (htraceless : ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
      ∑ i : Index, sign i * (T.B i i).val (g.jet P x) = 0) :
    ¬ T.TraceLaw :=
  Stress.traceless_impossible T htraceless

example (g : Gauge) (c : ℝ) (Λ : Lorentz) (i j : Index) (J : g.Jet) :
    (belinfantePlusTrace g c i j).val (g.pull Λ J) =
      ∑ k : Index, ∑ l : Index,
        Λ.L (eVec i) k * Λ.L (eVec j) l * (belinfantePlusTrace g c k l).val J :=
  belinfantePlusTrace_tensor g c Λ i j J

example (g : Gauge) (c : ℝ) (J : g.Jet) :
    ∑ i : Index, sign i * (belinfantePlusTrace g c i i).val J =
      4 * c * (curvatureSq g).val J :=
  belinfantePlusTrace_trace g c J

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} (F : Fields g S) (Λ : Lorentz) (y : H) :
    S.law (F.V Λ y) = (S.law y).map Λ.L :=
  Fields.law_boost F Λ y

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} (F : Fields g S) (M : ℝ) :
    ∃ (z : H) (hz : S.center z ≠ 0), M ≤ (Vacuum.detector S hz).edge :=
  Fields.unbounded_edge F M

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run}
    (link : ∀ h ∈ Final.thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h)
    (hD_lim : Tendsto (fun N : ℕ => (D N : ℝ)) atTop atTop)
    {K σ : ℝ} (hσ_pos : 0 < σ)
    (hD_ratio : ∀ᶠ N in atTop, (D (N + 1) : ℝ) ≤ K * (D N : ℝ))
    {b : ℕ → ℕ → ℝ} {bStar : ℕ → ℝ}
    (hb_le : ∀ᶠ p in atTop, ∀ᶠ N in atTop, b p N ≤ σ * Real.log (D N))
    (hcross : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t → b p N ≤ bStar t →
      ThermalBridge.defect (Z p N) t ≤ 1 / 1000) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, bStar t ≤ (σ + ε) * Real.log t :=
  crossing_slope_le Q hd link hD_lim hσ_pos hD_ratio hb_le hcross

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {a : A} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ThermalBridge.Run}
    (link : ∀ h ∈ Final.thermalSteps D Z, ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h)
    (hD_lim : Tendsto (fun N : ℕ => (D N : ℝ)) atTop atTop)
    {K σ τ : ℝ} (hσ_pos : 0 < σ) (hτ_nn : 0 ≤ τ)
    (hD_ratio : ∀ᶠ N in atTop, (D (N + 1) : ℝ) ≤ K * (D N : ℝ))
    {b : ℕ → ℕ → ℝ} {bStar : ℕ → ℝ}
    (hb_le : ∀ᶠ p in atTop, ∀ᶠ N in atTop,
      b p N ≤ σ * Real.log (D N) + τ * Real.log (Real.log (D N)))
    (hcross : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t → b p N ≤ bStar t →
      ThermalBridge.defect (Z p N) t ≤ 1 / 1000) :
    ∃ L : ℝ, ∀ᶠ t : ℕ in atTop,
      bStar t ≤ σ * Real.log t + τ * Real.log (Real.log t) + L :=
  crossing_twoloop_obstruction Q hd link hD_lim hσ_pos hτ_nn hD_ratio hb_le hcross

example {b C : ℝ} {Φ v : ℝ → ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Icc 0 b))
    (hcross : ∃ᶠ n : ℕ in atTop, ThermalBridge.Wilson.high ≤ ThermalBridge.Wilson.P n b) :
    ¬ ∀ᶠ n : ℕ in atTop, ThermalBridge.Wilson.Control n b C v :=
  no_control_of_finite_crossing hC hb hd hm hcross

example : Nonempty ContinuumTarget.Gauge := ContinuumTarget.Assembly.nonempty_gauge

example : ∀ I : Submodule ℝ (Vec 3),
    (∀ v w, w ∈ I → su2.bracket v w ∈ I) → I = ⊥ ∨ I = ⊤ :=
  ContinuumTarget.Assembly.su2_simple

example : ∀ I : Submodule ℝ (Vec 8),
    (∀ v w, w ∈ I → YMMassGap.su3.bracket v w ∈ I) → I = ⊥ ∨ I = ⊤ :=
  su3_simple

example {g : Gauge} {R : Reference g} (Q : Theory R) (F : Vacuum.Family Q.sector)
    (p : F.Predictions) {spacing : ℕ → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hk : Tendsto F.κ atTop atTop)
    (hα_ev : ∀ᶠ n in atTop, α ≤ F.κ n * spacing n ^ 2)
    (hprobes : ∀ z : Q.H, z ∈ F.probes) :
    ¬ F.PredictionTest p spacing δ :=
  theory_predictionTest_obstructed_of_univ Q F p hδ hα hk hα_ev hprobes

example {g : Gauge} {R : Reference g} (Q : Theory R) (F : Vacuum.Family Q.sector)
    (p : F.Predictions) {spacing : ℕ → ℝ} (δ : ℝ)
    (hk : Tendsto F.κ atTop atTop)
    (hdiv : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop atTop) :
    ¬ F.PredictionTest p spacing δ :=
  theory_predictionTest_obstructed_of_divergent Q F p δ hk hdiv

example {g : Gauge} {R : Reference g} (Q : Theory R) (F : Vacuum.Family Q.sector)
    (G : F.Blocks) {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ < 6)
    (hk : Tendsto F.κ atTop atTop)
    (htight : ∀ x hx h n t, 0 < t → (G x hx h).incident n t ≤ γ * (G x hx h).disjoint n t)
    (δ : ℝ) :
    ¬ F.GaussTest G δ :=
  theory_gaussTest_obstructed Q F G hγ0 hγ6 hk htight δ

example (tables : (g : Gauge) → Reference g)
    (build : ∀ a : Gauge, ∃ V : Theory (tables a), ∃ F : Vacuum.Family V.sector,
      ∃ δ > 0, F.Survives δ) :
    Final.Problem tables :=
  problem_of_vacuum_discharged_nonempty tables build
