import ym_mass_gap.quantum_rigidity

noncomputable section
set_option autoImplicit false

open Set Real Filter Topology Finset MeasureTheory Matrix
open scoped RealInnerProductSpace BigOperators Matrix

namespace StatementAudit

/-! ## 1. General `su(N)` Lie Algebra vs. Abelian `u(1)` -/

section SUNAlgebraAudit
open Gromov.Physics Gromov.Physics.YangMills YMMassGap YMMassGap.QuantumRigidity

example {N : ℕ} (hN : 2 ≤ N) (a b : Fin (N ^ 2 - 1)) :
    matInner (suNGen N hN a) (suNGen N hN b) = if a = b then 1 else 0 :=
  suNGen_orthonormal hN a b

example {N : ℕ} (hN : 2 ≤ N) (i j k l : Fin N) :
    (∑ a : Fin (N ^ 2 - 1), suNGen N hN a i j * suNGen N hN a k l) =
      (-1 / 2 : ℂ) * ((if i = l ∧ j = k then (1 : ℂ) else 0) -
        (1 / (N : ℂ)) * (if i = j ∧ k = l then (1 : ℂ) else 0)) :=
  suN_completeness hN i j k l

example {N : ℕ} (hN : 2 ≤ N) :
    (∑ a : Fin (N ^ 2 - 1), suNGen N hN a * suNGen N hN a) =
      (-(((N : ℂ) ^ 2 - 1) / (2 * (N : ℂ)))) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  suN_fundCasimir hN

example {N : ℕ} (hN : 2 ≤ N) (Y : Matrix (Fin N) (Fin N) ℂ) (htr : Matrix.trace Y = 0) :
    (∑ a : Fin (N ^ 2 - 1), suNGen N hN a * Y * suNGen N hN a) =
      (1 / (2 * (N : ℂ))) • Y :=
  suN_adjoint_sandwich hN Y htr

example (N : ℕ) (hN : 2 ≤ N) :
    HasAdjointCasimir (suN N hN) (N : ℝ) :=
  suN_hasAdjointCasimir N hN

example (N : ℕ) (hN : 2 ≤ N) :
    ∃ u v : Vec (N ^ 2 - 1), (suN N hN).bracket u v ≠ 0 :=
  suN_nonabelian N hN

example (N : ℕ) (hN : 2 ≤ N) (I : Submodule ℝ (Vec (N ^ 2 - 1)))
    (hideal : ∀ u : Vec (N ^ 2 - 1), ∀ v ∈ I, (suN N hN).bracket u v ∈ I) :
    I = ⊥ ∨ I = ⊤ :=
  suN_simple N hN I hideal

example : HasAdjointCasimir su2Alg 2 := su2Alg_casimir
example : HasAdjointCasimir su3Alg 3 := su3Alg_casimir
example : HasAdjointCasimir su4Alg 4 := su4Alg_casimir

example (I : Submodule ℝ (Vec 15))
    (hideal : ∀ u : Vec 15, ∀ v ∈ I, su4Alg.bracket u v ∈ I) :
    I = ⊥ ∨ I = ⊤ :=
  su4Alg_simple I hideal

example (X Y : Vec 1) : u1Alg.bracket X Y = 0 := u1Alg_abelian X Y
example : HasAdjointCasimir u1Alg 0 := u1Alg_hasAdjointCasimir
example (cA : ℝ) : 0 < beta04D cA ↔ 0 < cA := beta04D_pos_iff cA
example : stripWidth4D 4 = 11 / (12 * Real.pi) := stripWidth4D_su4
example : stripWidth4D 0 = 0 := stripWidth4D_u1_zero

end SUNAlgebraAudit

/-! ## 2. General-`G` Vacuum Geometry, 4D Gauss Law, Rosetta Stone, Virial & `U(1)` Contrast -/

section GeneralVacuumAudit
open Gromov.Physics Gromov.Physics.YangMills YMMassGap
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum YMMassGap.Vacuum.Magnetic
open YMMassGap.ContinuumTarget YMMassGap.QuantumRigidity

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A}
    (frame : LieFrame L C) (hcas : HasAdjointCasimir L cA) (f : A) :
    C.avg (C.H f * C.H f) =
      lieBending C f + (cA / 4) * C.avg (grad C.X f f) - 2 * ∑ i, C.mixed f i :=
  frame.balance hcas f

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {N : ℕ} (hN : 2 ≤ N)
    {C : Core (LieAxis Link (N ^ 2 - 1)) A}
    (frame : LieFrame (suN N hN) C) (f : A) :
    C.avg (C.H f * C.H f) =
      lieBending C f + ((N : ℝ) / 4) * C.avg (grad C.X f f) - 2 * ∑ i, C.mixed f i :=
  frame.suN_balance hN f

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {C : Core (LieAxis Link 15) A} (frame : LieFrame su4Alg C) (f : A) :
    C.avg (C.H f * C.H f) =
      lieBending C f + C.avg (grad C.X f f) - 2 * ∑ i, C.mixed f i :=
  frame.su4_balance f

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {C : Core (LieAxis Link 1) A} (frame : LieFrame u1Alg C) (f : A) :
    C.avg (C.H f * C.H f) = lieBending C f - 2 * ∑ i, C.mixed f i :=
  frame.u1_balance f

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V L : Type*} [Fintype V] [Fintype L]
    (a : V → Fin 6 → Fin 6 → E) (j : V → Fin 6 → E)
    (s : V → Fin 6 → Fin 5 → E) (v : L → Fin 5 → E) (m : L → Fin 5 → ℝ)
    (anti : ∀ x i k, a x i k = -a x k i) (row : ∀ x i, ∑ k, a x i k = j x i)
    (hm : ∀ l i, 0 < m l i) (budget : ∀ l, ∑ i, m l i ≤ 6)
    {cA A F Q D : ℝ}
    (casimir : ∑ x, ∑ i, ‖j x i‖ ^ 2 = (cA / 2) * Q)
    (diagonal : ∑ x, ∑ i, ‖∑ k, s x i k‖ ^ 2 = 2 * D)
    (adjacent : (∑ x, ∑ i, ∑ k, ‖a x i k‖ ^ 2) + (∑ x, ∑ i, ∑ k, ‖s x i k‖ ^ 2) = A)
    (columns : ∑ l, ‖∑ k, v l k‖ ^ 2 = A)
    (disjoint : (∑ l, ∑ k, ‖v l k‖ ^ 2 / m l k) ≤ F) :
    (7 * cA / 36) * Q + (7 / 15) * D ≤ A + F :=
  general_gauss_incidence a j s v m anti row hm budget casimir diagonal adjacent columns disjoint

example {cA κ Q D₀ A₁ F V R : ℝ}
    (stars : (cA / 6) * Q + (2 / 5) * D₀ ≤ A₁) (outer : A₁ ≤ 6 * F)
    (balance : R = κ ^ 2 * (D₀ + A₁ + F + (cA / 4) * Q) + V) :
    (4 * cA / 9) * (κ ^ 2 * Q) + (22 / 15) * (κ ^ 2 * D₀) + V ≤ R :=
  general_gauss_total stars outer balance

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]
    (h : ι → E) (J : ι → E →ₗ[ℝ] E) (hskew : ∀ i x y, ⟪x, J i y⟫ = -⟪J i x, y⟫)
    (hgauss : ∑ i : ι, h i = 0) :
    ∑ i : ι, ∑ j : ι, ⟪h i, J i (h j) - J j (h j)⟫ = 0 :=
  gauss_forced_skew_cancellation h J hskew hgauss

example {cA : ℝ} {S : Spectrum} {A : ℕ → Spectrum} {κ X : ℝ → ℝ}
    (W : Stress S X) (R : Refinement A S) (B : GeneralSplit cA A (fun n => κ n)) :
    (∀ t, S.cut < t → Tendsto (fun n => B.corrected n t) atTop (𝓝 (W.total t))) ∧
    Tendsto W.total atTop (𝓝 (S.edge ^ 2)) :=
  B.rosetta_bridge W R

example {cA : ℝ} {S : Spectrum} {A : ℕ → Spectrum} {κ : ℕ → ℝ}
    (R : Refinement A S) (B : GeneralSplit cA A κ)
    {t : ℝ} (ht : S.cut < t) (hk : Tendsto κ atTop atTop) :
    Tendsto (fun n => (B.bend n t + B.vacuum n t) / κ n) atTop (𝓝 (-(cA / 4) * S.M t)) :=
  B.compensation R ht hk

example {cA : ℝ} {S : Spectrum} {A : ℕ → Spectrum} {κ : ℕ → ℝ}
    (R : Refinement A S) (B : GeneralSplit cA A κ)
    {t : ℝ} (hcA : 0 < cA) (ht : S.cut < t) (hm : 0 < S.M t) (hk : Tendsto κ atTop atTop) :
    ∀ᶠ n in atTop, B.vacuum n t < -(cA / 8) * (κ n * S.M t) :=
  B.vacuum_negative R hcA ht hm hk

example {cA : ℝ} {S : Spectrum} (E : GeneralExperiment cA S) (live : S.Excited) {δ : ℝ} :
    E.Survives δ ↔ δ ≤ S.edge :=
  E.survives_iff live

example {cA : ℝ} {g : YMMassGap.ContinuumTarget.Gauge}
    {R : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory R)
    (F : GeneralFamily cA Q.sector) (p : F.Predictions) {spacing : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (test : F.PredictionTest p spacing δ) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  F.from_prediction Q p hδ test

example {cA : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : GeneralFamily cA S) (p : F.Predictions) {spacing : ℕ → ℝ} {δ α : ℝ}
    (hδ : 0 < δ) (test : F.PredictionTest p spacing δ)
    (small : Tendsto spacing atTop (𝓝 0))
    (scale : ∀ b : ℝ, b < α → ∀ᶠ n in atTop, b ≤ (cA / 2) * F.κ n * spacing n ^ 2)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0) :
    δ + α * (detector S h).edge ^ 2 / 6 ≤ (detector S h).edge :=
  F.spacing_penalty p hδ test small scale hx h

example {N : ℕ} (hN : 2 ≤ N) {b hess_e grad_e : ℝ} (hb : 0 ≤ b) (hhess : 0 ≤ hess_e)
    (wAvg : Fin 4 → ℝ) (hw : ∀ p, wAvg p ≤ 1)
    (hvirial : hess_e + grad_e / 2 = (fundCasimir N / 2) * b * ∑ p : Fin 4, wAvg p) :
    hess_e + grad_e / 2 ≤ ((N : ℝ) ^ 2 - 1) / (N : ℝ) * b ∧
    grad_e ≤ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * b :=
  suN_virial_bound hN hb hhess wAvg hw hvirial

example (κ : ℕ → ℝ) (k : ℝ) (hk : 0 < k) :
    let S : Spectrum :=
      { μ := Measure.dirac k
        edge := k
        cut := 0
        cut_nonneg := le_rfl
        nonneg := hk.le
        lower := by simp
        thick := fun b hb => by
          rw [Measure.dirac_apply' _ measurableSet_Iic]
          simp [hb.le]
        finite := fun t _ => integrable_dirac (by simp) }
    ∃ B : GeneralSplit 0 (fun _ => S) κ,
      (∀ n t, 0 < t → B.bend n t = 0) ∧
      (∀ n t, 0 < t → B.vacuum n t = k ^ 2) ∧
      (∀ n t, 0 < t → 0 ≤ B.vacuum n t) :=
  u1_gaussian_massless_contrast κ k hk

end GeneralVacuumAudit

/-! ## 3. Exact All-`SU(N)` Two-Plaquette Orientation-Rearrangement Theorem -/

section RearrangementAudit
open YMMassGap.QuantumRigidity.VacuumRearrangement

example {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ} (hu : u ≠ 0) : 0 < gInner N u u :=
  gramSU_pos_def hN hu

example {N : ℝ} (hN : N ≠ 0) : (energySU N)ᵀ = energySU N :=
  energySU_symm hN

example {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    energyQuad N u =
      (3 * (N ^ 2 - 1) / (2 * N ^ 3)) *
        (u 0 + u 2 / (2 * N ^ 2) + u 3 / (2 * N ^ 2)) ^ 2 +
      (2 * (N ^ 2 - 1) / N ^ 3) *
        (u 1 + 5 * u 2 / (8 * N ^ 2) - 5 * u 3 / (8 * N ^ 2)) ^ 2 +
      ((N ^ 2 - 1) * (32 * N ^ 2 - 37) / (32 * N ^ 7)) *
        (u 2 + 13 * u 3 / (32 * N ^ 2 - 37)) ^ 2 +
      ((N ^ 2 - 1) * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
        (2 * N ^ 7 * (32 * N ^ 2 - 37))) * u 3 ^ 2 :=
  energySU_quad_ldl hN u

example {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ} (hu : u ≠ 0) : 0 < energyQuad N u :=
  energySU_pos_def hN hu

example {N : ℝ} (hN : 2 ≤ N) : gInner N (sourceSU N) eP = 0 := source_orth_p hN
example {N : ℝ} (hN : 2 ≤ N) : gInner N (sourceSU N) eQ = 0 := source_orth_qI hN
example {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) : saving N u ≤ BFree N := saving_le_BFree hN u
example {N : ℝ} (hN : 2 ≤ N) : saving N (vFree N) = BFree N := saving_vFree hN

example {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ} (hu : gInner N u eP = 0) :
    saving N u ≤ BJointReal N :=
  saving_le_BJointReal hN hu

example {N : ℝ} (hN : 2 ≤ N) : saving N (vJointReal N) = BJointReal N := saving_vJointReal hN

example {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ}
    (hp : gInner N u eP = 0) (hq : gInner N u eQ = 0) :
    saving N u ≤ BJointFull N :=
  saving_le_BJointFull hN hp hq

example {N : ℝ} (hN : 2 ≤ N) : saving N (vJointFull N) = BJointFull N := saving_vJointFull hN
example {N : ℝ} (hN : 2 ≤ N) : BJointReal N / BFree N = ratioReal N := BJointReal_div_BFree hN
example {N : ℝ} (hN : 2 ≤ N) : BJointFull N / BFree N = ratioFull N := BJointFull_div_BFree hN
example : ratioReal 2 = 39 / 40 ∧ ratioFull 2 = 39 / 40 := su2_ratios
example : ratioReal 3 = 11781 / 11890 ∧ ratioFull 3 = 43197 / 43600 := su3_ratios
example : ratioReal 4 = 4697 / 4720 ∧ ratioFull 4 = 61061 / 61364 := su4_ratios

example {N : ℝ} (hN : 2 ≤ N) :
    (39 : ℝ) / 40 ≤ ratioFull N ∧ ratioFull N ≤ ratioReal N ∧ ratioReal N < 1 :=
  universal_rearrangement_hierarchy hN

example {N : ℝ} (hN : 2 < N) : ratioFull N < ratioReal N := ratioFull_lt_ratioReal hN
example : Tendsto ratioFull atTop (𝓝 1) := ratioFull_tendsto_one
example : Tendsto ratioReal atTop (𝓝 1) := ratioReal_tendsto_one

example (X Y X' Y' : ℂ) (hX : X' = X) (hY : Y' = Y) :
    X' * star Y' = X * star Y ∧ X' * Y' = X * Y :=
  u1_relative_holonomy_rigid X Y X' Y' hX hY

end RearrangementAudit

/-! ## 4. Exact Reciprocal Rigidity–Flexibility Law & 4D Mass-Shell / Trace-Anomaly Rigidity -/

section ReciprocalAudit
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.ReciprocalRigidity
open Gromov.Quantum.RigidityFeedback.TraceFeedbackODE

example {S : Spectrum} (h : S.Excited) {t : ℝ} (ht : S.cut < t) : 0 ≤ spectralVar S t :=
  spectralVar_nonneg h ht

example {S : Spectrum} (h : S.Excited) {t : ℝ} (ht : S.cut < t) (hv : 0 < spectralVar S t) :
    relFlex S t = 1 / (4 * (infAngularRigidity S t) ^ 2) :=
  relFlex_eq_inv_four_sq_infAngularRigidity h ht hv

example {S : Spectrum} (h : S.Excited) {T u : ℝ} (hT : S.cut < T) (hTu : T ≤ u) :
    1 / S.M u - 1 / S.M T = ∫ t in T..u, relFlex S t :=
  reciprocal_conservation_law h hT hTu

example {S : Spectrum} (h : S.Excited) {T I : ℝ} (hT : S.cut < T) (hI : 0 ≤ I)
    (hbdd : ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) :
    0 < (1 / S.M T + I)⁻¹ ∧ (1 / S.M T + I)⁻¹ ≤ S.edge :=
  reciprocal_gap_lower h hT hI hbdd

example {S : Spectrum} (h : S.Excited) {T : ℝ} (hT : S.cut < T) (hedge : 0 < S.edge) :
    Tendsto (fun u => ∫ t in T..u, relFlex S t) atTop (𝓝 (1 / S.edge - 1 / S.M T)) :=
  reciprocal_integral_tendsto h hT hedge

example {S : Spectrum} (h : S.Excited) {T : ℝ} (hT : S.cut < T) :
    0 < S.edge ↔ ∃ I : ℝ, ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I :=
  reciprocal_gap_iff h hT

example {cA : ℝ} {S : Spectrum} (E : GeneralExperiment cA S)
    (h : S.Excited) {T I : ℝ} (hT : S.cut < T) (hI : 0 ≤ I)
    (hbdd : ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) :
    E.Survives ((1 / S.M T + I)⁻¹) :=
  reciprocal_implies_general_survives E h hT hI hbdd

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hrec : ∀ x, ∀ _hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := detector Q.sector h
      ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
        (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧
        δ ≤ (1 / S.M T + I)⁻¹) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  reciprocal_family_mass_gap Q F hδ hrec

example {f R : ℝ → ℝ} {T I : ℝ} (hT : 0 < T) (hfT : 0 < f T) (hI : 0 ≤ I)
    (hderiv : ∀ t ≥ T, HasDerivAt f ((f t - R t) / t) t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < f s) →
      IntervalIntegrable (fun t => R t / f t ^ 2) volume T u ∧
      ∫ t in T..u, R t / f t ^ 2 ≤ I) :
    (∀ t ≥ T, 0 < f t) ∧ (∀ t ≥ T, t / (T / f T + I) ≤ f t) :=
  reciprocal_ode_trapping hT hfT hI hderiv hInt

example {D D1 D2 K F : ℝ → ℝ} {T₀ T I : ℝ}
    (h : TotalStressData D D1 D2 K T₀) (hT₀ : T₀ < T)
    (hxT : 0 < TotalStressData.x D D1 T) (hI : 0 ≤ I)
    (hF_ge : ∀ t ≥ T, TotalStressData.V D D1 D2 t - 6 ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TotalStressData.x D D1 s) →
      IntervalIntegrable (fun t => (TotalStressData.V D D1 D2 t - 6) /
        TotalStressData.x D D1 t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TotalStressData.x D D1 t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TotalStressData.x D D1 t ^ 2 ≤ I) :
    (∀ t ≥ T, 0 < TotalStressData.x D D1 t) ∧
    (∀ t ≥ T, t / (T / TotalStressData.x D D1 T + I) ≤ TotalStressData.x D D1 t) ∧
    (∀ Γ : ℝ,
      Tendsto (fun t => TotalStressData.x D D1 t / t) atTop (𝓝 Γ) →
      0 < (TotalStressData.x D D1 T / T) / (1 + (TotalStressData.x D D1 T / T) * I) ∧
      (TotalStressData.x D D1 T / T) / (1 + (TotalStressData.x D D1 T / T) * I) ≤ Γ) :=
  total_stress_reciprocal_rigidity h hT₀ hxT hI hF_ge hInt

example {D C X J F : ℝ → ℝ} {T₀ T I_A : ℝ}
    (h : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hAT : 0 < TraceFeedbackData.A D C T) (hI : 0 ≤ I_A)
    (hF_ge : ∀ t ≥ T, TraceFeedbackData.L D C X J t ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
      IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TraceFeedbackData.A D C t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TraceFeedbackData.A D C t ^ 2 ≤ I_A) :
    (∀ t ≥ T, 0 < TraceFeedbackData.A D C t) ∧
    (∀ t ≥ T, t / (T / TraceFeedbackData.A D C T + I_A) ≤ TraceFeedbackData.A D C t) ∧
    (∀ Γ : ℝ,
      (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
        TraceFeedbackData.Y D C J t - 6) →
      Tendsto (fun t => (TraceFeedbackData.Y D C J t - 6) / t) atTop (𝓝 Γ) →
      0 < (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
            (1 + (TraceFeedbackData.A D C T / T) * I_A) ∧
      (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
            (1 + (TraceFeedbackData.A D C T / T) * I_A) ≤ Γ) :=
  trace_feedback_reciprocal_rigidity h hT₀ hAT hI hF_ge hInt

example {cA : ℝ} {S : Spectrum} (E : GeneralExperiment cA S) (live : S.Excited)
    {D C X J F : ℝ → ℝ} {T₀ T I_A : ℝ}
    (hcut : S.cut ≤ T₀) (hD_eq : ∀ t > T₀, D t = S.D t)
    (hTF : TraceFeedbackData D C X J T₀) (hT₀ : T₀ < T)
    (hAT : 0 < TraceFeedbackData.A D C T) (hI : 0 ≤ I_A)
    (hF_ge : ∀ t ≥ T, TraceFeedbackData.L D C X J t ≤ F t)
    (hInt : ∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
      IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
        TraceFeedbackData.A D C t ^ 2) volume T u ∧
      IntervalIntegrable (fun t => F t / TraceFeedbackData.A D C t ^ 2) volume T u ∧
      ∫ t in T..u, F t / TraceFeedbackData.A D C t ^ 2 ≤ I_A)
    (hrel : ∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
      TraceFeedbackData.Y D C J t - 6) :
    (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
        (1 + (TraceFeedbackData.A D C T / T) * I_A) ≤ S.edge ∧
    E.Survives ((5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
        (1 + (TraceFeedbackData.A D C T / T) * I_A)) :=
  trace_reciprocal_implies_general_survives E live hcut hD_eq hTF hT₀ hAT hI hF_ge hInt hrel

example {μ₁ μ₂ w T : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hw : 0 < w) :
    let D : ℝ → ℝ := fun t => Real.exp (-μ₁ * t) + w * Real.exp (-μ₂ * t)
    let M : ℝ → ℝ := fun t => (μ₁ * Real.exp (-μ₁ * t) + μ₂ * w * Real.exp (-μ₂ * t)) / D t
    let Var : ℝ → ℝ := fun t =>
      w * Real.exp (-(μ₁ + μ₂) * t) * (μ₂ - μ₁) ^ 2 / (D t) ^ 2
    let Tstar : ℝ := Real.log w / (μ₂ - μ₁)
    (∀ t, 0 < M t) ∧
    Var Tstar = (μ₂ - μ₁) ^ 2 / 4 ∧
    (∀ t, HasDerivAt (fun s => 1 / M s) (Var t / (M t) ^ 2) t) ∧
    Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop (𝓝 (1 / μ₁ - 1 / M T)) :=
  two_mass_crossover_witness hμ₁ hμ hw

example {T : ℝ} (hT : 0 < T) :
    let M : ℝ → ℝ := fun t => 8 / t
    let Var : ℝ → ℝ := fun t => 8 / t ^ 2
    (∀ t > 0, HasDerivAt M (-Var t) t) ∧
    (∀ t > 0, M t / (2 * Real.sqrt (Var t)) = Real.sqrt 2) ∧
    (∀ t > 0, Var t / (M t) ^ 2 = 1 / 8) ∧
    (∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 = (u - T) / 8) ∧
    Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop ∧
    Tendsto M atTop (𝓝 0) :=
  maxwell_reciprocal_diverges hT

example {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    let M : ℝ → ℝ := fun t => Real.sqrt (a / t)
    let Var : ℝ → ℝ := fun t => Real.sqrt (a / t) / (2 * t)
    (∀ t > 0, HasDerivAt M (-Var t) t) ∧
    (∀ t > 0, Var t / (M t) ^ 2 = 1 / (2 * Real.sqrt a * Real.sqrt t)) ∧
    Tendsto (fun t => Var t / (M t) ^ 2) atTop (𝓝 0) ∧
    (∀ u ≥ T, ∫ t in T..u, Var t / (M t) ^ 2 = (Real.sqrt u - Real.sqrt T) / Real.sqrt a) ∧
    Tendsto (fun u => ∫ t in T..u, Var t / (M t) ^ 2) atTop atTop ∧
    Tendsto M atTop (𝓝 0) :=
  gapless_sqrt_reciprocal_diverges ha hT

end ReciprocalAudit

/-! ## 5. All-`SU(N)` `ℤ_N` Paired-Flux Thermal Rigidity & Full `S₄` Invariance -/

section ZNFluxAudit
open YMMassGap.QuantumRigidity.ZNFluxThermal
open Gromov.Quantum.FluxPair Gromov.Quantum.RigidityFeedback.FluxPairSharp

example (N : ℕ) [NeZero N] (a : Fin 3 → ZMod N) :
    (∑ k : Fin 3 → ZMod N, znPhase N (znDot a k)) = if a = 0 then ((N : ℂ) ^ 3) else 0 :=
  zn_orth_3d N a

example (N : ℕ) [NeZero N] (Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ) :
    znPaired N Z =
      (1 / (N : ℂ) ^ 6) *
        ∑ m : Fin 3 → ZMod N, ∑ k : Fin 3 → ZMod N,
          ∑ m' : Fin 3 → ZMod N, ∑ k' : Fin 3 → ZMod N,
            znPhase N (znWedge m k m' k') * ((Z m k : ℂ) * (Z m' k' : ℂ)) :=
  znPaired_eq_twist_sum N Z

example (N : ℕ) [NeZero N] (Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ)
    (m k : Fin 3 → ZMod N) :
    (∑ e : Fin 3 → ZMod N, znPhase N (-znDot e k) * znSector N Z m e) = (Z m k : ℂ) :=
  znSector_fourier_inversion N Z m k

example (N : ℕ) [NeZero N] {Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (htime : ∀ m k, Z m (-k) = Z m k) (m e : Fin 3 → ZMod N) :
    (znSector N Z m e).im = 0 :=
  znSector_real_of_time_refl N htime m e

example (N : ℕ) [NeZero N] {Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (hcc : ∀ m k, Z (-m) (-k) = Z m k) :
    (znPaired N Z).im = 0 :=
  znPaired_real_of_charge_conj N hcc

example {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4)) (p p' : (Fin 3 → R) × (Fin 3 → R)) :
    ringWedge (s4Act σ p) (s4Act σ p') = (Equiv.Perm.sign σ : ℤ) • ringWedge p p' :=
  ringWedge_s4Act σ p p'

example (N : ℕ) [NeZero N] {Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (hcc : ∀ m k, Z (-m) (-k) = Z m k) (σ : Equiv.Perm (Fin 4)) :
    znPaired N (fun m k => Z (s4Act σ (m, k)).1 (s4Act σ (m, k)).2) = znPaired N Z :=
  zn_paired_s4_invariance N hcc σ

example :
    Fintype.card (Fin 3 → ZMod 2) = 8 ∧
    Fintype.card (Fin 3 → ZMod 3) = 27 ∧
    Fintype.card (Fin 3 → ZMod 4) = 64 :=
  su2_su3_su4_sector_counts

example (N : ℕ) [NeZero N] (sec : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ) :
    (∑ m : Fin 3 → ZMod N, ∑ e : Fin 3 → ZMod N, sec m e * sec e m) =
      sec 0 0 ^ 2 + znOverlapSum N sec :=
  znPaired_real_decomp N sec

example (N : ℕ) [NeZero N] {u v : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (hu : ∀ m e, 0 ≤ u m e) (hv : ∀ m e, 0 ≤ v m e) (hd : ∀ m e, v m e ≤ u m e ^ 2) :
    znOverlapSum N v ≤ (znOverlapSum N u) ^ 2 :=
  zn_overlap_square N hu hv hd

example (N : ℕ) [NeZero N] (Nbox Rbox : Boxes) (c : ℕ → ℕ → ℕ → ℝ)
    (hLaw : Gromov.Quantum.FluxPair.Law Nbox Rbox c)
    (rN : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hrN : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ i, 0 ≤ rN a b d i)
    (hN_sum : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      HasSum (fun i => rN a b d i ^ t) (Nbox a b d t - 1))
    (sec : ℕ → ℕ → ℕ → (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℕ → ℝ)
    (rSec : ℕ → ℕ → ℕ → (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℕ → ℝ)
    (hrSec : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ m e i, 0 ≤ rSec a b d m e i)
    (hSec_sum : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → ∀ m e,
      HasSum (fun i => rSec a b d m e i ^ t) (sec a b d m e t))
    (hR_eq : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      Rbox a b d t = znOverlapSum N (fun m e => sec a b d m e t)) :
    ConvexLaw Nbox Rbox c :=
  zn_convex_law_of_spectral N Nbox Rbox c hLaw rN hrN hN_sum sec rSec hrSec hSec_sum hR_eq

end ZNFluxAudit

/-! ## 6. All-`SU(N)` 4D Schwinger–Dyson Non-Freezing Floor & Unified Bridge -/

section BridgeAudit
open YMMassGap.Bending YMMassGap.Vacuum
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.ThermalVacuumBridge
open Gromov.Quantum.FluxPair Gromov.Quantum.RigidityFeedback.FluxPairSharp
open Gromov.Quantum.RigidityFeedback.TraceFeedbackODE

example {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    (2 : ℂ) • hermDefect U - (antiHermPart U)ᴴ * antiHermPart U = hermDefect U * hermDefect U :=
  unitary_defect_identity U hU1 hU2

example {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    ThermalVacuumBridge.hsNormSq (antiHermPart U) +
      ThermalVacuumBridge.hsNormSq (hermDefect U) =
      2 * ((N : ℝ) - (Matrix.trace U).re) :=
  unitary_hs_defect_eq U hU1 hU2

example {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    ThermalVacuumBridge.hsNormSq (antiHermPart U) ≤ 2 * ((N : ℝ) - (Matrix.trace U).re) :=
  unitary_antiherm_hs_le_defect U hU1 hU2

example {N : ℕ} (hN : 2 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    (∑ a : Fin (N ^ 2 - 1), ((Matrix.trace (suNGen N hN a * U)).re) ^ 2) ≤
      (N : ℝ) - (Matrix.trace U).re :=
  suN_transverse_sq_le_defect hN U hU1 hU2

example {N : ℕ} (hN : 2 ≤ N) (U : Fin 6 → Matrix (Fin N) (Fin N) ℂ)
    (hU1 : ∀ j, (U j)ᴴ * U j = 1) (hU2 : ∀ j, U j * (U j)ᴴ = 1) :
    (∑ a : Fin (N ^ 2 - 1),
      (∑ j : Fin 6, (1 / (N : ℝ)) * (Matrix.trace (suNGen N hN a * U j)).re) ^ 2) ≤
      (6 / (N : ℝ)) * ∑ j : Fin 6, (1 - (1 / (N : ℝ)) * (Matrix.trace (U j)).re) :=
  suN_six_plaquette_transverse_bound hN U hU1 hU2

example {N : ℕ} (hN : 2 ≤ N) {β w_avg Δ_N : ℝ} (hβ : 0 ≤ β)
    (hsd : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_avg = β * Δ_N)
    (hbd : Δ_N ≤ (36 / (N : ℝ)) * (1 - w_avg)) :
    ((N : ℝ) ^ 2 - 1) / (12 * β + ((N : ℝ) ^ 2 - 1)) ≤ 1 - w_avg :=
  suN_4d_nonfreezing hN hβ hsd hbd

example {β : ℝ} (hβ : 0 ≤ β) :
    (((2 : ℝ) ^ 2 - 1) / (12 * β + ((2 : ℝ) ^ 2 - 1)) = 1 / (4 * β + 1)) ∧
    (((3 : ℝ) ^ 2 - 1) / (12 * β + ((3 : ℝ) ^ 2 - 1)) = 2 / (3 * β + 2)) ∧
    (((4 : ℝ) ^ 2 - 1) / (12 * β + ((4 : ℝ) ^ 2 - 1)) = 5 / (4 * β + 5)) :=
  su2_su3_su4_nonfreezing_floors hβ

example {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ =>
      ((N : ℝ) ^ 2 - 1) / (12 * ((N : ℝ) ^ 2 / lam) + ((N : ℝ) ^ 2 - 1)))
      atTop (𝓝 (lam / (12 + lam))) :=
  thooft_large_N_nonfreezing hlam

example {N : ℕ} (hN : 2 ≤ N) {β M w_M w_3M Δ_M Δ_3M : ℝ}
    (hsd_M : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_M = β * Δ_M)
    (hsd_3M : 6 * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * w_3M = β * Δ_3M) :
    486 * M ^ 4 * (w_M - w_3M) =
      (162 * (N : ℝ) * β * M ^ 4 / ((N : ℝ) ^ 2 - 1)) * (Δ_M - Δ_3M) :=
  suN_4d_corridor_response hN hsd_M hsd_3M

example {cA : ℝ} {S : Spectrum} (E : GeneralExperiment cA S) (live : S.Excited)
    {Nbox Rbox : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (hLaw : ConvexLaw Nbox Rbox c)
    {t₀ m : ℕ} (ht₀ : 3 ≤ t₀) (hm : 3 * t₀ ≤ m) (hcost : cost Nbox Rbox t₀ ≤ 1 / 1000)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (htime : t₀ * a ≤ τ)
    (htrace : ∀ s : ℕ, 3 ≤ s → Real.exp (-a * S.edge) ^ s ≤ Nbox m m m s - 1 + Rbox m m m s) :
    let δ : ℝ := Real.log (125 / 32) / τ
    δ ≤ S.edge ∧
    E.Survives δ ∧
    (∀ T : ℝ, S.cut < T →
      (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ 1 / δ - 1 / S.M T) ∧
      Tendsto (fun u => ∫ t in T..u, relFlex S t) atTop (𝓝 (1 / S.edge - 1 / S.M T))) ∧
    (0 < cA → Tendsto E.κ atTop atTop → ∀ T : ℝ, S.cut < T →
      ∀ᶠ n in atTop, E.split.vacuum n T < -(cA / 8) * (E.κ n * S.M T)) :=
  joint_thermal_vacuum_rigidity E live hLaw ht₀ hm hcost ha hτ htime htrace

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hcert : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := detector Q.sector h
      let E := F.read x hx h
      E.Survives δ ∨
      (∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
        (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧ δ ≤ (1 / S.M T + I)⁻¹) ∨
      (∃ (D C X J Fm : ℝ → ℝ) (T₀ T I_A : ℝ),
        S.cut ≤ T₀ ∧ (∀ t > T₀, D t = S.D t) ∧ TraceFeedbackData D C X J T₀ ∧
        T₀ < T ∧ 0 < TraceFeedbackData.A D C T ∧ 0 ≤ I_A ∧
        (∀ t ≥ T, TraceFeedbackData.L D C X J t ≤ Fm t) ∧
        (∀ u ≥ T, (∀ s ∈ Icc T u, 0 < TraceFeedbackData.A D C s) →
          IntervalIntegrable (fun t => TraceFeedbackData.L D C X J t /
            TraceFeedbackData.A D C t ^ 2) volume T u ∧
          IntervalIntegrable (fun t => Fm t / TraceFeedbackData.A D C t ^ 2) volume T u ∧
          ∫ t in T..u, Fm t / TraceFeedbackData.A D C t ^ 2 ≤ I_A) ∧
        (∀ᶠ t in atTop, (5 / 3 : ℝ) * TraceFeedbackData.A D C t ≤
          TraceFeedbackData.Y D C J t - 6) ∧
        δ ≤ (5 / 3 : ℝ) * (TraceFeedbackData.A D C T / T) /
              (1 + (TraceFeedbackData.A D C T / T) * I_A)) ∨
      (∃ (Nbox Rbox : Boxes) (c : ℕ → ℕ → ℕ → ℝ) (t₀ m : ℕ) (a τ : ℝ),
        ConvexLaw Nbox Rbox c ∧ 3 ≤ t₀ ∧ 3 * t₀ ≤ m ∧ cost Nbox Rbox t₀ ≤ 1 / 1000 ∧
        0 < a ∧ 0 < τ ∧ t₀ * a ≤ τ ∧
        (∀ s : ℕ, 3 ≤ s → Real.exp (-a * S.edge) ^ s ≤ Nbox m m m s - 1 + Rbox m m m s) ∧
        δ ≤ Real.log (125 / 32) / τ)) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  unified_four_route_mass_gap Q F hδ hcert

end BridgeAudit

/-! ## 7. Concrete 4D `SU(4)` Local Quantum Rigidity & Infinite-Time Band Floor -/

section SU4LocalAudit
open YMMassGap YMMassGap.QuantumRigidity

example (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ a : Fin 4, ∑ b : Fin 4, Matrix.trace (pauli4 a b * X * pauli4 a b * Y) =
      4 * Matrix.trace X * Matrix.trace Y :=
  pauli4_schur_trace X Y

example {Q : Matrix (Fin 4) (Fin 4) ℂ} (hQ : Qᴴ * Q = 1) :
    hsNormSq (tracelessPart Q) + ∑ α : Fin 15, hsNormSq (tracelessPart (su4InvMat α * Q)) = 60 :=
  su4_traceless_sum hQ

example {P : Matrix (Fin 4) (Fin 4) ℂ} (hP : Pᴴ * P = 1) (V : Matrix (Fin 4) (Fin 4) ℂ) :
    hsNormSq (P * V - V * P) +
      ∑ α : Fin 15, hsNormSq ((su4InvMat α * P) * V - V * (su4InvMat α * P)) =
        32 * hsNormSq (tracelessPart V) :=
  su4_comm_sum hP V

example (P Q : SU4) :
    su4CommObs P Q = (1 / 8 : ℝ) * hsNormSq (P.1 * Q.1 - Q.1 * P.1) :=
  su4_commutator_eq_hs P Q

example (P Q : SU4) : 0 ≤ su4CommObs P Q ∧ su4CommObs P Q ≤ 2 :=
  su4CommObs_range P Q

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    (e₀ : Link4 L T) (h : SU4) (U : Config4SU4 L T) :
    wilsonAction4SU4 1 (singleLinkMulSU4 e₀ h U) =
      wilsonAction4SU4 1 U - linkPlaqSum4SU4 U e₀ +
        su4NormTraceMat ((h * U e₀).1 * (stapleSum4SU4 U e₀)ᴴ) :=
  wilsonAction4SU4_singleLinkMul hL hT e₀ h U

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (e : Link4 L T) (α : Fin 15) {F : Config4SU4 L T → ℝ} (hc : Continuous F) (hp : ∀ U, 0 ≤ F U)
    (quad : ∀ U s, Real.sin s ^ 2 * F (singleLinkMulSU4 e (su4Inv α) U) ≤
      2 * F U + 2 * F (singleLinkMulSU4 e (su4RotPath α s) U)) :
    wilsonExpect4SU4 L T β (fun U => F (singleLinkMulSU4 e (su4Inv α) U)) ≤
      (1 + 6 * β) * (2 + 4 * Real.exp 1) * wilsonExpect4SU4 L T β F :=
  su4_direction hL hT hβ e α hc hp quad

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (e : Link4 L T) {F G : Config4SU4 L T → ℝ} (hc : Continuous F) (hp : ∀ U, 0 ≤ F U)
    (quad : ∀ α U s, Real.sin s ^ 2 * F (singleLinkMulSU4 e (su4Inv α) U) ≤
      2 * F U + 2 * F (singleLinkMulSU4 e (su4RotPath α s) U))
    (trace : ∀ U, F U + ∑ α : Fin 15, F (singleLinkMulSU4 e (su4Inv α) U) = G U) :
    wilsonExpect4SU4 L T β G ≤ su4Loss β * wilsonExpect4SU4 L T β F :=
  su4_average hL hT hβ e hc hp quad trace

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4 L T) (V A : Config4SU4 L T → Matrix (Fin 4) (Fin 4) ℂ)
    (cV : Continuous V) (cA : Continuous A)
    (blind : ∀ h U, A (singleLinkMulSU4 (x, 0) h U) = A U) :
    wilsonExpect4SU4 L T β (fun U => hsNormSq (tracelessPart (V U))) ≤
      wilsonExpect4SU4 L T β (fun U =>
        (su4Loss β / 8) * hsNormSq ((plaquetteHol4SU4 U x 0 1).1 * V U -
          V U * (plaquetteHol4SU4 U x 0 1).1) +
        (su4Loss β / 2 + 2) * hsNormSq (tracelessPart (V U - A U))) :=
  su4_prediction_rigidity hL hT hβ x V A cV cA blind

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (e f : Link4 L T) (P Q : Config4SU4 L T → SU4)
    (cP : Continuous P) (cQ : Continuous Q)
    (pe : ∀ h U, P (singleLinkMulSU4 e h U) = h * P U)
    (qe : ∀ h U, Q (singleLinkMulSU4 e h U) = Q U)
    (qf : ∀ h U, Q (singleLinkMulSU4 f h U) = h * Q U)
    (W : Config4SU4 L T → ℝ) (cW : Continuous W) (hW : ∀ U, 0 ≤ W U)
    (we : ∀ h U, W (singleLinkMulSU4 e h U) = W U)
    (wf : ∀ h U, W (singleLinkMulSU4 f h U) = W U) :
    240 * wilsonExpect4SU4 L T β W ≤
      su4Loss β ^ 2 * wilsonExpect4SU4 L T β (fun U => W U * su4CommObs (P U) (Q U)) :=
  su4_weighted_loop_floor hL hT hβ e f P Q cP cQ pe qe qf W cW hW we wf

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4 L T) (F H : Config4SU4 L T → ℝ) (cF : Continuous F) (cH : Continuous H)
    (he : ∀ h U, H (singleLinkMulSU4 (x, 0) h U) = H U)
    (hf : ∀ h U, H (singleLinkMulSU4 (x, 2) h U) = H U) :
    120 * wilsonExpect4SU4 L T β (fun U => H U ^ 2) ≤
      su4Loss β ^ 2 * wilsonExpect4SU4 L T β (fun U =>
        su4SpatialComm x U * F U ^ 2 + 2 * (H U - F U) ^ 2) :=
  su4_spatial_form hL hT hβ x F H cF cH he hf

example {c D normSq commExp dirichlet diffSq : ℝ}
    (hD : 0 < D) (hstat : diffSq = 2 * dirichlet)
    (hfloor : c * normSq ≤ D ^ 2 * (commExp + 2 * diffSq)) :
    (c / D ^ 2) * normSq ≤ commExp + 4 * dirichlet :=
  low_energy_band_commutator_floor hD hstat hfloor

example {c D normSq commExp dirichlet diffSq ε : ℝ}
    (hD : 0 < D) (hstat : diffSq = 2 * dirichlet)
    (hfloor : c * normSq ≤ D ^ 2 * (commExp + 2 * diffSq))
    (hband : dirichlet ≤ ε * normSq) :
    (c / D ^ 2 - 4 * ε) * normSq ≤ commExp :=
  low_energy_band_noncommutation_lower_bound hD hstat hfloor hband

example {β normSq commExp dirichlet diffSq : ℝ} (hβ : 0 ≤ β)
    (hstat : diffSq = 2 * dirichlet)
    (hfloor : 120 * normSq ≤ su4Loss β ^ 2 * (commExp + 2 * diffSq)) :
    (120 / su4Loss β ^ 2) * normSq ≤ commExp + 4 * dirichlet :=
  su4_low_energy_band_floor hβ hstat hfloor

example {β normSq commExp dirichlet diffSq : ℝ} (hβ : 0 ≤ β)
    (hstat : diffSq = 2 * dirichlet)
    (hfloor : 6 * normSq ≤ (1 + 3 * (1 + 6 * β) * (2 + 4 * Real.exp 1)) ^ 2 *
      (commExp + 2 * diffSq)) :
    (6 / (1 + 3 * (1 + 6 * β) * (2 + 4 * Real.exp 1)) ^ 2) * normSq ≤
      commExp + 4 * dirichlet :=
  su2_low_energy_band_floor hβ hstat hfloor

end SU4LocalAudit

/-! ## 8. Signed Four-Slice Response, Bochner Unification & Two-Well Mechanism -/

section SignedResponseAudit
open YMMassGap YMMassGap.QuantumRigidity
open YMMassGap.MasterAssembly.SU2SchwingerDyson

example {Ω ι : Type*} [Fintype ι] (M : SignedTwoSlice Ω ι) :
    M.DgNormSq = M.transportPairing + (1 / 2 : ℝ) * M.signedResponse :=
  M.signed_two_slice_response_identity

example {Ω ι : Type*} [Fintype ι] (M : SignedTwoSlice Ω ι)
    (E4 : (Ω × Ω × Ω × Ω → ℝ) → ℝ)
    (AX AYp : ι → Ω × Ω × Ω × Ω → ℝ)
    (hcond : ∀ a : ι,
      E4 (fun q => M.residual (q.2.1, q.2.2.1) ^ 2 * AX a q * AYp a q) =
        M.E2 (fun p => M.residual p ^ 2 * M.SX a p * M.u a p.2)) :
    M.DgNormSq = M.transportPairing +
      (1 / 2 : ℝ) * ∑ a : ι, E4 (fun q => M.residual (q.2.1, q.2.2.1) ^ 2 * AX a q * AYp a q) :=
  M.signed_four_slice_local_representation E4 AX AYp hcond

example {Ω ι : Type*} [Fintype ι] (M : SignedTwoSlice Ω ι) (a : ι)
    (hzero : M.E2 (fun p => M.f p.2 ^ 2 * M.SX a p * M.u a p.2) = 0) :
    M.E2 (fun p => M.residual p ^ 2 * M.SX a p * M.u a p.2) =
      M.E2 (fun p => (M.g p.1 ^ 2 - 2 * M.f p.2 * M.g p.1) * M.SX a p * M.u a p.2) :=
  M.signed_fY_sq_exact_cancellation a hzero

example {Ω ι : Type*} [Fintype ι] (M : SignedTwoSlice Ω ι) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ a x, M.Dg a x = lam * M.Df a x) (hDf : 0 < M.DfNormSq) :
    lam = M.colorTransport / M.DfNormSq + M.signedResponse / (2 * lam * M.DfNormSq) :=
  M.eigenvalue_signed_response_formula hlam heig hDf

example {Ω ι : Type*} [Fintype ι] (M : SignedTwoSlice Ω ι) {lam lam_color : ℝ} (hlam : 0 < lam)
    (heig : ∀ a x, M.Dg a x = lam * M.Df a x) (hDf : 0 < M.DfNormSq)
    (hresp : M.signedResponse ≤ 0)
    (hcolor : M.colorTransport ≤ lam_color * M.DfNormSq) :
    lam ≤ lam_color :=
  M.nonpositive_response_implies_color_gap hlam heig hDf hresp hcolor

example {Ω ι : Type*} [Fintype ι] (M : SignedTwoSlice Ω ι) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (heig : ∀ a x, M.Dg a x = lam * M.Df a x) (hDf : 0 < M.DfNormSq)
    (hcharged : M.colorTransport ≤ (6 * t / (6 * t + 4)) * M.DfNormSq) :
    lam - 6 * t / (6 * t + 4) ≤ M.signedResponse / (2 * lam * M.DfNormSq) :=
  M.falsifiable_response_threshold hlam ht heig hDf hcharged

example {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    let lam := t / (α + t)
    let var_r := 1 / (α + t)
    let γ := α * (α + 2 * t) / (α + t)
    let resp := -(α / 2) * (t * (3 * var_r ^ 2) - γ * lam * (var_r / γ))
    resp = -α * t / (α + t) ^ 2 ∧ resp = -(lam * (1 - lam)) ∧ resp < 0 :=
  gaussian_chain_exact_negative_response hα ht

example {E G Bend CA κ : ℝ} (colorPair : ℝ → ℝ)
    (hcolor_deriv : Tendsto (fun h : ℝ => (colorPair h - G) / h) (𝓝[>] 0)
      (𝓝 (-(Bend + (CA / 4) * κ * G)))) :
    Tendsto
      (fun h : ℝ => (Real.exp (-2 * h * E) * G - Real.exp (-h * E) * colorPair h) / h)
      (𝓝[>] 0)
      (𝓝 (-(E * G - Bend - (CA / 4) * κ * G))) :=
  signed_response_continuous_time_bochner_limit colorPair hcolor_deriv

example (x y : Fin 4 → SU2) :
    qnormSq (fun k => (x 0 * x 1 * x 2 * x 3).1 k - (y 0 * y 1 * y 2 * y 3).1 k) ≤
      8 * chordDist4 x y :=
  su2_four_link_holonomy_chord_bound x y

example (x y : Fin 4 → SU2) :
    (plaqZ x - plaqZ y) ^ 2 ≤ 8 * chordDist4 x y :=
  su2_four_link_chord_telescoping x y

example {x y : Fin 4 → SU2} (hopp : plaqZ x * plaqZ y ≤ 0) :
    plaqZ x ^ 2 + plaqZ y ^ 2 ≤ 8 * chordDist4 x y ∧
      (1 / 4 : ℝ) ≤ chordDist4 x y + 1 - (plaqZ x ^ 2 + plaqZ y ^ 2) / 2 :=
  two_well_opposite_sign_barrier hopp

example {x y : Fin 4 → SU2}
    (hx : ∀ j : Fin 4, qnormSq (fun k => (x j).1 k - (1 : SU2).1 k) ≤ (1 / 16 : ℝ) ^ 2)
    (hy : ∀ j : Fin 4, qnormSq (fun k => (y j).1 k - (1 : SU2).1 k) ≤ (1 / 16 : ℝ) ^ 2) :
    chordDist4 x y ≤ 1 / 32 ∧
      1 - plaqZ x ^ 2 ≤ 1 / 16 ∧
      1 - plaqZ y ^ 2 ≤ 1 / 16 ∧
      chordDist4 x y + 1 - (plaqZ x ^ 2 + plaqZ y ^ 2) / 2 ≤ 3 / 32 :=
  two_well_identity_cap_exponent hx hy

example {t m lam0 lam_scalar : ℝ} (hm : 0 < m)
    (hlam0 : m * Real.exp (-3 * t / 32) ≤ lam0)
    (hloss : lam0 - lam_scalar ≤ 2 * Real.exp (-t / 4)) :
    1 - 2 * m⁻¹ * Real.exp (-5 * t / 32) ≤ lam_scalar / lam0 :=
  two_well_slow_mode_rayleigh_bound hm hlam0 hloss

example {N : ℕ} (hN : 2 ≤ N) :
    centerFundPot N 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < N → 0 < centerFundPot N k) :=
  suN_fundamental_unique_center_well hN

example (N k : ℕ) : centerAdjPot N k = 0 :=
  suN_adjoint_degenerate_center_wells N k

end SignedResponseAudit

/-! ## 9. Bounded-Covariance Continuum Renormalization Obstruction & Reciprocal-Ratio Invariance -/

section ContinuumObstructionAudit
open YMMassGap.Bending YMMassGap.Response YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.ReciprocalRigidity

example {K : ℝ → ℝ} (hcont : ContinuousOn K (Ici 0))
    (hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), 2 * K ((s + t) / 2) ≤ K s + K t) :
    ConvexOn ℝ (Ici 0) K :=
  convexOn_Ici_of_continuous_midpoint hcont hmid

example {K : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) K) (hbd : ∃ B : ℝ, ∀ t ≥ 0, K t ≤ B) :
    AntitoneOn K (Ici 0) :=
  convex_bounded_above_antitoneOn hconv hbd

example {K : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) K) (hbd : ∃ B : ℝ, ∀ t ≥ 0, K t ≤ B)
    (hderiv0 : Tendsto (fun t : ℝ => (K t - K 0) / t) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ≥ 0, K t = K 0 :=
  convex_bounded_zero_right_deriv_const hconv hbd hderiv0

example {K : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) K) (hbd : ∃ B : ℝ, ∀ t ≥ 0, K t ≤ B)
    (hderiv0 : Tendsto (fun t : ℝ => (K t - K 0) / t) (𝓝[>] 0) (𝓝 0))
    (hclust : Tendsto K atTop (𝓝 0)) :
    ∀ t ≥ 0, K t = 0 :=
  convex_bounded_zero_right_deriv_clustering_zero hconv hbd hderiv0 hclust

example {R M_H L_H t u : ℝ} {H : ℝ → ℝ}
    (hM : 0 ≤ M_H) (hL : 0 ≤ L_H) (ht : 0 ≤ t) (htu : t ≤ u) (huR : u ≤ R)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|) :
    |u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) - u ^ 2 * H u| ≤
      (M_H + L_H * R) * t ^ 2 :=
  sphericalKernel_pointwise_diff hM hL ht htu huR hHbd hHlip

example {R M_H L_H : ℝ} {H C : ℝ → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|)
    (hCo : Tendsto (fun u : ℝ => u ^ 2 * C u) (𝓝[>] 0) (𝓝 0))
    (hCbd : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc δ R, |C u| ≤ B)
    (hInt0 : IntervalIntegrable (fun u => u ^ 2 * H u * C u) volume 0 R)
    (hIntt : ∀ t ∈ Ioo 0 R,
      IntervalIntegrable
        (fun u => u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u)
        volume t R) :
    Tendsto
      (fun t : ℝ => (sphericalCorrelator R H C t - sphericalCorrelator R H C 0) / t)
      (𝓝[>] 0) (𝓝 0) :=
  sphericalCorrelator_diff_o_t_of_o_inv_sq hR hM hL hHbd hHlip hCo hCbd hInt0 hIntt

example {R M_H L_H : ℝ} {H C : ℝ → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|)
    (hCo : Tendsto (fun u : ℝ => u ^ 2 * C u) (𝓝[>] 0) (𝓝 0))
    (hCbd : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc δ R, |C u| ≤ B)
    (hInt0 : IntervalIntegrable (fun u => u ^ 2 * H u * C u) volume 0 R)
    (hIntt : ∀ t ∈ Ioo 0 R,
      IntervalIntegrable
        (fun u => u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u)
        volume t R)
    (hcont : ContinuousOn (sphericalCorrelator R H C) (Ici 0))
    (hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      2 * sphericalCorrelator R H C ((s + t) / 2) ≤
        sphericalCorrelator R H C s + sphericalCorrelator R H C t)
    (hbd : ∃ B : ℝ, ∀ t ≥ 0, sphericalCorrelator R H C t ≤ B) :
    (∀ t ≥ 0, sphericalCorrelator R H C t = sphericalCorrelator R H C 0) ∧
      (Tendsto (sphericalCorrelator R H C) atTop (𝓝 0) →
        ∀ t ≥ 0, sphericalCorrelator R H C t = 0) :=
  bounded_covariance_renormalization_obstruction hR hM hL hHbd hHlip hCo hCbd hInt0 hIntt hcont hmid hbd

example {R M_H L_H : ℝ} {H C : ℝ → ℝ}
    (hR : 0 < R) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    (hHbd : ∀ r ∈ Icc 0 R, |H r| ≤ M_H)
    (hHlip : ∀ r₁ ∈ Icc 0 R, ∀ r₂ ∈ Icc 0 R, |H r₁ - H r₂| ≤ L_H * |r₁ - r₂|)
    (hCbd : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc δ R, |C u| ≤ B)
    (hInt0 : IntervalIntegrable (fun u => u ^ 2 * H u * C u) volume 0 R)
    (hIntt : ∀ t ∈ Ioo 0 R,
      IntervalIntegrable
        (fun u => u * Real.sqrt (u ^ 2 - t ^ 2) * H (Real.sqrt (u ^ 2 - t ^ 2)) * C u)
        volume t R)
    (hcont : ContinuousOn (sphericalCorrelator R H C) (Ici 0))
    (hmid : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      2 * sphericalCorrelator R H C ((s + t) / 2) ≤
        sphericalCorrelator R H C s + sphericalCorrelator R H C t)
    (hbd : ∃ B : ℝ, ∀ t ≥ 0, sphericalCorrelator R H C t ≤ B)
    (hclust : Tendsto (sphericalCorrelator R H C) atTop (𝓝 0))
    (hne : sphericalCorrelator R H C 0 ≠ 0) :
    ¬ Tendsto (fun u : ℝ => u ^ 2 * C u) (𝓝[>] 0) (𝓝 0) :=
  nontrivial_continuum_forces_divergent_covariance hR hM hL hHbd hHlip hCbd hInt0 hIntt hcont hmid hbd hclust hne

example (S : Spectrum) {Z : ℝ} (hZ : 0 < Z) (T u t : ℝ) :
    let SZ := rescaleSpectrum S hZ
    SZ.D t = Z * S.D t ∧
      SZ.N t = Z * S.N t ∧
      second SZ t = Z * second S t ∧
      SZ.M t = S.M t ∧
      spectralVar SZ t = spectralVar S t ∧
      relFlex SZ t = relFlex S t ∧
      infAngularRigidity SZ t = infAngularRigidity S t ∧
      (∫ s in T..u, relFlex SZ s) = ∫ s in T..u, relFlex S s :=
  renormalization_invariance_of_reciprocal_ratios S hZ T u t

end ContinuumObstructionAudit

/-! ## 10. Minimal Continuum Bridge (IR-Neutral Ratio Seed & Bare-Lattice Physical Transfers) -/

section MinimalBridgeAudit
open YMMassGap.Bending YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.MinimalBridge

example (L : DiscreteLatticeLaw) {Z : ℝ} (hZ : 0 < Z) (k : ℕ) :
    (L.rescale hZ).stepFlex k = L.stepFlex k ∧
      (L.rescale hZ).stepRecipLoss k = L.stepRecipLoss k :=
  L.stepFlex_renorm_invariant hZ k

example (L : DiscreteLatticeLaw) (k : ℕ) :
    L.stepFlex (k + 1) ≤ L.stepFlex k :=
  L.stepFlex_antitone k

example (L : DiscreteLatticeLaw) {k : ℕ} (hpos : 0 < L.stepFlex (k + 1)) :
    0 ≤ L.stepRecipLoss k :=
  L.stepRecipLoss_nonneg hpos

example (L : DiscreteLatticeLaw) {K₀ K : ℕ} (hle : K₀ ≤ K) :
    1 / L.stepFlex K - 1 / L.stepFlex K₀ =
      ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k :=
  L.discrete_reciprocal_telescoping hle

example (L : DiscreteLatticeLaw) {K₀ K : ℕ} {m₀ I : ℝ}
    (hle : K₀ ≤ K) (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : m₀ ≤ L.stepFlex K₀)
    (hpos : ∀ k, K₀ ≤ k → k ≤ K → 0 < L.stepFlex k)
    (hbud : ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ I) :
    L.D K / L.D K₀ ≤ Real.exp (-(((K - K₀ : ℕ) : ℝ) * L.a) / (1 / m₀ + I)) :=
  L.discrete_reciprocal_ratio_decay hle hm₀ hI hinit hpos hbud

example {S : Spectrum} (live : S.Excited) {T m₀ I : ℝ}
    (hT : S.cut < T) (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : m₀ ≤ S.M T) (hbud : ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) :
    ∀ u ≥ T, S.D u / S.D T ≤ Real.exp (-(u - T) / (1 / m₀ + I)) :=
  continuous_reciprocal_ratio_decay live hT hm₀ hI hinit hbud

example {S : Spectrum} {T δ : ℝ} (hT : S.cut < T)
    (hdec : ∀ u ≥ T, S.D u / S.D T ≤ Real.exp (-δ * (u - T))) :
    δ ≤ S.edge :=
  edge_ge_of_ratio_exp_decay hT hdec

example {S : Spectrum} (seed : MinimalRatioSeed S) {m₀ I : ℝ}
    (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : ∀ᶠ n in atTop, m₀ ≤ (seed.L n).stepFlex (seed.steps seed.T n))
    (hpos : ∀ u ≥ seed.T, ∀ᶠ n in atTop,
      ∀ k, seed.steps seed.T n ≤ k → k ≤ seed.steps u n → 0 < (seed.L n).stepFlex k)
    (hbud : ∀ u ≥ seed.T, ∀ᶠ n in atTop,
      ∑ k ∈ Finset.Ico (seed.steps seed.T n) (seed.steps u n), (seed.L n).stepRecipLoss k ≤ I) :
    let δ : ℝ := (1 / m₀ + I)⁻¹
    (∀ u ≥ seed.T, S.D u / S.D seed.T ≤ Real.exp (-δ * (u - seed.T))) ∧
      δ ≤ S.edge ∧
      (S.Excited →
        (∀ u ≥ seed.T, ∫ t in seed.T..u, relFlex S t ≤ 1 / δ - 1 / S.M seed.T) ∧
        Tendsto (fun u => ∫ t in seed.T..u, relFlex S t) atTop (𝓝 (1 / S.edge - 1 / S.M seed.T))) :=
  minimal_seed_discrete_reciprocal_gap seed hm₀ hI hinit hpos hbud

example {S : Spectrum} (seed : MinimalRatioSeed S) {δ : ℝ}
    (lam lam_color resp_frac : ℕ → ℝ)
    (hlam_nn : ∀ᶠ n in atTop, 0 ≤ lam n)
    (hbalance : ∀ᶠ n in atTop, lam n = lam_color n + resp_frac n)
    (hresidual : ∀ᶠ n in atTop, lam_color n + resp_frac n ≤ 1 - δ * (seed.L n).a)
    (hspec : ∀ u ≥ seed.T, ∀ᶠ n in atTop,
      (seed.L n).D (seed.steps u n) / (seed.L n).D (seed.steps seed.T n) ≤
        lam n ^ (seed.steps u n - seed.steps seed.T n)) :
    (∀ u ≥ seed.T, S.D u / S.D seed.T ≤ Real.exp (-δ * (u - seed.T))) ∧
      δ ≤ S.edge :=
  minimal_seed_signed_response_gap seed lam lam_color resp_frac hlam_nn hbalance hresidual hspec

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H))
    {δ : ℝ} (hδ : 0 < δ)
    (hcert : ∀ x ∈ P, ∀ hx : S.center x ≠ 0,
      PhysicalMechanismCertifies (YMMassGap.Vacuum.detector S hx) δ) :
    S.HasGap δ ∧ S.OpenGap δ :=
  minimal_seed_sector_hasGap S hd hδ hcert

example {g : Gauge} {Ref : Reference g} (Q : Theory Ref)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {δ : ℝ} (hδ : 0 < δ)
    (hcert : ∀ x ∈ P, ∀ hx : Q.sector.center x ≠ 0,
      PhysicalMechanismCertifies (YMMassGap.Vacuum.detector Q.sector hx) δ) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  minimal_seed_to_final_atMass Q hd hδ hcert

example (Z : ℕ → ℝ) (hZ : ∀ n, 0 < Z n) :
    ∃ seed : MinimalRatioSeed gaplessPowerSpectrum,
      gaplessPowerSpectrum.edge = 0 ∧
      ∀ n, seed.L n = gaplessLatticeLaw (1 / ((n + 1 : ℕ) : ℝ)) (Z n)
        (by positivity) (hZ n) :=
  minimal_seed_gapless_witness Z hZ

end MinimalBridgeAudit

/-! ## 11. Concrete 4D `SU(4)` All-`β` Transfer Kernel, Lüscher Positivity & Bare `DiscreteLatticeLaw` -/

section SU4ReflectionPositivityAudit
open YMMassGap YMMassGap.VolumeGap
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.SU4RP
open YMMassGap.QuantumRigidity.MinimalBridge

example (u v : SU4) :
    su4Inner u v = ∑ c : Fin 4 × Fin 4 × Bool, su4Coord c u * su4Coord c v :=
  su4Inner_eq_sum32 u v

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRectSU4 a b c) : 0 < su4WilsonKernel a b c β x y :=
  su4WilsonKernel_pos a b c β x y

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRectSU4 a b c) :
    su4WilsonKernel a b c β x y = su4WilsonKernel a b c β y x :=
  su4WilsonKernel_symm a b c β x y

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRectSU4 a b c) (x y : SpaceRectSU4 a b c) :
    su4WilsonKernel a b c β (gaugeActSU4 h x) y = su4WilsonKernel a b c β x y :=
  su4WilsonKernel_gauge_left a b c β h x y

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (α : Fin 3 → Fin 4) (x y : SpaceRectSU4 a b c) :
    su4WilsonKernel a b c β (su4CenterTwist α x) (su4CenterTwist α y) =
      su4WilsonKernel a b c β x y :=
  su4WilsonKernel_centerTwist a b c β α x y

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    IsCompactOperator (su4TransferCLM a b c β) :=
  isCompactOperator_su4Transfer a b c β

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {β : ℝ} (hβ : 0 ≤ β)
    (f : LatticeL2SU4 a b c) :
    0 ≤ inner ℝ f (su4TransferCLM a b c β f) :=
  su4TransferCLM_nonneg a b c hβ f

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {β : ℝ} (hβ : 0 ≤ β)
    {f : SpaceRectSU4 a b c → ℝ} (hf : Continuous f) :
    0 ≤ ∫ x, ∫ y, f x * su4WilsonKernel a b c β x y * f y
      ∂spaceHaarSU4 a b c ∂spaceHaarSU4 a b c :=
  su4WilsonKernel_psd a b c hβ hf

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (f : LatticeL2SU4 a b c) :
    (inner ℝ f (((su4TransferCLM a b c β) ^ (k + 1)) f)) ^ 2 ≤
      inner ℝ f (((su4TransferCLM a b c β) ^ k) f) *
        inner ℝ f (((su4TransferCLM a b c β) ^ (k + 2)) f) :=
  su4_bare_correlator_log_convex a b c hβ k f

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β : ℝ} (hβ : 0 ≤ β) {f : LatticeL2SU4 a b c} (hf : su4TransferCLM a b c β f ≠ 0) :
    ∀ k : ℕ, 0 < inner ℝ f (((su4TransferCLM a b c β) ^ k) f) :=
  su4_correlator_pos_of_apply_ne_zero a b c hβ hf

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β a_lat m₀ I : ℝ} (hβ : 0 ≤ β) (ha : 0 < a_lat)
    (f : LatticeL2SU4 a b c) (hf : su4TransferCLM a b c β f ≠ 0)
    {K₀ K : ℕ} (hle : K₀ ≤ K) (hm₀ : 0 < m₀) (hI : 0 ≤ I)
    (hinit : m₀ ≤ (su4BareDiscreteLatticeLaw a b c hβ ha f hf).stepFlex K₀)
    (hpos : ∀ k, K₀ ≤ k → k ≤ K → 0 < (su4BareDiscreteLatticeLaw a b c hβ ha f hf).stepFlex k)
    (hbud : ∑ k ∈ Finset.Ico K₀ K,
      (su4BareDiscreteLatticeLaw a b c hβ ha f hf).stepRecipLoss k ≤ I) :
    inner ℝ f (((su4TransferCLM a b c β) ^ K) f) /
        inner ℝ f (((su4TransferCLM a b c β) ^ K₀) f) ≤
      Real.exp (-(((K - K₀ : ℕ) : ℝ) * a_lat) / (1 / m₀ + I)) :=
  su4_bare_discrete_reciprocal_decay a b c hβ ha f hf hle hm₀ hI hinit hpos hbud

example (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    wilsonPartition4SU4 L T β =
      ∫ x, su4WilsonKernelPow L L L β (T - 1) x x ∂spaceHaarSU4 L L L :=
  wilsonPartition4SU4_eq_kernel_trace L T β

example (L T : ℕ) [NeZero L] [NeZero T] {β : ℝ} (hβ : 0 ≤ β) (α : Fin 3 → Fin 4) :
    |∫ x, su4WilsonKernelPow L L L β (T - 1) x (su4CenterTwist α x) ∂spaceHaarSU4 L L L| ≤
      wilsonPartition4SU4 L T β :=
  su4_center_twist_trace_le_partition L T hβ α

end SU4ReflectionPositivityAudit

/-! ## 12. Concrete 4D `SU(4)` Strong-Coupling Decay, Polyakov Confinement & Bare Reciprocal Budget -/

section SU4StrongCouplingAudit
open YMMassGap
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.SU4RP
open YMMassGap.QuantumRigidity.SU4StrongCoupling
open YMMassGap.QuantumRigidity.MinimalBridge

example {E : Type*} [Fintype E] [DecidableEq E]
    {S : (E → SU4) → ℝ} (hS_meas : Measurable S) (hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B)
    (Bset : Finset E)
    {C : E → E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hC_nn : ∀ e e', 0 ≤ C e e') (hC_diag : ∀ e, C e e = 0)
    (hC_sum : ∀ e, e ∉ Bset → ∑ e' : E, C e e' ≤ α)
    (hvar : ∀ e, e ∉ Bset → HasSingleLinkVarBoundSU4 S C e)
    {d : E → ℝ} (hd_lip : ∀ e, e ∉ Bset → ∀ e', C e e' ≠ 0 → d e' ≤ d e + 1)
    {D : ℝ} (hD : ∀ e ∈ Bset, D ≤ d e)
    {F G : (E → SU4) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : E → ℝ} (hF_lip : IsLinkLipSU4 F v)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ Bset, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |gibbsCovSU4 S F G| ≤
      (∑ e : E, Real.exp ((-Real.log α) * d e) * v e) * oscG *
        Real.exp (-(-Real.log α) * D) :=
  dobrushin_cov_exp_decay_su4 hS_meas hS_bd Bset hα_pos hα_lt hC_nn hC_diag hC_sum hvar hd_lip
    hD hF_meas hF_bd hF_lip hG_meas hG_bd hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4SU4 L T → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ MF : ℝ, ∀ U, |F U| ≤ MF)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLipSU4 F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_meas : Measurable G) (hG_bd : ∃ MG : ℝ, ∀ U, |G U| ≤ MG)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4SU4 L T β F G| ≤
      (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4DSU4_strong_coupling_decay L T hβ_pos hβ_lt A B hA hB hF_meas hF_bd hF_lip hv_supp
    hG_meas hG_bd hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (x : Fin L × Fin L × Fin L) :
    wilsonExpect4SU4 L T β (fun U => SU4.normTrace (polyakovLoop4SU4 U x)) = 0 :=
  wilson4DSU4_polyakov_zero L T β x

example (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (x y : Fin L × Fin L × Fin L) :
    let Ax := polyakovLinks4 (L := L) (T := T) x
    let Ay := polyakovLinks4 (L := L) (T := T) y
    have hAx : Ax.Nonempty := ⟨((x.1, x.2.1, x.2.2, 0), 3),
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    have hAy : Ay.Nonempty := ⟨((y.1, y.2.1, y.2.2, 0), 3),
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
    |wilsonExpect4SU4 L T β (fun U =>
        SU4.normTrace (polyakovLoop4SU4 U x) * SU4.normTrace (polyakovLoop4SU4 U y))| ≤
      4 * (T : ℝ) *
        Real.exp (-(-Real.log (72 * β)) * (linkFinsetDist4 Ax Ay hAx hAy : ℝ)) :=
  wilson4DSU4_polyakov_two_point_decay L T hβ_pos hβ_lt x y

example (L : DiscreteLatticeLaw) {C Δ : ℝ} (hC : 0 < C) (hΔ : 0 < Δ)
    (henv : ∀ k : ℕ, L.D k ≤ C * Real.exp (-Δ * ((k : ℝ) * L.a))) :
    (∀ k : ℕ, Δ ≤ L.stepFlex k) ∧
    (∀ K₀ K : ℕ, K₀ ≤ K →
      ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ 1 / Δ - 1 / L.stepFlex K₀) :=
  discrete_law_exp_decay_implies_stepFlex_ge L hC hΔ henv

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {β a_lat C : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) (ha : 0 < a_lat) (hC : 0 < C)
    (f : LatticeL2SU4 a b c) (hf : su4TransferCLM a b c β f ≠ 0)
    (henv : ∀ k : ℕ,
      inner ℝ f (((su4TransferCLM a b c β) ^ k) f) ≤
        C * Real.exp (-(-Real.log (72 * β)) * (k : ℝ))) :
    let L := su4BareDiscreteLatticeLaw a b c hβ_pos.le ha f hf
    let Δ := (-Real.log (72 * β)) / a_lat
    (∀ k : ℕ, Δ ≤ L.stepFlex k) ∧
    (∀ K₀ K : ℕ, K₀ ≤ K → ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ a_lat / (-Real.log (72 * β))) ∧
    (∀ (K₀ t₀ : ℕ), Real.log 1000 / (-Real.log (72 * β)) ≤ (t₀ : ℝ) →
      L.D (K₀ + t₀) / L.D K₀ ≤ 1 / 1000) :=
  su4_strong_coupling_bare_reciprocal_budget a b c hβ_pos hβ_lt ha hC f hf henv

end SU4StrongCouplingAudit

/-! ## 13. Weak-Coupling Scale Separation, All-Orders Cancellation & Physical-Scale Blocking -/

section WeakCouplingScalingAudit
open YMMassGap.QuantumRigidity.WeakCouplingScaling

example {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (p : ℕ) :
    (∀ β : ℝ, 0 < β →
      β ^ p * latSpacing Λ c β ≤ Λ⁻¹ * (((p + 1).factorial : ℝ) / c ^ (p + 1)) / β) ∧
    Tendsto (fun β : ℝ => β ^ p * latSpacing Λ c β) atTop (nhds 0) :=
  exp_scale_superpolynomial_decay hΛ hc p

example {Λ c K : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (hK : 0 < K) (p : ℕ) {lam : ℝ → ℝ}
    (hlam_pos : ∀ᶠ β in atTop, 0 < lam β)
    (hpert : ∀ᶠ β in atTop, K / β ^ p ≤ 1 - lam β) :
    Tendsto (fun β : ℝ => -Real.log (lam β) / latSpacing Λ c β) atTop atTop :=
  perturbative_residual_forces_infinite_mass hΛ hc hK p hlam_pos hpert

example {Λ c M_max : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (hM : 0 ≤ M_max)
    {lamColor resp : ℝ → ℝ}
    (hlam_pos : ∀ᶠ β in atTop, 0 < lamColor β + resp β)
    (hlam_le : ∀ᶠ β in atTop, lamColor β + resp β ≤ 1)
    (hmass : ∀ᶠ β in atTop, -Real.log (lamColor β + resp β) / latSpacing Λ c β ≤ M_max) :
    (∀ p : ℕ, Tendsto (fun β : ℝ => β ^ p * (1 - lamColor β - resp β)) atTop (nhds 0)) ∧
    (∀ {c₀ : ℝ} {q : ℕ}, 0 < c₀ → (∀ᶠ β in atTop, c₀ / β ^ q ≤ 1 - lamColor β) →
      Tendsto (fun β : ℝ => resp β / (1 - lamColor β)) atTop (nhds 1)) :=
  finite_mass_forces_all_orders_signed_response_cancellation hΛ hc hM hlam_pos hlam_le hmass

example {Λ c δ τ : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (hδ : 0 < δ) (hτ : 0 < τ) {lam : ℝ → ℝ}
    (hlam_nn : ∀ β, 0 ≤ lam β)
    (hres : ∀ β, δ * latSpacing Λ c β ≤ 1 - lam β) :
    (∀ β : ℝ, lam β ^ blockingSteps Λ c τ β ≤
      Real.exp (-δ * τ + δ * latSpacing Λ c β)) ∧
    (∀ ε > 0, ∀ᶠ β in atTop, lam β ^ blockingSteps Λ c τ β ≤ Real.exp (-δ * τ) + ε) :=
  physical_scale_blocking_amplification hΛ hc hδ hτ hlam_nn hres

example {Λ c δ τ : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (hδ : 0 < δ) (hτ : Real.log 1000 / δ < τ)
    {lam : ℝ → ℝ} (hlam_nn : ∀ β, 0 ≤ lam β)
    (hres : ∀ β, δ * latSpacing Λ c β ≤ 1 - lam β) :
    ∀ᶠ β in atTop, lam β ^ blockingSteps Λ c τ β ≤ 1 / 1000 :=
  physical_scale_blocking_crosses_thermal_threshold hΛ hc hδ hτ hlam_nn hres

example {N : ℕ} (hN : 2 ≤ N) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun β : ℝ =>
        latSpacing Λ (suNAsympRate N) β /
          (((N : ℝ) ^ 2 - 1) / (12 * β + ((N : ℝ) ^ 2 - 1))))
      atTop (nhds 0) :=
  bare_nonfreezing_dominates_physical_mass_scale hN hΛ

example {N : ℕ} (hN : 2 ≤ N) {Λ : ℝ} (hΛ : 0 < Λ) :
    (0 < suNBeta0 N ∧ 0 < suNAsympRate N ∧
      ∀ p : ℕ, Tendsto (fun β : ℝ => β ^ p * latSpacing Λ (suNAsympRate N) β) atTop (nhds 0)) ∧
    (suNBeta0 0 = 0 ∧
      ∀ T : ℝ, 0 < T →
        Tendsto (fun u : ℝ => ∫ _t in T..u, (1 / 8 : ℝ)) atTop atTop) :=
  u1_vs_suN_asymptotic_scaling_dichotomy hN hΛ

end WeakCouplingScalingAudit

/-! ## 14. Exact Lie-Frame Coupling-Flow Strain, Plaquette Hessian Split & Flow Obstructions -/

section CouplingFlowStrainAudit
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.SU4RP
open YMMassGap.QuantumRigidity.WeakCouplingScaling
open YMMassGap.QuantumRigidity.CouplingFlowStrain

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) (g : A) (v : LieAxis Link d → A) :
    C.avg (g * lieDiv C v) = - ∑ i : LieAxis Link d, C.avg (C.X i g * v i) :=
  lieDiv_ibp C g v

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) (g f : A) :
    C.avg (g * C.H f) = C.avg (grad C.X g f) :=
  core_H_dirichlet C g f

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    {L : MetricLieAlg d} {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {h S : A} {f : ℝ} (v : LieAxis Link d → A)
    (heig : C.H h = f • h) (hcont : lieDiv C v = -S) :
    C.avg ((grad C.X h h - f • (h * h)) * S) = -strainForm C v h :=
  lieFrame_coupling_flow_strain hF v heig hcont

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    {L : MetricLieAlg d} {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {h : A} {f : ℝ} (v w : LieAxis Link d → A)
    (heig : C.H h = f • h) (hdiv : lieDiv C w = 0) :
    strainForm C w h = 0 ∧ strainForm C (fun i => v i + w i) h = strainForm C v h :=
  strain_invariant_under_div_free hF v w heig hdiv

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) (h : A) :
    strainForm C (fun i => (-2 : ℝ) • C.X i C.ℓ) h =
      -4 * ∑ i : LieAxis Link d, ∑ j : LieAxis Link d,
        C.avg (C.X i (C.X j C.ℓ) * (C.X i h * C.X j h)) :=
  heat_flow_strain_eq_bochner_vacuum C h

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    {L : MetricLieAlg d} {cA : ℝ} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {u s : A} (hpoisson : C.H u = s) :
    lieBending C u + (cA / 4) * C.avg (grad C.X u u) -
      2 * ∑ i : LieAxis Link d, C.mixed u i =
    C.avg (s * s) :=
  lieFrame_witten_bochner_flow hF hcas hpoisson

example {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) (S : ι → ι → ℝ) (ΔP lam_max : ℝ)
    (htrace : ∑ i : ι, S i i = ΔP)
    (hupper : ∀ ξ : ι → ℝ,
      ∑ i : ι, ∑ j : ι, S i j * ξ i * ξ j ≤ lam_max * ∑ i : ι, (ξ i) ^ 2) :
    ΔP / (Fintype.card ι : ℝ) ≤ lam_max :=
  flow_critical_point_trace_floor hcard S ΔP lam_max htrace hupper

example {N : ℕ} (hN : 2 ≤ N) :
    suNAsympRate N < (12 : ℝ) / ((N : ℝ) ^ 2 - 1) :=
  suN_local_flow_exceeds_asymp_rate hN

example {N : ℕ} (U_p : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    let w : ℝ → ℝ := fun t =>
      (Matrix.trace (U_p * (matJet2 t (Y 0) * matJet2 t (Y 1) * matJet2 t (Y 2) * matJet2 t (Y 3)))).re / (N : ℝ)
    HasDerivAt (deriv w) (plaqHessCurl U_p Y + plaqHessComm U_p Y) 0 :=
  suN_plaquette_hessian_split U_p Y

example {N : ℕ} (U_p : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hcomm : ∀ k l : Fin 4, Y k * Y l = Y l * Y k) :
    plaqHessComm U_p Y = 0 :=
  abelian_plaquette_hessian_comm_zero U_p Y hcomm

example {N : ℕ} (Y : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hskew : ∀ k : Fin 4, (Y k)ᴴ = -Y k) :
    plaqHessComm (1 : Matrix (Fin N) (Fin N) ℂ) Y = 0 ∧
    plaqHessCurl (1 : Matrix (Fin N) (Fin N) ℂ) Y ≤ 0 :=
  suN_plaquette_hessian_at_id_nonpos Y hskew

example {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Matrix (Fin N) (Fin N) ℂ) (Yp Ym : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
      Fᴴ = -F ∧ Matrix.trace F = 0 ∧
      (∀ k, (Yp k)ᴴ = -Yp k ∧ Matrix.trace (Yp k) = 0) ∧
      (∀ k, (Ym k)ᴴ = -Ym k ∧ Matrix.trace (Ym k) = 0) ∧
      plaqHessComm (1 + (ε : ℂ) • F) Yp = ε / (2 * (N : ℝ)) ∧
      plaqHessComm (1 + (ε : ℂ) • F) Ym = -(ε / (2 * (N : ℝ))) :=
  suN_plaquette_hessian_comm_indefinite hN hε

example {f_Lang lam D₀ E_slice : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hD₀ : 0 ≤ D₀)
    (hpoin : ∀ T : ℕ, 0 < T →
      f_Lang * ((T : ℝ) * D₀ +
        2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * (lam ^ k * D₀)) ≤
      (T : ℝ) * E_slice) :
    f_Lang * (((1 + lam) / (1 - lam)) * D₀) ≤ E_slice :=
  langevin_gap_bounds_transfer_susceptibility hlam0 hlam1 hD₀ hpoin

example {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (f_Lang : ℕ → ℝ) (hf_nonneg : ∀ L, 0 ≤ f_Lang L)
    (hphoton : ∀ L : ℕ, 1 ≤ L →
      f_Lang L * (C₂ * (L : ℝ) ^ 4) ≤ C₁ * (2 * Real.pi / (L : ℝ)) ^ 2 * (L : ℝ) ^ 4) :
    (∀ L : ℕ, 1 ≤ L → f_Lang L ≤ (4 * Real.pi ^ 2 * C₁ / C₂) / (L : ℝ) ^ 2) ∧
    Tendsto f_Lang atTop (nhds 0) :=
  u1_massless_langevin_gap_collapse hC₁ hC₂ f_Lang hf_nonneg hphoton

example {N : ℕ} {Λ β₀ B : ℝ} (hΛ : 0 < Λ)
    {μ μ' c Ψ ψ : ℝ → ℝ}
    (hμ0 : 0 < μ β₀)
    (hdμ : ∀ β, β₀ ≤ β → HasDerivAt μ (μ' β) β)
    (hdΨ : ∀ β, β₀ ≤ β → HasDerivAt Ψ (ψ β) β)
    (hstrain : ∀ β, β₀ ≤ β → -(2 * c β * μ β) ≤ μ' β)
    (hrate : ∀ β, β₀ ≤ β → 2 * c β ≤ suNAsympRate N + ψ β)
    (hμ_nonneg : ∀ β, β₀ ≤ β → 0 ≤ μ β)
    (hΨ_bdd : ∀ β, β₀ ≤ β → Ψ β - Ψ β₀ ≤ B) :
    let δ := μ β₀ * Λ * Real.exp (suNAsympRate N * β₀ - B)
    0 < δ ∧ ∀ β, β₀ ≤ β → δ * latSpacing Λ (suNAsympRate N) β ≤ μ β :=
  strain_bound_to_asymptotic_freedom_gap hΛ hμ0 hdμ hdΨ hstrain hrate hμ_nonneg hΨ_bdd

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    {Λ β₀ B : ℝ} (hΛ : 0 < Λ) (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < 1 / 72)
    {μ μ' cFlow Ψ ψ : ℝ → ℝ}
    (hanchor : -Real.log (72 * β₀) ≤ μ β₀)
    (hdμ : ∀ β, β₀ ≤ β → HasDerivAt μ (μ' β) β)
    (hdΨ : ∀ β, β₀ ≤ β → HasDerivAt Ψ (ψ β) β)
    (hstrain : ∀ β, β₀ ≤ β → -(2 * cFlow β * μ β) ≤ μ' β)
    (hrate : ∀ β, β₀ ≤ β → 2 * cFlow β ≤ suNAsympRate 4 + ψ β)
    (hμ_nonneg : ∀ β, β₀ ≤ β → 0 ≤ μ β)
    (hΨ_bdd : ∀ β, β₀ ≤ β → Ψ β - Ψ β₀ ≤ B) :
    let δ := (-Real.log (72 * β₀)) * Λ * Real.exp (suNAsympRate 4 * β₀ - B)
    0 < δ ∧
    ∀ (β : ℝ) (hβ : β₀ ≤ β)
      (f : LatticeL2SU4 a b c) (hf : su4TransferCLM a b c β f ≠ 0) (C_env : ℝ),
        0 < C_env →
        (∀ k : ℕ, inner ℝ f (((su4TransferCLM a b c β) ^ k) f) ≤
          C_env * Real.exp (-μ β * (k : ℝ))) →
        let a_lat := latSpacing Λ (suNAsympRate 4) β
        let L := su4BareDiscreteLatticeLaw a b c (hβ₀_pos.le.trans hβ)
                  (latSpacing_pos (c := suNAsympRate 4) hΛ β) f hf
        (∀ k : ℕ, δ ≤ L.stepFlex k) ∧
        (∀ K₀ K : ℕ, K₀ ≤ K →
          ∑ k ∈ Finset.Ico K₀ K, L.stepRecipLoss k ≤ 1 / δ - 1 / L.stepFlex K₀) ∧
        (∀ K₀ t₀ : ℕ, Real.log 1000 / δ ≤ (t₀ : ℝ) * a_lat →
          L.D (K₀ + t₀) / L.D K₀ ≤ 1 / 1000) :=
  strain_bound_to_su4_bare_reciprocal_budget a b c hΛ hβ₀_pos hβ₀_lt hanchor hdμ hdΨ hstrain hrate hμ_nonneg hΨ_bdd

end CouplingFlowStrainAudit

/-! ## 15. Thermodynamic Characteristic Propagation & Literal 4D `SU(4)` Finite-Box Pressure Ladder -/

section ThermalCharacteristicsAudit
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.Torus YMMassGap.ThermalBridge YMMassGap.ThermalBridge.Wilson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.WeakCouplingScaling
open YMMassGap.QuantumRigidity.ThermalCharacteristics

example {H Ht Hβ : ℝ → ℝ → ℝ} {Γ γ : ℝ → ℝ} {t₀ β₀ β₁ : ℝ}
    (hβ : β₀ ≤ β₁)
    (hΓ : ∀ s ∈ Icc β₀ β₁, HasDerivAt Γ (γ s) s)
    (hchain : ∀ s ∈ Icc β₀ β₁,
      let ts := t₀ * Real.exp (Γ s - Γ β₀)
      HasDerivAt (fun u => H (t₀ * Real.exp (Γ u - Γ β₀)) u)
        (Hβ ts s + (γ s * ts) * Ht ts s) s)
    (hchar : ∀ s ∈ Icc β₀ β₁,
      let ts := t₀ * Real.exp (Γ s - Γ β₀)
      Hβ ts s + (γ s * ts) * Ht ts s ≤ 0) :
    H (t₀ * Real.exp (Γ β₁ - Γ β₀)) β₁ ≤ H t₀ β₀ :=
  thermal_characteristic_propagation hβ hΓ hchain hchar

example {ι : Type*} [Fintype ι]
    {E E' : ι → ℝ → ℝ} {Γ γ : ℝ → ℝ} {t₀ β₀ β₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (hβ : β₀ ≤ β₁)
    (hdE : ∀ j s, s ∈ Icc β₀ β₁ → HasDerivAt (E j) (E' j s) s)
    (hdΓ : ∀ s ∈ Icc β₀ β₁, HasDerivAt Γ (γ s) s)
    (hsoft : ∀ j s, s ∈ Icc β₀ β₁ → -(γ s * E j s) ≤ E' j s) :
    Real.log (1 + ∑ j : ι, Real.exp (-(t₀ * Real.exp (Γ β₁ - Γ β₀) * E j β₁))) ≤
    Real.log (1 + ∑ j : ι, Real.exp (-(t₀ * E j β₀))) :=
  spectral_thermal_characteristic_of_softening_bound ht₀ hβ hdE hdΓ hsoft

example {N : ℕ} {A β_c ν : ℝ} (hA : 0 < A) (hν : 0 < ν) :
    (∀ β < β_c,
      HasDerivAt (fun x => A * (β_c - x) ^ ν) (-A * ν * (β_c - β) ^ (ν - 1)) β ∧
      (-(-A * ν * (β_c - β) ^ (ν - 1))) / (A * (β_c - β) ^ ν) = ν / (β_c - β)) ∧
    Tendsto (fun β : ℝ => ν / (β_c - β)) (𝓝[<] β_c) atTop ∧
    (∀ β : ℝ,
      HasDerivAt (fun x => A * Real.exp (-suNAsympRate N * x))
        (-(suNAsympRate N * (A * Real.exp (-suNAsympRate N * β)))) β ∧
      (-(-(suNAsympRate N * (A * Real.exp (-suNAsympRate N * β))))) /
        (A * Real.exp (-suNAsympRate N * β)) = suNAsympRate N) :=
  thermal_ratio_critical_blowup_vs_af hA hν

example {P P' Φ v : ℝ → ℝ} {C b : ℝ} {n : ℕ}
    (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hP0 : P 0 = 0)
    (hdP : ∀ x, HasDerivAt P (P' x) x)
    (hdΦ : ∀ x, HasDerivAt Φ (v x) x)
    (hmΦ : MonotoneOn Φ (Icc 0 b))
    (hv : ∀ x ∈ Ioo (0 : ℝ) b, P x ∈ Ioo (Real.exp (-(n : ℝ))) high → P' x ≤ v x * Wilson.cost C (P x))
    (lo : Real.exp (-(n : ℝ)) < high)
    (bad : high ≤ P b) :
    Real.log (n : ℝ) + potential C high ≤ Φ b - Φ 0 :=
  general_single_passage_scale hc hb hP0 hdP hdΦ hmΦ hv lo bad

example {L T : ℕ} [NeZero L] [NeZero T] (b : ℝ) (U : Config4SU4 L T) :
    YMMassGap.Torus.energy (su4Action b) (shift L L L T) U =
      6 * b * Fintype.card (YMMassGap.Site4 L T) - wilsonAction4SU4 b U :=
  su4_energy_wilson b U

example {m : ℕ} [NeZero m] (b : ℝ) :
    Real.log (torus (su4Action b) haarSU4 m m m m) =
      Real.log (wilsonPartition4SU4 m m b) - 6 * b * (m : ℝ) ^ 4 :=
  su4_torus_wilson b

example (k : ℕ) (b : ℝ) :
    YMMassGap.Torus.reading (su4Action 1) haarSU4 k b = su4Pressure (2 * rung k) b :=
  su4_reading_eq_pressure k b

example (n : ℕ) [NeZero n] (b : ℝ) :
    HasDerivAt (fun x => Real.log (wilsonPartition4SU4 n n x))
      (wilsonExpect4SU4 n n b (wilsonAction4SU4 1)) b :=
  su4_log_partition_deriv n b

example (n : ℕ) (b : ℝ) :
    HasDerivAt (su4Pressure n) (su4Response n b) b :=
  su4_pressure_deriv n b

example {B C : ℝ} (hC : 0 < C)
    (hmarginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, su4Pressure (2 * rung k) z ≤ 3 / 2000 →
      su4Response (2 * rung k) z ≤ C * (k + 1))
    {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3 * t ≤ n →
      ∃ w L, Level (links haarSU4 (Cube (2 * n) (2 * n) (2 * n) × Fin 3))
        (slab ((su4Action 1).at b) haarSU4 (shift₃ (2 * n) (2 * n) (2 * n)) (2 * t)) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links haarSU4 _) w u = 0 →
          Growth (signal (links haarSU4 _)
            (slab ((su4Action 1).at b) haarSU4 (shift₃ (2 * n) (2 * n) (2 * n)) (2 * t)) L u) gain :=
  su4_no_soft_of_plaquette_response hC hmarginal hb

example {B C : ℝ} (hC : 0 < C)
    (hconst : ∀ k : ℕ, ∀ z ∈ Icc 0 B, su4Pressure (2 * rung k) z ≤ 3 / 2000 →
      su4Response (2 * rung k) z ≤ C)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ} (hm : 1000 * b * C < m) :
    Test (table ((su4Action 1).at b) haarSU4) (rung m) :=
  su4_length_bound_exponential_gap hC hconst hb hm

example {C b : ℝ} {k : ℕ}
    (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hlo : Real.exp (-((2 * rung k : ℕ) : ℝ)) < high)
    (hsize : Real.exp (suNAsympRate 4 * b - potential C high) < ((2 * rung k : ℕ) : ℝ))
    (hctrl : ∀ x ∈ Ioo (0 : ℝ) b,
      su4Pressure (2 * rung k) x ∈ Ioo (Real.exp (-((2 * rung k : ℕ) : ℝ))) high →
      su4Response (2 * rung k) x ≤ suNAsympRate 4 * Wilson.cost C (su4Pressure (2 * rung k) x)) :
    Test (table ((su4Action 1).at b) haarSU4) (rung k) :=
  su4_single_passage_asymptotic_freedom hc hb hlo hsize hctrl

end ThermalCharacteristicsAudit

/-! ## 16. Exact Closed-Surface Non-Abelian Bianchi Frustration (`SU(2)`, `SU(3)`, `SU(4)`, All `SU(N)`) -/

section BianchiFrustrationAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.VacuumRearrangement
open YMMassGap.QuantumRigidity.BianchiFrustration

example (U₁ U₂ U₃ : SU2) (hbianchi : U₁ * U₂ * U₃ = 1) :
    let w1 := SU2.normTrace U₁
    let w2 := SU2.normTrace U₂
    let w3 := SU2.normTrace U₃
    SU2.normTrace (U₁ * U₂⁻¹) = 2 * w1 * w2 - w3 ∧
    SU2.normTrace (U₁ * U₂⁻¹) + SU2.normTrace (U₂ * U₃⁻¹) + SU2.normTrace (U₃ * U₁⁻¹) =
      2 * (w1 * w2 + w2 * w3 + w3 * w1) - (w1 + w2 + w3) :=
  su2_bianchi_figure8_collapse U₁ U₂ U₃ hbianchi

example :
    (energyBianchiSU2)ᵀ = energyBianchiSU2 ∧
    (∀ u : Fin 2 → ℝ,
      (∑ i, ∑ j, u i * energyBianchiSU2 i j * u j) =
        (9 / 8) * (u 0 + u 1 / 4) ^ 2 + (63 / 128) * u 1 ^ 2) ∧
    (∀ u : Fin 2 → ℝ,
      2 * (∑ i, ∑ j, sourceBianchiSU2 i * gramBianchiSU2 i j * u j) -
        (∑ i, ∑ j, u i * energyBianchiSU2 i j * u j) ≤ 1 / 63) ∧
    (let uStar : Fin 2 → ℝ := ![8 / 63, -(4 / 63)];
      2 * (∑ i, ∑ j, sourceBianchiSU2 i * gramBianchiSU2 i j * uStar j) -
        (∑ i, ∑ j, uStar i * energyBianchiSU2 i j * uStar j) = 1 / 63) ∧
    (∀ u : Fin 2 → ℝ,
      (∑ j, gramBianchiSU2 0 j * u j = 0) →
      (∑ j, gramBianchiSU2 1 j * u j = 0) → u = 0) :=
  su2_bianchi_total_collapse

example {N : ℝ} (hN : N ≠ 0) : (energyBianchi N)ᵀ = energyBianchi N :=
  energyBianchi_symm hN

example {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) (hu : u ≠ 0) : 0 < gBInner N u u :=
  gramBianchi_pos_def hN u hu

example {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    eBQuad N u =
      (3 * (N ^ 2 - 1) / (2 * N ^ 3)) * (u 0 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 +
      (3 * (N ^ 2 - 1) / N ^ 3) * (u 1 + 3 * (u 2 + u 3) / (4 * N ^ 2)) ^ 2 +
      (3 * (N ^ 2 - 1) * (8 * N ^ 2 - 11) / (16 * N ^ 7)) *
        (u 2 - 7 * u 3 / (8 * N ^ 2 - 11)) ^ 2 +
      (3 * (N ^ 2 - 1) * (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) / (2 * N ^ 7 * (8 * N ^ 2 - 11))) *
        u 3 ^ 2 :=
  energyBianchi_quad_ldl hN u

example {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) (hu : u ≠ 0) : 0 < eBQuad N u :=
  energyBianchi_pos_def hN u hu

example {N : ℝ} (hN : 2 ≤ N) :
    gBInner N (sourceBianchi N) eS1 = 3 / (4 * N ^ 3 * (N ^ 2 - 1)) ∧
    gBInner N (sourceBianchi N) ePr = 0 ∧
    gBInner N (sourceBianchi N) ePi = 0 :=
  sourceBianchi_leakage hN

example {N : ℝ} (hN : 4 ≤ N) :
    (∀ u, savingBianchi N u ≤ BFreeBianchi N) ∧
    savingBianchi N (vFreeBianchi N) = BFreeBianchi N ∧
    (∀ u, gBInner N eS1 u = 0 → gBInner N ePr u = 0 → savingBianchi N u ≤ BRealBianchi N) ∧
    (gBInner N eS1 (vRealBianchi N) = 0 ∧ gBInner N ePr (vRealBianchi N) = 0 ∧
      savingBianchi N (vRealBianchi N) = BRealBianchi N) ∧
    (∀ u, gBInner N eS1 u = 0 → gBInner N ePr u = 0 → gBInner N ePi u = 0 →
      savingBianchi N u ≤ BFullBianchi N) ∧
    (gBInner N eS1 (vFullBianchi N) = 0 ∧ gBInner N ePr (vFullBianchi N) = 0 ∧
      gBInner N ePi (vFullBianchi N) = 0 ∧ savingBianchi N (vFullBianchi N) = BFullBianchi N) :=
  bianchi_exact_optima hN

example {N : ℝ} (hN : 4 ≤ N) :
    BRealBianchi N / BFreeBianchi N = ratioBianchiReal N ∧
    BFullBianchi N / BFreeBianchi N = ratioBianchiFull N ∧
    ratioBianchiReal 4 = 427955 / 1129309 ∧
    ratioBianchiFull 4 = 1705 / 4816 :=
  bianchi_ratio_formulas hN

example {N : ℝ} (hN : 4 ≤ N) :
    (1 / 3 : ℝ) < ratioBianchiFull N ∧
    ratioBianchiFull N < ratioBianchiReal N ∧
    ratioBianchiReal N < (2 / 5 : ℝ) ∧
    (2 / 5 : ℝ) < (39 / 40 : ℝ) ∧
    (39 / 40 : ℝ) ≤ ratioFull N ∧
    ratioFull N < 1 :=
  bianchi_frustration_ceiling hN

example :
    Tendsto ratioBianchiFull atTop (nhds (1 / 3)) ∧
    Tendsto ratioBianchiReal atTop (nhds (1 / 3)) ∧
    Tendsto ratioFull atTop (nhds 1) :=
  bianchi_ratio_tendsto_one_third

example :
    (∀ j : Fin 4, (∑ i : Fin 4, su3BaryonVec i * lapBianchi 3 i j) = 4 * su3BaryonVec j) ∧
    (energyBianchiSU3)ᵀ = energyBianchiSU3 ∧
    (∀ u : Fin 4 → ℝ, e3Quad u =
      (4 / 9) * (u 0 + u 2 / 18 - u 3 / 18) ^ 2 +
      (4 / 3) * u 1 ^ 2 +
      (44 / 729) * (u 2 + 5 * u 3 / 22) ^ 2 +
      (17 / 297) * u 3 ^ 2) ∧
    (∀ u : Fin 4 → ℝ, u ≠ 0 → 0 < e3Quad u) :=
  su3_baryon_eigenvector_and_pos_def

example :
    (∀ u, savingBianchiSU3 u ≤ 139 / 1880064) ∧
    (let uF : Fin 4 → ℝ := ![9 / 1088, -(1 / 192), 1 / 272, 13 / 1088];
      savingBianchiSU3 uF = 139 / 1880064) ∧
    (∀ u, g3Inner eS1 u = 0 → g3Inner ePr u = 0 → savingBianchiSU3 u ≤ 917 / 23371776) ∧
    (let uR : Fin 4 → ℝ := ![41 / 40576, -(391 / 81152), -(579 / 81152), 897 / 81152];
      g3Inner eS1 uR = 0 ∧ g3Inner ePr uR = 0 ∧ savingBianchiSU3 uR = 917 / 23371776) ∧
    (∀ u, g3Inner eS1 u = 0 → g3Inner ePr u = 0 → g3Inner ePi u = 0 →
      savingBianchiSU3 u ≤ 3 / 106496) ∧
    (let uC : Fin 4 → ℝ := ![0, -(15 / 3328), -(9 / 3328), -(9 / 3328)];
      g3Inner eS1 uC = 0 ∧ g3Inner ePr uC = 0 ∧ g3Inner ePi uC = 0 ∧
      savingBianchiSU3 uC = 3 / 106496) ∧
    ((917 / 23371776 : ℝ) / (139 / 1880064) = 46767 / 88126) ∧
    ((3 / 106496 : ℝ) / (139 / 1880064) = 1377 / 3614) ∧
    ((1377 / 3614 : ℝ) < ratioFull 3) :=
  su3_bianchi_exact_ratios

end BianchiFrustrationAudit

/-! ## 17. Vacuum Convexity Deficit, Singlet Bending Dichotomy & Moving-Frame Ceiling -/

section VacuumConvexityCeilingAudit
open Gromov.Physics Gromov.Physics.YangMills YMMassGap
open YMMassGap.Vacuum.Magnetic YMMassGap.Turning
open YMMassGap.QuantumRigidity YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.VacuumConvexityCeiling

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) :
    C.avg (lap C.X C.ℓ) = -2 * C.avg (grad C.X C.ℓ C.ℓ) :=
  lieFrame_global_concavity C

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A] {d : ℕ}
    (C : Core (LieAxis Link d) A) (hnonconst : 0 < C.avg (grad C.X C.ℓ C.ℓ)) :
    C.avg (lap C.X C.ℓ) < 0 :=
  lieFrame_global_concavity_strict C hnonconst

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {f : A} (hM : 0 < C.avg (grad C.X f f)) :
    C.avg (C.H f * C.H f) / C.avg (grad C.X f f) =
      lieBending C f / C.avg (grad C.X f f) + cA / 4 - harvestedConvexity C f :=
  bochner_convexity_deficit_identity hF hcas hM

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    {f : A} (hM : 0 < C.avg (grad C.X f f)) (δ : ℝ) :
    δ ≤ C.avg (C.H f * C.H f) / C.avg (grad C.X f f) ↔
      harvestedConvexity C f ≤ cA / 4 + lieBending C f / C.avg (grad C.X f f) - δ :=
  bochner_convexity_ceiling_iff hF hcas hM δ

example {cA κ M₁ B V_conv Δ : ℝ} (hκ : 0 < κ) (hM : 0 < M₁) (hB : 0 ≤ B)
    (hbal : Δ * M₁ = B + (cA / 4) * κ * M₁ - κ * V_conv * M₁)
    (hsub : Δ < (cA / 4) * κ) :
    0 < cA / 4 - Δ / κ ∧ cA / 4 - Δ / κ ≤ V_conv ∧ 0 < V_conv :=
  sub_ricci_forces_positive_convexity hκ hM hB hbal hsub

example {d : ℕ} (hd : 1 ≤ d) {ω : ℝ} (hω : 0 < ω) :
    let M1_lin : ℝ := 1
    let B_lin : ℝ := 0
    let Vconv_lin : ℝ := -2 * ω
    let Delta_lin : ℝ := B_lin / M1_lin - Vconv_lin
    let M1_quad : ℝ := 4 * ((d : ℝ) / (2 * ω))
    let B_quad : ℝ := 4 * (d : ℝ)
    let Vconv_quad : ℝ := -2 * ω
    let Delta_quad : ℝ := B_quad / M1_quad - Vconv_quad
    (B_lin / M1_lin = 0 ∧ Delta_lin = 2 * ω) ∧
    (B_quad / M1_quad = 2 * ω ∧ Delta_quad = 4 * ω ∧ B_quad / M1_quad = Delta_quad / 2) :=
  abelian_linear_vs_nonabelian_singlet_bending hd hω

example {A d e z κ N Δ V_conv : ℝ} (H : LinkBudget A d e z) (hκ : 0 < κ) (hN : 0 < N)
    (hboch : Δ * N = 6 * κ * N * e - κ * V_conv * N) :
    (d ≤ 1 / (100 * (1 + A)) → 3 / 2 - Δ / κ < V_conv) ∧
    (d = 0 → 3 - Δ / κ ≤ V_conv) :=
  moving_frame_convexity_jump H hκ hN hboch

example (γ : ℝ) :
    let ℓ : ℝ → ℝ := fun x => Real.log (Real.cosh (γ * x))
    (∀ x, HasDerivAt ℓ (γ * Real.tanh (γ * x)) x) ∧
    HasDerivAt (fun x => γ * Real.tanh (γ * x)) (γ ^ 2) 0 ∧
    (0 < γ → Real.cosh 0 / Real.cosh γ ≤ 2 * Real.exp (-γ)) ∧
    Tendsto (fun g : ℝ => g ^ 2) atTop atTop :=
  twowell_neck_convexity_blowup γ

example {cA : ℝ} {S : YMMassGap.Bending.Spectrum} (E : GeneralExperiment cA S) (live : S.Excited)
    {δ : ℝ} (hδ : 0 < δ)
    (hceil : ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
      (E.cutoff n).cut < t ∧
      0 < E.κ n ∧
      0 < (E.cutoff n).M t ∧
      (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
        cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) :
    E.Survives δ ∧
    δ ≤ S.edge ∧
    (∀ T : ℝ, S.cut < T →
      ∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ 1 / δ - 1 / S.M T) :=
  convexity_ceiling_implies_survives_and_reciprocal E live hδ hceil

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hceil : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := YMMassGap.Vacuum.detector Q.sector h
      let E := F.read x hx h
      ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        (E.cutoff n).cut < t ∧
        0 < E.κ n ∧
        0 < (E.cutoff n).M t ∧
        (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
          cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) - δ / E.κ n) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m :=
  convexity_ceiling_to_final_atMass Q F hδ hceil

end VacuumConvexityCeilingAudit

/-! ## 18. Gauge Tensor Geometry (GTG) & Exact `K`-Interlocking Bianchi Frustration -/

section GaugeTensorGeometryAudit
open YMMassGap.QuantumRigidity.BianchiFrustration
open YMMassGap.QuantumRigidity.GaugeTensorGeometry

example {d k : ℕ} (hk : 1 ≤ k)
    (g gInv : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hinvL : ∀ i, gInv i * g i = 1) (hinvR : ∀ i, g i * gInv i = 1)
    (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    let gWrap : Fin (k + 1) → Matrix (Fin d) (Fin d) ℂ :=
      fun i => g ⟨i.val % k, Nat.mod_lt _ (by omega)⟩
    let gInvWrap : Fin (k + 1) → Matrix (Fin d) (Fin d) ℂ :=
      fun i => gInv ⟨i.val % k, Nat.mod_lt _ (by omega)⟩
    Matrix.trace (cycProd k (fun i => gWrap i.castSucc * A i * gInvWrap i.succ)) =
      Matrix.trace (cycProd k A) :=
  cycProd_gauge_invariant hk g gInv hinvL hinvR A

example {d k : ℕ} (hk : 2 ≤ k) (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    ‖Matrix.trace (cycProd k A)‖ ≤ ∏ j : Fin k, matFrob (A j) :=
  trace_cycProd_le_prod_frob hk A

example {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    (∀ A : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ j, matFrob (A j) = 1) →
      bianchiTensorEval A ≤ (Real.sqrt (d : ℝ))⁻¹ ^ k) ∧
    (∃ A : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ j, matFrob (A j) = 1) ∧
      bianchiTensorEval A = (Real.sqrt (d : ℝ))⁻¹ ^ k) ∧
    ((Real.sqrt (d : ℝ))⁻¹ ^ k) ^ 2 = ((d : ℝ) ^ k)⁻¹ ∧
    -Real.log (((Real.sqrt (d : ℝ))⁻¹ ^ k) ^ 2) = fullMultiLegPrice k d :=
  bianchiTensor_injective_norm_exact hd hk

example {d k m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (Real.sqrt ((d ^ m : ℕ) : ℝ))⁻¹ ^ k = ((Real.sqrt (d : ℝ))⁻¹ ^ k) ^ m ∧
    fullMultiLegPrice k (d ^ m) / (m : ℝ) = fullMultiLegPrice k d :=
  bianchiTensor_kronecker_multiplicative hd hm

example (k k₁ k₂ d : ℕ) :
    irreducibleBianchiExcess k d = ((k : ℝ) - 2) * Real.log (d : ℝ) ∧
    irreducibleBianchiExcess k 1 = 0 ∧
    irreducibleBianchiExcess 2 d = 0 ∧
    (2 ≤ d → 3 ≤ k → 0 < irreducibleBianchiExcess k d) ∧
    irreducibleBianchiExcess 6 d = 4 * Real.log (d : ℝ) ∧
    (2 ≤ k₁ → 2 ≤ k₂ →
      irreducibleBianchiExcess k₁ d + irreducibleBianchiExcess k₂ d =
        irreducibleBianchiExcess (k₁ + k₂ - 2) d) ∧
    (2 ≤ d → 0 < (1 : ℝ) / (d : ℝ) ∧ (1 : ℝ) / (d : ℝ) ≤ 1 / 2) :=
  bianchiTensor_multileg_excess_and_gluing k k₁ k₂ d

example {G : Type*} [Group G]
    (X00 X10 X01 X11 Y00 Y10 Y01 Y11 Z00 Z10 Z01 Z11 : G) :
    let Fz0 := X00 * Y10 * X10⁻¹ * Y00⁻¹
    let Fy0 := Z00 * X01 * Z10⁻¹ * X00⁻¹
    let Fx0 := Y00 * Z01 * Y01⁻¹ * Z00⁻¹
    let Fx1 := X00 * (Z10 * Y11 * Z11⁻¹ * Y10⁻¹) * X00⁻¹
    let Fz1 := Z00 * (Y01 * X11 * Y11⁻¹ * X01⁻¹) * Z00⁻¹
    let Fy1 := Y00 * (X10 * Z11 * X11⁻¹ * Z01⁻¹) * Y00⁻¹
    Fz0 * Fy1 * Fx0 * Fz1 * Fy0 * Fx1 = 1 :=
  cube_bianchi_identity X00 X10 X01 X11 Y00 Y10 Y01 Y11 Z00 Z10 Z01 Z11

example {K N : ℝ} (hN : N ≠ 0) : (energyInterlock K N)ᵀ = energyInterlock K N :=
  energyInterlock_symm hN

example {K N : ℝ} (hK : 3 ≤ K) (hN : 2 ≤ N) (u : Fin 4 → ℝ) (hu : u ≠ 0) :
    0 < gIInner K N u u :=
  gramInterlock_pos_def hK hN u hu

example {K N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    eIQuad K N u =
      (K * (K - 1) * (N ^ 2 - 1) / (4 * N ^ 3)) *
        (u 0 + (K - 2) * (u 2 - u 3) / (2 * N ^ 2)) ^ 2 +
      (K * (K - 1) * (K - 2) * (N ^ 2 - 1) / (2 * N ^ 3)) *
        (u 1 + 3 * (u 2 + u 3) / (4 * N ^ 2)) ^ 2 +
      (K * (K - 1) * (K - 2) * (N ^ 2 - 1) * (8 * N ^ 2 - 11) / (32 * N ^ 7)) *
        (u 2 - 7 * u 3 / (8 * N ^ 2 - 11)) ^ 2 +
      (K * (K - 1) * (K - 2) * (N ^ 2 - 1) * (4 * N ^ 2 - 9) * (2 * N ^ 2 - 1) /
        (4 * N ^ 7 * (8 * N ^ 2 - 11))) * u 3 ^ 2 :=
  energyInterlock_quad_ldl hN u

example {K N : ℝ} (hK : 3 ≤ K) (hN : 2 ≤ N) (u : Fin 4 → ℝ) (hu : u ≠ 0) :
    0 < eIQuad K N u :=
  energyInterlock_pos_def hK hN u hu

example {K N : ℝ} (hN : 2 ≤ N) :
    gIInner K N (sourceInterlock K N) eS1 =
      K * (K - 1) * (K - 2) / (8 * N ^ 3 * (N ^ 2 - 1)) ∧
    gIInner K N (sourceInterlock K N) ePr =
      K * (K - 1) * (K - 2) * (K - 3) / (16 * N ^ 5 * (N ^ 2 - 1)) ∧
    gIInner K N (sourceInterlock K N) ePi =
      -(K * (K - 1) * (K - 2) * (K - 3) / (16 * N ^ 5 * (N ^ 2 - 1))) :=
  sourceInterlock_leakage hN

example {K N : ℝ} (hK : 3 ≤ K) (hN : 4 ≤ N) :
    (∀ u, savingInterlock K N u ≤ BFreeInterlock K N) ∧
    savingInterlock K N (vFreeInterlock K N) = BFreeInterlock K N ∧
    (∀ u, gIInner K N eS1 u = 0 → gIInner K N ePr u = 0 →
      savingInterlock K N u ≤ BRealInterlock K N) ∧
    (gIInner K N eS1 (vRealInterlock K N) = 0 ∧ gIInner K N ePr (vRealInterlock K N) = 0 ∧
      savingInterlock K N (vRealInterlock K N) = BRealInterlock K N) ∧
    (∀ u, gIInner K N eS1 u = 0 → gIInner K N ePr u = 0 → gIInner K N ePi u = 0 →
      savingInterlock K N u ≤ BFullInterlock K N) ∧
    (gIInner K N eS1 (vFullInterlock K N) = 0 ∧ gIInner K N ePr (vFullInterlock K N) = 0 ∧
      gIInner K N ePi (vFullInterlock K N) = 0 ∧
      savingInterlock K N (vFullInterlock K N) = BFullInterlock K N) :=
  interlock_exact_optima hK hN

example {K N : ℝ} (hK : 3 ≤ K) (hN : 4 ≤ N) :
    BRealInterlock K N / BFreeInterlock K N = ratioInterlockReal K N ∧
    BFullInterlock K N / BFreeInterlock K N = ratioInterlockFull K N ∧
    ratioInterlockFull 3 N = ratioBianchiFull N ∧
    ratioInterlockReal 3 N = ratioBianchiReal N ∧
    ratioInterlockFull 4 4 = 6820 / 31199 ∧
    ratioInterlockReal 4 4 = 27389120 / 117054191 ∧
    ratioInterlockFull 6 4 = 6820 / 55069 ∧
    ratioInterlockReal 6 4 = 27389120 / 206611021 :=
  interlock_ratio_formulas hK hN

example :
    (∀ {K₁ K₂ N : ℝ}, 3 ≤ K₁ → K₁ < K₂ → 4 ≤ N →
      ratioInterlockFull K₂ N < ratioInterlockFull K₁ N ∧
      ratioInterlockReal K₂ N < ratioInterlockReal K₁ N) ∧
    (∀ {K : ℝ}, 3 ≤ K →
      Tendsto (fun N : ℝ => ratioInterlockFull K N) atTop (nhds (1 / (2 * K - 3))) ∧
      Tendsto (fun N : ℝ => ratioInterlockReal K N) atTop (nhds (1 / (2 * K - 3)))) ∧
    (∀ {N : ℝ}, 4 ≤ N →
      Tendsto (fun K : ℝ => ratioInterlockFull K N) atTop (nhds 0) ∧
      Tendsto (fun K : ℝ => ratioInterlockReal K N) atTop (nhds 0)) :=
  interlock_strict_antitone_and_limits

end GaugeTensorGeometryAudit

/-! ## 19. Connecting Gauge Tensor Geometry (GTG) to the Vacuum-Convexity Ceiling -/

section GTGConvexityBridgeAudit
open Gromov.Physics Gromov.Physics.YangMills YMMassGap
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.GTGConvexityBridge

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) (f : A) (i : LieAxis Link d) :
    C.X i (lap C.X f) = lap C.X (C.X i f) :=
  lieFrame_comm_lap_zero hF f i

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) {V_B : A} {E₀ : ℝ}
    (hric : lap C.X C.ℓ + grad C.X C.ℓ C.ℓ = V_B - algebraMap ℝ A E₀)
    (i : LieAxis Link d) :
    C.H (C.X i C.ℓ) = -C.X i V_B :=
  lieFrame_riccati_gradient_eq hF hric i

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA) {V_B : A} {E₀ : ℝ}
    (hric : lap C.X C.ℓ + grad C.X C.ℓ C.ℓ = V_B - algebraMap ℝ A E₀) :
    lieBending C C.ℓ + (cA / 4) * C.avg (grad C.X C.ℓ C.ℓ) =
      (1 / 2 : ℝ) * C.avg (lap C.X V_B) :=
  lieFrame_riccati_commutator_tax hF hcas hric

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA) {V_B : A} {E₀ : ℝ}
    (hric : lap C.X C.ℓ + grad C.X C.ℓ C.ℓ = V_B - algebraMap ℝ A E₀) :
    lieBending C C.ℓ = (1 / 2 : ℝ) * C.avg (lap C.X V_B) - (cA / 4) * C.avg (grad C.X C.ℓ C.ℓ) ∧
    (0 < cA → 0 < C.avg (grad C.X C.ℓ C.ℓ) →
      lieBending C C.ℓ < (1 / 2 : ℝ) * C.avg (lap C.X V_B)) ∧
    (cA = 0 → lieBending C C.ℓ = (1 / 2 : ℝ) * C.avg (lap C.X V_B)) :=
  riccati_tax_caps_hessian_budget hF hcas hric

example {cA H_sym B M₁ V_conv Δ K₄ δ : ℝ}
    (hM : 0 < M₁) (hbal : Δ = B / M₁ + cA / 4 - V_conv)
    (hcs : |V_conv| ≤ 2 * K₄ * Real.sqrt H_sym) :
    (2 * K₄ * Real.sqrt H_sym ≤ cA / 4 + B / M₁ - δ →
      V_conv ≤ cA / 4 + B / M₁ - δ ∧ δ ≤ Δ) ∧
    (0 ≤ B → Δ < cA / 4 → cA / 4 - Δ ≤ 2 * K₄ * Real.sqrt H_sym) :=
  riccati_budget_to_convexity_ceiling_and_gap hM hbal hcs

example {cA B M₁ K₄ c_vol Vol H_sym : ℝ}
    (hK : 0 < K₄) (hc : 0 < c_vol)
    (hext : c_vol * Vol ≤ H_sym)
    (hlarge : ((cA / 4 + B / M₁) / (2 * K₄)) ^ 2 / c_vol < Vol) :
    cA / 4 + B / M₁ - 2 * K₄ * Real.sqrt H_sym < 0 :=
  global_hessian_volume_collapse hK hc hext hlarge

example {ι : Type*} [Fintype ι]
    (M Q : ι → ι → ℝ) (g : ι → ℝ) {Λ_row : ℝ}
    (hMsym : ∀ i j, M i j = M j i) (hMnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j : ι, M i j ≤ Λ_row)
    (hQ : ∀ i j, |Q i j| ≤ M i j * g i * g j) :
    |∑ i : ι, ∑ j : ι, Q i j| ≤ Λ_row * ∑ i : ι, (g i) ^ 2 :=
  schur_local_hessian_volume_uniform_bound M Q g hMsym hMnn hrow hQ

example {ι : Type*} [Fintype ι]
    (M Q : ι → ι → ℝ) (g : ι → ℝ)
    {cA B M₁ V_conv Δ K₄_loc H_link_max Λ_row δ : ℝ}
    (hM : 0 < M₁) (hM_eq : M₁ = ∑ i : ι, (g i) ^ 2)
    (hV_eq : V_conv = (∑ i : ι, ∑ j : ι, Q i j) / M₁)
    (hMsym : ∀ i j, M i j = M j i) (hMnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j : ι, M i j ≤ Λ_row)
    (hQ : ∀ i j, |Q i j| ≤ M i j * g i * g j)
    (hloc : Λ_row ≤ 2 * K₄_loc * Real.sqrt H_link_max)
    (hbal : Δ = B / M₁ + cA / 4 - V_conv) :
    |V_conv| ≤ 2 * K₄_loc * Real.sqrt H_link_max ∧
    (2 * K₄_loc * Real.sqrt H_link_max ≤ cA / 4 + B / M₁ - δ →
      V_conv ≤ cA / 4 + B / M₁ - δ ∧ δ ≤ Δ) :=
  localized_riccati_convexity_ceiling_and_gap M Q g hM hM_eq hV_eq hMsym hMnn hrow hQ hloc hbal

example {C : ℕ → ℝ} {Cstar γ : ℝ} (hCpos : ∀ k, 0 < C k) (hCstar : 0 < Cstar) (hγ : 0 < γ)
    (hstep : ∀ k, C k < Cstar → 1 / Real.sqrt (C (k + 1)) ≤ 1 / Real.sqrt (C k) - γ) :
    ∃ k : ℕ,
      Cstar ≤ C k ∧
      (k : ℝ) ≤ max 0 (1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar) / γ + 1 ∧
      (2 : ℝ) ^ k ≤ 2 * Real.exp ((Real.log 2 / γ) * max 0 (1 / Real.sqrt (C 0) - 1 / Real.sqrt Cstar)) :=
  gtg_commutator_doubling_descent hCpos hCstar hγ hstep

example {β C₀ : ℝ} (hβ : 0 ≤ β) (hC₀ : 0 < C₀) (hfloor : 240 ≤ su4Loss β ^ 2 * C₀) :
    1 / Real.sqrt C₀ ≤ su4Loss β / Real.sqrt 240 ∧
    su4Loss β = 1 + 15 * (1 + 6 * β) * (2 + 4 * Real.exp 1) :=
  su4_local_floor_gives_linear_rg_depth hβ hC₀ hfloor

example {cN α B Cstar μstar β Δ_lat : ℝ} {C : ℕ → ℝ}
    (hcN : 0 < cN) (hα : 0 < α) (hCstar : 0 < Cstar) (hμ : 0 < μstar) (hβ : 0 ≤ β)
    (hCpos : ∀ k, 0 < C k)
    (huv : 1 / Real.sqrt (C 0) ≤ α * β + B)
    (hstep : ∀ k, C k < Cstar →
      1 / Real.sqrt (C (k + 1)) ≤ 1 / Real.sqrt (C k) - (α * Real.log 2) / cN)
    (hcross : ∀ k : ℕ, Cstar ≤ C k → μstar / (2 : ℝ) ^ k ≤ Δ_lat) :
    let τ₀ : ℝ := 2 * Real.exp (cN * max 0 B / α)
    0 < μstar / τ₀ ∧
    (∃ k : ℕ, Cstar ≤ C k ∧ (2 : ℝ) ^ k * Real.exp (-cN * β) ≤ τ₀) ∧
    μstar / τ₀ ≤ Δ_lat / Real.exp (-cN * β) :=
  gtg_scale_crossing_to_physical_gap hcN hα hCstar hμ hβ hCpos huv hstep hcross

example {g : YMMassGap.ContinuumTarget.Gauge} {Ref : YMMassGap.ContinuumTarget.Reference g}
    (Q : YMMassGap.ContinuumTarget.Theory Ref)
    {cA : ℝ} (F : GeneralFamily cA Q.sector)
    {cN α B Cstar μstar : ℝ}
    (hcN : 0 < cN) (hα : 0 < α) (hCstar : 0 < Cstar) (hμ : 0 < μstar)
    (hgtg : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      let S := YMMassGap.Vacuum.detector Q.sector h
      let E := F.read x hx h
      ∀ T₀ : ℝ, ∃ t > max S.cut T₀, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        (E.cutoff n).cut < t ∧
        0 < E.κ n ∧
        0 < (E.cutoff n).M t ∧
        ∃ β : ℝ, 0 ≤ β ∧
        ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
        1 / Real.sqrt (C 0) ≤ α * β + B ∧
        (∀ k, C k < Cstar →
          1 / Real.sqrt (C (k + 1)) ≤ 1 / Real.sqrt (C k) - (α * Real.log 2) / cN) ∧
        (∀ k : ℕ, Cstar ≤ C k →
          (-(E.split.vacuum n t) / (E.κ n * (E.cutoff n).M t)) ≤
            cA / 4 + E.split.bend n t / (E.κ n * (E.cutoff n).M t) -
            (μstar / ((2 : ℝ) ^ k * Real.exp (-cN * β))) / E.κ n)) :
    let δ : ℝ := μstar / (2 * Real.exp (cN * max 0 B / α))
    (∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m) ∧
    (∀ C_u1 : ℕ → ℝ, (∀ k, C_u1 k = 0) → ¬ (∀ k, 0 < C_u1 k)) :=
  gtg_doubling_to_vacuum_convexity_and_final_atMass Q F hcN hα hCstar hμ hgtg

example :
    (∀ N : ℝ, 2 ≤ N → 4 < 4 * N ^ 2 / (N ^ 2 - 1)) ∧
    (4 * (2 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 - 1) = 16 / 3) ∧
    (4 * (3 : ℝ) ^ 2 / ((3 : ℝ) ^ 2 - 1) = 9 / 2) ∧
    (4 * (4 : ℝ) ^ 2 / ((4 : ℝ) ^ 2 - 1) = 64 / 15) ∧
    Tendsto (fun N : ℝ => 4 * N ^ 2 / (N ^ 2 - 1)) atTop (nhds 4) ∧
    (∀ N : ℝ, 2 ≤ N → (3 / 4 : ℝ) ≤ 1 - 1 / N ^ 2 ∧ 1 - 1 / N ^ 2 < 1) ∧
    (1 - 1 / (2 : ℝ) ^ 2 = 3 / 4 ∧ 1 - 1 / (3 : ℝ) ^ 2 = 8 / 9 ∧ 1 - 1 / (4 : ℝ) ^ 2 = 15 / 16) ∧
    Tendsto (fun N : ℝ => 1 - 1 / N ^ 2) atTop (nhds 1) :=
  gtg_gaussian_ratio_exact_suN

end GTGConvexityBridgeAudit

/-! ## 20. Unified Quantum Rigidity & Flexibility Framework (`unified_flow_rigidity`) -/

section UnifiedFlowRigidityAudit
open Gromov.Physics Gromov.Physics.YangMills YMMassGap
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.UnifiedFlowRigidity
open YMMassGap.StripResponse

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {C : Core (LieAxis Link d) A}
    (hF : LieFrame L C) (u : A) (i j : LieAxis Link d) :
    covVorticity L C (fun k => C.X k u) i j = 0 :=
  covVorticity_grad_eq_zero hF u i j

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    (C : Core (LieAxis Link d) A) (hcas : HasAdjointCasimir L cA)
    (v : LieAxis Link d → A) (hconst : ∀ i j, C.X i (v j) = 0) :
    symStrainNormSq C v = 0 ∧ covVorticityNormSq L C v = (cA / 4) * vecNormSq C v :=
  covVorticity_const_norm_sq C hcas v hconst

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (v : LieAxis Link d → A) :
    symStrainNormSq C v + (cA / 4) * vecNormSq C v + vacConcavityForm C v =
      C.avg (lieDiv C v * lieDiv C v) + covVorticityNormSq L C v :=
  weighted_korn_bochner_rigidity hF hcas v

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA) (u : A) :
    symStrainNormSq C (fun i => C.X i u) + (cA / 4) * vecNormSq C (fun i => C.X i u) +
      vacConcavityForm C (fun i => C.X i u) =
    C.avg (C.H u * C.H u) :=
  korn_bochner_of_grad hF hcas u

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (w : LieAxis Link d → A) (hdiv : lieDiv C w = 0) :
    (symStrainNormSq C w + (cA / 4) * vecNormSq C w + vacConcavityForm C w =
      covVorticityNormSq L C w) ∧
    (0 ≤ vacConcavityForm C w → (cA / 4) * vecNormSq C w ≤ covVorticityNormSq L C w) ∧
    (0 < cA → 0 ≤ vacConcavityForm C w → covVorticityNormSq L C w = 0 →
      vecNormSq C w = 0) :=
  korn_bochner_div_free_tradeoff hF hcas w hdiv

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {C : Core (LieAxis Link d) A} (hF : LieFrame L C)
    {h S : A} {f : ℝ} (u : LieAxis Link d → A) (heig : C.H h = f • h) :
    C.avg ((grad C.X h h - f • (h * h)) * S) =
      -strainForm C u h +
      C.avg ((grad C.X h h - f • (h * h)) * (S + lieDiv C u)) :=
  approximate_flow_strain_residual hF u heig

example {vP g2 vL : ℝ} (hvP : 0 < vP) (hvL : 0 < vL) (hcs : g2 ^ 2 ≤ vP * vL) :
    let c1 := g2 / vL
    let R2 := g2 ^ 2 / (vP * vL)
    0 ≤ R2 ∧ R2 ≤ 1 ∧
    vP - 2 * c1 * g2 + c1 ^ 2 * vL = (1 - R2) * vP ∧
    ∀ c : ℝ, (1 - R2) * vP ≤ vP - 2 * c * g2 + c ^ 2 * vL :=
  wilson_flow_optimal_screening_residual hvP hvL hcs

example {f₀ E_pull E_kin δE₀ cov overlapSq : ℝ}
    (hf₀ : 0 < f₀) (hspec : f₀ * (1 - overlapSq) ≤ E_pull)
    (hmarkov : overlapSq ≤ δE₀ / f₀) (hpull : E_pull = E_kin + δE₀ + cov) :
    f₀ ≤ E_kin + 2 * δE₀ + cov :=
  finite_step_transport_rigidity hf₀ hspec hmarkov hpull

example {slope f σ χ_IR : ℝ} (hf : 0 < f) (hχ : 0 < χ_IR)
    (hstep : ∀ d : ℝ, 0 < d → d * slope ≤ f + 2 * σ * d * f + d ^ 2 * χ_IR) :
    slope ≤ 2 * σ * f + 2 * Real.sqrt (f * χ_IR) :=
  uv_screened_variational_slope_bound hf hχ hstep

example {slope f σ c₀ α L R : ℝ} (hf : 0 < f) (hc₀ : 0 < c₀) (hα : 0 < α) (hL : 0 < L)
    (hR : R = α * L) {χ_IR : ℝ} (hχ_pos : 0 < χ_IR) (hχ_le : χ_IR ≤ c₀ * (L / R) ^ 3 * f)
    (hstep : ∀ d : ℝ, 0 < d → d * slope ≤ f + 2 * σ * d * f + d ^ 2 * χ_IR) :
    slope ≤ (2 * σ + 2 * Real.sqrt (c₀ / α ^ 3)) * f :=
  uv_flow_closes_L_sq_shortfall hf hc₀ hα hL hR hχ_pos hχ_le hstep

example {meanE_L meanE_3L meanDiv_L meanDiv_3L bulk_L : ℝ}
    (hdivL : meanDiv_L = 0) (hdiv3L : meanDiv_3L = 0) :
    meanE_3L - 81 * meanE_L =
      (meanE_3L + meanDiv_3L - 81 * bulk_L) -
      81 * (meanE_L + meanDiv_L - bulk_L) :=
  flow_screened_corridor_energy_invariant hdivL hdiv3L

example (g : ContinuumTarget.Gauge) {A : Torus.Action g.G}
    (H : Torus.Sized A (Torus.haar g.G))
    {C : ℝ → ℝ} (hC : ∀ B, 0 < C B) (bulk : ℝ → ℕ → ℝ → ℝ)
    (hres : ∀ B k (z : ℝ), 0 ≤ z → z ≤ B →
      1/2000 < Torus.reading A (Torus.haar g.G) k z →
      Torus.reading A (Torus.haar g.G) k z ≤ 3/2000 →
        (meanEnergy A (Torus.haar g.G) (Torus.rung (k+1)) z - 81 * bulk B k z) -
          81 * (meanEnergy A (Torus.haar g.G) (Torus.rung k) z - bulk B k z) ≤
        C B * ((k : ℝ) + 1)) :
    Reached g A :=
  unified_flow_screened_corridor_reached g H hC bulk hres

example {C_N C_U ν : ℝ} (hCN : 0 < C_N) (hCU : 0 < C_U) (hν : 0 < ν) :
    (¬ Summable fun _k : ℕ => 1 / C_N) ∧
    (Summable fun k : ℕ => 1 / (C_U * ((3 : ℝ) ^ (1 / ν)) ^ k)) :=
  suN_strain_vs_u1_critical_corridor hCN hCU hν

end UnifiedFlowRigidityAudit

/-! ## 21. Extending Quantum Rigidity & Flexibility to GTG (`gtg_rigidity_flexibility`) -/

section GTGRigidityFlexibilityAudit
open Gromov.Physics Gromov.Physics.YangMills YMMassGap
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.CouplingFlowStrain
open YMMassGap.QuantumRigidity.UnifiedFlowRigidity
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.GTGRigidityFlexibility

example {d k : ℕ} {L : MetricLieAlg d} (hab : ∀ x y : Vec d, L.bracket x y = 0)
    (Z : Fin k → Vec d) :
    bianchiObstruction L Z = 0 :=
  bianchiObstruction_abelian_zero hab Z

example {k : ℕ} (Z : Fin k → Vec 1) :
    bianchiObstruction u1Alg Z = 0 :=
  bianchiObstruction_u1_zero Z

example {d : ℕ} (L : MetricLieAlg d) (Z : Fin 2 → Vec d) (hlin : Z 0 + Z 1 = 0) :
    bianchiObstruction L Z = 0 :=
  bianchiObstruction_two_leg_zero L Z hlin

example {d : ℕ} (L : MetricLieAlg d) (Z : Fin 3 → Vec d) (hlin : Z 0 + Z 1 + Z 2 = 0) :
    bianchiObstruction L Z = L.bracket (Z 0) (Z 1) :=
  bianchiObstruction_three_leg_eq_bracket L Z hlin

example {d : ℕ} (L : MetricLieAlg d) (Z : Fin 4 → Vec d) (hlin : Z 0 + Z 1 + Z 2 + Z 3 = 0) :
    bianchiObstruction L Z = L.bracket (Z 0) (Z 1) + L.bracket (Z 0 + Z 1) (Z 2) :=
  bianchiObstruction_four_leg_eq L Z hlin

example (N : ℕ) (hN : 2 ≤ N) :
    (∃ Z : Fin 3 → Vec (N ^ 2 - 1),
      Z 0 + Z 1 + Z 2 = 0 ∧
      0 < (1 / (8 * (N : ℝ))) * vecSqNorm (bianchiObstruction (suN N hN) Z)) ∧
    (∀ Z : Fin 3 → Vec 1,
      (1 / (8 : ℝ)) * vecSqNorm (bianchiObstruction u1Alg Z) = 0) ∧
    (∀ Z : Fin 2 → Vec (N ^ 2 - 1), Z 0 + Z 1 = 0 →
      (1 / (8 * (N : ℝ))) * vecSqNorm (bianchiObstruction (suN N hN) Z) = 0) :=
  bianchi_quartic_rigidity_wall_suN N hN

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA β : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (P : A) (hgibbs : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P) :
    symStrainNormSq C (fun i => C.X i P) + (cA / 4) * vecNormSq C (fun i => C.X i P) -
      (β / 2) * strainForm C (fun i => C.X i P) P =
    C.avg (C.H P * C.H P) :=
  wilson_korn_bochner_strain_law hF hcas P hgibbs

example {Link A : Type} [Fintype Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA β : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (P : A) (hgibbs : ∀ i : LieAxis Link d, C.X i C.ℓ = (β / 2) • C.X i P)
    (hvL : 0 < C.avg (C.H P * C.H P)) :
    let vL := C.avg (C.H P * C.H P)
    let c1 := vecNormSq C (fun i => C.X i P) / vL
    let σ_WF := strainForm C (fun i => C.X i P) P / (2 * vL)
    symStrainNormSq C (fun i => C.X i P) / vL + (cA / 4) * c1 + (-β * σ_WF) = 1 ∧
    (cA / 4) * c1 + (-β * σ_WF) ≤ 1 :=
  wilson_flow_normalized_budget_sum_one hF hcas P hgibbs hvL

example {η E E_UV : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hgap : E < E_UV) :
    (∀ τ : ℝ, 0 ≤ τ →
      ∀ w_low w_hi : ℝ,
        η ^ 2 * Real.exp (-2 * τ * E) ≤ w_low →
        0 ≤ w_hi →
        w_hi ≤ (1 - η ^ 2) * Real.exp (-2 * τ * E_UV) →
        η ^ 2 / (η ^ 2 + (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E))) ≤
          w_low / (w_low + w_hi)) ∧
    Tendsto (fun τ : ℝ => η ^ 2 / (η ^ 2 + (1 - η ^ 2) * Real.exp (-2 * τ * (E_UV - E))))
      atTop (𝓝 1) :=
  cooled_gtg_low_band_amplification hη0 hη1 hgap

example {b₀ Λsq c_E c_C E_star : ℝ}
    (hb₀ : 0 < b₀) (hΛ : 0 < Λsq) (hcE : 0 < c_E) (hcC : 0 < c_C) (hEs : 0 < E_star) :
    let gSq : ℝ → ℝ := fun t => 1 / (2 * b₀ * Real.log (Λsq / t))
    let E_flow : ℝ → ℝ := fun t => c_E * gSq t
    let C_flow : ℝ → ℝ := fun t => c_C * (gSq t) ^ 2
    (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < Λsq →
      E_flow t₁ < E_flow t₂ ∧ C_flow t₁ < C_flow t₂) ∧
    (∀ t : ℝ, 0 < t → t < Λsq →
      HasDerivAt (fun s => Real.log (E_flow s)) (1 / (t * Real.log (Λsq / t))) t ∧
      HasDerivAt (fun s => Real.log (C_flow s)) (2 / (t * Real.log (Λsq / t))) t) ∧
    (let t₀ := Λsq * Real.exp (-c_E / (2 * b₀ * E_star));
      0 < t₀ ∧ t₀ < Λsq ∧ E_flow t₀ = E_star ∧
      C_flow t₀ = (c_C / c_E ^ 2) * E_star ^ 2 ∧ 0 < C_flow t₀) :=
  wilson_flowed_gtg_asymptotic_freedom_growth hb₀ hΛ hcE hcC hEs

example {g : ContinuumTarget.Gauge} {R : ContinuumTarget.Reference g}
    (Q : ContinuumTarget.Theory R)
    {cA : ℝ} (F : GeneralFamily cA Q.sector) {δ : ℝ} (hδ : 0 < δ)
    (hgtg : ∀ x, ∀ _hx : x ∈ F.probes, ∀ hx : Q.sector.center x ≠ 0,
      let S := YMMassGap.Vacuum.detector Q.sector hx
      ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
        (∀ u ≥ T, ∫ t in T..u, relFlex S t ≤ I) ∧
        δ ≤ (1 / S.M T + I)⁻¹) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  gtg_cooled_reciprocal_rigidity_to_mass_gap Q F hδ hgtg

end GTGRigidityFlexibilityAudit

/-! ## 22. Complex Lüscher Flow-Screened Shield & 4D `SU(2)` GTG Laplacian (`complex_flow_shield`) -/

section ComplexFlowShieldAudit
open MeasureTheory Set Real Topology Filter Metric Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MasterAssembly.VarianceShield
open YMMassGap.QuantumRigidity.ComplexFlowShield

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A Θ : Ω → ℝ) (θ₀ : ℝ)
    (hC : Integrable (fun ω => Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ))) μ)
    (hCos : Integrable (fun ω => Real.exp (A ω) * Real.cos (Θ ω - θ₀)) μ)
    (hLow : Integrable (fun ω => Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2)) μ) :
    (∫ ω, Real.exp (A ω) * (1 - (Θ ω - θ₀) ^ 2 / 2) ∂μ) ≤
      ‖∫ ω, Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ)) ∂μ‖ :=
  complex_contour_variance_shield A Θ θ₀ hC hCos hLow

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A Θ : Ω → ℝ) (θ₀ : ℝ)
    (hC : Integrable (fun ω => Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ))) μ)
    (hCos : Integrable (fun ω => Real.exp (A ω) * Real.cos (Θ ω - θ₀)) μ)
    (hExp : Integrable (fun ω => Real.exp (A ω)) μ)
    (hSq : Integrable (fun ω => Real.exp (A ω) * (Θ ω - θ₀) ^ 2) μ)
    (hM : 0 < ∫ ω, Real.exp (A ω) ∂μ) :
    let M_A := ∫ ω, Real.exp (A ω) ∂μ
    let V_A := (∫ ω, Real.exp (A ω) * (Θ ω - θ₀) ^ 2 ∂μ) / M_A
    (1 - V_A / 2) * M_A ≤ ‖∫ ω, Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ)) ∂μ‖ ∧
      (V_A < 2 → ∫ ω, Complex.exp ((A ω : ℂ) + Complex.I * (Θ ω : ℂ)) ∂μ ≠ 0) :=
  complex_contour_tilted_shield A Θ θ₀ hC hCos hExp hSq hM

example {V₀ R2 y : ℝ} (hV₀ : 0 < V₀) (hR2_lt : R2 < 1)
    (hy : |y| < Real.sqrt (2 / V₀) / Real.sqrt (1 - R2)) :
    (1 - R2) * y ^ 2 * V₀ < 2 :=
  flow_screened_radius_boost hV₀ hR2_lt hy

example (k : ℕ) {C_k L y : ℝ} (hC : 0 < C_k) (hL : 0 < L)
    (hy : |y| < (2 / C_k) ^ ((1 : ℝ) / (4 * (k : ℝ) + 2)) *
      L ^ (-(2 : ℝ) / (2 * (k : ℝ) + 1))) :
    C_k * L ^ 4 * |y| ^ (4 * k + 2) < 2 :=
  order_k_holomorphic_flow_radius k hC hL hy

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)
    {n : ℕ} {z : ℂ} {c₀ : ℝ} (S : TorusContourShield A ν n z c₀) :
    partition (Action.none G) A ν n z ≠ 0 ∧
      (c₀ / 2) * torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) ≤
        ‖partition (Action.none G) A ν n z‖ :=
  S.norm_lower A

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)
    {n : ℕ} {z : ℂ} {c₀ : ℝ}
    (hdec : ‖partition (Action.none G) A ν n z‖ /
        torus (A.at z.re) ν (2 * n) (2 * n) (2 * n) (2 * n) < c₀ / 2) :
    IsEmpty (TorusContourShield A ν n z c₀) :=
  TorusContourShield.bulk_collapse_obstruction A hdec

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)
    (k : ℕ) {z : ℂ} {c₀ : ℝ} (S : TorusContourShield A ν (rung (k + 1)) z c₀) :
    partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 ∧
      ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤
        ((2 / c₀) * Real.exp (reading A ν k z.re)) *
          ‖partition (Action.none G) A ν (rung (k + 1)) z‖ :=
  flow_screened_torus_quotient_bound A k S

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)
    [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {B c₀ R_max : ℝ} {ρ : ℕ → ℝ} (hc₀ : 0 < c₀)
    (hshield : ∀ k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A ν k b → reading A ν k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (ρ k),
        Nonempty (TorusContourShield A ν (rung (k + 1)) z c₀) ∧ reading A ν k z.re ≤ R_max) :
    Guarded A ν B ρ (fun _ => (2 / c₀) * Real.exp R_max) :=
  flow_screened_guarded A hc₀ hshield

example (g : Gauge) {A : Action g.G} (H : Torus.Sized A (Torus.haar g.G))
    {r c₀ R_max : ℝ → ℝ} (hr : ∀ B, 0 < r B) (hc₀ : ∀ B, 0 < c₀ B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A (Torus.haar g.G) k b →
      reading A (Torus.haar g.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / (k + 1)),
        Nonempty (TorusContourShield A (Torus.haar g.G) (rung (k + 1)) z (c₀ B)) ∧
        reading A (Torus.haar g.G) k z.re ≤ R_max B) :
    StripResponse.Reached g A :=
  flow_screened_corridor_reached g H hr hc₀ hshield

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (S : E) (D : Fin m → E) (c : Fin m → ℝ) :
    screeningFrac S D c ≤ 1 :=
  screeningFrac_le_one S D c

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (S : E) (D : Fin m → E) (D_new : E) (c : Fin m → ℝ) :
    screeningFrac S (Fin.snoc D D_new) (Fin.snoc c 0) = screeningFrac S D c :=
  multi_operator_screening_monotone S D D_new c

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (S : E) (D : Fin m → E) (D_new : E) (c : Fin m → ℝ)
    (hS : S ≠ 0) (hD : D_new ≠ 0)
    (hcov : ⟪S - ∑ j : Fin m, c j • D j, D_new⟫ ≠ 0) :
    let R := S - ∑ j : Fin m, c j • D j
    let c_new := ⟪R, D_new⟫ / ‖D_new‖ ^ 2
    residualSq S (Fin.snoc D D_new) (Fin.snoc c c_new) =
      residualSq S D c - ⟪R, D_new⟫ ^ 2 / ‖D_new‖ ^ 2 ∧
    screeningFrac S D c < screeningFrac S (Fin.snoc D D_new) (Fin.snoc c c_new) :=
  multi_operator_screening_strict_improvement S D D_new c hS hD hcov

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (S : E) (D : Fin m → E) (c : Fin m → ℝ) (c_new : ℝ) :
    screeningFrac S (Fin.snoc D (0 : E)) (Fin.snoc c c_new) = screeningFrac S D c :=
  u1_gtg_screening_increment_zero S D c c_new

example (a : Fin 3) (p q : Quat4) :
    HasDerivAt
      (fun t => deriv (fun s => su2GTGComm (quatGeodesic a p s) q) t)
      (2 * (su2GTGComm (leftImagMul a p) q - su2GTGComm p q)) 0 :=
  su2_gtg_geodesic_second_deriv a p q

example (p q : Quat4) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1) :
    su2GTGSingleLinkLaplacian p q = 8 * quatImSq q - 8 * su2GTGComm p q :=
  su2_gtg_single_link_laplacian p q hp

example (p q : Quat4)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1)
    (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    4 * su2GTGSingleLinkLaplacian p q + 4 * su2GTGSingleLinkLaplacian q p =
      32 * (quatImSq p + quatImSq q) - 64 * su2GTGComm p q :=
  su2_gtg_4d_full_laplacian p q hp hq

example {eC eP eQ eDrift β : ℝ} (hibp : 32 * (eP + eQ) - 64 * eC = β * eDrift) :
    eC = (1 / 2 : ℝ) * (eP + eQ) - (β / 64) * eDrift :=
  su2_gtg_schwinger_dyson_expectation hibp

end ComplexFlowShieldAudit

/-! ## 23. Continuum GTG Labels, Faithful `SU(2)` Flow-Shield & Master Synthesis (`continuum_gtg_master`) -/

section ContinuumGTGMasterAudit
open scoped ContDiff
open Set Real Filter Topology Metric
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MasterAssembly.SU2Faithful
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.ComplexFlowShield
open YMMassGap.QuantumRigidity.ContinuumGTGMaster

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

example (g : Gauge) (v : Vec g.d) : g.Ad 1 v = v := gauge_ad_one g v

example (g : Gauge) (u : g.G) (v : Vec g.d) : g.Ad u⁻¹ (g.Ad u v) = v := gauge_ad_inv g u v

example (g : Gauge) (u : g.G) (v w : Vec g.d) :
    g.Ad u (g.alg.bracket v w) = g.alg.bracket (g.Ad u v) (g.Ad u w) :=
  gauge_ad_bracket g u v w

example (g : Gauge) (A : YMField 4 g.d) (x : X) (i₁ j₁ i₂ j₂ i₃ j₃ : Index) :
    (gtgCubicBianchiLabel g i₁ j₁ i₂ j₂ i₃ j₃).val (g.jet A x) =
      euclInner (g.alg.bracket (ymCurvature g.alg A x i₁ j₁) (ymCurvature g.alg A x i₂ j₂))
        (ymCurvature g.alg A x i₃ j₃) :=
  gtgCubicBianchiLabel_eval g A x i₁ j₁ i₂ j₂ i₃ j₃

example (g : Gauge) (A : YMField 4 g.d) (x : X) (i₁ j₁ i₂ j₂ : Index) :
    (gtgCommutatorLabel g i₁ j₁ i₂ j₂).val (g.jet A x) =
      euclInner (g.alg.bracket (ymCurvature g.alg A x i₁ j₁) (ymCurvature g.alg A x i₂ j₂))
        (g.alg.bracket (ymCurvature g.alg A x i₁ j₁) (ymCurvature g.alg A x i₂ j₂)) :=
  gtgCommutatorLabel_eval g A x i₁ j₁ i₂ j₂

example (g : Gauge) (i₁ j₁ i₂ j₂ : Index) (J : g.Jet) :
    0 ≤ (gtgCommutatorLabel g i₁ j₁ i₂ j₂).val J :=
  gtgCommutatorLabel_nonneg g i₁ j₁ i₂ j₂ J

example (g : Gauge) :
    ∃ A : YMField 4 g.d, ContDiff ℝ ∞ A ∧
      0 < (gtgCubicBianchiLabel g 0 1 2 3 0 2).val (g.jet A 0) ∧
      0 < (gtgCommutatorLabel g 0 1 2 3).val (g.jet A 0) :=
  gtg_labels_nontrivial_on_smooth_connection g

example (A : YMField 4 1) (x : X) (i₁ j₁ i₂ j₂ i₃ j₃ : Index) :
    euclInner (u1Alg.bracket (ymCurvature u1Alg A x i₁ j₁) (ymCurvature u1Alg A x i₂ j₂))
      (ymCurvature u1Alg A x i₃ j₃) = 0 ∧
    euclInner (u1Alg.bracket (ymCurvature u1Alg A x i₁ j₁) (ymCurvature u1Alg A x i₂ j₂))
      (u1Alg.bracket (ymCurvature u1Alg A x i₁ j₁) (ymCurvature u1Alg A x i₂ j₂)) = 0 :=
  abelian_u1_gtg_labels_vanish A x i₁ j₁ i₂ j₂ i₃ j₃

example (g : Gauge) (R : Reference g) (i₁ j₁ i₂ j₂ i₃ j₃ : Index) :
    (∃ c : (d : ℕ) → Fin (R.count d) → ℝ,
      ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        (gtgCubicBianchiLabel g i₁ j₁ i₂ j₂ i₃ j₃).val (g.jet P x) =
          ∑ d ∈ Finset.range 7, ∑ j, c d j * (R.output d j).val (g.jet P x)) ∧
    (∃ c : (d : ℕ) → Fin (R.count d) → ℝ,
      ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        (gtgCommutatorLabel g i₁ j₁ i₂ j₂).val (g.jet P x) =
          ∑ d ∈ Finset.range 9, ∑ j, c d j * (R.output d j).val (g.jet P x)) :=
  gtg_labels_in_canonical_reference g R i₁ j₁ i₂ j₂ i₃ j₃

example {σ : ℝ} (hσ : σ ≤ 1) {r P_max : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading su2Fund (Torus.haar su2Gauge.G) k b →
      reading su2Fund (Torus.haar su2Gauge.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (YMMassGap.QuantumRigidity.MultiscaleComplexRiccati.PairedTorusContourShield
          su2Fund (Torus.haar su2Gauge.G) k z (P_max B))) :
    StripResponse.Reached su2Gauge su2Fund :=
  su2_faithful_flow_shield_reached hσ hr hshield

example {σ : ℝ} (hσ : σ ≤ 1) {r P_max : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading su2Fund (Torus.haar su2Gauge.G) k b →
      reading su2Fund (Torus.haar su2Gauge.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (YMMassGap.QuantumRigidity.MultiscaleComplexRiccati.PairedTorusContourShield
          su2Fund (Torus.haar su2Gauge.G) k z (P_max B))) :
    ∃ C : Torus.Calibration su2Fund (Torus.haar su2Gauge.G),
      Tendsto C.b atTop atTop ∧
      ∀ {R : Reference su2Gauge} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
        (hn : ∀ k, 3 * rung k ≤ n k) {s τ : ℝ},
        Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
        ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m :=
  su2_faithful_flow_shield_mass_gap hσ hr hshield

example {g : Gauge} {R : Reference g} (route : QuantumRigidityRoute g R) :
    ∃ Q : Theory R, ∃! m : ℝ, Final.AtMass Q m :=
  route.solves_group

example (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (QuantumRigidityRoute g (tables g))) :
    Final.Problem tables :=
  quantum_rigidity_master_problem tables routes

example (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (QuantumRigidityRoute g (tables g))) :
    ContinuumTarget.AllGroups tables :=
  quantum_rigidity_master_allGroups tables routes

end ContinuumGTGMasterAudit

/-! ## 24. Stripped Continuum Core & OpenAI Odd-Mesh Ladder (`stripped_continuum_core`) -/

section StrippedContinuumCoreAudit
open Complex Real Filter Topology Matrix MeasureTheory Set
open YMMassGap.ThermalBridge YMMassGap.QuantumRigidity.ThermalVacuumBridge
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open Gromov.Quantum.Thermal
open scoped Matrix

example {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq A = (Matrix.trace (Aᴴ * A)).re :=
  hsNormSq_eq_trace_re A

example {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (A * B) ≤ hsNormSq A * hsNormSq B :=
  hsNormSq_mul_le A B

example {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hd : 0 < d) (hU : Uᴴ * U = 1) :
    1 - (Matrix.trace U).re / (d : ℝ) = hsNormSq (U - 1) / (2 * (d : ℝ)) :=
  unitary_wilson_eq_hs_defect hd hU

example {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hd : 0 < d) (hU1 : Uᴴ * U = 1)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (U * X * Uᴴ - X) ≤ 4 * hsNormSq (U - 1) * hsNormSq X ∧
    hsNormSq (U * X * Uᴴ - X) ≤ 8 * (d : ℝ) * (1 - (Matrix.trace U).re / (d : ℝ)) * hsNormSq X :=
  unitary_adjoint_comm_hs_le hd hU1 X

section SkewAudit
open scoped Matrix.Norms.Frobenius

example {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) (s : ℝ) :
    (NormedSpace.exp (s • X))ᴴ * NormedSpace.exp (s • X) = 1 :=
  exp_smul_skew_unitary hX s

example {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hd : 0 < d) (hX : Xᴴ = -X) :
    hsNormSq (NormedSpace.exp X - 1) ≤ hsNormSq X ∧
    1 - (Matrix.trace (NormedSpace.exp X)).re / (d : ℝ) ≤ hsNormSq X / (2 * (d : ℝ)) :=
  unitary_exp_sub_one_hs_le hd hX

end SkewAudit

example {Z : YMMassGap.ThermalBridge.Table} (H : Tori Z) {t : ℕ} (ht : 3 ≤ t)
    (small : pressure Z t ≤ 151 / 100000) :
    excess H t ≤ 1 / 1900 :=
  pressure_threshold_1900 H ht small

example {Z : YMMassGap.ThermalBridge.Table} (H : Tori Z) {t : ℕ} (ht : 2000 ≤ t)
    (small : pressure Z t ≤ 151 / 100000) :
    let w := Real.exp (Real.log (96 / 1900 : ℝ) / (t : ℝ))
    0 < w ∧ w ≤ 1 ∧ w ^ t = 96 / 1900 ∧
      (∀ m : ℕ, t ≤ m → excess H m ≤ (1 / 96 : ℝ) * w ^ m) ∧
      (∀ n : ℕ, 3 * t ≤ n →
        (∀ i, H.r n n n i ≤ w) ∧
        Real.exp (H.thermal n n n n) - 1 ≤ (1 / 96 : ℝ) * w ^ n) :=
  openai_mesh_rates_1900 H ht small

example {Z : YMMassGap.ThermalBridge.Table} (H : Tori Z) {t s : ℕ} (ht : 2000 ≤ t)
    (hs_ge : 3 * t ≤ s) (hs_div : 3 ∣ s) (small : pressure Z t ≤ 151 / 100000) :
    pressure Z s ≤ 1 / 2000 :=
  openai_mesh_reserve_all_multiples H ht hs_ge hs_div small

example {P uL u3L : ℝ → ℝ} {L b : ℝ} (h0 : P 0 = 0)
    (hderiv : ∀ x ∈ uIcc 0 b, HasDerivAt P (486 * L ^ 4 * (uL x - u3L x)) x)
    (hint : IntervalIntegrable (fun x => uL x - u3L x) volume 0 b) :
    P b = 486 * L ^ 4 * ∫ x in (0 : ℝ)..b, (uL x - u3L x) :=
  openai_signed_pressure_integral h0 hderiv hint

end StrippedContinuumCoreAudit

/-! ## 25. Calibration-to-Spectrum Continuum Bridge & Unique Vacuum Phase (`continuum_spectrum_bridge`) -/

section ContinuumSpectrumBridgeAudit
open Complex Real Filter Topology MeasureTheory Set
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge
open YMMassGap.QuantumRigidity.ReciprocalRigidity

example {r : ℕ → ℝ} {h : ℕ → ℂ} (h₀ : ℂ) {n l : ℕ}
    (hr0 : ∀ i, 0 ≤ r i) (hnl : 2 * l ≤ n)
    (hsum_r : Summable (fun i => r i ^ n))
    (hsum_h : Summable (fun i => r i ^ (n - 2 * l) * ‖h i‖ ^ 2)) :
    let ε : ℝ := ∑' i, r i ^ n
    let Z : ℝ := 1 + ε
    let F : ℂ := (h₀ + ∑' i, ((r i ^ (n - l) : ℝ) : ℂ) * h i) / (Z : ℂ)
    let G : ℝ := (‖h₀‖ ^ 2 + ∑' i, r i ^ (n - 2 * l) * ‖h i‖ ^ 2) / Z
    ‖F - h₀‖ ^ 2 ≤ ε * (G - ‖F‖ ^ 2) ∧ ‖F - h₀‖ ^ 2 ≤ ε * G :=
  periodic_trace_ground_state_bound h₀ hr0 hnl hsum_r hsum_h

example (C : StrippedContinuum)
    (hcluster : ∀ w : C.Word,
      Tendsto (fun j : ℕ => C.trainCorr w j) atTop
        (𝓝 (star (C.unselected w) * C.unselected w))) :
    (∀ (χ : C.Character) (w : C.Word), C.sig χ w = C.unselected w) ∧
      Subsingleton C.Character :=
  unique_vacuum_phase_of_clustering C hcluster

example (C : StrippedContinuum) {δ : ℝ} (hδ : 0 < δ)
    (hexp : ∀ w : C.Word, ∃ (M w₀ : ℝ),
      ∀ j : ℕ, ‖C.trainCorr w j - star (C.unselected w) * C.unselected w‖ ≤
        M * Real.exp (-δ * ((j : ℝ) - w₀))) :
    (∀ (χ : C.Character) (w : C.Word), C.sig χ w = C.unselected w) ∧
      Subsingleton C.Character :=
  unique_vacuum_phase_of_exp_clustering C hδ hexp

example {ρ μ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure μ] {δ : ℝ}
    (hρ_nn : ∀ᵐ E ∂ρ, 0 ≤ E) (hμ_supp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hμ_gap : μ (Ioo (Real.exp (-δ)) 1) = 0)
    (hlap : ∀ s : ℝ, 0 < s → (∫ E, Real.exp (-s * E) ∂ρ) = ∫ x, x ^ s ∂μ) :
    ρ (Ioo 0 δ) = 0 :=
  compact_laplace_support_kills_strip hρ_nn hμ_supp hμ_gap hlap

example {ρ : Measure ℝ} {δ : ℝ}
    (htest : ∀ k : ℕ, ∃ φ : ℝ → ℝ, (∀ E, 0 ≤ φ E) ∧
      (∀ E ∈ Icc ((k + 1 : ℝ)⁻¹) (δ - (k + 1 : ℝ)⁻¹), 1 ≤ φ E) ∧
      Integrable φ ρ ∧ (∫ E, φ E ∂ρ) = 0) :
    ρ (Ioo 0 δ) = 0 :=
  open_strip_null_of_compact_test htest

example (S : StrippedSpectralCore) {A : Set ℝ} (hA : MeasurableSet A)
    (hnull : ∀ u ∈ S.cyclicSet, S.diagMeasure u A = 0) :
    S.proj A = 0 :=
  spectral_proj_zero_of_cyclic_null S hA hnull

example (C : StrippedContinuum) {δ : ℝ} (hδ : 0 < δ)
    (hgap : C.spec.proj (Ioo 0 δ) = 0) :
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 :=
  sharp_finite_mass_of_stripped_gap C hδ hgap

example {ν : Measure ℝ} [IsFiniteMeasure ν] {δ A : ℝ}
    (htail : ∀ t : ℝ, 0 < t → (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂ν) ≤ A * Real.exp (-δ * t)) :
    ν (Ioo 0 δ) = 0 :=
  laplace_tail_kills_strip htail

example (C : StrippedContinuum) {δ : ℝ} (hδ : 0 < δ)
    (hexp : ∀ w : C.Word, ∃ (M w₀ : ℝ),
      ∀ j : ℕ, ‖C.trainCorr w j - star (C.unselected w) * C.unselected w‖ ≤
        M * Real.exp (-δ * ((j : ℝ) - w₀)))
    (htail : ∀ u ∈ C.spec.cyclicSet, ∃ A : ℝ, ∀ t : ℝ, 0 < t →
      (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂C.spec.diagMeasure u) ≤ A * Real.exp (-δ * t)) :
    Subsingleton C.Character ∧
    C.spec.proj (Ioo 0 δ) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 :=
  stripped_continuum_calibration_to_spectrum C hδ hexp htail

example (C : StrippedContinuum) {δ : ℝ} (hδ : 0 < δ)
    (hrec : ∀ u ∈ C.spec.cyclicSet,
      C.spec.diagMeasure u (Ioi 0) = 0 ∨
      ∃ (S : YMMassGap.Bending.Spectrum),
        S.μ = (C.spec.diagMeasure u).restrict (Ioi 0) ∧
        S.Excited ∧
        ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
          (∀ v ≥ T, ∫ t in T..v, relFlex S t ≤ I) ∧
          δ ≤ (1 / S.M T + I)⁻¹) :
    C.spec.proj (Ioo 0 δ) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 :=
  stripped_continuum_gap_of_reciprocal_flexibility C hδ hrec

end ContinuumSpectrumBridgeAudit

/-! ## 26. Paired Complex Shield, Gevrey-1, 4D `SU(2) → SL(2,ℂ)` Homology, IBP Kernel & Localized Riccati -/

section MultiscaleComplexRiccatiAudit
open Complex Real Filter Topology MeasureTheory Set Metric Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap
open YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.Vacuum.Magnetic
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.MultiscaleComplexRiccati
open YMMassGap.MasterAssembly.SU2SchwingerDyson

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G) {k : ℕ} {z : ℂ} {P_max : ℝ}
    (S : PairedTorusContourShield A ν k z P_max) :
    partition (Action.none G) A ν (rung (k + 1)) z ≠ 0 ∧
      ‖partition (Action.none G) A ν (rung k) z‖ ^ 81 ≤
        (2 * Real.exp P_max) * ‖partition (Action.none G) A ν (rung (k + 1)) z‖ :=
  S.quotient_bound A

example {n : ℕ} (hn : 1 ≤ n) {A σ C_k y : ℝ} (hA : 0 < A) (hσ : 0 ≤ σ)
    (hCk : C_k ≤ (A * ((2 * (Nat.ceil (Real.log (n : ℝ)) : ℝ) + 1) ^ σ)) ^
      (4 * Nat.ceil (Real.log (n : ℝ)) + 2))
    (hy : |y| ≤ 1 / (Real.exp 1 * A * ((2 * (Nat.ceil (Real.log (n : ℝ)) : ℝ) + 1) ^ σ))) :
    C_k * (n : ℝ) ^ 4 * |y| ^ (4 * Nat.ceil (Real.log (n : ℝ)) + 2) ≤ Real.exp (-2) ∧
      Real.exp (-2) < 1 :=
  gevrey_optimal_truncation hn hA hσ hCk hy

example {r a σ : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (σ ≤ 1 → ¬ Summable (fun m : ℕ => (r / ((m : ℝ) + 1) ^ σ) / a)) ∧
    (1 < σ → Summable (fun m : ℕ => (r / ((m : ℝ) + 1) ^ σ) / a)) :=
  gevrey_sigma_summability_dichotomy hr ha

example (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z)
    (v v' : ℝ → ℝ) (hv_deriv : ∀ t, HasDerivAt v (v' t) t) (hv'_cont : Continuous v')
    (hv_per : v (2 * Real.pi) = v 0) (y : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        f ((t : ℂ) + Complex.I * ((y * v t : ℝ) : ℂ)) * (1 + Complex.I * ((y * v' t : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f (t : ℂ) :=
  periodic_entire_nonlinear_flow_cauchy_eq f hf hper v v' hv_deriv hv'_cont hv_per y

example {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (e₀ : Link4 L T) (a : Fin 3) (w : ℂ)
    (s : Config4 L T → ℝ) (hs_cont : Continuous s)
    (hs_inv : ∀ (h : SU2) (U : Config4 L T), s (singleLinkMul e₀ h U) = s U) :
    ∫ U : Config4 L T, Complex.exp (w * (wilsonAction4 1 U : ℂ)) ∂configHaar4 L T =
      ∫ U : Config4 L T, Complex.exp (w * su2ComplexLinkAction e₀ a (Complex.I * (s U : ℂ)) U)
        ∂configHaar4 L T :=
  su2_4d_complex_link_cauchy_eq hL hT e₀ a w s hs_cont hs_inv

example {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < (1 - su2PlaqMean β) / 3 ∧
      (1 - su2PlaqMean β) / 3 ≤ su2IBPKernel β x ∧
      su2IBPKernel β x ≤ (1 + su2PlaqMean β) / 3 ∧
      β * (1 + x) * su2IBPKernel β x ≤ 1 :=
  su2IBPKernel_bounds hβ hx

example {Link A : Type} [Fintype Link] [DecidableEq Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (e : Link) :
    linkSymHess C C.ℓ e + linkCrossHess C C.ℓ e + (cA / 4) * linkGradSq C C.ℓ e =
      (1 / 2 : ℝ) * linkLapAvg C C.V e :=
  lieFrame_link_local_riccati_tax hF hcas e

example {Link A : Type} [Fintype Link] [DecidableEq Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) (hcas : HasAdjointCasimir L cA)
    (S : LieAxis Link d → Finset (LieAxis Link d)) (f : A)
    (hd : ∀ i, 0 < C.localStiff i (S i)) :
    lieBending C f + (cA / 4) * C.avg (grad C.X f f) -
        2 * ∑ i : LieAxis Link d, C.localUpper f i (S i) ≤
      C.avg (C.H f * C.H f) :=
  lieFrame_local_bochner_certified hF hcas S f hd

example {Link A : Type} [Fintype Link] [DecidableEq Link] [CommRing A] [Algebra ℝ A]
    {d : ℕ} {L : MetricLieAlg d}
    {C : Core (LieAxis Link d) A} (hF : LieFrame L C) {v₀ lamV : ℝ}
    (hchar : lap C.X C.V = v₀ • (1 : A) - lamV • C.V)
    (i : LieAxis Link d) (S₁ : Finset (LieAxis Link d))
    (hsupp : ∀ j ∉ S₁, C.X j (C.X i C.V) = 0) :
    lamV ^ 2 * C.farContact i S₁ ≤
      2 * C.avg ((lamV • C.X i C.ℓ + C.X i C.V) * grad C.X C.ℓ (C.force i)) :=
  lieFrame_screened_farContact_le hF hchar i S₁ hsupp

end MultiscaleComplexRiccatiAudit

/-! ## 27. Non-Abelian Bianchi Telescoping, All-`SU(N)` 't Hooft Toron Gap, E-M Duality & Transfer RG -/

section NonAbelianBianchiTwistRGAudit
open Complex Real Filter Topology Matrix MeasureTheory Set BigOperators
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ThermalVacuumBridge
open YMMassGap.QuantumRigidity.NonAbelianBianchiTwistRG
open YMMassGap.ThermalBridge
open Gromov.Quantum.Thermal
open scoped Matrix

example {d : ℕ} {U P : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) :
    hsNormSq (U * P * Uᴴ - P) = 2 * (d : ℝ) * gtgMatrixComm U P :=
  bianchi_telescoping_eq_gtg hd hU1 hU2 hP1 hP2

example {d : ℕ} {W₁ W₂ P : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hW₁1 : W₁ᴴ * W₁ = 1) (hW₁2 : W₁ * W₁ᴴ = 1)
    (hW₂1 : W₂ᴴ * W₂ = 1) (hW₂2 : W₂ * W₂ᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) :
    hsNormSq (W₁ * P * W₁ᴴ - W₂ * P * W₂ᴴ) =
      2 * (d : ℝ) * gtgMatrixComm (W₂ᴴ * W₁) P :=
  bianchi_telescoping_two_paths hd hW₁1 hW₁2 hW₂1 hW₂2 hP1 hP2

example {d : ℕ} {U P : Matrix (Fin d) (Fin d) ℂ}
    (hd : 0 < d) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) (hcomm : U * P = P * U) :
    hsNormSq (U * P * Uᴴ - P) = 0 ∧ gtgMatrixComm U P = 0 :=
  abelian_bianchi_telescoping_zero hd hU1 hU2 hP1 hP2 hcomm

example {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) (w : ι → ℝ) (hw : ∑ s, w s = 1)
    (W : ι → Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin d) (Fin d) ℂ) :
    hsNormSq (∑ s, (w s : ℂ) • (W s * P * (W s)ᴴ)) =
      (d : ℝ) - (d : ℝ) * ∑ s, ∑ t, w s * w t * gtgMatrixComm ((W t)ᴴ * W s) P :=
  adjoint_coherence_eq_one_sub_gtg hd w hw W P

example {d : ℕ} (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    let c : ℂ := Matrix.trace X / (d : ℂ)
    let Xperp : Matrix (Fin d) (Fin d) ℂ := X - c • (1 : Matrix (Fin d) (Fin d) ℂ)
    hsNormSq X = hsNormSq Xperp + ‖Matrix.trace X‖ ^ 2 / (d : ℝ) :=
  hsNormSq_traceless_split hd X

example {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) (w : ι → ℝ) (hw : ∑ s, w s = 1)
    (W : ι → Matrix (Fin d) (Fin d) ℂ) (hW1 : ∀ s, (W s)ᴴ * W s = 1) (hW2 : ∀ s, W s * (W s)ᴴ = 1)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : Pᴴ * P = 1) :
    let Pperp : Matrix (Fin d) (Fin d) ℂ :=
      P - ((Matrix.trace P / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))
    hsNormSq (∑ s, (w s : ℂ) • (W s * Pperp * (W s)ᴴ)) =
      hsNormSq Pperp - (d : ℝ) * ∑ s, ∑ t, w s * w t * gtgMatrixComm ((W t)ᴴ * W s) P :=
  adjoint_traceless_coherence_eq_sub_gtg hd w hw W hW1 hW2 P hP

example {d : ℕ} (hd : 0 < d) :
    (weylClock d)ᴴ * weylClock d = 1 ∧ weylClock d * (weylClock d)ᴴ = 1 ∧
    (weylShift d)ᴴ * weylShift d = 1 ∧ weylShift d * (weylShift d)ᴴ = 1 :=
  weyl_clock_shift_unitary hd

example {d : ℕ} (hd : 2 ≤ d) :
    weylClock d * weylShift d * (weylClock d)ᴴ * (weylShift d)ᴴ =
      (star (weylOmega d)) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
    (weylOmega d) • (weylClock d * weylShift d * (weylClock d)ᴴ * (weylShift d)ᴴ) = 1 ∧
    gtgMatrixComm (weylClock d) (weylShift d) = 1 - Real.cos (2 * Real.pi / (d : ℝ)) ∧
    0 < gtgMatrixComm (weylClock d) (weylShift d) :=
  weyl_clock_shift_commutator hd

example {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℂ) (hzero : ∑ i, z i = 0) :
    4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 * ∑ i, ‖z i‖ ^ 2 ≤
      ∑ i : Fin d, ‖z ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ (by omega)⟩ - z i‖ ^ 2 :=
  discrete_cycle_poincare hd z hzero

example {d : ℕ} (hd : 2 ≤ d) (X : Matrix (Fin d) (Fin d) ℂ) (htr : Matrix.trace X = 0) :
    4 * (Real.sin (Real.pi / (d : ℝ))) ^ 2 * hsNormSq X ≤
      hsNormSq (weylClock d * X * (weylClock d)ᴴ - X) +
      hsNormSq (weylShift d * X * (weylShift d)ᴴ - X) :=
  suN_twisted_toron_spectral_gap hd X htr

example {d : ℕ} (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    ((1 / ((d : ℂ) * (d : ℂ))) •
      ∑ a : Fin d, ∑ b : Fin d,
        ((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ)) * X *
        ((weylClock d) ^ (a : ℕ) * (weylShift d) ^ (b : ℕ))ᴴ) =
      (Matrix.trace X / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  weyl_group_annihilates_traceless hd X

example {N M : ℕ} (hN : 2 ≤ N)
    (θ : Fin M → ℝ) (m : ℤ) (htwist : ∑ i : Fin M, θ i = 2 * Real.pi / (N : ℝ) + (m : ℝ) * (2 * Real.pi)) :
    8 / ((N : ℝ) ^ 2) ≤ (M : ℝ) * ∑ i : Fin M, (1 - Real.cos (θ i)) :=
  u1_zn_twist_classical_barrier hN θ m htwist

example {N : ℕ} {Z₀ Z₁ : ℝ} (hN : 2 ≤ N) (hZ₁ : 0 < Z₁) (hZ : Z₁ < Z₀) :
    let fMag := Real.log (Z₀ / Z₁)
    let Zelec0 := (Z₀ + ((N : ℝ) - 1) * Z₁) / (N : ℝ)
    let Zelec1 := (Z₀ - Z₁) / (N : ℝ)
    let fElec := Real.log (Zelec0 / Zelec1)
    (Real.exp fMag - 1) * (Real.exp fElec - 1) = (N : ℝ) :=
  electric_magnetic_reciprocal_exact hN hZ₁ hZ

example {N : ℕ} (hN : 2 ≤ N)
    (Z : Fin N → ℝ) (Zmin : ℝ) (hZmin : 0 < Zmin)
    (hZlt : Zmin < Z ⟨0, by omega⟩)
    (hZbounds : ∀ k : Fin N, (k : ℕ) ≠ 0 → Zmin ≤ Z k ∧ Z k ≤ Z ⟨0, by omega⟩)
    (q : Fin N) (hq : (q : ℕ) ≠ 0)
    (hZeq_pos : 0 < (∑ k : Fin N, Real.cos (2 * Real.pi * (q : ℕ) * (k : ℕ) / (N : ℝ)) * Z k) / (N : ℝ)) :
    let z0 : Fin N := ⟨0, by omega⟩
    let Zelec (r : Fin N) : ℝ :=
      (∑ k : Fin N, Real.cos (2 * Real.pi * (r : ℕ) * (k : ℕ) / (N : ℝ)) * Z k) / (N : ℝ)
    (N : ℝ) / ((N : ℝ) - 1) ≤ (Z z0 / Zmin - 1) * (Zelec z0 / Zelec q - 1) :=
  suN_electric_magnetic_reciprocal_bound hN Z Zmin hZmin hZlt hZbounds q hq hZeq_pos

example {E E' : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 < K) (hstep : b - a ≤ Real.log 3 / K)
    (hEpos : ∀ x ∈ Icc a b, 0 < E x)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt E (E' x) x)
    (hsoft : ∀ x ∈ Icc a b, -E' x ≤ K * E x) :
    E a / 3 ≤ E b ∧ (Real.exp (-E b)) ^ 3 ≤ Real.exp (-E a) :=
  eigenvalue_softening_of_log_deriv hab hK hstep hEpos hderiv hsoft

example {Za Zb : YMMassGap.ThermalBridge.Table} (Ha : Tori Za) (Hb : Tori Zb)
    {t : ℕ} (ht : 2000 ≤ t)
    (hseed : seed Ha.thermal t ≤ 1 / 1900)
    (hsoft : ∀ i, Hb.r (27 * t) (27 * t) (27 * t) i ^ 3 ≤ Ha.r (27 * t) (27 * t) (27 * t) i) :
    seed Hb.thermal (9 * t) ≤ 1 / 1900 ∧ YMMassGap.ThermalBridge.pressure Zb (27 * t) ≤ 1 / 2000 :=
  thermal_seed_rg_step Ha Hb ht hseed hsoft

example (Z : ℝ → YMMassGap.ThermalBridge.Table) (H : ∀ x, Tori (Z x))
    (b : ℕ → ℝ) {t₀ : ℕ} (ht₀ : 2000 ≤ t₀)
    (hbase : YMMassGap.ThermalBridge.pressure (Z (b 0)) t₀ ≤ 151 / 100000)
    (hstep : ∀ k i,
      (H (b (k + 1))).r (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) i ^ 3 ≤
      (H (b k)).r (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) i) :
    ∀ k : ℕ, seed (H (b k)).thermal (9 ^ k * t₀) ≤ 1 / 1900 ∧
      YMMassGap.ThermalBridge.pressure (Z (b k)) (3 * (9 ^ k * t₀)) ≤ 1 / 2000 :=
  thermal_seed_rg_induction Z H b ht₀ hbase hstep

example {E₁ E₁' E E' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hE₁ : ∀ x ∈ Icc a b, HasDerivAt E₁ (E₁' x) x)
    (hE : ∀ x ∈ Icc a b, HasDerivAt E (E' x) x)
    (hdisp : ∀ x ∈ Icc a b, E₁ x * E₁' x ≤ E x * E' x) :
    E a ^ 2 - E₁ a ^ 2 ≤ E b ^ 2 - E₁ b ^ 2 ∧
    ∀ {L k_phys t : ℝ}, 0 < L → 0 ≤ E₁ a →
      L * Real.sqrt ((E₁ a / L) ^ 2 + (k_phys / L) ^ 2) = Real.sqrt (E₁ a ^ 2 + k_phys ^ 2) ∧
      (L * t) * Real.sqrt ((E₁ a / L) ^ 2 + (k_phys / L) ^ 2) = t * Real.sqrt (E₁ a ^ 2 + k_phys ^ 2) :=
  relativistic_dispersion_rg_invariance hab hE₁ hE hdisp

end NonAbelianBianchiTwistRGAudit

/-! ## 28. Multi-Scale Non-Abelian Paramagnetic Anti-Screening, GBP Blocking, BCH Decoherence & Breaking `1/β` -/

section ParamagneticGTGBlockingAudit

open scoped BigOperators Matrix
open Set Real Filter Topology Metric MeasureTheory Matrix
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.ReciprocalRigidity
open YMMassGap.QuantumRigidity.MultiscaleComplexRiccati
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge
open YMMassGap.QuantumRigidity.NonAbelianBianchiTwistRG
open YMMassGap.QuantumRigidity.ParamagneticGTGBlocking

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

example {x R : ℝ} (hx_gt : -1 < x) (hx_le : x ≤ R) (hR : 0 ≤ R) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + R)) :=
  real_log_one_add_le_quad_drop hx_gt hx_le hR

example {ι : Type*} [Fintype ι] (ev : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hgt : ∀ i, -1 < ev i) (hle : ∀ i, ev i ≤ R) (htr : ∑ i : ι, ev i = 0) :
    (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 + ev i) ≤
      -(1 / (4 * (1 + R))) * ∑ i : ι, (ev i) ^ 2 ∧
    ((∃ i : ι, ev i ≠ 0) → (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 + ev i) < 0) :=
  traceless_spectrum_concave_logdet_antiscreening ev hR hgt hle htr

example {ι : Type*} [Fintype ι] (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1) :
    (1 / 2 : ℝ) * ∑ i : ι, (Real.log (1 + ev i) + Real.log (1 - ev i)) =
      (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) ∧
    (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) ≤ -(1 / 2 : ℝ) * ∑ i : ι, (ev i) ^ 2 ∧
    ((∃ i : ι, ev i ≠ 0) → (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) < 0) :=
  pm_paired_spectrum_logdet_exact_antiscreening ev hlt

example {ι : Type*} [Fintype ι] [DecidableEq ι] (J A P_spin : Matrix ι ι ℂ)
    (hJ2 : J * J = 1) (hJA : J * A = A * J) (hJP : J * P_spin = -(P_spin * J)) :
    let M : Matrix ι ι ℂ := A * P_spin * A
    J * M = -(M * J) ∧
    Matrix.trace M = 0 ∧
    (∀ (lam : ℂ) (v : ι → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
      J *ᵥ v ≠ 0 ∧ M *ᵥ (J *ᵥ v) = (-lam) • (J *ᵥ v)) :=
  lorentz_involution_anticomm_spectrum_paired J A P_spin hJ2 hJA hJP

example (n : ℕ) (A P_spin : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℂ)
    (hAdiag : ∀ μ ν x y, μ ≠ ν → A (μ, x) (ν, y) = 0)
    (hP01 : ∀ μ ν x y, P_spin (μ, x) (ν, y) ≠ 0 → (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) :
    let J := lorentzReflect n
    let M := A * P_spin * A
    J * M = -(M * J) ∧
    Matrix.trace M = 0 ∧
    (∀ (lam : ℂ) (v : Fin 4 × Fin n → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
      J *ᵥ v ≠ 0 ∧ M *ᵥ (J *ᵥ v) = (-lam) • (J *ᵥ v)) :=
  four_dim_lorentz_block_paramagnetic_pairing n A P_spin hAdiag hP01

example {d : ℕ} (L : MetricLieAlg d) (F : Vec d) :
    Matrix.trace (L.adMat F) = 0 :=
  adMat_trace_zero L F

example {d : ℕ} (L : MetricLieAlg d) {cA : ℝ} (hcA : HasAdjointCasimir L cA) (F : Vec d) :
    Matrix.trace ((L.adMat F)ᵀ * L.adMat F) = cA * euclInner F F ∧
    (∑ a : Fin d, ∑ b : Fin d, (L.bracket F (eVec a) b) ^ 2) = cA * euclInner F F :=
  adMat_frob_sq_eq_casimir L hcA F

example (N : ℕ) (hN : 2 ≤ N) (F : Vec (N ^ 2 - 1)) (F₁ : Vec 1) :
    Matrix.trace (((suN N hN).adMat F)ᵀ * (suN N hN).adMat F) = (N : ℝ) * euclInner F F ∧
    Matrix.trace ((u1Alg.adMat F₁)ᵀ * u1Alg.adMat F₁) = 0 :=
  suN_vs_u1_paramagnetic_casimir N hN F F₁

example {η_para η_dia cA : ℝ} (hdom : η_dia < η_para) :
    (0 < cA → (η_dia - η_para) * cA < 0) ∧
    (cA = 0 → (η_dia - η_para) * cA = 0) ∧
    (let ηp := (12 : ℝ) / (24 * Real.pi ^ 2)
     let ηd := (1 : ℝ) / (24 * Real.pi ^ 2)
     ηp / ηd = 12 ∧ (ηd - ηp) * cA = -(11 * cA) / (24 * Real.pi ^ 2)) :=
  nielsen_hughes_antiscreening_net_drift hdom

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S ρ : Ω → ℝ) (hρ_pos : ∀ ω, 0 < ρ ω) (hρ_int : Integrable ρ μ)
    (hρ_one : ∫ ω, ρ ω ∂μ = 1)
    (hF_int : Integrable (fun ω => ρ ω * (S ω + Real.log (ρ ω))) μ)
    (hZ_int : Integrable (fun ω => Real.exp (-S ω)) μ) :
    0 < ∫ ω, Real.exp (-S ω) ∂μ ∧
    -Real.log (∫ ω, Real.exp (-S ω) ∂μ) ≤ ∫ ω, ρ ω * (S ω + Real.log (ρ ω)) ∂μ :=
  gibbs_bogoliubov_peierls_nonperturbative_upper_bound S ρ hρ_pos hρ_int hρ_one hF_int hZ_int

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Ω → Ω) (ρ C₃ : Ω → ℝ)
    (hT_meas : Measurable T) (hT_mp : Measure.map T μ = μ)
    (hf_meas : AEStronglyMeasurable (fun ω => ρ ω * C₃ ω) μ)
    (hρ_even : ∀ ω, ρ (T ω) = ρ ω) (hC_odd : ∀ ω, C₃ (T ω) = -C₃ ω) :
    ∫ ω, ρ ω * C₃ ω ∂μ = 0 :=
  even_measure_odd_cubic_vanishes T ρ C₃ hT_meas hT_mp hf_meas hρ_even hC_odd

example {ι : Type*} [Fintype ι] (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1)
    {ΔS_eff β S_cl S_orb C_rem η_para η_dia cA : ℝ}
    (hβ : 0 < β) (hScl : 0 < S_cl) (hcA : 0 < cA) (hdom : η_dia < η_para)
    (hgbp : ΔS_eff ≤ β * S_cl + S_orb + (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) +
      C_rem / β)
    (horb : S_orb ≤ η_dia * cA * S_cl)
    (hpara : η_para * cA * S_cl ≤ (1 / 2 : ℝ) * ∑ i : ι, (ev i) ^ 2)
    (hβ_large : C_rem / (((η_para - η_dia) * cA / 2) * S_cl) < β) :
    ΔS_eff < (β - (η_para - η_dia) * cA / 2) * S_cl ∧
    ΔS_eff < β * S_cl :=
  nonperturbative_paramagnetic_block_action_upper_bound ev hlt hβ hScl hcA hdom hgbp horb hpara
    hβ_large

example {m : ℕ} (z c : ℂ) (hz : 0 < z.re) (hc : c ≠ 0)
    (h h0 : Fin m → ℝ) (hh : ∀ j, 0 < h j) :
    (∏ j : Fin m, (z * (h0 j : ℂ)) / (z * (h j : ℂ))) =
      ((∏ j : Fin m, h0 j / h j : ℝ) : ℂ) ∧
    (∏ j : Fin m, (z * (h0 j : ℂ)) / (z * (h j : ℂ))).im = 0 ∧
    ((c / z) ^ m) ^ 81 / (c / z) ^ (81 * m) = 1 :=
  complex_gaussian_block_real_paramagnetic_drift z c hz hc h h0 hh

example (X : Fin 4 → Vec 1) : blockBCHComm4 u1Alg X = 0 :=
  bch_2x2_block_commutator_abelian_zero X

example {d : ℕ} (L : MetricLieAlg d) {u v : Vec d} (hne : L.bracket u v ≠ 0) :
    let X : Fin 4 → Vec d := ![u, v, -u, -v]
    blockSum4 X = 0 ∧
    blockBCHComm4 L X = L.bracket u v ∧
    0 < euclInner (blockBCHComm4 L X) (blockBCHComm4 L X) :=
  bch_2x2_zero_linear_flux_nonzero_commutator L hne

example {d : ℕ} (hd : 0 < d) (W₁ W₂ P : Matrix (Fin d) (Fin d) ℂ)
    (hW₁1 : W₁ᴴ * W₁ = 1) (hW₁2 : W₁ * W₁ᴴ = 1)
    (hW₂1 : W₂ᴴ * W₂ = 1) (hW₂2 : W₂ * W₂ᴴ = 1)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1) :
    let Pperp : Matrix (Fin d) (Fin d) ℂ :=
      P - ((Matrix.trace P / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))
    ThermalVacuumBridge.hsNormSq
        ((1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ)) =
      ThermalVacuumBridge.hsNormSq Pperp - ((d : ℝ) / 2) * gtgMatrixComm (W₂ᴴ * W₁) P ∧
    (0 < gtgMatrixComm (W₂ᴴ * W₁) P →
      ThermalVacuumBridge.hsNormSq
          ((1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ)) <
        ThermalVacuumBridge.hsNormSq Pperp) ∧
    ((W₂ᴴ * W₁) * P = P * (W₂ᴴ * W₁) →
      ThermalVacuumBridge.hsNormSq
          ((1 / 2 : ℂ) • (W₁ * Pperp * W₁ᴴ) + (1 / 2 : ℂ) • (W₂ * Pperp * W₂ᴴ)) =
        ThermalVacuumBridge.hsNormSq Pperp) :=
  two_path_adjoint_decoherence_destroys_alignment hd W₁ W₂ P hW₁1 hW₁2 hW₂1 hW₂2 hP1 hP2

example {β₀ β_k c_G C₀ C_k : ℝ}
    (hβk : 0 < β_k) (hdrop : β_k < β₀) (hcG : 0 < c_G)
    (hbare : C₀ ≤ c_G / β₀ ^ 2) (hblock : c_G / β_k ^ 2 ≤ C_k) :
    (β₀ / β_k) ^ 2 * C₀ ≤ C_k ∧ 1 < (β₀ / β_k) ^ 2 ∧ (0 < C₀ → C₀ < C_k) :=
  paramagnetic_amplifies_gtg_quadratically hβk hdrop hcG hbare hblock

example {C_D C_G C₁ ε : ℝ} (hε : 0 < ε) :
    ∃ β_min : ℝ, 0 < β_min ∧ ∀ β : ℝ, β_min < β →
      C_D / β < ε ∧ C_G / β ^ 2 < ε ∧ C₁ / β ^ 2 < ε :=
  bare_single_step_trapped_behind_one_over_beta hε

example {η_para η_dia cA βstar c_D c_G : ℝ} {β_eff D C_GTG : ℕ → ℝ}
    (hdom : η_dia < η_para) (hcA : 0 < cA)
    (hβstar : 0 < βstar) (hcD : 0 < c_D) (hcG : 0 < c_G)
    (hβpos : ∀ k, 0 < β_eff k)
    (hstep : ∀ k, βstar < β_eff k → β_eff (k + 1) ≤ β_eff k - (η_para - η_dia) * cA)
    (hD : ∀ k, c_D / β_eff k ≤ D k) (hG : ∀ k, c_G / (β_eff k) ^ 2 ≤ C_GTG k)
    (h0_ge : βstar ≤ β_eff 0) :
    let γ_N : ℝ := (η_para - η_dia) * cA
    0 < γ_N ∧
    ∃ K : ℕ,
      β_eff K ≤ βstar ∧ c_D / βstar ≤ D K ∧ c_G / βstar ^ 2 ≤ C_GTG K ∧
      (K : ℝ) ≤ (β_eff 0 - βstar) / γ_N + 1 ∧
      (2 : ℝ) ^ K * Real.exp (-(Real.log 2 / γ_N) * β_eff 0) ≤
        2 * Real.exp (-(Real.log 2 / γ_N) * βstar) :=
  paramagnetic_blocking_breaks_one_over_beta_barrier hdom hcA hβstar hcD hcG hβpos hstep hD hG h0_ge

example {β₀ βstar C_D ε : ℝ} {β_eff D C_GTG : ℕ → ℝ}
    (hβstar : 0 < βstar) (hε : 0 < ε)
    (hno_anti : ∀ k, β₀ ≤ β_eff k) (hD : ∀ k, D k ≤ C_D / β_eff k)
    (hG : ∀ k, C_GTG k = 0) (hlarge : max βstar (C_D / ε) < β₀) :
    ∀ k : ℕ, βstar < β_eff k ∧ D k < ε ∧ C_GTG k = 0 :=
  abelian_u1_permanently_trapped_behind_barrier hβstar hε hno_anti hD hG hlarge

example {g : Gauge} {Ref : Reference g} (Q : Theory Ref) (F : Vacuum.Family Q.sector)
    {η_para η_dia cA βstar c_D c_G μstar β₀ Δ_lat : ℝ} {β_eff D C_GTG : ℕ → ℝ}
    (hdom : η_dia < η_para) (hcA : 0 < cA)
    (hβstar : 0 < βstar) (hcD : 0 < c_D) (hcG : 0 < c_G) (hμ : 0 < μstar)
    (hβpos : ∀ k, 0 < β_eff k) (h0_eq : β_eff 0 = β₀) (h0_ge : βstar ≤ β₀)
    (hstep : ∀ k, βstar < β_eff k → β_eff (k + 1) ≤ β_eff k - (η_para - η_dia) * cA)
    (hD : ∀ k, c_D / β_eff k ≤ D k) (hG : ∀ k, c_G / (β_eff k) ^ 2 ≤ C_GTG k)
    (hcross_gap : ∀ k : ℕ, c_G / βstar ^ 2 ≤ C_GTG k → μstar / (2 : ℝ) ^ k ≤ Δ_lat)
    (hsurv : F.Survives (μstar / (2 * Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA)) * βstar)))) :
    let γ_N : ℝ := (η_para - η_dia) * cA
    let τ₀ : ℝ := 2 * Real.exp (-(Real.log 2 / γ_N) * βstar)
    0 < μstar / τ₀ ∧
    μstar / τ₀ ≤ Δ_lat / Real.exp (-(Real.log 2 / γ_N) * β₀) ∧
    ∃ m : ℝ, Final.AtMass Q m ∧ μstar / τ₀ ≤ m :=
  paramagnetic_crossing_to_vacuum_convexity_atMass Q F hdom hcA hβstar hcD hcG hμ hβpos h0_eq h0_ge
    hstep hD hG hcross_gap hsurv

example (g : Gauge) {A : Action g.G} (H : Torus.Sized A (Torus.haar g.G))
    {σ : ℝ} (hσ : σ ≤ 1) {r P_max : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading A (Torus.haar g.G) k b →
      reading A (Torus.haar g.G) k b ≤ 3 / 2000 →
      ∀ z ∈ closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (PairedTorusContourShield A (Torus.haar g.G) k z (P_max B))) :
    StripResponse.Reached g A :=
  paramagnetic_crossing_to_paired_complex_shield_reached g H hσ hr hshield

example (C : StrippedContinuum) {η_para η_dia cA βstar μstar : ℝ} (hμ : 0 < μstar)
    (hrec : ∀ u ∈ C.spec.cyclicSet,
      C.spec.diagMeasure u (Ioi 0) = 0 ∨
      ∃ (S : YMMassGap.Bending.Spectrum),
        S.μ = (C.spec.diagMeasure u).restrict (Ioi 0) ∧
        S.Excited ∧
        ∃ T I : ℝ, S.cut < T ∧ 0 ≤ I ∧
          (∀ v ≥ T, ∫ t in T..v, relFlex S t ≤ I) ∧
          μstar / (2 * Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA)) * βstar)) ≤
            (1 / S.M T + I)⁻¹) :
    let δ : ℝ := μstar / (2 * Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA)) * βstar))
    0 < δ ∧ C.spec.proj (Ioo 0 δ) = 0 ∧
    ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
      C.spec.proj (Ioo 0 m) = 0 :=
  paramagnetic_crossing_to_stripped_reciprocal_gap C hμ hrec

example (N : ℕ) (hN : 2 ≤ N) (F : Vec (N ^ 2 - 1)) (F₁ : Vec 1) (X₁ : Fin 4 → Vec 1)
    {d : ℕ} (L : MetricLieAlg d) {u v : Vec d} (hne : L.bracket u v ≠ 0)
    {ι : Type*} [Fintype ι] (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1) (hnz : ∃ i, ev i ≠ 0) :
    Matrix.trace (((suN N hN).adMat F)ᵀ * (suN N hN).adMat F) = (N : ℝ) * euclInner F F ∧
    Matrix.trace ((u1Alg.adMat F₁)ᵀ * u1Alg.adMat F₁) = 0 ∧
    -((11 * (N : ℝ)) / (24 * Real.pi ^ 2)) < 0 ∧
    blockBCHComm4 u1Alg X₁ = 0 ∧
    (let X : Fin 4 → Vec d := ![u, v, -u, -v]
     blockSum4 X = 0 ∧ 0 < euclInner (blockBCHComm4 L X) (blockBCHComm4 L X)) ∧
    (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) < 0 :=
  nonabelian_vs_abelian_multiscale_master_dichotomy N hN F F₁ X₁ L hne ev hlt hnz

end ParamagneticGTGBlockingAudit

/-! ## 29. Non-Perturbative Two-Sided Block Anti-Screening, 4D Combes–Thomas, Peierls 4D KP & Quartic-GTG Crossover -/

section NonPerturbativeRGStepAudit

open scoped BigOperators Matrix
open Set Real Filter Topology Metric MeasureTheory Matrix
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MultiscalePolymer
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.NonPerturbativeRGStep

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (S_sf : Set Ω) (hS_meas : MeasurableSet S_sf) (S Q : Ω → ℝ) {β ε E_lf : ℝ} (hβ : 0 < β)
    (hS_int : Integrable (fun ω => Real.exp (-β * S ω)) μ)
    (hQ_int : IntegrableOn (fun ω => Real.exp (-β * (1 - ε) * Q ω)) S_sf μ)
    (hsf : ∀ ω ∈ S_sf, (1 - ε) * Q ω ≤ S ω) (hlf : ∀ ω ∈ S_sfᶜ, E_lf ≤ S ω) :
    ∫ ω, Real.exp (-β * S ω) ∂μ ≤
      (∫ ω in S_sf, Real.exp (-β * (1 - ε) * Q ω) ∂μ) +
      (μ S_sfᶜ).toReal * Real.exp (-β * E_lf) :=
  small_large_field_integral_upper_bound S_sf hS_meas S Q hβ hS_int hQ_int hsf hlf

example {Z_flat Z_G tail ε : ℝ} {m : ℕ}
    (hZf : 0 < Z_flat) (hZG : 0 < Z_G) (htail : 0 ≤ tail) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hup : Z_flat ≤ (1 - ε) ^ (-((m : ℝ) / 2)) * Z_G + tail) :
    -Real.log Z_G - ((m : ℝ) / 2) * Real.log (1 / (1 - ε)) - Real.log (1 + tail / Z_G) ≤
      -Real.log Z_flat ∧
    -Real.log Z_G - ((m : ℝ) / 2) * (ε / (1 - ε)) - tail / Z_G ≤ -Real.log Z_flat :=
  small_large_field_effective_action_lower_bound hZf hZG htail hε0 hε1 hup

example {ι : Type*} [Fintype ι] (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1)
    {S_eff_V Z_flat Z_G tail β S_cl S_orb c₀ C_rem C_lf η_para η_dia cA : ℝ} {m : ℕ}
    (hZf : 0 < Z_flat) (hZG : 0 < Z_G) (htail : 0 ≤ tail)
    (hScl : 0 < S_cl) (hcA : 0 < cA) (hdom : η_dia < η_para) (hc0 : 0 ≤ c₀)
    (hε_lt : c₀ * Real.log β / β ≤ 1 / 2) (hε_pos : 0 < c₀ * Real.log β / β)
    (hflat_up : Z_flat ≤ (1 - c₀ * Real.log β / β) ^ (-((m : ℝ) / 2)) * Z_G + tail)
    (htail_le : tail / Z_G ≤ C_lf / β)
    (hcurved_gbp : S_eff_V ≤ β * S_cl + (-Real.log Z_G) + S_orb +
      (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) + C_rem / β)
    (horb : S_orb ≤ η_dia * cA * S_cl)
    (hpara : η_para * cA * S_cl ≤ (1 / 2 : ℝ) * ∑ i : ι, (ev i) ^ 2)
    (hβ_gt :
      let gap : ℝ := ((η_para - η_dia) * cA / 2) * S_cl
      max 1 (max (4 * (C_rem + C_lf) / gap) ((8 * (m : ℝ) * c₀ / gap) ^ 2)) < β) :
    S_eff_V - (-Real.log Z_flat) < (β - (η_para - η_dia) * cA / 2) * S_cl ∧
    S_eff_V - (-Real.log Z_flat) < β * S_cl :=
  nonperturbative_two_sided_block_antiscreening ev hlt hZf hZG htail hScl hcA hdom hc0
    hε_lt hε_pos hflat_up htail_le hcurved_gbp horb hpara hβ_gt

example (t : ℝ) : |Real.exp t - 1| ≤ Real.exp |t| - 1 :=
  real_abs_exp_sub_one_le t

example {V : Type*} [Fintype V] (A : Matrix V V ℂ) (M : V → V → ℝ) {Λ_row : ℝ}
    (hMsym : ∀ x y, M x y = M y x) (hMnn : ∀ x y, 0 ≤ M x y)
    (hrow : ∀ x, ∑ y : V, M x y ≤ Λ_row) (hdom : ∀ x y, ‖A x y‖ ≤ M x y) (ψ : V → ℂ) :
    ‖∑ x : V, star (ψ x) * (A *ᵥ ψ) x‖ ≤ Λ_row * ∑ x : V, ‖ψ x‖ ^ 2 :=
  complex_schur_quadratic_bound A M hMsym hMnn hrow hdom ψ

example {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_sym : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (H : Matrix V V ℂ) (hHsym : ∀ x y, ‖H x y‖ = ‖H y x‖) {m2 α : ℝ} (hα : 0 ≤ α)
    (hgap : ∀ ψ : V → ℂ, m2 * ∑ x : V, ‖ψ x‖ ^ 2 ≤ (∑ x : V, star (ψ x) * (H *ᵥ ψ) x).re)
    (hhop : ∀ x : V, ∑ y : V, ‖H x y‖ * (Real.exp (α * d x y) - 1) ≤ m2 / 2)
    (y₀ : V) (ψ : V → ℂ) :
    (m2 / 2) * ∑ x : V, ‖ψ x‖ ^ 2 ≤
      (∑ x : V, star (ψ x) * ((tiltedOp α d y₀ H) *ᵥ ψ) x).re :=
  lattice_combes_thomas_accretivity d hd_zero hd_sym hd_tri H hHsym hα hgap hhop y₀ ψ

example {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_sym : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (H G : Matrix V V ℂ) (hHsym : ∀ x y, ‖H x y‖ = ‖H y x‖) (hinv : H * G = 1)
    {m2 α : ℝ} (hm2 : 0 < m2) (hα : 0 ≤ α)
    (hgap : ∀ ψ : V → ℂ, m2 * ∑ x : V, ‖ψ x‖ ^ 2 ≤ (∑ x : V, star (ψ x) * (H *ᵥ ψ) x).re)
    (hhop : ∀ x : V, ∑ y : V, ‖H x y‖ * (Real.exp (α * d x y) - 1) ≤ m2 / 2)
    (x y₀ : V) :
    ‖G x y₀‖ ≤ (2 / m2) * Real.exp (-(α * d x y₀)) :=
  lattice_combes_thomas_propagator_decay d hd_zero hd_sym hd_tri H G hHsym hinv hm2 hα hgap hhop
    x y₀

example {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_sym : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (H_orb P_spin G : Matrix V V ℂ) (M_spin : V → V → ℝ)
    {m_pin2 Λ_spin α : ℝ} (hstab : Λ_spin < m_pin2) (hα : 0 ≤ α)
    (horb_psd : ∀ ψ : V → ℂ, 0 ≤ (∑ x : V, star (ψ x) * (H_orb *ᵥ ψ) x).re)
    (hMsym : ∀ x y, M_spin x y = M_spin y x) (hMnn : ∀ x y, 0 ≤ M_spin x y)
    (hMrow : ∀ x, ∑ y : V, M_spin x y ≤ Λ_spin) (hPdom : ∀ x y, ‖P_spin x y‖ ≤ M_spin x y)
    (hHsym : ∀ x y, ‖(H_orb + P_spin + (m_pin2 : ℂ) • (1 : Matrix V V ℂ)) x y‖ =
      ‖(H_orb + P_spin + (m_pin2 : ℂ) • (1 : Matrix V V ℂ)) y x‖)
    (hinv : (H_orb + P_spin + (m_pin2 : ℂ) • (1 : Matrix V V ℂ)) * G = 1)
    (hhop : ∀ x : V, ∑ y : V,
      ‖(H_orb + P_spin + (m_pin2 : ℂ) • (1 : Matrix V V ℂ)) x y‖ * (Real.exp (α * d x y) - 1) ≤
      (m_pin2 - Λ_spin) / 2) (x y₀ : V) :
    ‖G x y₀‖ ≤ (2 / (m_pin2 - Λ_spin)) * Real.exp (-(α * d x y₀)) :=
  balaban_pinned_propagator_spectral_gap_and_ct d hd_zero hd_sym hd_tri H_orb P_spin G M_spin
    hstab hα horb_psd hMsym hMnn hMrow hPdom hHsym hinv hhop x y₀

example {B : Type*} [DecidableEq B] (Λ : Finset B) (χ : B → ℝ) :
    (∏ b ∈ Λ, (χ b + (1 - χ b))) = 1 ∧
    ∑ Ω ∈ Λ.powerset, (∏ b ∈ Λ \ Ω, χ b) * (∏ b ∈ Ω, (1 - χ b)) = 1 :=
  multiblock_characteristic_partition_of_unity Λ χ

example {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U : Finset Γ) (w : Γ → ℂ) {c μ K_anim κ_LF : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) (hK : 0 < K_anim) (hnonempty : ∀ γ ∈ U, (supp γ).Nonempty)
    (hanim : ∀ (x : V) (n : ℕ), 1 ≤ n →
      ((U.filter (fun γ => x ∈ supp γ)).filter (fun γ => (supp γ).card = n)).card ≤ K_anim ^ n)
    (hpeierls : ∀ γ ∈ U, ‖w γ‖ ≤ Real.exp (-κ_LF * ((supp γ).card : ℝ)))
    (hthresh : μ + c + Real.log K_anim + Real.log (1 + 1 / (Real.exp c - 1)) ≤ κ_LF) :
    KPMargin supp U w c μ :=
  peierls_large_field_satisfies_4d_kp_margin supp U w hc hμ hK hnonempty hanim hpeierls hthresh

example {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc] [DecidableEq Γ]
    (supp : Γ → Finset Vf) (proj : Vf → Vc) (U Λ : Finset Γ) (w : Γ → ℂ) {c μ K_anim κ_LF : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) (hK : 0 < K_anim) (hΛ : Λ ⊆ U)
    (hnonempty : ∀ γ ∈ U, (supp γ).Nonempty)
    (hanim : ∀ (x : Vf) (n : ℕ), 1 ≤ n →
      ((U.filter (fun γ => x ∈ supp γ)).filter (fun γ => (supp γ).card = n)).card ≤ K_anim ^ n)
    (hpeierls : ∀ γ ∈ U, ‖w γ‖ ≤ Real.exp (-κ_LF * ((supp γ).card : ℝ)))
    (hthresh_kp : μ + c + Real.log K_anim + Real.log (1 + 1 / (Real.exp c - 1)) ≤ κ_LF)
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ,
      2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hthresh_4d : c + Real.log 16 ≤ μ) :
    KPMargin supp U w c μ ∧
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ :=
  peierls_large_field_self_reproducing_4d_rg supp proj U Λ w hc hμ hK hΛ hnonempty hanim hpeierls
    hthresh_kp hfiber hscale hthresh_4d

example {c μ K_anim c₁ C β : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C)
    (hβ : Real.exp ((μ + c + Real.log K_anim + Real.log (1 + 1 / (Real.exp c - 1))) / (c₁ * C)) ≤ β) :
    μ + c + Real.log K_anim + Real.log (1 + 1 / (Real.exp c - 1)) ≤ c₁ * C * Real.log β :=
  peierls_uv_coupling_basin_threshold hc₁ hC hβ

example (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -∑ n ∈ Finset.range N, u ^ (n + 1) / ((n : ℝ) + 1) :=
  real_log_one_sub_le_neg_partial_sum N hu0 hu1

example {ι : Type*} [Fintype ι] (ev : ι → ℝ) (hlt : ∀ i, |ev i| < 1) (N : ℕ) :
    (1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - (ev i) ^ 2) ≤
      -(1 / 2 : ℝ) * ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1)) *
        ∑ i : ι, (ev i) ^ (2 * (n + 1)) :=
  paramagnetic_logdet_all_orders_acceleration ev hlt N

example {C_G B_max α d_xy R g_xy g_yx p_x p_y : ℝ}
    (hCG : 0 ≤ C_G) (hB : 0 ≤ B_max) (hα : 0 ≤ α) (hd : R ≤ d_xy)
    (hg1 : |g_xy| ≤ C_G * Real.exp (-(α * d_xy)))
    (hg2 : |g_yx| ≤ C_G * Real.exp (-(α * d_xy)))
    (hp1 : |p_x| ≤ B_max) (hp2 : |p_y| ≤ B_max) :
    |g_xy * p_y * g_yx * p_x| ≤ C_G ^ 2 * B_max ^ 2 * Real.exp (-(2 * α * R)) :=
  paramagnetic_nonlocal_tail_exponential_decay hCG hB hα hd hg1 hg2 hp1 hp2

example {η_para η_dia cA β_crit β₀ : ℝ} {β_eff : ℕ → ℝ} {InKPBasin : ℕ → Prop}
    (hdom : η_dia < η_para) (hcA : 0 < cA) (h0_eq : β_eff 0 = β₀) (h0_ge : β_crit ≤ β₀)
    (hkp0 : InKPBasin 0)
    (hstep_beta : ∀ k, β_crit < β_eff k →
      β_eff (k + 1) ≤ β_eff k - ((η_para - η_dia) * cA / 2))
    (hstep_kp : ∀ k, β_crit < β_eff k → InKPBasin k → InKPBasin (k + 1)) :
    let γ_half : ℝ := (η_para - η_dia) * cA / 2
    0 < γ_half ∧
    ∃ K_UV : ℕ,
      β_eff K_UV ≤ β_crit ∧ (∀ k ≤ K_UV, InKPBasin k) ∧
      (K_UV : ℝ) ≤ (β₀ - β_crit) / γ_half + 1 ∧
      (2 : ℝ) ^ K_UV * Real.exp (-(Real.log 2 / γ_half) * β₀) ≤
        2 * Real.exp (-(Real.log 2 / γ_half) * β_crit) :=
  nonperturbative_uv_rg_induction_to_crossover hdom hcA h0_eq h0_ge hkp0 hstep_beta hstep_kp

example {g : Gauge} {Ref : Reference g} (Q : Theory Ref) (F : Vacuum.Family Q.sector)
    {η_para η_dia cA β_crit β₀ μstar Δ_lat : ℝ} {K_cross : ℕ}
    {β_eff : ℕ → ℝ} {InKPBasin : ℕ → Prop}
    (hdom : η_dia < η_para) (hcA : 0 < cA) (hμ : 0 < μstar)
    (h0_eq : β_eff 0 = β₀) (h0_ge : β_crit ≤ β₀) (hkp0 : InKPBasin 0)
    (hstep_beta : ∀ k, β_crit < β_eff k →
      β_eff (k + 1) ≤ β_eff k - ((η_para - η_dia) * cA / 2))
    (hstep_kp : ∀ k, β_crit < β_eff k → InKPBasin k → InKPBasin (k + 1))
    (hcross : ∀ K_UV : ℕ, β_eff K_UV ≤ β_crit → InKPBasin K_UV →
      μstar / (2 : ℝ) ^ (K_UV + K_cross) ≤ Δ_lat)
    (hsurv : F.Survives (μstar / ((2 : ℝ) ^ (K_cross + 1) *
      Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA / 2)) * β_crit)))) :
    let γ_half : ℝ := (η_para - η_dia) * cA / 2
    let τ_total : ℝ := (2 : ℝ) ^ (K_cross + 1) * Real.exp (-(Real.log 2 / γ_half) * β_crit)
    0 < μstar / τ_total ∧
    μstar / τ_total ≤ Δ_lat / Real.exp (-(Real.log 2 / γ_half) * β₀) ∧
    ∃ m : ℝ, Final.AtMass Q m ∧ μstar / τ_total ≤ m :=
  crossover_bridge_to_strong_coupling_and_mass_gap Q F hdom hcA hμ h0_eq h0_ge hkp0
    hstep_beta hstep_kp hcross hsurv

example {θ δ : ℝ} (hθ : |θ| ≤ δ) :
    (1 / 2 : ℝ) * (1 - δ ^ 2 / 12) * θ ^ 2 ≤ 1 - Real.cos θ :=
  su2_plaquette_small_field_coercivity hθ

example {θ δ : ℝ} (hδ : 0 ≤ δ) (hlo : δ ≤ |θ|) (hhi : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * δ ^ 2 ≤ 1 - Real.cos θ :=
  su2_plaquette_large_field_peierls_floor hδ hlo hhi

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {E_fine E_coarse : Type} [Fintype E_fine] [Fintype E_coarse]
    (ν : Measure G) [IsProbabilityMeasure ν]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g)
    {C : (E_fine → G) → (E_coarse → G)} (hC_cont : Continuous C)
    (S_sf : Set (E_fine → G)) (hS_meas : MeasurableSet S_sf)
    (S Q : (E_fine → G) → ℝ) (hS_cont : Continuous S)
    {β ε E_lf K_max : ℝ} (hβ : 0 < β) (V : E_coarse → G)
    (hQ_int : IntegrableOn (fun U => blockKernel ν K C U V * Real.exp (-β * (1 - ε) * Q U))
      S_sf (links ν E_fine))
    (hK_le : ∀ U, blockKernel ν K C U V ≤ K_max)
    (hsf : ∀ U ∈ S_sf, (1 - ε) * Q U ≤ S U) (hlf : ∀ U ∈ S_sfᶜ, E_lf ≤ S U) :
    (fluctWeight ν K C (fun U => ((Real.exp (-β * S U) : ℝ) : ℂ)) V).re ≤
      (∫ U in S_sf, blockKernel ν K C U V * Real.exp (-β * (1 - ε) * Q U) ∂(links ν E_fine)) +
      K_max * ((links ν E_fine) S_sfᶜ).toReal * Real.exp (-β * E_lf) :=
  exact_blocking_fluctWeight_real_sf_lf_split ν hK_cont hK_pos hC_cont S_sf hS_meas S Q hS_cont
    hβ V hQ_int hK_le hsf hlf

example {β c_GTG : ℝ} (hβ : 0 < β) (hcG : 0 < c_GTG) :
    (∫ x : ℝ, Real.exp (-(β * c_GTG / 4) * x ^ 4)) =
      (β * c_GTG / 4) ^ (-(1 / 4 : ℝ)) * (∫ u : ℝ, Real.exp (-u ^ 4)) :=
  quartic_gtg_crossover_integral_scaling hβ hcG

example {β m_pin2 c_GTG I₄ : ℝ} (hβ : 0 < β) (hm : 0 < m_pin2) (hcG : 0 < c_GTG) (hI : 0 < I₄) :
    let Z_flat : ℝ := (2 * Real.pi / (β * m_pin2)) ^ (1 / 2 : ℝ)
    let Z_NO : ℝ := (β * c_GTG / 4) ^ (-(1 / 4 : ℝ)) * I₄
    (-Real.log Z_NO) - (-Real.log Z_flat) =
      -(1 / 4 : ℝ) * Real.log β +
      ((1 / 4 : ℝ) * Real.log (c_GTG / 4) - Real.log I₄ +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi / m_pin2)) :=
  nielsen_olesen_quartic_gtg_super_log_drop hβ hm hcG hI

example {μ_neg c_GTG : ℝ} (hμ : μ_neg < 0) (hcG : 0 < c_GTG) :
    (∀ x : ℝ, (1 / 2 : ℝ) * μ_neg * x ^ 2 + (1 / 4 : ℝ) * c_GTG * x ^ 4 =
      (c_GTG / 4) * (x ^ 2 + μ_neg / c_GTG) ^ 2 - μ_neg ^ 2 / (4 * c_GTG)) ∧
    (∀ x : ℝ, -μ_neg ^ 2 / (4 * c_GTG) ≤
      (1 / 2 : ℝ) * μ_neg * x ^ 2 + (1 / 4 : ℝ) * c_GTG * x ^ 4) ∧
    (let xstar : ℝ := Real.sqrt (-μ_neg / c_GTG)
     (1 / 2 : ℝ) * μ_neg * xstar ^ 2 + (1 / 4 : ℝ) * c_GTG * xstar ^ 4 =
       -μ_neg ^ 2 / (4 * c_GTG) ∧
     -μ_neg ^ 2 / (4 * c_GTG) < 0) :=
  nielsen_olesen_gtg_double_well_condensation hμ hcG

end NonPerturbativeRGStepAudit

/-! ## 30. SU(2) single-link estimates, shifted finite traces and conditional descent -/

section DobrushinParamagneticShiftAudit
open Complex Real Filter Topology Matrix MeasureTheory Set BigOperators
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.ThermalBridge
open Gromov.Quantum.Thermal
open scoped Matrix

example {r : ℝ} (hr : 0 < r) :
    HasDerivAt su2Mean (su2Var (fun k => r * e0Vec k) (fun u => u.1 0)) r ∧
    su2Var (fun k => r * e0Vec k) (fun u => u.1 0) =
      1 - su2Mean r ^ 2 - 3 * su2Mean r / r :=
  su2Mean_hasDerivAt_riccati hr

example {r : ℝ} (hr : 0 ≤ r) :
    su2RiccatiBarrier r ≤ su2Mean r ∧
    su2Var (fun k => r * e0Vec k) (fun u => u.1 0) ≤ 1 / 4 :=
  su2_riccati_mean_lower_and_radial_var_le_quarter hr

example {r : ℝ} (hr : 0 ≤ r) (i : Fin 3) :
    su2Expect (fun k => r * e0Vec k) (fun u => u.1 i.succ ^ 2) ≤ 1 / 4 :=
  su2_transverse_var_le_quarter hr i

example (V w : Fin 4 → ℝ) :
    su2Var V (fun u => qdot u.1 w) ≤ (1 / 4 : ℝ) * qnormSq w :=
  su2_boltzmann_directional_var_le_quarter V w

example (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : Continuous f) (h01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V)) :=
  su2_boltzmann_tv_lipschitz_quarter V V' hf h01

example (β : ℝ) (S_rest : Fin 4 → ℝ) (S₁ S₂ : SU2)
    {f : SU2 → ℝ} (hf : Continuous f) (h01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    let V₁ : Fin 4 → ℝ := fun k => β * (S_rest k + S₁.1 k)
    let V₂ : Fin 4 → ℝ := fun k => β * (S_rest k + S₂.1 k)
    |su2Expect V₂ f - su2Expect V₁ f| ≤ |β| / 2 ∧
    (0 < |β| → |β| < 1 / 9 → (18 : ℝ) * (|β| / 2) < 1 ∧ 0 < -Real.log (9 * |β|)) ∧
    (0 < |β| → |β| < 1 / 7 → (14 : ℝ) * (|β| / 2) < 1 ∧ 0 < -Real.log (7 * |β|)) :=
  su2_4d_wilson_dobrushin_one_ninth β S_rest S₁ S₂ hf h01

example {L : ℕ} (hL : 3 ≤ L) (U₁ U₂ : Fin L × Fin L → ℂ)
    (hU₁ : ∀ x, star (U₁ x) * U₁ x = 1) (hU₂ : ∀ x, star (U₂ x) * U₂ x = 1) :
    let h0 : 0 < L := by omega
    (covLap2D h0 U₁ U₂)ᴴ = covLap2D h0 U₁ U₂ ∧
    ∀ v : Fin L × Fin L → ℂ,
      (star v ⬝ᵥ (covLap2D h0 U₁ U₂).mulVec v).re =
        ∑ x : Fin L × Fin L, (‖U₁ x * v (hopP1 h0 x) - v x‖ ^ 2 +
          ‖U₂ x * v (hopP2 h0 x) - v x‖ ^ 2) :=
  covLap2D_hermitian_and_psd hL U₁ U₂ hU₁ hU₂

example {L : ℕ} (hL : 3 ≤ L) (U₁ U₂ : Fin L × Fin L → ℂ)
    (hU₁ : ∀ x, ‖U₁ x‖ = 1) (hU₂ : ∀ x, ‖U₂ x‖ = 1) :
    let h0 : 0 < L := by omega
    Matrix.trace (covLap2D h0 U₁ U₂) = (4 * (L * L : ℕ) : ℂ) ∧
    ∑ x : Fin L × Fin L, ∑ y : Fin L × Fin L, ‖covLap2D h0 U₁ U₂ x y‖ ^ 2 =
      20 * ((L * L : ℕ) : ℝ) :=
  covLap2D_first_two_traces_field_invariant hL U₁ U₂ hU₁ hU₂

example {ι : Type*} [Fintype ι] (E : ι → ℝ) (B : ℝ) (hstab : ∀ a, 2 * |Real.sin B| < E a) :
    (1 / 2 : ℝ) * ∑ a : ι, (Real.log (E a + 2 * Real.sin B) + Real.log (E a - 2 * Real.sin B) -
      2 * Real.log (E a)) =
      (1 / 2 : ℝ) * ∑ a : ι, Real.log (1 - (2 * Real.sin B / E a) ^ 2) ∧
    (1 / 2 : ℝ) * ∑ a : ι, Real.log (1 - (2 * Real.sin B / E a) ^ 2) ≤
      -(2 * (Real.sin B) ^ 2 * ∑ a : ι, (E a) ^ (-(2 : ℤ))) :=
  lattice_4d_background_spin_antiscreening E B hstab

example {ι : Type*} [Fintype ι] [Nonempty ι] (E p : ι → ℝ) (L h : ℝ) :
    shiftedDiscrepancy E p L h =
      (4 * ∑ i : ι, (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i)) /
        (∑ i : ι, Real.exp (-L * E i)) ∧
    0 ≤ shiftedDiscrepancy E p L h ∧
    shiftedDiscrepancy E p L h ≤ 4 ∧
    (∀ i : ι, p i = 0 → (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i) = 0) :=
  shifted_boundary_spectral_identity E p L h

example :
    let c₀ : ℝ := 16 * Real.exp (-(2 * Real.pi)) / (1 + Real.exp (-(2 * Real.pi)))
    0 < c₀ ∧
    (∀ R_p : ℝ, 2 ≤ R_p →
      c₀ / R_p ^ 2 ≤
        shiftedDiscrepancy ![0, 2 * Real.pi] ![0, 2 * Real.pi] 1 (1 / R_p)) ∧
    ¬ ∃ γ A : ℝ, 0 < γ ∧ ∀ R_p : ℝ, 2 ≤ R_p →
      Real.exp (γ * R_p) *
        shiftedDiscrepancy ![0, 2 * Real.pi] ![0, 2 * Real.pi] 1 (1 / R_p) ≤ A :=
  shifted_boundary_massless_power_law_obstruction

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (E p : ι → ℝ) (L h : ℝ) (hE0 : E i₀ = 0) (hp0 : p i₀ = 0) :
    let Y : ℝ := ∑ i ∈ Finset.univ.erase i₀, Real.exp (-L * E i)
    shiftedDiscrepancy E p L h ≤ 4 * Y / (1 + Y) ∧ 4 * Y / (1 + Y) ≤ 4 * Y :=
  shifted_boundary_le_four_thermal_excess i₀ E p L h hE0 hp0

example (Z : ℝ → ThermalBridge.Table) (H : ∀ x, Tori (Z x))
    (b : ℕ → ℝ) {t₀ : ℕ} (ht₀ : 2000 ≤ t₀)
    (hbase : ThermalBridge.pressure (Z (b 0)) t₀ ≤ 151 / 100000)
    (hstep : ∀ k i,
      (H (b (k + 1))).r (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) i ^ 3 ≤
      (H (b k)).r (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) (27 * (9 ^ k * t₀)) i)
    (k R_p : ℕ) (hRp : 3 ≤ R_p) :
    let t_k := 3 * (9 ^ k * t₀)
    let n := R_p * t_k
    let γ := Real.log (1900 / 96 : ℝ)
    0 < γ ∧
    Real.exp (γ * (R_p : ℝ)) * (4 * (Real.exp ((H (b k)).thermal n n n n) - 1)) ≤ 1 / 24 :=
  shifted_boundary_exp_decay_of_thermal_rg Z H b ht₀ hbase hstep k R_p hRp

example {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ su2Mean β ∧ su2Mean β ≤ β / 4 ∧ (su2Mean β) ^ 6 ≤ (β / 4) ^ 6 :=
  su2Mean_le_quarter_mul hβ

example {β : ℝ} (hβ : 0 ≤ β) :
    1 ≤ su2Z (fun k => β * e0Vec k) ∧
    su2Z (fun k => β * e0Vec k) ≤ Real.exp (β ^ 2 / 8) ∧
    (∫ u : SU2, (Real.exp (β * u.1 0) / su2Z (fun k => β * e0Vec k) - 1) ^ 2 ∂su2Haar) =
      su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 - 1 ∧
    su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 - 1 ≤
      Real.exp (β ^ 2 / 4) - 1 ∧
    (β ≤ 3 / 10 →
      su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 - 1 < (1 / 6 : ℝ) ^ 2) :=
  su2_plaquette_partition_and_character_l2_excess_le hβ

example {η_para η_dia β₀ c_D c_G : ℝ}
    (hnet : η_dia < η_para) (hβ₀ : (1 / 10 : ℝ) < β₀)
    (hcD : 0 < c_D) (hcG : 0 < c_G)
    {β_seq D_seq C_seq : ℕ → ℝ}
    (hinit : β_seq 0 = β₀)
    (hpos : ∀ k, 0 < β_seq k)
    (hstep : ∀ k, 1 / 10 < β_seq k → β_seq (k + 1) ≤ β_seq k - (η_para - η_dia) * (2 : ℝ))
    (hD_lb : ∀ k, c_D / β_seq k ≤ D_seq k)
    (hC_lb : ∀ k, c_G / (β_seq k) ^ 2 ≤ C_seq k) :
    let γ₂ : ℝ := (η_para - η_dia) * 2
    ∃ K : ℕ,
      β_seq K ≤ 1 / 10 ∧
      β_seq K < 1 / 9 ∧
      β_seq K < 1 / 7 ∧
      (18 : ℝ) * (|β_seq K| / 2) < 1 ∧
      (14 : ℝ) * (|β_seq K| / 2) < 1 ∧
      0 < -Real.log (9 * |β_seq K|) ∧
      0 < -Real.log (7 * |β_seq K|) ∧
      su2Z (fun k => (2 * β_seq K) * e0Vec k) / (su2Z (fun k => β_seq K * e0Vec k)) ^ 2 - 1 <
        (1 / 6 : ℝ) ^ 2 ∧
      10 * c_D ≤ D_seq K ∧
      100 * c_G ≤ C_seq K ∧
      (2 : ℝ) ^ K * Real.exp (-(Real.log 2 / γ₂) * β₀) ≤
        2 * Real.exp (-(Real.log 2 / γ₂) * (1 / 10 : ℝ)) :=
  su2_paramagnetic_uv_to_dobrushin_one_seventh_bridge hnet hβ₀ hcD hcG hinit hpos hstep hD_lb hC_lb

example {β : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hstart : 1 / 10 < β 0)
    (hpos : ∀ k, 0 < β k) (hstep : ∀ k, 1 / 10 < β k → β (k + 1) ≤ β k - γ) :
    ∃ K : ℕ, 0 < K ∧ β K ≤ 1 / 10 ∧
      (∀ (S : Fin 4 → ℝ) (u v : SU2) (f : SU2 → ℝ), Continuous f →
        (∀ w, 0 ≤ f w ∧ f w ≤ 1) →
        18 * |su2Expect (fun i => β K * (S i + v.1 i)) f -
          su2Expect (fun i => β K * (S i + u.1 i)) f| ≤ 9 / 10) ∧
      (∫ u : SU2, (Real.exp (β K * u.1 0) / su2Z (fun i => β K * e0Vec i) - 1) ^ 2
        ∂su2Haar) < (1 / 6 : ℝ) ^ 2 :=
  su2_stopped_descent hγ hstart hpos hstep

example :
    let β : ℕ → ℝ := fun k => if k = 0 then 1 / 5 else 1 / 10
    ∃ K : ℕ, 0 < K ∧ β K = 1 / 10 ∧
      (∫ u : SU2, (Real.exp (β K * u.1 0) / su2Z (fun i => β K * e0Vec i) - 1) ^ 2
        ∂su2Haar) < (1 / 6 : ℝ) ^ 2 :=
  su2_stopped_descent_example

end DobrushinParamagneticShiftAudit

/-! ## 31. BKAR PSD Interpolation, Brydges Tree-Graph 4D KP, All-`β` Vortex Duality & Dobrushin–Shlosman Mixing -/

section BKARTreeVortexBridgeAudit

open scoped BigOperators Matrix
open Set Real Filter Topology Metric MeasureTheory Matrix
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MultiscalePolymer
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.BKARTreeVortexBridge

example {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (G : V → V → ℝ) (hG_psd : ∀ u : V → ℝ, 0 ≤ ∑ x : V, ∑ y : V, u x * G x y * u y)
    (part : V → C) (ψ : V → ℝ) :
    0 ≤ ∑ x : V, ∑ y : V, ψ x * (clusterKernel part x y * G x y) * ψ y :=
  schur_product_cluster_partition_psd G hG_psd part ψ

example {V C ι : Type*} [Fintype V] [Fintype C] [Fintype ι] [DecidableEq C]
    (G : V → V → ℝ) (hG_psd : ∀ u : V → ℝ, 0 ≤ ∑ x : V, ∑ y : V, u x * G x y * u y)
    (part : ι → V → C) (p : ι → ℝ) (hp : ∀ r, 0 ≤ p r) (ψ : V → ℝ) :
    0 ≤ ∑ x : V, ∑ y : V,
      ψ x * ((∑ r : ι, p r * clusterKernel (part r) x y) * G x y) * ψ y :=
  bkar_convex_cluster_interpolation_psd G hG_psd part p hp ψ

example (Z Z' : ℝ → ℂ) (Z_C Z_rest : ℂ) (h0 : Z 0 = Z_C * Z_rest)
    (hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Z (Z' s) s)
    (hint : IntervalIntegrable Z' volume (0 : ℝ) 1) :
    Z 1 = Z_C * Z_rest + ∫ s in (0 : ℝ)..1, Z' s :=
  cluster_decoupling_ftc_identity Z Z' Z_C Z_rest h0 hderiv hint

example {μ c lam : ℝ} {T : ℕ → ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ Real.exp (-(μ + c + 1)))
    (h0 : T 0 ≤ Real.exp (μ + c))
    (hstep : ∀ n, T (n + 1) ≤ Real.exp (μ + c) * Real.exp (lam * T n)) :
    (∀ n : ℕ, T n ≤ Real.exp (μ + c + 1)) ∧
    (∀ n : ℕ, T (n + 1) - Real.exp (μ + c) ≤
      Real.exp (μ + c) * (Real.exp (lam * Real.exp (μ + c + 1)) - 1)) :=
  brydges_lambert_w_tree_fixed_point hlam_nn hlam_le h0 hstep

example {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U : Finset Γ) (w : Γ → ℂ)
    {c μ lam : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (hnonempty : ∀ γ ∈ U, (supp γ).Nonempty)
    (hlam : lam ≤ Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))))
    (htree_sum : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        Real.exp ((μ + c) * ((supp γ).card : ℝ)) * ‖w γ‖ ≤
      Real.exp (μ + c) * (Real.exp (lam * Real.exp (μ + c + 1)) - 1)) :
    KPMargin supp U w c μ :=
  brydges_tree_polymer_satisfies_4d_kp_margin supp U w hc hμ hnonempty hlam htree_sum

example {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc] [DecidableEq Γ]
    (supp : Γ → Finset Vf) (proj : Vf → Vc) (U Λ : Finset Γ) (w : Γ → ℂ)
    {c μ lam : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hΛ : Λ ⊆ U)
    (hnonempty : ∀ γ ∈ U, (supp γ).Nonempty)
    (hlam : lam ≤ Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))))
    (htree_sum : ∀ x : Vf,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        Real.exp ((μ + c) * ((supp γ).card : ℝ)) * ‖w γ‖ ≤
      Real.exp (μ + c) * (Real.exp (lam * Real.exp (μ + c + 1)) - 1))
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ,
      2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hthresh_4d : c + Real.log 16 ≤ μ) :
    KPMargin supp U w c μ ∧
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ :=
  brydges_tree_polymer_self_reproducing_4d_rg supp proj U Λ w hc hμ hΛ hnonempty hlam htree_sum
    hfiber hscale hthresh_4d

example {C_prop c μ β : ℝ} (hC : 0 ≤ C_prop) (hc : 0 < c)
    (hβ :
      let lam_max : ℝ :=
        Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c)))
      0 < β ∧ (C_prop / lam_max) ^ 2 ≤ β) :
    C_prop / Real.sqrt β ≤
      Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))) :=
  combes_thomas_to_brydges_tree_coupling_threshold hC hc hβ

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ₁ ψ₂ : E) {Z_per Z_twist : ℝ}
    (hper1 : Z_per = ‖ψ₁‖ ^ 2) (hper2 : Z_per = ‖ψ₂‖ ^ 2)
    (htw : Z_twist = inner ℝ ψ₁ ψ₂) :
    |Z_twist| ≤ Z_per ∧ (0 < Z_twist → 0 ≤ Real.log (Z_per / Z_twist)) :=
  rp_vortex_free_energy_nonneg ψ₁ ψ₂ hper1 hper2 htw

example {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u :=
  real_tanh_le_self_of_nonneg hu

example {Z_per Z_twist : ℝ} (hZtw : 0 < Z_twist) (hlt : Z_twist < Z_per) :
    let F_vort : ℝ := Real.log (Z_per / Z_twist)
    let F_elec : ℝ := Real.log (((Z_per + Z_twist) / 2) / ((Z_per - Z_twist) / 2))
    0 < F_vort ∧
    Real.exp (-F_elec) = Real.tanh (F_vort / 2) ∧
    Real.exp (-F_elec) ≤ F_vort / 2 ∧
    Real.log (2 / F_vort) ≤ F_elec :=
  su2_electric_magnetic_tanh_duality hZtw hlt

example {F_vort F_elec A₀ σ L : ℝ} (hFv : 0 < F_vort) (hA : 0 < A₀) (hL : 0 < L)
    (hcond : F_vort ≤ A₀ * L ^ 2 * Real.exp (-(σ * L ^ 2)))
    (hdual : Real.log (2 / F_vort) ≤ F_elec) :
    σ * L ^ 2 - Real.log (A₀ * L ^ 2 / 2) ≤ F_elec :=
  vortex_condensation_implies_area_law_confinement hFv hA hL hcond hdual

example {F_vort F_elec c₀ : ℝ} (hc0 : 0 < c₀) (hbar : c₀ ≤ F_vort)
    (hdual : Real.exp (-F_elec) = Real.tanh (F_vort / 2)) :
    0 < Real.tanh (c₀ / 2) ∧ F_elec ≤ -Real.log (Real.tanh (c₀ / 2)) :=
  u1_twist_barrier_obstructs_area_law hc0 hbar hdual

example {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (C : V → V → ℝ) (v : V → ℝ) (x₀ : V) {κ θ : ℝ}
    (hκ : 0 ≤ κ) (hθ : θ < 1) (hCnn : ∀ x y, 0 ≤ C x y) (hvnn : ∀ x, 0 ≤ v x)
    (hmix : ∀ x, x ≠ x₀ → v x ≤ ∑ y : V, C x y * v y)
    (hcontract : ∀ x, x ≠ x₀ → ∑ y : V, C x y * Real.exp (κ * d x y) ≤ θ) :
    ∀ x : V, v x ≤ v x₀ * Real.exp (-(κ * d x x₀)) :=
  dobrushin_shlosman_maximum_principle_decay d hd_zero hd_tri C v x₀ hκ hθ hCnn hvnn hmix
    hcontract

example {V : Type*} [Fintype V]
    (C : V → V → ℝ) (v : V → ℝ) {δ_max α : ℝ}
    (hα : α < 1) (hCnn : ∀ x y, 0 ≤ C x y) (hvnn : ∀ x, 0 ≤ v x)
    (hrow : ∀ x, ∑ y : V, C x y ≤ α)
    (hstep : ∀ x, v x ≤ δ_max + ∑ y : V, C x y * v y) :
    ∀ x : V, v x ≤ δ_max / (1 - α) :=
  dobrushin_shlosman_uniform_contraction_resolvent C v hα hCnn hvnn hrow hstep

example {g : Gauge} {Ref : Reference g} (Q : Theory Ref) (F : Vacuum.Family Q.sector)
    {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (C_ds : V → V → ℝ) (v : V → ℝ) (x₀ : V) {κ_ds θ : ℝ}
    (hκ : 0 ≤ κ_ds) (hθ : θ < 1) (hCnn : ∀ x y, 0 ≤ C_ds x y) (hvnn : ∀ x, 0 ≤ v x)
    (hmix : ∀ x, x ≠ x₀ → v x ≤ ∑ y : V, C_ds x y * v y)
    (hcontract : ∀ x, x ≠ x₀ → ∑ y : V, C_ds x y * Real.exp (κ_ds * d x y) ≤ θ)
    {η_para η_dia cA β_crit β₀ μstar Δ_lat : ℝ} {K_cross : ℕ}
    {β_eff : ℕ → ℝ} {InKPBasin : ℕ → Prop}
    (hdom : η_dia < η_para) (hcA : 0 < cA) (hμ : 0 < μstar)
    (h0_eq : β_eff 0 = β₀) (h0_ge : β_crit ≤ β₀) (hkp0 : InKPBasin 0)
    (hstep_beta : ∀ k, β_crit < β_eff k →
      β_eff (k + 1) ≤ β_eff k - ((η_para - η_dia) * cA / 2))
    (hstep_kp : ∀ k, β_crit < β_eff k → InKPBasin k → InKPBasin (k + 1))
    (hcross : ∀ K_UV : ℕ, β_eff K_UV ≤ β_crit → InKPBasin K_UV →
      μstar / (2 : ℝ) ^ (K_UV + K_cross) ≤ Δ_lat)
    (hsurv : F.Survives (μstar / ((2 : ℝ) ^ (K_cross + 1) *
      Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA / 2)) * β_crit)))) :
    (∀ x : V, v x ≤ v x₀ * Real.exp (-(κ_ds * d x x₀))) ∧
    (let γ_half : ℝ := (η_para - η_dia) * cA / 2
     let τ_total : ℝ := (2 : ℝ) ^ (K_cross + 1) * Real.exp (-(Real.log 2 / γ_half) * β_crit)
     0 < μstar / τ_total ∧
     μstar / τ_total ≤ Δ_lat / Real.exp (-(Real.log 2 / γ_half) * β₀) ∧
     ∃ m : ℝ, Final.AtMass Q m ∧ μstar / τ_total ≤ m) :=
  complete_three_regime_mass_gap_synthesis Q F d hd_zero hd_tri C_ds v x₀ hκ hθ hCnn hvnn hmix
    hcontract hdom hcA hμ h0_eq h0_ge hkp0 hstep_beta hstep_kp hcross hsurv

end BKARTreeVortexBridgeAudit

/-! ## 32. Concrete 4D `SU(2)` Weak-Coupling Lattice, Literal `1/9` Dobrushin & Chordal `W₁` -/

section Concrete4DWeakLatticeAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice

example {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T) (U : Config4 L T) (u : SU2) :
    wilsonAction4 β (Function.update U e u) =
      β * (wilsonAction4 1 U - linkPlaqSum4 U e) +
      qdot u.1 (fun k => β * stapleSum4 U e k) :=
  wilsonAction4_update_eq_staple hL hT β e U u

example {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T) (F : Config4 L T → ℝ) (U : Config4 L T) :
    singleLinkCond (wilsonAction4 β) e F U =
      su2Expect (fun k => β * stapleSum4 U e k) (fun u => F (Function.update U e u)) :=
  singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F U

example {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T) :
    (∑ e' : Link4 L T, (stapleMult4 e e' : ℝ)) ≤ 18 ∧
    (∀ e' : Link4 L T, stapleMult4 e e' ≠ 0 → siteDist4 e.1 e'.1 ≤ 1) ∧
    (∀ (e' : Link4 L T), e' ≠ e → ∀ (U V : Config4 L T),
      (∀ l, l ≠ e' → U l = V l) →
      Real.sqrt (qnormSq (stapleSum4 U e - stapleSum4 V e)) ≤
        (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e') ∧
      Real.sqrt (qnormSq (stapleSum4 U e - stapleSum4 V e)) ≤
        2 * (stapleMult4 e e' : ℝ)) :=
  stapleSum4_diff_norm_le hL hT e

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ} (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (9 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_strong_coupling_decay_one_ninth L T hL hT hβ_pos hβ_lt A B hA hB
    hF_cont hF_lip hv_supp hG_cont hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      (2 * (T : ℝ)) * 2 * Real.exp (-(-Real.log (9 * β)) * (spatialDist3 x y : ℝ)) :=
  wilson4D_polyakov_confinement_one_ninth L T hL hT hβ_pos hβ_lt x y

example {r : ℝ} (hr : 0 ≤ r) (i : Fin 3) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect (fun k => r * e0Vec k) (fun u => f u * u.1 i.succ)| ≤ 1 / 4 :=
  su2_transverse_chordal_w1_le_quarter hr i hf

example {r : ℝ} (hr : 0 ≤ r) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect (fun k => r * e0Vec k) (fun u => (f u - su2Expect (fun k => r * e0Vec k) f) *
      (u.1 0 - su2Mean r))| ≤ 1 / (2 * Real.sqrt 2) :=
  su2_radial_chordal_w1_le_inv_two_sqrt_two hr hf

example (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V' f - su2Expect V f| ≤ (Real.sqrt 3 / 4) * Real.sqrt (qnormSq (V' - V)) ∧
    (∀ β : ℝ, 0 < |β| → |β| < 2 / (9 * Real.sqrt 3) →
      18 * ((Real.sqrt 3 / 4) * |β|) < 1 ∧ 0 < -Real.log ((9 * Real.sqrt 3 / 2) * |β|)) ∧
    (∀ β : ℝ, 0 < |β| → |β| < 2 / (7 * Real.sqrt 3) →
      14 * ((Real.sqrt 3 / 4) * |β|) < 1 ∧ 0 < -Real.log ((7 * Real.sqrt 3 / 2) * |β|)) :=
  su2_boltzmann_chordal_w1_lipschitz V V' hf

example (P : SU2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (0 < 1 + P.1 0 → 1 - P.1 0 = su2ImNormSq P / (1 + P.1 0)) ∧
    (1 - P.1 0 ≤ η →
      (1 / 2 : ℝ) * su2ImNormSq P ≤ 1 - P.1 0 ∧
      1 - P.1 0 ≤ (1 / (2 - η)) * su2ImNormSq P) ∧
    (η < 1 - P.1 0 → η < 1 - P.1 0) :=
  su2_algebraic_plaquette_coercivity P hη0 hη1

example (L T : ℕ) [NeZero L] [NeZero T] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (∀ U : Config4 L T, 0 ≤ wilsonDefect4 U) ∧
    (∀ (g : Site4 L T → SU2) (U : Config4 L T),
      wilsonDefect4 (gaugeTransform4 g U) = wilsonDefect4 U) ∧
    (∀ (g : Site4 L T → SU2) (U : Config4 L T),
      gaugeTransform4 g U ∈ SmallField4 L T η ↔ U ∈ SmallField4 L T η) ∧
    IsClosed (SmallField4 L T η) ∧
    (∀ U ∈ SmallField4 L T η,
      (1 / 2 : ℝ) * quadCurv4 U ≤ wilsonDefect4 U ∧
      wilsonDefect4 U ≤ (1 / (2 - η)) * quadCurv4 U) :=
  wilsonDefect4_gauge_invariant_and_coercive L T hη0 hη1

example (L T : ℕ) [NeZero L] [NeZero T]
    {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (U : Config4 (2 * L) (2 * T)) (Ω : Finset (Site4 L T))
    (hΩ : ∀ b ∈ Ω, IsLargeFieldBlock4 η U b) :
    η * (Ω.card : ℝ) ≤ wilsonDefect4 U ∧
    Real.exp (-β * wilsonDefect4 U) ≤ Real.exp (-(β * η) * (Ω.card : ℝ)) :=
  wilson4D_multiblock_peierls_partition_bound L T hβ hη U Ω hΩ

example {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Link4 L L → ℂ) (hU : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1) :
    (covLap4D U)ᴴ = covLap4D U ∧
    (∀ v : Site4 L L → ℂ,
      (star v ⬝ᵥ (covLap4D U).mulVec v).re =
        ∑ x : Site4 L L, ∑ μ : Fin 4, ‖U (x, μ) * v (stepSite4 x μ) - v x‖ ^ 2) ∧
    Matrix.trace (covLap4D U) = (8 * (L ^ 4 : ℕ) : ℂ) ∧
    ∑ x : Site4 L L, ∑ y : Site4 L L, ‖covLap4D U x y‖ ^ 2 = 72 * ((L ^ 4 : ℕ) : ℝ) :=
  covLap4D_hermitian_psd_and_traces hL U hU hUnorm

end Concrete4DWeakLatticeAudit

/-! ## 33. GTG Crossover Simplification, Literal `2/(9√3)` Chordal `W₁`, Riccati & Heine–Borel -/

section GTGCrossoverSimplificationAudit
open YMMassGap
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.StrippedContinuumCore

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / (9 * Real.sqrt 3))
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ} (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log ((9 * Real.sqrt 3 / 2) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_chordal_w1_strong_coupling_decay L T hL hT hβ_pos hβ_lt A B hA hB
    hF_cont hF_lip hv_supp hG_cont hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / (9 * Real.sqrt 3))
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (T : ℝ) * Real.exp (-(-Real.log ((9 * Real.sqrt 3 / 2) * β)) * (spatialDist3 x y : ℝ)) :=
  wilson4D_polyakov_confinement_chordal_w1 L T hL hT hβ_pos hβ_lt x y

example {r : ℝ} (hr : 0 < r) :
    su2Mean r ≤ su2RiccatiUpper r ∧ su2RiccatiUpper r < 2 * r / (2 * r + 3) :=
  su2Mean_le_riccati_upper hr

example {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v v' : ℝ → ℝ)
    (hv_cont : ContinuousOn v (Ici r₀))
    (hv_nn : ∀ x, r₀ ≤ x → 0 ≤ v x) (hv_init : v r₀ ≤ su2Mean r₀)
    (hv_deriv : ∀ x, r₀ < x → HasDerivAt v (v' x) x)
    (hv_sub : ∀ x, r₀ < x → v' x < 1 - v x ^ 2 - 3 * v x / x) :
    ∀ r : ℝ, r₀ ≤ r → v r ≤ su2Mean r :=
  su2Mean_ge_of_riccati_subsolution hr₀ v v' hv_cont hv_nn hv_init hv_deriv hv_sub

example {r : ℝ} (hr : 0 < r) : 1 - 3 / (2 * r) ≤ su2Mean r :=
  su2Mean_ge_asymptotic_lower hr

example {r : ℝ} (hr : 0 ≤ r) : su2RationalLower r ≤ su2Mean r :=
  su2Mean_ge_rational_subsolution hr

example {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 19 / 20) :
    su2Mean (4 * β) ^ 4 < su2Mean β :=
  su2_pure_4d_character_decimation_contraction hβ_pos hβ_le

example {γ₂ β : ℝ} (hγ : 1 ≤ γ₂) (hβ : γ₂ < β) :
    su2Mean (4 * (β - γ₂)) ^ 4 < su2Mean β :=
  su2_paramagnetic_shifted_character_all_beta_contraction hγ hβ

example {n : ℕ} [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ U : Config4 n n, wilsonDefect4 U = 6 * (n : ℝ) ^ 4 - wilsonAction4 1 U) ∧
    (∀ U : Config4 n n,
      (∑ x : Site4 n n, ∑ p ∈ plaqPairs4, su2ChordSq (plaquetteHol4 U x p.1 p.2) 1) =
        2 * wilsonDefect4 U) ∧
    1 / (4 * β + 1) ≤ wilsonExpect4 n n β wilsonDefect4 / (6 * (n : ℝ) ^ 4) ∧
    2 / (4 * β + 1) ≤
      wilsonExpect4 n n β (fun U =>
        ∑ x : Site4 n n, ∑ p ∈ plaqPairs4, su2ChordSq (plaquetteHol4 U x p.1 p.2) 1) /
      (6 * (n : ℝ) ^ 4) :=
  wilson4D_all_beta_defect_and_chordal_floor hn hβ

example {β_lo β_hi : ℝ} (hlo_hi : β_lo ≤ β_hi)
    (α : ℕ → ℝ → ℝ)
    (hα_nn : ∀ L β, β ∈ Icc β_lo β_hi → 0 ≤ α L β)
    (hα_cont : ∀ L, Continuous (α L))
    (hpointwise : ∀ β ∈ Icc β_lo β_hi, ∃ L : ℕ, α L β < 1) :
    ∃ (L_max : ℕ) (θ_max μ_cross : ℝ),
      0 < θ_max ∧ θ_max < 1 ∧ 0 < μ_cross ∧
      ∀ β ∈ Icc β_lo β_hi, ∃ L : ℕ, L ≤ L_max ∧
        α L β ≤ θ_max ∧
        μ_cross ≤ -Real.log θ_max / ((L : ℝ) + 1) :=
  heine_borel_crossover_uniform_ds_contraction hlo_hi α hα_nn hα_cont hpointwise

example (C : StrippedContinuum)
    {β_strong β_crit η δ : ℝ}
    (hβs_pos : 0 < β_strong) (hβs_lt : β_strong < 2 / (9 * Real.sqrt 3))
    (hcross_ord : 2 / (9 * Real.sqrt 3) ≤ β_crit)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (α_ds : ℕ → ℝ → ℝ)
    (hα_nn : ∀ L β, β ∈ Icc (2 / (9 * Real.sqrt 3)) β_crit → 0 ≤ α_ds L β)
    (hα_cont : ∀ L, Continuous (α_ds L))
    (hα_pt : ∀ β ∈ Icc (2 / (9 * Real.sqrt 3)) β_crit, ∃ L : ℕ, α_ds L β < 1)
    (hδ : 0 < δ)
    (hexp : ∀ w : C.Word, ∃ (M w₀ : ℝ),
      ∀ j : ℕ, ‖C.trainCorr w j - star (C.unselected w) * C.unselected w‖ ≤
        M * Real.exp (-δ * ((j : ℝ) - w₀)))
    (htail : ∀ u ∈ C.spec.cyclicSet, ∃ A : ℝ, ∀ t : ℝ, 0 < t →
      (∫ E in Ioi (0 : ℝ), Real.exp (-E * t) ∂C.spec.diagMeasure u) ≤ A * Real.exp (-δ * t)) :
    (∀ (L T : ℕ) [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
      ∀ x y : Fin L × Fin L × Fin L,
        |wilsonExpect4 L T β_strong (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
          4 * (T : ℝ) * Real.exp (-(-Real.log ((9 * Real.sqrt 3 / 2) * β_strong)) *
            (spatialDist3 x y : ℝ))) ∧
    (∃ (L_max : ℕ) (θ_max μ_cross : ℝ),
      0 < θ_max ∧ θ_max < 1 ∧ 0 < μ_cross ∧
      ∀ β ∈ Icc (2 / (9 * Real.sqrt 3)) β_crit, ∃ L : ℕ, L ≤ L_max ∧
        α_ds L β ≤ θ_max ∧ μ_cross ≤ -Real.log θ_max / ((L : ℝ) + 1)) ∧
    (∀ (L T : ℕ) [NeZero L] [NeZero T] (U : Config4 L T),
      U ∈ SmallField4 L T η →
        (1 / 2 : ℝ) * quadCurv4 U ≤ wilsonDefect4 U ∧
        wilsonDefect4 U ≤ (1 / (2 - η)) * quadCurv4 U) ∧
    (∀ (L T : ℕ) [NeZero L] [NeZero T] (β_uv : ℝ), 0 < β_uv →
      ∀ (U : Config4 (2 * L) (2 * T)) (Ω : Finset (Site4 L T)),
        (∀ b ∈ Ω, IsLargeFieldBlock4 η U b) →
          Real.exp (-β_uv * wilsonDefect4 U) ≤ Real.exp (-(β_uv * η) * (Ω.card : ℝ))) ∧
    (Subsingleton C.Character ∧
      C.spec.proj (Ioo 0 δ) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ δ ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧
        C.spec.proj (Ioo 0 m) = 0) :=
  three_regime_concrete_4d_gtg_to_stripped_gap C hβs_pos hβs_lt hcross_ord hη0 hη1
    α_ds hα_nn hα_cont hα_pt hδ hexp htail

end GTGCrossoverSimplificationAudit

/-! ## 34. Exact SU(2) Barta–Darboux Spectral Gap, Chordal W1 Push, Riccati–Bessel Turán & 6-Family Plaquette Coloring -/

section WassersteinSU2BesselPushAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush

example (n : ℕ) :
    ((n : ℝ) + 4) * ∫ u : SU2, u.1 0 ^ (n + 2) ∂su2Haar =
    ((n : ℝ) + 1) * ∫ u : SU2, u.1 0 ^ n ∂su2Haar :=
  su2Haar_coord0_moment_recurrence n

example : ∫ u : SU2, (2 * u.1 0) ^ 6 ∂su2Haar = 5 :=
  su2Haar_fund_char_l6_eq_five

example {f : SU2 → ℝ} (hf : Continuous f) :
    ∫ u : SU2, f u ∂su2Haar = su2SphIntegral f :=
  su2Haar_spherical_integral hf

example {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u : SU2, g (u.1 0) ∂su2Haar =
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ 2 :=
  su2Haar_weyl_class_integral hg

example {d r θ : ℝ} (hd : 2 ≤ d) (hsin : Real.sin θ ≠ 0) :
    let p : ℝ := (d - 2) / 2
    let α₁ : ℝ := (d - 1) / (2 * (d + 1)) * r
    let α₀ : ℝ := (d - 3) / (2 * (d + 1)) * r
    let V₁ : ℝ := (p + 1) * p / Real.sin θ ^ 2 - p ^ 2 - ((d - 1) / 2) * r * Real.cos θ +
      (r ^ 2 / 4) * Real.sin θ ^ 2
    let V₀ : ℝ := (p + 1) * p / Real.sin θ ^ 2 - p ^ 2 - ((d - 3) / 2) * r * Real.cos θ +
      (r ^ 2 / 4) * Real.sin θ ^ 2
    let Q : ℝ → ℝ := fun α =>
      (p + 1) * p / Real.sin θ ^ 2 - (p + 1) ^ 2 - (2 * p + 3) * α * Real.cos θ +
      α ^ 2 * Real.sin θ ^ 2
    (V₁ - Q α₁ = (d - 1) + (d / (d + 1) ^ 2) * r ^ 2 * Real.sin θ ^ 2 ∧
      d - 1 ≤ V₁ - Q α₁) ∧
    (V₀ - Q α₀ = (d - 1) + (2 * (d - 1) / (d + 1) ^ 2) * r ^ 2 * Real.sin θ ^ 2 ∧
      d - 1 ≤ V₀ - Q α₀) :=
  vmf_barta_darboux_general_d_identities hd hsin

example {h h' : ℝ → ℝ}
    (hcont : Continuous h) (hcont' : Continuous h')
    (hderiv : ∀ x, HasDerivAt h (h' x) x)
    (hper : h (2 * Real.pi) = h 0)
    (hmean : ∫ ψ in (0 : ℝ)..(2 * Real.pi), h ψ = 0) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), h ψ ^ 2 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), h' ψ ^ 2 :=
  circle_wirtinger_poincare hcont hcont' hderiv hper hmean

example (r : ℝ) {h h' : ℝ → ℝ}
    (hh_c : Continuous h) (hh'_c : Continuous h')
    (hh_d : ∀ θ, HasDerivAt h (h' θ) θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdy : ∀ θ ∈ Icc (0 : ℝ) Real.pi, |h θ| ≤ C * Real.sin θ) :
    3 * ∫ θ in (0 : ℝ)..Real.pi, h θ ^ 2 * Real.exp (r * Real.cos θ) * Real.sin θ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (h' θ ^ 2 * Real.sin θ ^ 2 + 2 * h θ ^ 2) * Real.exp (r * Real.cos θ) :=
  su2_vmf_transverse_poincare_three r hh_c hh'_c hh_d hC hbdy

example (r : ℝ) {g g' : ℝ → ℝ}
    (hg_c : Continuous g) (hg'_c : Continuous g')
    (hg_d : ∀ θ, HasDerivAt g (g' θ) θ)
    (hmean : ∫ θ in (0 : ℝ)..Real.pi, g θ * Real.exp (r * Real.cos θ) * Real.sin θ ^ 2 = 0) :
    3 * ∫ θ in (0 : ℝ)..Real.pi, g θ ^ 2 * Real.exp (r * Real.cos θ) * Real.sin θ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, g' θ ^ 2 * Real.exp (r * Real.cos θ) * Real.sin θ ^ 2 :=
  su2_vmf_radial_poincare_three r hg_c hg'_c hg_d hmean

example (a u v : SU2) :
    su2ChordDist (a * u) (a * v) = su2ChordDist u v ∧
    su2ChordDist (u * a) (v * a) = su2ChordDist u v ∧
    su2ChordDist u⁻¹ v⁻¹ = su2ChordDist u v ∧
    su2ChordDist u v = su2ChordDist v u ∧
    0 ≤ su2ChordDist u v :=
  su2_chordal_metric_biinvariant a u v

example (β : ℝ) (S_rest : Fin 4 → ℝ) (A B U U' : SU2) :
    let V : Fin 4 → ℝ := fun k => β * (S_rest k + (A * U * B).1 k)
    let V' : Fin 4 → ℝ := fun k => β * (S_rest k + (A * U' * B).1 k)
    let Vinv : Fin 4 → ℝ := fun k => β * (S_rest k + (A * U⁻¹ * B).1 k)
    let Vinv' : Fin 4 → ℝ := fun k => β * (S_rest k + (A * U'⁻¹ * B).1 k)
    Real.sqrt (qnormSq (V' - V)) = |β| * su2ChordDist U' U ∧
    Real.sqrt (qnormSq (Vinv' - Vinv)) = |β| * su2ChordDist U' U :=
  su2_4d_staple_chordal_shift_eq β S_rest A B U U'

example (V w : Fin 4 → ℝ) (horth : qdot V w = 0)
    {f : SU2 → ℝ} (hf : Continuous f) (hlip : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v) :
    |su2Expect V (fun u => (f u - su2Expect V f) *
      (qdot u.1 w - su2Expect V (fun u => qdot u.1 w)))| ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq w) :=
  su2_transverse_chordal_cov_le_quarter V w horth hf hlip

example (V : Fin 4 → ℝ)
    {F : (Fin 4 → ℝ) → ℝ} {DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hDF_cont : Continuous DF)
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (DF x) x)
    (hlip : ∀ u v : SU2, |F u.1 - F v.1| ≤ su2ChordDist u v) :
    su2Var V (fun u => F u.1) ≤ 1 / 3 :=
  su2_vmf_poincare_three_on_su2 V hDF_cont hF_deriv hlip

example (V V' : Fin 4 → ℝ)
    {F : (Fin 4 → ℝ) → ℝ} {DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hDF_cont : Continuous DF)
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (DF x) x)
    (hlip : ∀ u v : SU2, |F u.1 - F v.1| ≤ su2ChordDist u v) :
    |su2Expect V' (fun u => F u.1) - su2Expect V (fun u => F u.1)| ≤
      (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) :=
  su2_boltzmann_chordal_lipschitz_inv_two_sqrt_three V V' hDF_cont hF_deriv hlip

example (β : ℝ) (S_rest : Fin 4 → ℝ) (A B U U' : SU2)
    {F : (Fin 4 → ℝ) → ℝ} {DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hDF_cont : Continuous DF)
    (hF_deriv : ∀ x : Fin 4 → ℝ, HasFDerivAt F (DF x) x)
    (hlip : ∀ u v : SU2, |F u.1 - F v.1| ≤ su2ChordDist u v) :
    let V : Fin 4 → ℝ := fun k => β * (S_rest k + (A * U * B).1 k)
    let V' : Fin 4 → ℝ := fun k => β * (S_rest k + (A * U' * B).1 k)
    |su2Expect V' (fun u => F u.1) - su2Expect V (fun u => F u.1)| ≤
      (|β| / (2 * Real.sqrt 3)) * su2ChordDist U' U ∧
    (0 < |β| → |β| < Real.sqrt 3 / 9 →
      (18 : ℝ) * (|β| / (2 * Real.sqrt 3)) < 1 ∧
      0 < -Real.log ((18 : ℝ) * (|β| / (2 * Real.sqrt 3)))) ∧
    (0 < |β| → |β| < Real.sqrt 3 / 7 →
      (14 : ℝ) * (|β| / (2 * Real.sqrt 3)) < 1 ∧
      0 < -Real.log ((14 : ℝ) * (|β| / (2 * Real.sqrt 3)))) :=
  su2_4d_wilson_chordal_dobrushin_push β S_rest A B U U' hDF_cont hF_deriv hlip

example {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (adj : V → Finset V) (hadj_dist : ∀ x, ∀ y ∈ adj x, d x y ≤ 1)
    {deg : ℕ} (hdeg : ∀ x, (adj x).card ≤ deg) (hdeg_pos : 0 < deg)
    {β : ℝ} (hβ_pos : 0 < |β|) (hβ_lt : |β| < (2 * Real.sqrt 3) / (deg : ℝ))
    (v : V → ℝ) (x₀ : V) (hvnn : ∀ x, 0 ≤ v x)
    (hmix : ∀ x, x ≠ x₀ → v x ≤ ∑ y ∈ adj x, (|β| / (2 * Real.sqrt 3)) * v y) :
    let α := (deg : ℝ) * (|β| / (2 * Real.sqrt 3))
    α < 1 ∧ 0 < -Real.log α ∧
    ∀ κ : ℝ, 0 ≤ κ → κ < -Real.log α →
      ∀ x : V, v x ≤ v x₀ * Real.exp (-(κ * d x x₀)) :=
  su2_4d_chordal_dobrushin_exponential_clustering d hd_zero hd_tri adj hadj_dist
    hdeg hdeg_pos hβ_pos hβ_lt v x₀ hvnn hmix

example {ν_lo ν_hi : ℝ}
    (hν0 : 0 ≤ 2 * ν_lo + 1) (hν : ν_lo < ν_hi)
    {R_lo R_hi : ℝ → ℝ}
    (hlo_c : ContinuousOn R_lo (Ici 0)) (hhi_c : ContinuousOn R_hi (Ici 0))
    (hlo0 : R_lo 0 = 0) (hhi0 : R_hi 0 = 0)
    (hlo_nn : ∀ β ≥ 0, 0 ≤ R_lo β) (hhi_nn : ∀ β ≥ 0, 0 ≤ R_hi β)
    (hlo_ode : ∀ β > 0, HasDerivAt R_lo (1 - R_lo β ^ 2 - ((2 * ν_lo + 1) / β) * R_lo β) β)
    (hhi_ode : ∀ β > 0, HasDerivAt R_hi (1 - R_hi β ^ 2 - ((2 * ν_hi + 1) / β) * R_hi β) β) :
    (∀ β ≥ 0, R_hi β ≤ R_lo β) ∧
    (∀ β > 0, 0 < R_hi β → R_hi β < R_lo β) :=
  bessel_riccati_turan_strict_mono hν0 hν hlo_c hhi_c hlo0 hhi0 hlo_nn hhi_nn hlo_ode hhi_ode

example {ν : ℝ} (hν : 0 ≤ ν)
    {R : ℝ → ℝ} (hR_c : ContinuousOn R (Ici 0)) (hR0 : R 0 = 0)
    (hR_nn : ∀ β ≥ 0, 0 ≤ R β)
    (hR_ode : ∀ β > 0, HasDerivAt R (1 - R β ^ 2 - ((2 * ν + 1) / β) * R β) β) :
    ∀ β ≥ 0,
      β / ((ν + 1) + Real.sqrt ((ν + 1) ^ 2 + β ^ 2)) ≤ R β ∧
      R β ≤ β / ((ν + 1 / 2) + Real.sqrt ((ν + 1 / 2) ^ 2 + β ^ 2)) ∧
      R β ≤ β / (2 * (ν + 1)) :=
  bessel_riccati_sharp_algebraic_sandwich hν hR_c hR0 hR_nn hR_ode

example {β : ℝ} (hβ : 0 ≤ β)
    {u r : ℕ → ℝ} (hu0 : u 0 = 1) (hrec : ∀ n, u (n + 1) = r (n + 1) * u n)
    (hr_nn : ∀ n, 0 ≤ r (n + 1))
    (hr_turan : ∀ n, r (n + 1) ≤ u 1)
    (hr_lin : ∀ n, r (n + 1) ≤ β / (2 * ((n : ℝ) + 2))) :
    (∀ n, 0 ≤ u n ∧ u n ≤ u 1 ^ n ∧ u n ≤ (β / 2) ^ n / ((n + 1).factorial : ℝ)) ∧
    (∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + 1) * u n ≤ Real.exp (β / 2) - 1) ∧
    (∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + 1) ^ 2 * u n ≤ (1 + β / 2) * Real.exp (β / 2) - 1) :=
  su2_character_ratio_factorial_suppression_and_sums hβ hu0 hrec hr_nn hr_turan hr_lin

example :
    Fintype.card (Fin 3 × Bool) = 6 ∧
    (∀ P₁ P₂ : PlaqZ4, plaqColorZ4 P₁ = plaqColorZ4 P₂ → P₁ ≠ P₂ →
      Disjoint (plaqLinksZ4 P₁) (plaqLinksZ4 P₂)) ∧
    (∀ {dim : ℝ} {χ : SU2 → ℝ}, Continuous χ → 0 ≤ dim →
      (∫ u : SU2, χ u ^ 2 ∂su2Haar = 1) → (∀ u : SU2, |χ u| ≤ dim) →
      ∫ u : SU2, χ u ^ 6 ∂su2Haar ≤ dim ^ 4) :=
  four_dim_plaquette_six_disjoint_families

end WassersteinSU2BesselPushAudit

/-! ## 35. Exact SU(2) Master Loop Equations, Axial Gauge Boost, 8/6-Color Block Poincaré & Bakry–Émery Hessian -/

section MasterLoopPolchinskiPushAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.QuantumRigidity.MasterLoopPolchinskiPush

example (i : Fin 3) (t s : ℝ) : rotPath i (t + s) = rotPath i s * rotPath i t :=
  rotPath_add i t s

example (i : Fin 3) (t : ℝ) : (rotPath i t)⁻¹ = rotPath i (-t) :=
  rotPath_inv i t

example (p q : SU2) : (p * q).1 0 = (q * p).1 0 :=
  su2_coord0_mul_comm p q

example (u x : SU2) : (u * x * u⁻¹).1 0 = x.1 0 :=
  su2_coord0_conj_inv u x

example (u v : SU2) : (u * v).1 0 = qdot u.1 (v⁻¹).1 :=
  su2_coord0_mul_eq_qdot_inv u v

example (p q : SU2) : 2 * (p.1 0 * q.1 0) = (p * q).1 0 + (p * q⁻¹).1 0 :=
  su2_coord0_mandelstam p q

example (u R S : SU2) :
    ∑ i : Fin 3, (imagUnit i * u * R).1 0 * (imagUnit i * u * S).1 0 =
      (R * S⁻¹).1 0 - (u * R).1 0 * (u * S).1 0 :=
  su2_grad_dot_parseval u R S

example (u R S : SU2) :
    ∑ i : Fin 3, (imagUnit i * u * R).1 0 * (imagUnit i * u * S).1 0 =
      (1 / 2 : ℝ) * ((R * S⁻¹).1 0 - (u * R * u * S).1 0) :=
  su2_grad_dot_mandelstam u R S

example (p q : SU2) :
    ∑ i : Fin 3, (imagUnit i * p * imagUnit i * q).1 0 =
      -(p * q).1 0 - 2 * (p⁻¹ * q).1 0 :=
  su2_imag_sandwich_coord0 p q

example (u A B : SU2) :
    ∑ i : Fin 3, (imagUnit i * u * A * imagUnit i * u * B).1 0 =
      -(u * A * u * B).1 0 - 2 * (A⁻¹ * B).1 0 :=
  su2_double_same_sum u A B

example (u A B : SU2) :
    ∑ i : Fin 3, (imagUnit i * u * A * u⁻¹ * imagUnit i * B).1 0 =
      (u * A * u⁻¹ * B).1 0 - 4 * (A.1 0 * B.1 0) :=
  su2_double_opp_sum u A B

example (i : Fin 3) {G G' : SU2 → ℝ}
    (hG : Continuous G) (hG' : Continuous G')
    (hderiv : ∀ u : SU2, HasDerivAt (fun t : ℝ => G (rotPath i t * u)) (G' u) 0) :
    ∫ u : SU2, G' u ∂su2Haar = 0 :=
  su2Haar_left_ibp i hG hG' hderiv

example {ι : Type*} [Fintype ι] (β : ℝ) (S : ι → SU2) (u : SU2) :
    qdot u.1 (stapleField β S) = β * ∑ p : ι, (u * S p).1 0 :=
  qdot_stapleField β S u

example {ι : Type*} [Fintype ι] (β : ℝ) (S : ι → SU2) (R : SU2) :
    let V := stapleField β S
    3 * su2Expect V (fun u => (u * R).1 0) =
      (β / 2) * ∑ p : ι, su2Expect V (fun u => (R * (S p)⁻¹).1 0 - (u * R * u * S p).1 0) :=
  su2_master_loop_single_visit β S R

example {ι : Type*} [Fintype ι] (β : ℝ) (S : ι → SU2) (A B : SU2) :
    let V := stapleField β S
    4 * su2Expect V (fun u => (u * A * u * B).1 0) + 2 * (A⁻¹ * B).1 0 =
      (β / 2) * ∑ p : ι, su2Expect V (fun u =>
        (A * u * B * (S p)⁻¹).1 0 - (u * A * u * B * u * S p).1 0) :=
  su2_master_loop_double_same_dir β S A B

example {ι : Type*} [Fintype ι] (β : ℝ) (S : ι → SU2) (A B : SU2) :
    let V := stapleField β S
    4 * su2Expect V (fun u => (u * A * u⁻¹ * B).1 0) - 4 * (A.1 0 * B.1 0) =
      (β / 2) * ∑ p : ι, su2Expect V (fun u =>
        (A * u⁻¹ * B * (S p)⁻¹).1 0 - (u * A * u⁻¹ * B * u * S p).1 0) :=
  su2_master_loop_double_opp_dir β S A B

example {ι : Type*} [Fintype ι] {k : ℕ} (β : ℝ) (S : ι → SU2) (R₀ : SU2) (Q : Fin k → SU2) :
    let V := stapleField β S
    let P : SU2 → ℝ := fun u => ∏ j : Fin k, (u * Q j).1 0
    ((k : ℝ) + 3) * su2Expect V (fun u => (u * R₀).1 0 * P u) -
        ∑ j : Fin k, (R₀ * (Q j)⁻¹).1 0 *
          su2Expect V (fun u => ∏ l ∈ Finset.univ.erase j, (u * Q l).1 0) =
      (β / 2) * ∑ p : ι, su2Expect V (fun u =>
        ((R₀ * (S p)⁻¹).1 0 - (u * R₀ * u * S p).1 0) * P u) :=
  su2_master_loop_multiplicity_m β S R₀ Q

example (β α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let C : ℝ := Real.sqrt 2
    (∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) + 2) - 2 * ((m : ℝ) - 1) / C ^ 2 = 3) ∧
    (6 * |β| < α → ∀ m : ℕ, 1 ≤ m →
      (2 * ((m : ℝ) - 1) / C ^ 2 + (6 * (|β| / 2) * (C ^ 2 + C ^ 4)) / α) / ((m : ℝ) + 2) < 1) ∧
    (5 * |β| < α → ∀ m : ℕ, 1 ≤ m →
      (2 * ((m : ℝ) - 1) / C ^ 2 +
        ((4 * (C ^ 2 + C ^ 4) + 2 * (1 + C ^ 2)) * (|β| / 2)) / α) / ((m : ℝ) + 2) < 1) ∧
    (|β| < 1 / 2 → (6 * (|β| / 2) * 2) / 3 < 1) ∧
    0 < -Real.log α :=
  su2_master_loop_all_m_area_law_contraction β α hα0 hα1

example :
    Fintype.card (Fin 4 × Bool) = 8 ∧
    ∀ (P : PlaqZ4) (e₁ e₂ : WassersteinSU2BesselPush.LinkZ4),
      e₁ ∈ plaqLinksZ4 P → e₂ ∈ plaqLinksZ4 P →
      linkColor8 e₁ = linkColor8 e₂ → e₁ = e₂ :=
  four_dim_link_eight_color_conditional_independence

example :
    Fintype.card (Fin 3 × Bool) = 6 ∧
    ∀ (P : PlaqZ4) (x₁ x₂ : Fin 4 → ℤ) (μ₁ μ₂ : Fin 3),
      ((x₁, μ₁.castSucc) : WassersteinSU2BesselPush.LinkZ4) ∈ plaqLinksZ4 P →
      ((x₂, μ₂.castSucc) : WassersteinSU2BesselPush.LinkZ4) ∈ plaqLinksZ4 P →
      linkColor6Axial x₁ μ₁ = linkColor6Axial x₂ μ₂ → x₁ = x₂ ∧ μ₁ = μ₂ :=
  four_dim_axial_link_six_color_conditional_independence

example :
    (Fintype.card (Fin 4 × Bool) = 8 ∧
      ∀ (P : PlaqZ4) (e₁ e₂ : WassersteinSU2BesselPush.LinkZ4),
        e₁ ∈ plaqLinksZ4 P → e₂ ∈ plaqLinksZ4 P →
        linkColor8 e₁ = linkColor8 e₂ → e₁ = e₂) ∧
    (Fintype.card (Fin 3 × Bool) = 6 ∧
      ∀ (P : PlaqZ4) (x₁ x₂ : Fin 4 → ℤ) (μ₁ μ₂ : Fin 3),
        ((x₁, μ₁.castSucc) : WassersteinSU2BesselPush.LinkZ4) ∈ plaqLinksZ4 P →
        ((x₂, μ₂.castSucc) : WassersteinSU2BesselPush.LinkZ4) ∈ plaqLinksZ4 P →
        linkColor6Axial x₁ μ₁ = linkColor6Axial x₂ μ₂ → x₁ = x₂ ∧ μ₁ = μ₂) ∧
    (∀ (β : ℝ) (S : Fin 6 → SU2)
      (F : (Fin 4 → ℝ) → ℝ) (DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ),
      Continuous DF →
      (∀ x : Fin 4 → ℝ, HasFDerivAt F (DF x) x) →
      (∀ u v : SU2, |F u.1 - F v.1| ≤ su2ChordDist u v) →
      su2Var (stapleField β S) (fun u => F u.1) ≤ 1 / 3) :=
  su2_4d_color_block_conditional_poincare_all_beta

example (i : Fin 3) (β : ℝ) (u S : SU2) :
    let U : ℝ → ℝ := fun t => -β * (rotPath i t * u * S).1 0
    HasDerivAt (deriv U) (β * (u * S).1 0) 0 ∧
    (β * (S⁻¹ * S).1 0 = β) ∧
    (β * ((antipodalOneSU2 * S⁻¹) * S).1 0 = -β) :=
  su2_plaquette_hessian_exact_antipodal i β u S

example :
    (1 / 72 : ℝ) < 1 / 12 ∧
    (1 / 12 : ℝ) < 1 / 9 ∧
    (1 / 9 : ℝ) < 2 / (9 * Real.sqrt 3) ∧
    (2 / (9 * Real.sqrt 3) : ℝ) < 1 / 6 ∧
    (1 / 6 : ℝ) < Real.sqrt 3 / 9 ∧
    (Real.sqrt 3 / 9 : ℝ) < 1 / 5 ∧
    (1 / 5 : ℝ) < Real.sqrt 3 / 7 ∧
    (Real.sqrt 3 / 7 : ℝ) < 1 / 2 :=
  su2_strong_coupling_threshold_hierarchy

end MasterLoopPolchinskiPushAudit

/-! ## 36. Standalone & Proof-Integrated Gauge Tensor Geometry (GTG) -/

section GTGUnifiedGeometryAudit
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MasterAssembly.SU2Faithful
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.GaugeTensorGeometry
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.MultiscaleComplexRiccati
open YMMassGap.QuantumRigidity.MasterLoopPolchinskiPush
open YMMassGap.QuantumRigidity.GTGUnifiedGeometry

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

example {V E G : Type*} [Group G] (Γ : DiscreteGaugeGraph V E)
    (g h : V → G) (A : E → G) :
    gaugeAct Γ (fun _ => (1 : G)) A = A ∧
    gaugeAct Γ (fun v => g v * h v) A = gaugeAct Γ g (gaugeAct Γ h A) :=
  discrete_gauge_action_group_law Γ g h A

example {V E G : Type*} [Group G] (Γ : DiscreteGaugeGraph V E)
    (g : V → G) (A : E → G)
    {u v : V} {walk : List (E × Bool)} (hw : IsWalk Γ u v walk) :
    pathHol (gaugeAct Γ g A) walk = g u * pathHol A walk * (g v)⁻¹ :=
  discrete_path_holonomy_gauge_covariant Γ g A hw

example {V E G : Type*} [Group G] (Γ : DiscreteGaugeGraph V E)
    (g : V → G) (A : E → G)
    {v₀ : V} {loop : List (E × Bool)} (hloop : IsWalk Γ v₀ v₀ loop)
    {χ : G → ℝ} (hχ : ∀ h x : G, χ (h * x * h⁻¹) = χ x) :
    χ (pathHol (gaugeAct Γ g A) loop) = χ (pathHol A loop) ∧
    ∀ {N : ℕ} (U F₁ F₂ : Matrix (Fin N) (Fin N) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      let F₁' := U * F₁ * Uᴴ
      let F₂' := U * F₂ * Uᴴ
      matFrobSq (F₁' * F₂' - F₂' * F₁') = matFrobSq (F₁ * F₂ - F₂ * F₁) :=
  discrete_gtg_commutator_gauge_invariant Γ g A hloop hχ

example {G : Type*} [Group G] (e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : G) :
    let F₀₁₂ := e₀₁ * e₁₂ * e₀₂⁻¹
    let F₀₂₃ := e₀₂ * e₂₃ * e₀₃⁻¹
    let F₀₃₁ := e₀₃ * e₁₃⁻¹ * e₀₁⁻¹
    let F₁₂₃_conj := e₀₁ * (e₁₂ * e₂₃ * e₁₃⁻¹) * e₀₁⁻¹
    F₀₁₂ * F₀₂₃ * F₀₃₁ = F₁₂₃_conj ∧
    F₀₁₂ * F₀₂₃ * F₀₃₁ * F₁₂₃_conj⁻¹ = 1 :=
  discrete_nonabelian_bianchi_tetrahedron e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃

example {E_idx V_idx : Type*} [Fintype E_idx] [Fintype V_idx] [DecidableEq V_idx]
    (D_A : Matrix E_idx V_idx ℝ) (G_FP : Matrix V_idx V_idx ℝ)
    (hinv : (D_Aᵀ * D_A) * G_FP = 1) (hG_sym : G_FPᵀ = G_FP) (w : V_idx → ℝ) :
    let L_A := D_Aᵀ * D_A
    let A_oneill := D_A *ᵥ (G_FP *ᵥ w)
    (3 * finNormSq A_oneill = 3 * finInner w (G_FP *ᵥ w) ∧ 0 ≤ 3 * finInner w (G_FP *ᵥ w)) ∧
    (∀ M : ℝ, 0 < M → (∀ v : E_idx → ℝ, finNormSq (D_Aᵀ *ᵥ v) ≤ M * finNormSq v) →
      3 * finNormSq w / M ≤ 3 * finInner w (G_FP *ᵥ w)) ∧
    (∀ lam_min : ℝ, 0 < lam_min → (∀ ξ : V_idx → ℝ, lam_min * finNormSq ξ ≤ finNormSq (D_A *ᵥ ξ)) →
      3 * finInner w (G_FP *ᵥ w) ≤ 3 * finNormSq w / lam_min) ∧
    (∀ lam : ℝ, 0 < lam → L_A *ᵥ w = lam • w →
      3 * finInner w (G_FP *ᵥ w) = 3 * finNormSq w / lam) :=
  orbit_space_oneill_curvature_exact D_A G_FP hinv hG_sym w

example {N : ℕ} (hN : 2 ≤ N)
    {E_u1 E_su : Type*} [Fintype E_u1] [Fintype E_su]
    (D_u1 : Matrix E_u1 (Fin 1) ℝ) (G_u1 : Matrix (Fin 1) (Fin 1) ℝ)
    (D_su : Matrix E_su (Fin (N ^ 2 - 1)) ℝ) (G_su : Matrix (Fin (N ^ 2 - 1)) (Fin (N ^ 2 - 1)) ℝ)
    (hinv_su : (D_suᵀ * D_su) * G_su = 1) (hG_su_sym : G_suᵀ = G_su)
    {M : ℝ} (hM : 0 < M) (htop : ∀ v : E_su → ℝ, finNormSq (D_suᵀ *ᵥ v) ≤ M * finNormSq v) :
    (∀ X Y : Vec 1,
      3 * finNormSq (D_u1 *ᵥ (G_u1 *ᵥ u1Alg.bracket X Y)) = 0 ∧
      3 * finInner (u1Alg.bracket X Y) (G_u1 *ᵥ u1Alg.bracket X Y) = 0) ∧
    (∃ X Y : Vec (N ^ 2 - 1),
      0 < 3 * finNormSq ((suN N hN).bracket X Y) / M ∧
      3 * finNormSq ((suN N hN).bracket X Y) / M ≤
        3 * finInner ((suN N hN).bracket X Y) (G_su *ᵥ (suN N hN).bracket X Y)) :=
  orbit_space_curvature_abelian_vs_nonabelian hN D_u1 G_u1 D_su G_su hinv_su hG_su_sym hM htop

example {D d : ℕ} {L : MetricLieAlg d} {cA : ℝ}
    (hcas : HasAdjointCasimir L cA)
    (F : Fin D → Fin D → Vec d) (hskew : ∀ μ ν, F ν μ = -F μ ν) :
    let S := spinAdMat L F
    Sᵀ = S ∧
    Matrix.trace S = 0 ∧
    Matrix.trace (S * S) = 4 * cA * ∑ μ : Fin D, ∑ ν : Fin D, euclInner (F μ ν) (F μ ν) :=
  bochner_weitzenbock_spin_operator_exact hcas F hskew

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hsym : Sᵀ = S) (htr : Matrix.trace S = 0) (hpos : 0 < Matrix.trace (S * S)) :
    ∃ v : ι → ℝ, 0 < finNormSq v ∧ finInner v (S *ᵥ v) < 0 :=
  symmetric_traceless_nonzero_has_negative_rayleigh S hsym htr hpos

example {D N : ℕ} (hN : 2 ≤ N)
    (F_u1 : Fin D → Fin D → Vec 1)
    (F_su : Fin D → Fin D → Vec (N ^ 2 - 1))
    (hskew_su : ∀ μ ν, F_su ν μ = -F_su μ ν)
    (hF_ne : ∃ μ ν : Fin D, F_su μ ν ≠ 0) :
    spinAdMat u1Alg F_u1 = 0 ∧
    (0 < Matrix.trace (spinAdMat (suN N hN) F_su * spinAdMat (suN N hN) F_su) ∧
      ∃ v : Fin D × Fin (N ^ 2 - 1) → ℝ,
        0 < finNormSq v ∧ finInner v (spinAdMat (suN N hN) F_su *ᵥ v) < 0) :=
  bochner_weitzenbock_suN_vs_u1 hN F_u1 F_su hskew_su hF_ne

example {β_crit η : ℝ} (hcross_ord : Real.sqrt 3 / 9 ≤ β_crit)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (α_ds : ℕ → ℝ → ℝ)
    (hα_nn : ∀ L β, β ∈ Icc (Real.sqrt 3 / 9) β_crit → 0 ≤ α_ds L β)
    (hα_cont : ∀ L, Continuous (α_ds L))
    (hα_pt : ∀ β ∈ Icc (Real.sqrt 3 / 9) β_crit, ∃ L : ℕ, α_ds L β < 1)
    {σ : ℝ} (hσ : σ ≤ 1) {r P_max : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (hshield : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B →
      1 / 2000 < reading su2Fund (Torus.haar su2Gauge.G) k b →
      reading su2Fund (Torus.haar su2Gauge.G) k b ≤ 3 / 2000 →
      ∀ z ∈ Metric.closedBall (b : ℂ) (r B / ((k : ℝ) + 1) ^ σ),
        Nonempty (PairedTorusContourShield su2Fund (Torus.haar su2Gauge.G) k z (P_max B))) :
    (∀ (β : ℝ) (S : Fin 6 → SU2)
      (F : (Fin 4 → ℝ) → ℝ) (DF : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ),
      Continuous DF → (∀ x, HasFDerivAt F (DF x) x) →
      (∀ u v : SU2, |F u.1 - F v.1| ≤ WassersteinSU2BesselPush.su2ChordDist u v) →
      su2Var (stapleField β S) (fun u => F u.1) ≤ 1 / 3) ∧
    ((1 / 12 : ℝ) < 1 / 6 ∧ (1 / 6 : ℝ) < Real.sqrt 3 / 9 ∧
      (Real.sqrt 3 / 9 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < Real.sqrt 3 / 7 ∧
      (Real.sqrt 3 / 7 : ℝ) < 1 / 2) ∧
    (∃ (L_max : ℕ) (θ_max μ_cross : ℝ),
      0 < θ_max ∧ θ_max < 1 ∧ 0 < μ_cross ∧
      ∀ β ∈ Icc (Real.sqrt 3 / 9) β_crit, ∃ L : ℕ, L ≤ L_max ∧
        α_ds L β ≤ θ_max ∧ μ_cross ≤ -Real.log θ_max / ((L : ℝ) + 1)) ∧
    (∀ (L T : ℕ) [NeZero L] [NeZero T] (U : Config4 L T),
      U ∈ SmallField4 L T η →
        (1 / 2 : ℝ) * quadCurv4 U ≤ wilsonDefect4 U ∧
        wilsonDefect4 U ≤ (1 / (2 - η)) * quadCurv4 U) ∧
    (∀ (L T : ℕ) [NeZero L] [NeZero T] (β_uv : ℝ), 0 < β_uv →
      ∀ (U : Config4 (2 * L) (2 * T)) (Ω : Finset (Site4 L T)),
        (∀ b ∈ Ω, IsLargeFieldBlock4 η U b) →
          Real.exp (-β_uv * wilsonDefect4 U) ≤ Real.exp (-(β_uv * η) * (Ω.card : ℝ))) ∧
    (∃ C : Torus.Calibration su2Fund (Torus.haar su2Gauge.G),
      Tendsto C.b atTop atTop ∧
      ∀ {R : Reference su2Gauge} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
        (hn : ∀ k, 3 * rung k ≤ n k) {s τ : ℝ},
        Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
        ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m) :=
  gtg_unified_4d_su2_master_synthesis hcross_ord hη0 hη1 α_ds hα_nn hα_cont hα_pt
    hσ hr hshield

end GTGUnifiedGeometryAudit

/-! ## 37. Literal 4D Barta–Darboux Strong-Coupling Push (β < √3/9 ≈ 0.19245) -/

section Literal4DBartaDarbouxPushAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.Literal4DBartaDarbouxPush

example (V : Fin 4 → ℝ) {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ Concrete4DWeakLattice.su2ChordDist u v) :
    su2Var V f ≤ 1 / 3 :=
  su2_vmf_poincare_three_all_lip V hlip

example (V V' : Fin 4 → ℝ) {f : SU2 → ℝ}
    (hlip : ∀ u v : SU2, |f u - f v| ≤ Concrete4DWeakLattice.su2ChordDist u v) :
    |su2Expect V' f - su2Expect V f| ≤
      (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) :=
  su2_boltzmann_chordal_lipschitz_all_lip V V' hlip

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_barta_darboux_strong_coupling_decay L T hL hT hβ_pos hβ_lt A B hA hB
    hF_cont hF_lip hv_supp hG_cont hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (T : ℝ) * Real.exp (-(-Real.log ((3 * Real.sqrt 3) * β)) * (spatialDist3 x y : ℝ)) :=
  wilson4D_polyakov_confinement_barta_darboux L T hL hT hβ_pos hβ_lt x y

end Literal4DBartaDarbouxPushAudit

/-! ## 38. Sharp Literal 4D SU(2) Decay (Zero-Arccos 0.1582 & Axial Barta–Darboux 0.2122) & 4D O'Neill–GTG Curvature -/

section Sharp4DSU2DecayAndOneillAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill

example (r : ℝ) (p p' : ℝ → ℝ) (hp_cont : Continuous p) (hp'_cont : Continuous p')
    (hderiv : ∀ x : ℝ, HasDerivAt p (p' x) x) :
    ∫ u : SU2, ((r * p (u.1 0) + p' (u.1 0)) * (1 - u.1 0 ^ 2) - 3 * u.1 0 * p (u.1 0)) *
      Real.exp (r * u.1 0) ∂su2Haar = 0 :=
  su2_poly_schwinger_dyson r p p' hp_cont hp'_cont hderiv

example {r : ℝ} (hr : 0 < r) :
    su2Expect (fun k => r * e0Vec k) (fun u => 1 - u.1 0 ^ 2) = 3 * su2Mean r / r ∧
    su2Expect (fun k => r * e0Vec k) (fun u => (1 - u.1 0 ^ 2) ^ 2) =
      15 * (r - 4 * su2Mean r) / r ^ 3 :=
  su2_fourth_moment_identities hr

example {r : ℝ} (hr : 0 ≤ r) : su2V4Subsolution r ≤ su2Mean r :=
  su2Mean_ge_v4_rational hr

example {r : ℝ} (hr : 0 ≤ r) :
    su2Var (fun k => r * e0Vec k) (fun u => u.1 0) +
      su2Var (fun k => r * e0Vec k) (fun u => Real.sqrt (1 - u.1 0 ^ 2)) ≤ 7 / 20 :=
  su2_radial_semicircle_var_le_seven_twentieths hr

example {r : ℝ} (hr : 0 ≤ r) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect (fun k => r * e0Vec k) (fun u => (f u - su2Expect (fun k => r * e0Vec k) f) *
      (u.1 0 - su2Mean r))| ≤ Real.sqrt (7 / 80) :=
  su2_radial_chordal_w1_sharp hr hf

example (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V' f - su2Expect V f| ≤
      Real.sqrt (3 / 20) * Real.sqrt (qnormSq (V' - V)) :=
  su2_boltzmann_chordal_w1_sharp V V' hf

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 15 / 27)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ} {v : Link4 L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hF_lip : IsChordalLinkLip F v)
    (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) → G U = G V)
    (hoscG : ∀ U V : Config4 L T, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (2 * ∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (18 * Real.sqrt (3 / 20) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_sharp_chordal_decay L T hL hT hβ_pos hβ_lt A B hA hB
    hF_cont hF_lip hv_supp hG_cont hG_dep hoscG

example {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (e : Link4 L T) (he : isTemporalAxialLink e) :
    gaugeTransform4 (temporalAxialGaugeField4 U) U e = 1 :=
  gaugeTransform4_temporalAxial_eq_one U e he

example {L T : ℕ} [NeZero L] [NeZero T] {F : Config4 L T → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U) :
    (∫ U : Config4 L T, F U ∂configHaar4 L T) =
      ∫ U : Config4 L T, F (fixTemporalAxial4 U) ∂configHaar4 L T :=
  integral_configHaar4_temporal_axial_eq hF_cont hF_inv

example (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    {F G : Config4 L T → ℝ} (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U)
    (hG_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), G (gaugeTransform4 g U) = G U) :
    wilsonCov4 L T β F G =
      gibbsCov (fun U => wilsonAction4 β (fixTemporalAxial4 U))
        (fun U => F (fixTemporalAxial4 U)) (fun U => G (fixTemporalAxial4 U)) :=
  wilsonCov4_temporal_axial_reduction L T β hF_cont hG_cont hF_inv hG_inv

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T) :
    ∑ e' : Link4 L T, (axialFreeStapleMult4 e e' : ℝ) * axialPFWeight e' ≤
      (10 + 2 * Real.sqrt 10) * axialPFWeight e :=
  axialFreeStapleMult4_pf_row_sum hL hT e

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 5 / ((5 + Real.sqrt 10) * Real.sqrt 3))
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ} {v : Link4 L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U)
    (hG_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), G (gaugeTransform4 g U) = G U)
    (hF_lip : IsChordalLinkLip (fun U => F (fixTemporalAxial4 U)) v)
    (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hv_free : ∀ e, isTemporalAxialLink e → v e = 0)
    (hG_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) → G (fixTemporalAxial4 U) = G (fixTemporalAxial4 V))
    (hoscG : ∀ U V : Config4 L T, |G (fixTemporalAxial4 U) - G (fixTemporalAxial4 V)| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (2 * ∑ e ∈ A, axialPFWeight e * v e) * oscG *
        Real.exp (-(-Real.log ((10 + 2 * Real.sqrt 10) * Real.sqrt (3 / 20) * β)) *
          (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_temporal_axial_weighted_decay L T hL hT hβ_pos hβ_lt A B hA hB
    hF_cont hG_cont hF_inv hG_inv hF_lip hv_supp hv_free hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / (5 + Real.sqrt 10))
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ} {v : Link4 L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U)
    (hG_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), G (gaugeTransform4 g U) = G U)
    (hF_lip : IsChordalLinkLip (fun U => F (fixTemporalAxial4 U)) v)
    (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hv_free : ∀ e, isTemporalAxialLink e → v e = 0)
    (hG_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) → G (fixTemporalAxial4 U) = G (fixTemporalAxial4 V))
    (hoscG : ∀ U V : Config4 L T, |G (fixTemporalAxial4 U) - G (fixTemporalAxial4 V)| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (2 * ∑ e ∈ A, axialPFWeight e * v e) * oscG *
        Real.exp (-(-Real.log (((5 + Real.sqrt 10) / Real.sqrt 3) * β)) *
          (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_temporal_axial_barta_darboux_decay L T hL hT hβ_pos hβ_lt A B hA hB
    hF_cont hG_cont hF_inv hG_inv hF_lip hv_supp hv_free hG_dep hoscG

example {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Fin L × Fin L × Fin L) :
    polyakovHol4 (fixTemporalAxial4 U) x =
      U ((x.1, x.2.1, x.2.2, ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne T)) Nat.zero_lt_one⟩), 3) :=
  polyakovHol4_fixTemporalAxial4 U x

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 5 / ((5 + Real.sqrt 10) * Real.sqrt 3))
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (-2 + Real.sqrt 10) *
        Real.exp (-(-Real.log ((10 + 2 * Real.sqrt 10) * Real.sqrt (3 / 20) * β)) *
          (spatialDist3 x y : ℝ)) :=
  wilson4D_polyakov_confinement_axial_uniform L T hL hT hβ_pos hβ_lt x y

example (L T : ℕ) [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / (5 + Real.sqrt 10))
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (-2 + Real.sqrt 10) *
        Real.exp (-(-Real.log (((5 + Real.sqrt 10) / Real.sqrt 3) * β)) *
          (spatialDist3 x y : ℝ)) :=
  wilson4D_polyakov_confinement_axial_barta_darboux L T hL hT hβ_pos hβ_lt x y

example (p q : SU2) :
    su2AdMat 1 = 1 ∧ (su2AdMat q)ᵀ * su2AdMat q = 1 ∧
    su2AdMat q * (su2AdMat q)ᵀ = 1 ∧ su2AdMat (p * q) = su2AdMat p * su2AdMat q :=
  su2AdMat_orth_and_mul p q

example {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T)
    (ε : Site4 L T → Fin 3 → ℝ) (X : Link4 L T → Fin 3 → ℝ) :
    linkVecInner (covDiff4D U ε) X = siteVecInner ε (covDiv4D U X) ∧
    siteVecInner ε (covLapAdjoint4D U ε) = linkVecNormSq (covDiff4D U ε) ∧
    0 ≤ siteVecInner ε (covLapAdjoint4D U ε) ∧
    (siteVecInner ε (covLapAdjoint4D U ε) = 0 ↔
      ∀ e : Link4 L T, ε e.1 = su2AdMat (U e) *ᵥ ε (stepSite4 e.1 e.2)) :=
  covLapAdjoint4D_dirichlet_and_ker U ε X

example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T) :
    (∀ (r d : ℕ) (Vbasis : Fin r → Link4 L T → Fin 3 → ℝ)
        (Hbasis : Fin d → Link4 L T → Fin 3 → ℝ) (X : Link4 L T → Fin 3 → ℝ),
      3 * ∑ k : Fin d, ∑ a : Fin r,
          (linkVecInner (Vbasis a) (fun e => vecCross3 (X e) (Hbasis k e))) ^ 2 =
        3 * ∑ a : Fin r, ∑ k : Fin d,
          (linkVecInner (Hbasis k) (fun e => vecCross3 (Vbasis a e) (X e))) ^ 2 ∧
      0 ≤ 3 * ∑ a : Fin r, ∑ k : Fin d,
          (linkVecInner (Hbasis k) (fun e => vecCross3 (Vbasis a e) (X e))) ^ 2) ∧
    (∃ (X E : Link4 L T → Fin 3 → ℝ) (ε : Site4 L T → Fin 3 → ℝ),
      covDiv4D (fun _ => (1 : SU2)) X = 0 ∧
      covDiv4D (fun _ => (1 : SU2)) E = 0 ∧
      0 < 3 * (linkVecInner E (fun e => vecCross3 (covDiff4D (fun _ => (1 : SU2)) ε e) (X e))) ^ 2) :=
  oneill_gtg_ad_invariance_and_su2_vs_u1_dichotomy hL hT

end Sharp4DSU2DecayAndOneillAudit

/-! ## 39. Concrete Literal 4D Weak-Coupling Block-Tree Gauge, Plaquette Remainders, S³ Jacobian & Combes–Thomas Decay -/

section Literal4DWeakRGBlockAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill
open YMMassGap.QuantumRigidity.Literal4DWeakRGBlock

example {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T)) (he : isBlockTreeLink4 e) :
    gaugeTransform4 (blockTreeGaugeField4 U) U e = 1 :=
  gaugeTransform4_blockTree_eq_one U e he

example (L T : ℕ) [NeZero L] [NeZero T]
    {F : Config4 (2 * L) (2 * T) → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      F (gaugeTransform4 g U) = F U) :
    (∫ U : Config4 (2 * L) (2 * T), F U ∂configHaar4 (2 * L) (2 * T)) =
      ∫ U : Config4 (2 * L) (2 * T), F (fixBlockTree4 U) ∂configHaar4 (2 * L) (2 * T) :=
  blockTreeGauge4D_fixes_tree_and_preserves_haar L T hF_cont hF_inv

example (L T : ℕ) [NeZero L] [NeZero T]
    {η : ℝ} (hη : 0 ≤ η) (U : Config4 (2 * L) (2 * T))
    (hU : U ∈ SmallField4 (2 * L) (2 * T) η) :
    let U' := gaugeTransform4 (blockTreeGaugeField4 U) U
    (∀ e, isBlockTreeLink4 e → U' e = 1) ∧
    (∀ e, isIntraBlockLink4 e →
      su2ChordDist (U' e) 1 ≤ 3 * Real.sqrt (2 * η) ∧
      su2ChordSq (U' e) 1 ≤ 18 * η ∧
      1 - (U' e).1 0 ≤ 9 * η ∧
      su2ImNormSq (U' e) ≤ 18 * η) :=
  blockTreeGauge4D_smallField_link_bounds L T hη U hU

example (u₁ u₂ u₃ u₄ : SU2) {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hc₁ : 0 ≤ u₁.1 0) (hc₂ : 0 ≤ u₂.1 0) (hc₃ : 0 ≤ u₃.1 0) (hc₄ : 0 ≤ u₄.1 0)
    (ha₁ : vecNorm3 (su2ImVec u₁) ≤ r) (ha₂ : vecNorm3 (su2ImVec u₂) ≤ r)
    (ha₃ : vecNorm3 (su2ImVec u₃) ≤ r) (ha₄ : vecNorm3 (su2ImVec u₄) ≤ r) :
    let P := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    let a₁ := su2ImVec u₁; let a₂ := su2ImVec u₂
    let a₃ := su2ImVec u₃; let a₄ := su2ImVec u₄
    let F_lin := a₁ + a₂ - a₃ - a₄
    let F_quad := F_lin + vecCross3 a₁ a₂ - vecCross3 (a₁ + a₂) (a₃ + a₄) + vecCross3 a₃ a₄
    |(1 - P.1 0) - (1 / 2 : ℝ) * su2ImNormSq P| = (1 - P.1 0) ^ 2 / 2 ∧
    (∀ η : ℝ, 0 ≤ η → η < 1 → 1 - P.1 0 ≤ η →
      |(1 - P.1 0) - (1 / 2 : ℝ) * su2ImNormSq P| ≤ (η / (2 * (2 - η))) * su2ImNormSq P) ∧
    vecNorm3 (su2ImVec P - F_lin) ≤ 18 * r ^ 2 ∧
    vecNorm3 (su2ImVec P - F_quad) ≤ 28 * r ^ 3 :=
  su2_plaquette_exact_cubic_quartic_remainders u₁ u₂ u₃ u₄ hr0 hrhalf hc₁ hc₂ hc₃ hc₄ ha₁ ha₂ ha₃ ha₄

example (u : SU2) {η : ℝ} (hη0 : 0 ≤ η) (hηhalf : η < 1 / 2) (hu : 1 - u.1 0 ≤ η) :
    0 < 1 - su2ImNormSq u ∧
    1 ≤ (Real.sqrt (1 - su2ImNormSq u))⁻¹ ∧
    (Real.sqrt (1 - su2ImNormSq u))⁻¹ ≤ (Real.sqrt (1 - 2 * η))⁻¹ :=
  su2_haar_projection_jacobian_sandwich u hη0 hηhalf hu

example (L T : ℕ) [NeZero L] [NeZero T] {β η : ℝ} (hβ : 0 < β) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let SF := SmallField4 (2 * L) (2 * T) η
    let μ := configHaar4 (2 * L) (2 * T)
    ((∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) +
      (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ)) ∧
    ((∫ U in SF, Real.exp (-(β / (2 - η)) * quadCurv4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ∧
     (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-(β / 2) * quadCurv4 U) ∂μ)) ∧
    ((∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η))) ∧
    (∀ Ω : Finset (Site4 L T),
      (∫ U in {U : Config4 (2 * L) (2 * T) | ∀ b ∈ Ω, IsLargeFieldBlock4 η U b},
        Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η) * (Ω.card : ℝ))) :=
  wilson4D_small_large_integral_split L T hβ hη0 hη1

example {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Link4 L L → ℂ) (hU : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1)
    {m2 : ℝ} (hm2 : 0 < m2) :
    let H : Matrix (Site4 L L) (Site4 L L) ℂ := covLap4D U + (m2 : ℂ) • 1
    H * H⁻¹ = 1 ∧
    ∀ x y : Site4 L L,
      ‖H⁻¹ x y‖ ≤ (2 / m2) * Real.exp (-(Real.log (1 + m2 / 16) * (siteDist4 x y : ℝ))) :=
  covLap4D_combes_thomas_propagator_decay hL U hU hUnorm hm2

example (L T : ℕ) [NeZero L] [NeZero T] {β η : ℝ} (hβ : 0 < β) (hη0 : 0 < η) (hη18 : 18 * η < 1) :
    let SF := SmallField4 (2 * L) (2 * T) η
    let μ := configHaar4 (2 * L) (2 * T)
    ((∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      ∫ U, Real.exp (-β * wilsonDefect4 (fixBlockTree4 U)) ∂μ) ∧
    ((∫ U, Real.exp (-β * wilsonDefect4 U) ∂μ) =
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) +
      (∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ)) ∧
    ((∫ U in SF, Real.exp (-(β / (2 - η)) * quadCurv4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ∧
     (∫ U in SF, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤
      (∫ U in SF, Real.exp (-(β / 2) * quadCurv4 U) ∂μ)) ∧
    ((∫ U in SFᶜ, Real.exp (-β * wilsonDefect4 U) ∂μ) ≤ Real.exp (-(β * η))) ∧
    (∀ U ∈ SF, ∀ e, isIntraBlockLink4 e →
      let u := gaugeTransform4 (blockTreeGaugeField4 U) U e
      su2ChordSq u 1 ≤ 18 * η ∧
      1 ≤ (Real.sqrt (1 - su2ImNormSq u))⁻¹ ∧
      (Real.sqrt (1 - su2ImNormSq u))⁻¹ ≤ (Real.sqrt (1 - 18 * η))⁻¹) :=
  wilson4D_single_step_blocked_fluctuation_bounds L T hβ hη0 hη18

end Literal4DWeakRGBlockAudit

/-! ## 40. Literal 4D Finite-Box Dobrushin–Shlosman, Temporal-Axial √3/7 Push, Literal 4D Makeenko–Migdal & 8-Color All-β Block Poincaré -/

section Literal4DDSBoxAxialMasterAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.Literal4DDSBoxAxialMaster

example (L T : ℕ) [NeZero L] [NeZero T]
    (β : ℝ) (B : Finset (Link4 L T))
    {F G : Config4 L T → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hG_indep : ∀ U W, (∀ e, e ∉ B → U e = W e) → G U = G W) :
    Continuous (boxCond4 L T β B F) ∧
    wilsonExpect4 L T β (fun U => boxCond4 L T β B F U * G U) =
      wilsonExpect4 L T β (fun U => F U * G U) ∧
    wilsonExpect4 L T β (boxCond4 L T β B F) = wilsonExpect4 L T β F ∧
    wilsonCov4 L T β (boxCond4 L T β B F) G = wilsonCov4 L T β F G :=
  wilsonExpect4_boxCond4_tower L T β B hF hG hG_indep

example (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} {R : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (box : Link4 L T → Finset (Link4 L T))
    (c : Link4 L T → Link4 L T → Link4 L T → ℝ)
    (he_mem : ∀ e, e ∈ box e)
    (hbox_rad : ∀ e, ∀ a ∈ box e, linkDist4 e a ≤ R)
    (hc_nn : ∀ e a f, 0 ≤ c e a f)
    (hc_range : ∀ e, ∀ a ∈ box e, ∀ f, f ∉ box e → c e a f ≠ 0 → linkDist4 a f ≤ R + 1)
    (hc_sum : ∀ e, ∀ a ∈ box e, ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f ≤ θ)
    (hds : ∀ e, ∀ {H : Config4 L T → ℝ} {w : Link4 L T → ℝ},
      Continuous H → IsChordalLinkLip H w →
      IsChordalLinkLip (boxCond4 L T β (box e) H)
        (fun f => if f ∈ box e then 0 else w f + ∑ a ∈ box e, c e a f * w a))
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    let lam : ℝ := -Real.log θ / ((R : ℝ) + 1)
    |wilsonCov4 L T β F G| ≤
      2 * Real.exp (lam * (R : ℝ)) * (∑ e ∈ A, v e) * oscG *
        Real.exp (-lam * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_finite_box_ds_exponential_decay L T hθ0 hθ1 box c he_mem hbox_rad hc_nn hc_range
    hc_sum hds A B hA hB hF_cont hF_lip hv_supp hG_cont hG_dep hoscG

example {β_crit : ℝ}
    (hcross_ord : Real.sqrt 3 / 9 ≤ β_crit)
    (α_ds : ℕ → ℝ → ℝ)
    (hα_nn : ∀ R β, β ∈ Icc (Real.sqrt 3 / 9) β_crit → 0 ≤ α_ds R β)
    (hα_cont : ∀ R, Continuous (α_ds R))
    (hα_pt : ∀ β ∈ Icc (Real.sqrt 3 / 9) β_crit, ∃ R : ℕ, α_ds R β < 1) :
    ∃ (R_max : ℕ) (θ_max μ_cross : ℝ),
      0 < θ_max ∧ θ_max < 1 ∧ 0 < μ_cross ∧
      ∀ β ∈ Icc (Real.sqrt 3 / 9) β_crit, ∃ R : ℕ, R ≤ R_max ∧
        α_ds R β ≤ θ_max ∧
        μ_cross ≤ -Real.log θ_max / ((R : ℝ) + 1) ∧
        ∀ (L T : ℕ) [NeZero L] [NeZero T],
          ∀ (box : Link4 L T → Finset (Link4 L T))
            (c : Link4 L T → Link4 L T → Link4 L T → ℝ),
            (∀ e, e ∈ box e) →
            (∀ e, ∀ a ∈ box e, linkDist4 e a ≤ R) →
            (∀ e a f, 0 ≤ c e a f) →
            (∀ e, ∀ a ∈ box e, ∀ f, f ∉ box e → c e a f ≠ 0 → linkDist4 a f ≤ R + 1) →
            (∀ e, ∀ a ∈ box e, ∑ f ∈ Finset.univ.filter (fun f => f ∉ box e), c e a f ≤ α_ds R β) →
            (∀ e, ∀ {H : Config4 L T → ℝ} {w : Link4 L T → ℝ},
              Continuous H → IsChordalLinkLip H w →
              IsChordalLinkLip (boxCond4 L T β (box e) H)
                (fun f => if f ∈ box e then 0 else w f + ∑ a ∈ box e, c e a f * w a)) →
            ∀ (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
              {F G : Config4 L T → ℝ}, Continuous F →
              ∀ {v : Link4 L T → ℝ}, IsChordalLinkLip F v → (∀ e, e ∉ A → v e = 0) →
              Continuous G →
              (∀ U V, (∀ e ∈ B, U e = V e) → G U = G V) →
              ∀ {oscG : ℝ}, (∀ U V, |G U - G V| ≤ oscG) →
              |wilsonCov4 L T β F G| ≤
                2 * Real.exp ((-Real.log θ_max / ((R : ℝ) + 1)) * (R : ℝ)) *
                  (∑ e ∈ A, v e) * oscG *
                  Real.exp (-μ_cross * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_heine_borel_literal_ds_crossover hcross_ord α_ds hα_nn hα_cont hα_pt

example (L T : ℕ) [NeZero L] (β : ℝ)
    {F G : OpenTimeConfig4 L T → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hF_gi : ∀ g U, F (openTimeGaugeTransform g U) = F U)
    (hG_gi : ∀ g U, G (openTimeGaugeTransform g U) = G U) :
    (∀ (g : Site3 L × Fin T → SU2) (U : OpenTimeConfig4 L T),
      openTimeWilsonAction4 β (openTimeGaugeTransform g U) = openTimeWilsonAction4 β U) ∧
    openTimeWilsonExpect4 L T β F =
      axialWilsonExpect4 L T β (fun Us => F (Us, fun _ => 1)) ∧
    openTimeWilsonCov4 L T β F G =
      axialWilsonCov4 L T β (fun Us => F (Us, fun _ => 1)) (fun Us => G (Us, fun _ => 1)) :=
  openTime_temporal_axial_gauge_exact_equivalence L T β hF hG hF_gi hG_gi

example (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (A B : Finset (SpatialLink4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : OpenTimeConfig4 L T → ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : ∀ g U, F (openTimeGaugeTransform g U) = F U)
    (hG_gi : ∀ g U, G (openTimeGaugeTransform g U) = G U)
    {v : SpatialLink4 L T → ℝ}
    (hF_lip : IsAxialChordalLip (fun Us => F (Us, fun _ => 1)) v)
    (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_dep : ∀ Us Vs, (∀ e ∈ B, Us e = Vs e) → G (Us, fun _ => 1) = G (Vs, fun _ => 1))
    {oscG : ℝ} (hoscG : ∀ Us Vs, |G (Us, fun _ => 1) - G (Vs, fun _ => 1)| ≤ oscG) :
    |openTimeWilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log ((7 / Real.sqrt 3) * β)) * (axialLinkFinsetDist A B hA hB : ℝ)) :=
  axial4D_barta_darboux_strong_coupling_decay L T hL hβ_pos hβ_lt A B hA hB
    hF_cont hG_cont hF_gi hG_gi hF_lip hv_supp hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T)
    {R : Config4 L T → SU2} (hR_cont : Continuous R)
    (hR_indep : ∀ U u, R (Function.update U e u) = R U) :
    3 * wilsonExpect4 L T β (fun U => (U e * R U).1 0) =
      (β / 2) * ∑ p : {ν : Fin 4 // ν ≠ e.2} × Bool,
        wilsonExpect4 L T β (fun U =>
          (R U * (staples6 U e p)⁻¹).1 0 - (U e * R U * U e * staples6 U e p).1 0) :=
  wilson4D_literal_master_loop_single_visit L T hL hT β e hR_cont hR_indep

example (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (x : Site4 L T) {μ ν : Fin 4} (hne : ν ≠ μ) :
    3 * wilsonExpect4 L T β (fun U => SU2.normTrace (plaquetteHol4 U x μ ν)) =
      (β / 2) * (1 - wilsonExpect4 L T β (fun U => SU2.normTrace (plaquetteHol4 U x μ ν * plaquetteHol4 U x μ ν)) +
        ∑ p ∈ Finset.univ.erase ((⟨ν, hne⟩ : {α : Fin 4 // α ≠ μ}), true),
          wilsonExpect4 L T β (fun U =>
            ((fwdStaple4 U x μ ν)⁻¹ * (staples6 U (x, μ) p)⁻¹).1 0 -
            (plaquetteHol4 U x μ ν * U (x, μ) * staples6 U (x, μ) p).1 0)) :=
  wilson4D_literal_plaquette_schwinger_dyson L T hL hT β x hne

example (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 1 ≤ L) (hT : 1 ≤ T) (β : ℝ) (c : Fin 4 × Bool)
    (U : Config4 (2 * L) (2 * T))
    {F : Config4 (2 * L) (2 * T) → ℝ} {v : Link4 (2 * L) (2 * T) → ℝ}
    (hF_cont : Continuous F) (hF_lip : IsChordalLinkLip F v) :
    Fintype.card (Fin 4 × Bool) = 8 ∧
    (∀ V : {e // e ∈ colorBlock8 L T c} → SU2,
      wilsonAction4 β (spliceBox (colorBlock8 L T c) U V) =
        wilsonAction4 β (spliceBox (colorBlock8 L T c) U (fun _ => 1)) +
        ∑ e : {e // e ∈ colorBlock8 L T c},
          (qdot (V e).1 (fun k => β * stapleSum4 U e.1 k) -
           qdot (1 : SU2).1 (fun k => β * stapleSum4 U e.1 k))) ∧
    boxVar4 (2 * L) (2 * T) β (colorBlock8 L T c) F U ≤
      (1 / 3 : ℝ) * ∑ e ∈ colorBlock8 L T c, v e ^ 2 :=
  wilson4D_eight_color_block_poincare_all_beta L T hL hT β c U hF_cont hF_lip

end Literal4DDSBoxAxialMasterAudit

/-! ## 41. Literal 4D Weak-Coupling Block-Spin RG (`Config4 (2*L) (2*T)`, `covLap4D`, `ExactBlocking`) -/

section Literal4DBlockRGAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.MultiscalePolymer
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DBlockRG

example {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 (2 * L) (2 * T)) (e : Link4 (2 * L) (2 * T))
    (htree : isBlockTreeLink4 e = true) :
    gaugeTransform4 (blockTreeGauge4D U) U e = 1 :=
  blockTreeGauge4D_fixes_tree U e htree

example {L T : ℕ} [NeZero L] [NeZero T]
    {F : Config4 (2 * L) (2 * T) → ℝ}
    (hF_int : Integrable F (configHaar4 (2 * L) (2 * T)))
    (hF_inv : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      F (gaugeTransform4 g U) = F U) :
    ∫ U : Config4 (2 * L) (2 * T), F U ∂configHaar4 (2 * L) (2 * T) =
      ∫ uN : NonTreeLink4 L T → SU2, F (treeFixedConfig4 uN) ∂piHaar (NonTreeLink4 L T) :=
  integral_configHaar4_eq_treeFixed hF_int hF_inv

example {L T : ℕ} [NeZero L] [NeZero T]
    {η : ℝ} (hη : 0 ≤ η) {U : Config4 (2 * L) (2 * T)}
    (hSF : U ∈ SmallField4 (2 * L) (2 * T) η)
    (e : Link4 (2 * L) (2 * T)) (hintra : isIntraBlockLink4 e = true) :
    let U' := gaugeTransform4 (blockTreeGauge4D U) U
    su2ChordDist (U' e) 1 ≤ 3 * Real.sqrt (2 * η) ∧
    su2ChordSq (U' e) 1 ≤ 18 * η ∧
    1 - (U' e).1 0 ≤ 9 * η :=
  blockTreeGauge4D_smallField_intraLink_bound hη hSF e hintra

example (u : SU2) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 2)
    (hu : 1 - u.1 0 ≤ η) :
    su2ImNormSq u ≤ 2 * η ∧
    (1 - su2ImNormSq u) ^ (-(1 / 2 : ℝ)) = (u.1 0)⁻¹ ∧
    1 ≤ (1 - su2ImNormSq u) ^ (-(1 / 2 : ℝ)) ∧
    (1 - su2ImNormSq u) ^ (-(1 / 2 : ℝ)) ≤ (1 - η)⁻¹ ∧
    (1 - η)⁻¹ ≤ (1 - 2 * η) ^ (-(1 / 2 : ℝ)) :=
  su2_hemisphere_jacobian_sandwich u hη0 hη hu

example (L T : ℕ) [NeZero L] [NeZero T]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {U : Config4 L T} (hSF : U ∈ SmallField4 L T η) :
    0 ≤ wilsonDefect4 U - (1 / 2 : ℝ) * quadCurv4 U ∧
    wilsonDefect4 U - (1 / 2 : ℝ) * quadCurv4 U ≤ (η / (2 * (2 - η))) * quadCurv4 U :=
  wilsonDefect4_sub_half_quadCurv4_le L T hη0 hη1 hSF

example (u₁ u₂ u₃ u₄ : SU2) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (h1 : 1 - u₁.1 0 ≤ δ) (h2 : 1 - u₂.1 0 ≤ δ) (h3 : 1 - u₃.1 0 ≤ δ) (h4 : 1 - u₄.1 0 ≤ δ) :
    let P := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    r3Norm (qIm P.1 - plaqFlin u₁ u₂ u₃ u₄) ≤ 19 * δ ∧
    r3Norm (qIm P.1 - plaqFquad u₁ u₂ u₃ u₄) ≤ 11 * (2 * δ) * Real.sqrt (2 * δ) ∧
    |su2ImNormSq P - r3NormSq (plaqFlin u₁ u₂ u₃ u₄)| ≤
      19 * δ * (8 * Real.sqrt (2 * δ) + 19 * δ) :=
  su2_plaquette_nonGaussian_remainders u₁ u₂ u₃ u₄ hδ0 hδ4 h1 h2 h3 h4

example {L T : ℕ} [NeZero L] [NeZero T]
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 36) {U : Config4 (2 * L) (2 * T)}
    (hSF : U ∈ SmallField4 (2 * L) (2 * T) η) :
    let U' := gaugeTransform4 (blockTreeGauge4D U) U
    |intraWilsonDefect4 U' - (1 / 2 : ℝ) * intraLinQuad4 U'| ≤
      ((Fintype.card (Site4 (2 * L) (2 * T)) * plaqPairs4.card : ℕ) : ℝ) *
        (η ^ 2 / (2 - η) + (171 / 2 : ℝ) * η * (24 * Real.sqrt (2 * η) + 171 * η)) :=
  intraBlock_treeGauge_quartic_remainder hη0 hη hSF

example {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Link4 L L → ℂ) (hU : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1)
    {m2 : ℝ} (hm2 : 0 < m2) :
    let H : Matrix (Site4 L L) (Site4 L L) ℂ :=
      covLap4D U + (m2 : ℂ) • (1 : Matrix (Site4 L L) (Site4 L L) ℂ)
    IsUnit H.det ∧ H * H⁻¹ = 1 ∧
    ∀ x y : Site4 L L,
      ‖H⁻¹ x y‖ ≤ (2 / m2) * Real.exp (-(Real.log (1 + m2 / 16) * (siteDist4 x y : ℝ))) :=
  covLap4D_combes_thomas_propagator_decay hL U hU hUnorm hm2

example (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    {K : SU2 → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g)
    (hK_inv : ∀ g, K g⁻¹ = K g) (hK_conj : ∀ a g, K (a * g * a⁻¹) = K g) :
    ((wilsonPartition4 (2 * L) (2 * T) β : ℝ) : ℂ) =
      ∫ V : Config4 L T,
        fluctWeight su2Haar K coarseTransport4D (fun U => ((wilsonWeight4 β U : ℝ) : ℂ)) V
        ∂configHaar4 L T ∧
    ∀ (g_c : Site4 L T → SU2) (V : Config4 L T),
      fluctWeight su2Haar K coarseTransport4D (fun U => ((wilsonWeight4 β U : ℝ) : ℂ))
        (gaugeTransform4 g_c V) =
      fluctWeight su2Haar K coarseTransport4D (fun U => ((wilsonWeight4 β U : ℝ) : ℂ)) V :=
  wilsonPartition4_exact_blocking_4d L T β hK_cont hK_pos hK_inv hK_conj

example (L T : ℕ) [NeZero L] [NeZero T]
    {β η : ℝ} (hβ : 0 < β) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let Z_def := ∫ U : Config4 (2 * L) (2 * T), Real.exp (-β * wilsonDefect4 U) ∂configHaar4 (2 * L) (2 * T)
    let SF_N : Set (NonTreeLink4 L T → SU2) := {uN | treeFixedConfig4 uN ∈ SmallField4 (2 * L) (2 * T) η}
    Z_def = ∫ uN : NonTreeLink4 L T → SU2,
        Real.exp (-β * wilsonDefect4 (treeFixedConfig4 uN)) ∂piHaar (NonTreeLink4 L T) ∧
    Z_def ≤ (∫ uN in SF_N, Real.exp (-(β / 2) * quadCurv4 (treeFixedConfig4 uN)) ∂piHaar (NonTreeLink4 L T)) +
        ((piHaar (NonTreeLink4 L T)) SF_Nᶜ).toReal * Real.exp (-β * η) :=
  wilson4D_one_step_treeGauge_small_large_split L T hβ hη0 hη1

end Literal4DBlockRGAudit

/-! ## 42. Zero-Fourier `SU(2)` vMF Poincaré (`λ₁ ≥ 3`) & Literal 4D Decay to `β < √3 / 9 ≈ 0.19245` -/

section SU2VMFPoincareAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare

example (V : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    su2Var V f ≤ 1 / 3 :=
  su2_vmf_poincare_three_lip V hf

example (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (V' - V)) :=
  su2_boltzmann_chordal_w1_inv_two_sqrt_three V V' hf

example (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (3 * Real.sqrt 3 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) :=
  wilson4D_strong_coupling_decay_sqrt3_over_9 L T hL hT hβ_pos hβ_lt A B hA hB
    hF_cont hF_lip hv_supp hG_cont hG_dep hoscG

example (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 9)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (T : ℝ) * Real.exp (-(-Real.log (3 * Real.sqrt 3 * β)) * (spatialDist3 x y : ℝ)) :=
  wilson4D_polyakov_confinement_sqrt3_over_9 L T hL hT hβ_pos hβ_lt x y

end SU2VMFPoincareAudit

/-! ## 43. Exact 4D Perfect-Plaquette-Hitting Decimation Past `β = 2 / 9` to `β = 139 / 500 = 0.278` -/

section Exact4DDecimationPushAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare
open YMMassGap.QuantumRigidity.Exact4DDecimationPush

example {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4)
    (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (if isDecimatedLink4 s (x, μ) then (1 : ℕ) else 0) +
    (if isDecimatedLink4 s (stepSite4 x μ, ν) then 1 else 0) +
    (if isDecimatedLink4 s (stepSite4 x ν, μ) then 1 else 0) +
    (if isDecimatedLink4 s (x, ν) then 1 else 0) = 1 :=
  isDecimatedLink4_plaq_unique hL hT s x hμν

example {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ) :
    wilsonPartition4 (2 * L) (2 * T) β = gibbsPartition (decimatedAction4 (L := L) (T := T) s β) :=
  wilsonPartition4_exact_decimation hL hT s β

example {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    [NeZero (2 * L)] [NeZero (2 * T)] (s : Shift4) (β : ℝ)
    {F G : (RemLink4 s L T → SU2) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCov4 (2 * L) (2 * T) β
        (fun U => F (fun e : RemLink4 s L T => U e.1))
        (fun U => G (fun e : RemLink4 s L T => U e.1)) =
      gibbsCov (decimatedAction4 (L := L) (T := T) s β) F G :=
  wilsonCov4_exact_decimation hL hT s β hF hG

example {s : ℝ} (hs : 0 < s) :
    ∃ d2 : ℝ, HasDerivAt psiSU2' d2 s ∧ -(1 / 64 : ℝ) ≤ d2 ∧ d2 ≤ 0 :=
  psiSU2_second_deriv_bounds hs

example {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 ≤ s) :
    -(1 / 128 : ℝ) * (s - s₀) ^ 2 ≤ psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ∧
    psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ≤ 0 :=
  psiSU2_tangent_sandwich hs₀ hs

example {β : ℝ} (hβ : 0 < β)
    (R R' : Fin 6 → Fin 4 → ℝ)
    (hR : ∀ k : Fin 6, qnormSq (R k) ≤ 25)
    (hR' : ∀ k : Fin 6, qnormSq (R' k) ≤ 25)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f -
     su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f| ≤
      (β ^ 2 / 12) * Real.exp ((75 / 16) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) :=
  decimated_singleLink_chordal_w1_bound hβ R R' hR hR' hf

example {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 139 / 500) : alphaDec β < 1 :=
  alphaDec_lt_one_of_le_139_div_500 hβ_pos hβ_le

example (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (s : Shift4)
    {β : ℝ} (hβ_pos : 0 < β) (hα_lt : alphaDec β < 1)
    (A B : Finset (RemLink4 s L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : (RemLink4 s L T → SU2) → ℝ}
    (hF_cont : Continuous F)
    {v : RemLink4 s L T → ℝ} (hF_lip : IsChordalRemLip s F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 (2 * L) (2 * T) β
        (fun U => F (fun e : RemLink4 s L T => U e.1))
        (fun U => G (fun e : RemLink4 s L T => U e.1))| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-((-Real.log (alphaDec β)) / 2) *
          (linkFinsetDist4 (A.image Subtype.val) (B.image Subtype.val)
            (hA.image Subtype.val) (hB.image Subtype.val) : ℝ)) :=
  wilson4D_decimated_strong_coupling_decay L T hL hT s hβ_pos hα_lt A B hA hB
    hF_cont hF_lip hv_supp hG_cont hG_dep hoscG

example (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 139 / 500)
    (x y : Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) :
    |wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDec β)) / 2) * (spatialDist3 x y : ℝ)) :=
  wilson4D_decimated_polyakov_confinement_139_div_500 L T hL hT hβ_pos hβ_le x y

end Exact4DDecimationPushAudit

/-! ## 44. Exact 4D `SU(2)` Antipodal Wilson Hessian (`-24 β`) & Curved-Manifold Polchinski Spectral-Gap Bound -/

section CurvedPolchinskiAnd4DHessianAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill
open YMMassGap.QuantumRigidity.CurvedPolchinskiAnd4DHessian

example (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1)
    (U₁ U₂ U₃ U₄ : SU2) (c₁ c₂ c₃ c₄ : ℝ) :
    let P : ℝ → SU2 := fun t =>
      (su2AxisRot n hn (t * c₁) * U₁) *
      (su2AxisRot n hn (t * c₂) * U₂) *
      (su2AxisRot n hn (t * c₃) * U₃)⁻¹ *
      (su2AxisRot n hn (t * c₄) * U₄)⁻¹
    let f : ℝ → ℝ := fun t => 1 - (P t).1 0
    (∃ (f' : ℝ → ℝ) (d2 : ℝ),
      (∀ t, HasDerivAt f (f' t) t) ∧
      HasDerivAt f' d2 0 ∧
      -(4 : ℝ) * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2) ≤ d2) ∧
    (let P_anti : ℝ → SU2 := fun t =>
      (su2AxisRot n hn (t * 1) * su2NegOne) *
      (su2AxisRot n hn (t * 1) * 1) *
      (su2AxisRot n hn (t * (-1)) * 1)⁻¹ *
      (su2AxisRot n hn (t * (-1)) * 1)⁻¹
     HasDerivAt (fun t => -4 * Real.sin (4 * t)) (-16) 0 ∧
     ∀ t, 1 - (P_anti t).1 0 = 1 + Real.cos (4 * t) ∧
       HasDerivAt (fun s => 1 - (P_anti s).1 0) (-4 * Real.sin (4 * t)) t) :=
  su2_plaquette_antipodal_second_deriv_exact n hn U₁ U₂ U₃ U₄ c₁ c₂ c₃ c₄

example (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ : 0 ≤ β) (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1)
    (U : Config4 L T) (c : Link4 L T → ℝ) :
    let U_t : ℝ → Config4 L T := fun t e => su2AxisRot n hn (t * c e) * U e
    let S : ℝ → ℝ := fun t => β * wilsonDefect4 (U_t t)
    ∃ (S' : ℝ → ℝ) (d2 : ℝ),
      (∀ t, HasDerivAt S (S' t) t) ∧
      HasDerivAt S' d2 0 ∧
      -(24 : ℝ) * β * ∑ e : Link4 L T, c e ^ 2 ≤ d2 :=
  wilsonDefect4_second_deriv_lower_bound_24 L T hβ n hn U c

example {V E : ℝ → ℝ} {tStar M κInf : ℝ}
    (htStar : 0 ≤ tStar) (hM : 0 < M) (hκ : 0 < κInf)
    (hV_deriv : ∀ t ≥ 0, HasDerivAt V (-2 * E t) t)
    (hV_lim : Tendsto V atTop (nhds 0))
    (hE_deriv : ∀ t ≥ 0, ∃ E' : ℝ, HasDerivAt E E' t ∧
      (t ≤ tStar → E' ≤ 2 * M * E t) ∧ (tStar ≤ t → E' ≤ -2 * κInf * E t)) :
    V 0 ≤ ((Real.exp (2 * M * tStar) - 1) / M + Real.exp (2 * M * tStar) / κInf) * E 0 :=
  curved_polchinski_poincare_of_nonconvex_kappa htStar hM hκ hV_deriv hV_lim hE_deriv

example {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    0 < (2 : ℝ) - 2 * h ∧ (0 : ℝ) - 2 * h ≤ 0 :=
  su2_vs_u1_polchinski_curvature_floor hh0 hh1

end CurvedPolchinskiAnd4DHessianAudit

/-! ## 45. Literal 4D `SU(2)` Background-Field Second Variation, Constant-Flux Paramagnetic Instability & Exact 1-Loop `covLap4D` Anti-Screening -/

section AsymptoticFreedom4DAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DBlockRG
open YMMassGap.QuantumRigidity.AsymptoticFreedom4D
open scoped ComplexOrder

example (u₁ u₂ u₃ u₄ : SU2) (a₁ a₂ a₃ a₄ : Fin 3 → ℝ) :
    let P₀ := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    let X₁ := a₁
    let X₂ := su2Ad u₁ a₂
    let X₃ : Fin 3 → ℝ := fun i => -su2Ad (u₁ * u₂ * u₃⁻¹) a₃ i
    let X₄ : Fin 3 → ℝ := fun i => -su2Ad P₀ a₄ i
    let S : Fin 3 → ℝ := fun i => X₁ i + X₂ i + X₃ i + X₄ i
    let C : Fin 3 → ℝ := fun i =>
      r3Cross X₁ X₂ i + r3Cross X₁ X₃ i + r3Cross X₁ X₄ i +
      r3Cross X₂ X₃ i + r3Cross X₂ X₄ i + r3Cross X₃ X₄ i
    let f : ℝ → ℝ := fun s =>
      1 - ((su2Cayley a₁ s * u₁) * (su2Cayley a₂ s * u₂) *
           (su2Cayley a₃ s * u₃)⁻¹ * (su2Cayley a₄ s * u₄)⁻¹).1 0
    ∃ f' : ℝ → ℝ, (∀ s, HasDerivAt f (f' s) s) ∧
      f' 0 = r3Dot (qIm P₀.1) S ∧
      HasDerivAt f' (P₀.1 0 * r3NormSq S + 2 * r3Dot (qIm P₀.1) C) 0 :=
  plaquette_first_second_variation_exact u₁ u₂ u₃ u₄ a₁ a₂ a₃ a₄

example {L T : ℕ} [NeZero L] [NeZero T]
    (U_bg : Config4 L T) (A : Link4 L T → (Fin 3 → ℝ)) :
    ∃ f' : ℝ → ℝ,
      (∀ s, HasDerivAt (fun t => wilsonDefect4 (fluctConfig4 U_bg A t)) (f' s) s) ∧
      f' 0 = wilsonFirstVar4 U_bg A ∧
      HasDerivAt f' (wilsonHess4 U_bg A) 0 :=
  wilsonDefect4_second_variation_exact U_bg A

example {L T : ℕ} [NeZero L] [NeZero T]
    {U_bg : Config4 L T} (hU : ∀ e, IsAbelianE3 (U_bg e))
    {A : Link4 L T → (Fin 3 → ℝ)} (hA : IsAbelianFluct4 A) :
    wilsonParamag4 U_bg A = 0 ∧
    (∀ {η : ℝ}, η ≤ 1 → U_bg ∈ SmallField4 L T η → 0 ≤ wilsonHess4 U_bg A) :=
  wilsonHess4_nonneg_of_abelian_smallField hU hA

example {L T : ℕ} [NeZero L] [NeZero T] (n : ℕ)
    (x : Site4 L T) {μ ν : Fin 4} (hμν : μ < ν) :
    plaquetteHol4 (constFluxBg4 L T n) x μ ν =
      if μ = 0 ∧ ν = 1 then su2RotE3 (2 * Real.pi * (n : ℝ) / (L : ℝ)) else 1 :=
  constFluxBg4_plaquettes n x hμν

example {L T : ℕ} [NeZero L] [NeZero T] (n : ℕ)
    (A : Link4 L T → (Fin 3 → ℝ)) :
    wilsonFirstVar4 (constFluxBg4 L T n) A = 0 :=
  constFluxBg4_is_critical_point n A

example {L T : ℕ} [NeZero L] [NeZero T]
    {n : ℕ} (hn0 : 0 < n) (hnL : 2 * n < L) :
    let α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
    wilsonHess4 (constFluxBg4 L T n) paramagConstFluct4 =
      ((L ^ 3 * T : ℕ) : ℝ) * (2 * Real.cos α - 4 * Real.sin α) :=
  wilsonHess4_constFlux_paramag_exact hn0 hnL

example {L T : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero T] :
    let n : ℕ := L / 5
    let α : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
    let U_bg : Config4 L T := constFluxBg4 L T n
    0 < Real.cos α ∧
    (∀ A, wilsonFirstVar4 U_bg A = 0) ∧
    (∀ A, IsAbelianFluct4 A → 0 ≤ wilsonHess4 U_bg A) ∧
    wilsonHess4 U_bg paramagConstFluct4 = ((L ^ 3 * T : ℕ) : ℝ) * (2 * Real.cos α - 4 * Real.sin α) ∧
    wilsonHess4 U_bg paramagConstFluct4 < 0 :=
  constFluxBg4_su2_vs_u1_instability hL

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K P J : Matrix ι ι ℂ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hK : K.PosDef) (hP : P.IsHermitian)
    (hK_ub : ∀ i : ι, hK.isHermitian.eigenvalues i ≤ Λ)
    (hJ_herm : J.IsHermitian) (hJ2 : J * J = 1) (hJKJ : J * K * J = K) (hJPJ : J * P * J = -P)
    (hKP : (K + P).PosDef) :
    (1 / 2 : ℝ) * Real.log (K + P).det.re - (1 / 2 : ℝ) * Real.log K.det.re ≤
      -(1 / (4 * Λ ^ 2)) * (Matrix.trace (P ^ 2)).re :=
  chiral_paramagnetic_logdet_antiscreening hΛ hK hP hK_ub hJ_herm hJ2 hJKJ hJPJ hKP

example {L : ℕ} (hL : 2 ≤ L) [NeZero L]
    {U : Link4 (2 * L) (2 * L) → ℂ} (hUunit : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1)
    {m2 : ℝ} (hm2 : 0 < m2)
    (F_B : Site4 (2 * L) (2 * L) → ℝ) (hFB : ∀ x, |F_B x| < m2 / 2) :
    let K_B := covLap4DVec U m2
    let P_B := paramagZeeman4D F_B
    K_B.PosDef ∧ (K_B + P_B).PosDef ∧
    ((∀ x, F_B x = 0) →
      (1 / 2 : ℝ) * Real.log (K_B + P_B).det.re - (1 / 2 : ℝ) * Real.log K_B.det.re = 0) ∧
    (1 / 2 : ℝ) * Real.log (K_B + P_B).det.re - (1 / 2 : ℝ) * Real.log K_B.det.re ≤
      -(2 / (16 + m2) ^ 2) * ∑ x : Site4 (2 * L) (2 * L), (F_B x) ^ 2 ∧
    ((∃ x, F_B x ≠ 0) →
      (1 / 2 : ℝ) * Real.log (K_B + P_B).det.re - (1 / 2 : ℝ) * Real.log K_B.det.re < 0) :=
  su2_4d_covLap_paramagnetic_antiscreening hL hUunit hUnorm hm2 F_B hFB

end AsymptoticFreedom4DAudit

/-! ## 46. Exact `-1/192` Riccati Curvature, Periodic 4D Torus Polyakov Confinement (`0.281`) & Double-Perfect Klein-Four 4D Push (`0.36`) -/

section DoublePerfect4DDecimationPushAudit
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.QuantumRigidity.DoublePerfect4DDecimationPush

example {r : ℝ} (hr : 0 ≤ r) :
    su2Mean r ≤ r / (1 + Real.sqrt (9 + r ^ 2)) :=
  su2Mean_le_sharp_riccati hr

example {s : ℝ} (hs : 0 < s) :
    ∃ d2 : ℝ, HasDerivAt psiSU2' d2 s ∧
      -(1 / 192 : ℝ) ≤ d2 ∧
      -(1 / (2 * (Real.sqrt (9 + s) + 3) * (1 + Real.sqrt (9 + s)) ^ 2)) ≤ d2 ∧
      d2 ≤ 0 :=
  psiSU2_second_deriv_sharp hs

example {β : ℝ} (hβ : 0 < β)
    (R R' : Fin 6 → Fin 4 → ℝ)
    (hR : ∀ k : Fin 6, qnormSq (R k) ≤ 25)
    (hR' : ∀ k : Fin 6, qnormSq (R' k) ≤ 25)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f -
     su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f| ≤
      (β ^ 2 / 12) * Real.exp ((25 / 16 : ℝ) * β ^ 4) * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) :=
  decimated_singleLink_chordal_w1_sharp hβ R R' hR hR' hf

example :
    ∀ (b : Shift4) (μ : Fin 4),
      (if isDecBits4 (xorShift4 b (k4Shift 0)) μ then (1 : ℕ) else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift 1)) μ then 1 else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift 2)) μ then 1 else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift 3)) μ then 1 else 0) = 1 :=
  klein4_partition_4d_links

example :
    ∀ (i : Fin 4) (b : Shift4) (μ ν : Fin 4), μ ≠ ν →
      (if isDecBits4 (xorShift4 b (k4Shift i)) μ then (1 : ℕ) else 0) +
      (if isDecBits4 (xorShift4 (flipBit4 b μ) (k4Shift i)) ν then 1 else 0) +
      (if isDecBits4 (xorShift4 (flipBit4 b ν) (k4Shift i)) μ then 1 else 0) +
      (if isDecBits4 (xorShift4 b (k4Shift i)) ν then 1 else 0) = 1 :=
  klein4_plaq_exact_one_each

example :
    ∀ (b : Shift4) (μ : Fin 4),
      (isDecBits4 b μ = true ↔ μ = lineDir0 b) ∧
      lineDir0 (flipBit4 b (lineDir0 b)) = lineDir0 b :=
  site_unique_D0_dir

example {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    {F : Config4 (2 * L) (2 * T) → ℝ} (hF_cont : Continuous F)
    (hF_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)),
      F (gaugeTransform4 g U) = F U) :
    ∫ U : Config4 (2 * L) (2 * T), F U ∂(piHaar (Link4 (2 * L) (2 * T))) =
      ∫ uNF : NonForestLink4 L T → SU2, F (mergeForest4 (fun _ => 1) uNF) ∂(piHaar (NonForestLink4 L T)) :=
  openBox4_forest_gauge_exact_equivalence hF_cont hF_gi

example {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 281 / 1000) : alphaDecSharp β < 1 :=
  alphaDecSharp_lt_one_of_le_281_div_1000 hβ_pos hβ_le

example (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 281 / 1000)
    (x y : Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) :
    |wilsonExpect4 (2 * L) (2 * T) β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      8 * (T : ℝ) * Real.exp (-((-Real.log (alphaDecSharp β)) / 2) * (spatialDist3 x y : ℝ)) :=
  wilson4D_decimated_polyakov_confinement_281_div_1000 L T hL hT hβ_pos hβ_le x y

example {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (f : BoxRemLink4 L T) :
    ∑ g : BoxRemLink4 L T, (boxDecWeight4 hL hT f g : ℝ) ≤ 90 :=
  sum_boxDecWeight4_le_90 hL hT f

example {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 9 / 25) : alphaDouble4D β < 1 :=
  alphaDouble4D_lt_one_of_le_nine_div_25 hβ_pos hβ_le

example (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 9 / 25)
    (A B : Finset (BoxRemLink4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 (2 * L) (2 * T) → ℝ} {FR GR : (BoxRemLink4 L T → SU2) → ℝ}
    {v : BoxRemLink4 L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), F (gaugeTransform4 g U) = F U)
    (hG_gi : ∀ (g : Site4 (2 * L) (2 * T) → SU2) (U : Config4 (2 * L) (2 * T)), G (gaugeTransform4 g U) = G U)
    (hF_eq : ∀ uD uR, F (mergeBox4 uD uR) = FR uR)
    (hG_eq : ∀ uD uR, G (mergeBox4 uD uR) = GR uR)
    (hFR_cont : Continuous FR) (hFR_lip : IsChordalBoxRemLip FR v)
    (hv_supp : ∀ e : BoxRemLink4 L T, e ∉ A → v e = 0)
    (hGR_cont : Continuous GR)
    (hGR_dep : ∀ U V : BoxRemLink4 L T → SU2, (∀ e ∈ B, U e = V e) → GR U = GR V)
    (hoscG : ∀ U V : BoxRemLink4 L T → SU2, |GR U - GR V| ≤ oscG) :
    |openBoxCov4 (2 * L) (2 * T) β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-((-Real.log (alphaDouble4D β)) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ)) :=
  openBox4_double_perfect_strong_coupling_decay L T hL hT hβ_pos hβ_le A B hA hB
    hF_cont hG_cont hF_gi hG_gi hF_eq hG_eq hFR_cont hFR_lip hv_supp hGR_cont hGR_dep hoscG

example (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 9 / 25)
    (e₁ e₂ : BoxDecLink4 L T) (ν₁ ν₂ : Fin 4)
    (hν₁ : ν₁ ≠ e₁.1.1.2) (hν₂ : ν₂ ≠ e₂.1.1.2)
    (he₁_open : isOpenLink4 e₁.1.1 = true) (he₂_open : isOpenLink4 e₂.1.1 = true)
    (hν₁_fwd : boxCoord4 e₁.1.1.1 ν₁ + 1 < boxDim4 (2 * L) (2 * T) ν₁)
    (hν₁_bwd : 0 < boxCoord4 e₁.1.1.1 ν₁)
    (hν₂_fwd : boxCoord4 e₂.1.1.1 ν₂ + 1 < boxDim4 (2 * L) (2 * T) ν₂)
    (hν₂_bwd : 0 < boxCoord4 e₂.1.1.1 ν₂) :
    |openBoxCov4 (2 * L) (2 * T) β
        (fun U => rectLoop4 U e₁.1.1.1 e₁.1.1.2 ν₁)
        (fun U => rectLoop4 U e₂.1.1.1 e₂.1.1.2 ν₂)| ≤
      24 * Real.exp (-((-Real.log (alphaDouble4D β)) / 2) *
        ((boxSiteDist4 e₁.1.1.1 e₂.1.1.1 : ℝ) - 4)) :=
  openBox4_double_perfect_rect_wilson_clustering L T hL hT hβ_pos hβ_le e₁ e₂ ν₁ ν₂
    hν₁ hν₂ he₁_open he₂_open hν₁_fwd hν₁_bwd hν₂_fwd hν₂_bwd

end DoublePerfect4DDecimationPushAudit

/-! ## 47. Quaternionic Benignity, 4D Site-Star Zero Abelian Metastability, 5-vs-4 Non-Abelian Global Optimality & Gross Pinned Bridge -/

section QuaternionicBenignity4DAudit
open YMMassGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DBlockRG
open YMMassGap.QuantumRigidity.AsymptoticFreedom4D
open YMMassGap.QuantumRigidity.QuaternionicBenignity4D

example (B u_a u_b : SU2) (ξ_a ξ_b : Fin 3 → ℝ) :
    let P₀ := u_a * B * u_b⁻¹
    let f : ℝ → ℝ := fun s => edgeDefect B (su2Cayley ξ_a s * u_a) (su2Cayley ξ_b s * u_b)
    ∃ f' : ℝ → ℝ, (∀ s, HasDerivAt f (f' s) s) ∧
      f' 0 = edgeFirstVar P₀ ξ_a ξ_b ∧
      HasDerivAt f' (edgeHess P₀ ξ_a ξ_b) 0 :=
  edgeDefect_second_variation_exact B u_a u_b ξ_a ξ_b

example (B u_a u_b v_a v_b : SU2) (hAb : IsAbelianE3 (u_a * B * u_b⁻¹)) :
    let P₀ := u_a * B * u_b⁻¹
    let q_a := v_a * u_a⁻¹
    let q_b := v_b * u_b⁻¹
    edgeDefect B v_a v_b - edgeDefect B u_a u_b =
      (1 / 2 : ℝ) * edgeHess P₀ ![q_a.1 3, q_a.1 0, 0] ![q_b.1 3, q_b.1 0, 0] +
      (1 / 2 : ℝ) * edgeHess P₀ ![q_a.1 1, q_a.1 2, 0] ![q_b.1 1, q_b.1 2, 0] :=
  edgeDefect_diff_eq_half_transverse_hess B u_a u_b v_a v_b hAb

example {V : Type*} [Fintype V]
    (w : V → V → ℝ) (B : V → V → SU2) (u : V → SU2)
    (hAb : ∀ a b, w a b ≠ 0 → IsAbelianE3 (u a * B a b * (u b)⁻¹))
    (hHess : ∀ ξ : V → (Fin 3 → ℝ), 0 ≤ graphHess w B u ξ)
    (v : V → SU2) :
    graphAction w B u ≤ graphAction w B v :=
  graph_abelian_local_min_is_global_min_su2 w B u hAb hHess v

example {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (v : StarDir4 → SU2) :
    wilsonDefect4 (siteStarUpdate4 U x v) - wilsonDefect4 U =
      ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
        (edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2) (v (p.1, b.1)) (v (p.2, b.2)) -
         edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2) (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2))) :=
  wilsonDefect4_siteStar_diff_exact hL hT U x v

example {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T)
    [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (hAb : ∀ p ∈ plaqPairs4, ∀ b₁ b₂ : Bool,
      IsAbelianE3 (starVal4 U x (p.1, b₁) * starCornerHol4 U x p.1 p.2 b₁ b₂ *
        (starVal4 U x (p.2, b₂))⁻¹))
    (hHess : ∀ A, IsStarFluct4 x A → 0 ≤ wilsonHess4 U A)
    (v : StarDir4 → SU2) :
    wilsonDefect4 U ≤ wilsonDefect4 (siteStarUpdate4 U x v) :=
  wilsonDefect4_siteStar_no_abelian_metastability hL hT U x hAb hHess v

example {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T)
    [NeZero L] [NeZero T] (x : Site4 L T) :
    let U_meta := u1MetaConfig4 L T x
    (∀ A, IsStarFluct4 x A → IsAbelianFluct4 A → 0 ≤ wilsonHess4 U_meta A) ∧
    (∃ v_low : StarDir4 → SU2, wilsonDefect4 (siteStarUpdate4 U_meta x v_low) < wilsonDefect4 U_meta) ∧
    (∃ A_neg, IsStarFluct4 x A_neg ∧ wilsonHess4 U_meta A_neg < 0) :=
  wilsonDefect4_siteStar_su2_destroys_u1_metastable hL hT x

example (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2)
    (hw : ∀ a b, w a b = w b a) (hB : ∀ a b, B b a = (B a b)⁻¹)
    (u : Fin 4 → SU2)
    (hcrit : ∀ ξ : Fin 4 → (Fin 3 → ℝ), graphFirstVar w B u ξ = 0)
    (hHess : ∀ ξ : Fin 4 → (Fin 3 → ℝ), 0 ≤ graphHess w B u ξ)
    (v : Fin 4 → SU2) :
    graphAction w B u ≤ graphAction w B v :=
  nonabelian_4vertex_local_min_is_global_min_su2 w B hw hB u hcrit hHess v

example {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 1) → SU2)
    (hcrit : ∀ ξ, IsPinnedFluct N ξ → bridgeFirstVar N u ξ = 0) :
    ∀ k : Fin N, qIm (u k.castSucc * (u k.succ)⁻¹).1 = qIm (u 0 * (u ⟨1, by omega⟩)⁻¹).1 :=
  pinnedBridgeSU2_critical_const_im hN u hcrit

example {N : ℕ} (hN : 1 ≤ N) (g : SU2)
    (u : Fin (N + 1) → SU2) (hu_pin : IsPinnedBridge N g u)
    (hcrit : ∀ ξ, IsPinnedFluct N ξ → bridgeFirstVar N u ξ = 0)
    (hHess : ∀ ξ, IsPinnedFluct N ξ → 0 ≤ bridgeHess N u ξ)
    (v : Fin (N + 1) → SU2) (hv_pin : IsPinnedBridge N g v) :
    bridgeDefect N u ≤ bridgeDefect N v :=
  pinnedBridgeSU2_local_min_is_global_min hN g u hu_pin hcrit hHess v hv_pin

example {N : ℕ} (hN : 2 ≤ N) {θ : ℝ}
    (hθ_lo : Real.pi < θ) (hθ_hi : θ < (N : ℝ) * Real.pi / 2) :
    let u := geodesicBridge N θ
    let S_sin := ∑ k : Fin N, (Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))) ^ 2
    (∀ ξ, IsPinnedFluct N ξ → bridgeFirstVar N u ξ = 0) ∧
    (∀ ξ, IsPinnedFluct N ξ → (∀ k, ξ k 0 = 0 ∧ ξ k 1 = 0) → 0 ≤ bridgeHess N u ξ) ∧
    (IsPinnedFluct N (bridgeSineMode1 N θ) ∧ IsPinnedFluct N (bridgeSineMode2 N θ) ∧
     (∀ k, r3Dot (bridgeSineMode1 N θ k) (bridgeSineMode2 N θ k) = 0) ∧
     bridgeHess N u (bridgeSineMode1 N θ) =
       2 * (Real.cos (θ / (N : ℝ)) - Real.cos (Real.pi / (N : ℝ))) * S_sin ∧
     bridgeHess N u (bridgeSineMode2 N θ) =
       2 * (Real.cos (θ / (N : ℝ)) - Real.cos (Real.pi / (N : ℝ))) * S_sin ∧
     bridgeHess N u (bridgeSineMode1 N θ) < 0 ∧
     bridgeHess N u (bridgeSineMode2 N θ) < 0) ∧
    (∀ (n : Fin 3 → ℝ) (hn : r3NormSq n = 1),
      let u_n : Fin (N + 1) → SU2 := fun k =>
        ⟨![Real.cos ((k.val : ℝ) * Real.pi / (N : ℝ)),
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 0,
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 1,
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 2], by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [r3NormSq, sq] using hn
          have h2 := Real.cos_sq_add_sin_sq ((k.val : ℝ) * Real.pi / (N : ℝ))
          linear_combination h2 + (Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))) ^ 2 * h1⟩
      bridgeDefect N u_n = (N : ℝ) * (1 - Real.cos (Real.pi / (N : ℝ)))) :=
  pinnedBridgeSU2_long_geodesic_index_ge_2 hN hθ_lo hθ_hi

end QuaternionicBenignity4DAudit

end StatementAudit
