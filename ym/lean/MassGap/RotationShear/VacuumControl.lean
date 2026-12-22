module

public import MassGap.RotationShear.CriticalWindow
public import MassGap.Vacuum.Recovery
public import MassGap.Vacuum.Coherence
public import MassGap.Vacuum.Gauss
public import MassGap.Vacuum.MagneticBounds
public import MassGap.Infrared.Discriminating
public import MassGap.Bending.GaussCost.MatrixValley

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response
open YMMassGap.Vacuum YMMassGap.Vacuum.Assembly YMMassGap.Vacuum.Magnetic
open YMMassGap.Bending.GaussCost.MatrixValley YMMassGap.Infrared
open scoped RealInnerProductSpace

namespace YMMassGap.RotationShear

def Prediction.toSemigroup_of_coherent {S : Spectrum} {t : ℝ}
    (P : Prediction S t) (hc : P.Coherent) : SemigroupPrediction S t where
  toPrediction := P
  triple := fun h hh => by
    have h2 : P.U h (P.U h P.x) = P.U (2 * h) P.x := by
      rw [hc h h hh hh, two_mul]
    have h3 : P.U h (P.U h (P.U h P.x)) = P.U (3 * h) P.x := by
      rw [h2, hc h (2 * h) hh (by positivity)]
      congr 2; ring
    rw [h3, P.single (3 * h) (by positivity)]
  quad := fun h hh => by
    have h2 : P.U h (P.U h P.x) = P.U (2 * h) P.x := by
      rw [hc h h hh hh, two_mul]
    have h3 : P.U h (P.U h (P.U h P.x)) = P.U (3 * h) P.x := by
      rw [h2, hc h (2 * h) hh (by positivity)]
      congr 2; ring
    have h4 : P.U h (P.U h (P.U h (P.U h P.x))) = P.U (4 * h) P.x := by
      rw [h3, hc h (3 * h) hh (by positivity)]
      congr 2; ring
    rw [h4, P.single (4 * h) (by positivity)]

def Family.coherent_toSemigroupPredictions {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Sector H} {F : Vacuum.Family S}
    {p : F.Predictions} (ok : F.Coherent p) : SemigroupPredictions F :=
  fun x hx h n t ht => Prediction.toSemigroup_of_coherent (p x hx h n t ht) (ok x hx h n t ht)

theorem Family.coherent_toSemigroupPredictions_eq {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Sector H} {F : Vacuum.Family S}
    {p : F.Predictions} (ok : F.Coherent p) :
    (Family.coherent_toSemigroupPredictions ok).toPredictions = p := rfl

def GaussVacuumControl {S : Spectrum} {E : Experiment S} (G : Vacuum.Geometry E)
    (n : ℕ) (t C_dyn : ℝ) : Prop :=
  -E.split.vacuum n t ≤
    (8 * E.κ n / 9 - C_dyn) * (E.cutoff n).M t +
      (22 / 15 : ℝ) * E.κ n ^ 2 * G.diagonal n t

theorem surplus_of_gaussVacuumControl {S : Spectrum} {E : Experiment S}
    (G : Vacuum.Geometry E) {n : ℕ} {t C_dyn : ℝ} (ht : S.cut < t)
    (hctrl : GaussVacuumControl G n t C_dyn) :
    (C_dyn - E.κ n / 2) * (E.cutoff n).M t ≤ E.split.bend n t + E.split.vacuum n t := by
  have hlow := G.lower n ht
  unfold Vacuum.Geometry.reduced Experiment.net at hlow
  unfold GaussVacuumControl at hctrl
  linarith

theorem mass_gap_of_gauss_vacuum_control_semigroup_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (G : F.Blocks) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hctrl : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, GaussVacuumControl (G x hx h) n t C_dyn) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  refine mass_gap_of_dynamical_surplus_semigroup_window (C_dyn := C_dyn) Q F p hδ hα_nn hk hpos hquad ?_
  intro x hx h
  refine (hctrl x hx h).mono ?_
  rintro t ⟨ht, hmargin, hfreq_n⟩
  refine ⟨ht, hmargin, hfreq_n.mono fun n hn => ?_⟩
  have hsurp := surplus_of_gaussVacuumControl (G x hx h) (show (detector Q.sector h).cut < t from ht) hn
  rwa [congrFun (F.common x hx h) n] at hsurp

theorem mass_gap_of_gauss_vacuum_control_linear_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (G : F.Blocks) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ c C_dyn : ℝ}
    (hδ : 0 < δ) (hc_nn : 0 ≤ c)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop (𝓝 c))
    (hctrl : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (c / 4) * (second (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, GaussVacuumControl (G x hx h) n t C_dyn) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  refine mass_gap_of_dynamical_surplus_linear_window (C_dyn := C_dyn) Q F p hδ hc_nn hpos hlin ?_
  intro x hx h
  refine (hctrl x hx h).mono ?_
  rintro t ⟨ht, hmargin, hfreq_n⟩
  refine ⟨ht, hmargin, hfreq_n.mono fun n hn => ?_⟩
  have hsurp := surplus_of_gaussVacuumControl (G x hx h) (show (detector Q.sector h).cut < t from ht) hn
  rwa [congrFun (F.common x hx h) n] at hsurp

theorem mass_gap_of_nonmeagre_gauss_vacuum_control
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0,
      SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    (hctrl : ∀ u ∈ U, ∃ h : Q.sector.center (A u) ≠ 0,
      ∃ Ex : Experiment (detector Q.sector h), ∃ G : Vacuum.Geometry Ex, ∃ δ_u > 0,
        ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop, GaussVacuumControl G n t r) :
    ∃! m : ℝ, Final.AtMass Q m := by
  refine mass_gap_of_nonmeagre_dynamical_surplus Q hc ht hu hm ?_
  intro u huU
  obtain ⟨h, Ex, G, δ_u, hδ_u, hG⟩ := hctrl u huU
  refine ⟨h, Ex, δ_u, hδ_u, fun r hr => ?_⟩
  refine ((hG r hr).and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro t ⟨hfreq_n, ht0⟩
  exact hfreq_n.mono fun n hn =>
    surplus_of_gaussVacuumControl G (show (detector Q.sector h).cut < t from ht0) hn

def LocalMagneticPass {B : Vacuum.Magnetic.Box} [DecidableEq (Axis B.Link)]
    (P : Vacuum.Magnetic.Probe B) (Nbr : Axis B.Link → Finset (Axis B.Link))
    (t r : ℝ) : Prop :=
  (∀ i, 0 < B.core.localStiff i (Nbr i)) ∧
  r * B.core.avg (grad B.core.X (P.filtered t) (P.filtered t)) ≤
    B.κ * B.core.localFloor Nbr (P.filtered t)

theorem localMagneticPass_net_lower {B : Vacuum.Magnetic.Box} [DecidableEq (Axis B.Link)]
    (P : Vacuum.Magnetic.Probe B) (Nbr : Axis B.Link → Finset (Axis B.Link))
    {t r : ℝ} (ht : P.law.cut < t) (ok : LocalMagneticPass P Nbr t r) :
    r * P.law.M t ≤ P.bend t + B.κ / 2 * P.law.M t + P.vacuum t := by
  rw [← P.split ht, Spectrum.M, P.mean ht, P.moment ht, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (P.law.pos ht).le
  have hc := ok.2.trans (mul_le_mul_of_nonneg_left
    (B.core.local_certified Nbr (P.filtered t) ok.1) B.positive.le)
  linarith only [mul_le_mul_of_nonneg_left hc B.positive.le]

def magneticFamily {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    (B : ℕ → Vacuum.Magnetic.Box)
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      Vacuum.Magnetic.Match B (Vacuum.detector Q.sector h)) :
    Vacuum.Family Q.sector where
  probes := P
  total := total
  κ := fun n => (B n).κ
  read := fun x hx h => (read x hx h).experiment
  common := fun _ _ _ => rfl

theorem from_local_magnetic_floor {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Axis (B n).Link)]
    (Nbr : ∀ n, Axis (B n).Link → Finset (Axis (B n).Link))
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      Vacuum.Magnetic.Match B (Vacuum.detector Q.sector h))
    {δ : ℝ} (hd : 0 < δ)
    (test : ∀ x hx h, ∀ r < δ, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
      LocalMagneticPass ((read x hx h).probe n) (Nbr n) t r) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  refine Final.from_vacuum Q (magneticFamily Q total B read) hd ?_
  intro x hx h r hr
  refine ((test x hx h r hr).and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro t ⟨hfreq_n, ht0⟩
  exact hfreq_n.mono fun n hn =>
    localMagneticPass_net_lower ((read x hx h).probe n) (Nbr n)
      (by rw [((read x hx h).probe n).zero]; exact ht0) hn

theorem mass_gap_of_local_magnetic_floor_semigroup_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Axis (B n).Link)]
    (Nbr : ∀ n, Axis (B n).Link → Finset (Axis (B n).Link))
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      Vacuum.Magnetic.Match B (Vacuum.detector Q.sector h))
    (p : SemigroupPredictions (magneticFamily Q total B read))
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto (fun n => (B n).κ) atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ (B n).κ / 2)
    (hquad : Tendsto (fun n => (B n).κ * spacing n ^ 2) atTop (𝓝 α))
    (hlocal : ∀ x, ∀ hx : x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, LocalMagneticPass ((read x hx h).probe n) (Nbr n) t C_dyn) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  refine mass_gap_of_dynamical_surplus_semigroup_window (C_dyn := C_dyn) Q
    (magneticFamily Q total B read) p hδ hα_nn hk hpos hquad ?_
  intro x hx h
  refine (hlocal x hx h).mono ?_
  rintro t ⟨ht, hmargin, hfreq_n⟩
  refine ⟨ht, hmargin, hfreq_n.mono fun n hn => ?_⟩
  have hlow := localMagneticPass_net_lower ((read x hx h).probe n) (Nbr n)
    (by rw [((read x hx h).probe n).zero]; exact ht) hn
  dsimp only [magneticFamily, Vacuum.Magnetic.Match.experiment]
  linarith

theorem mass_gap_of_local_magnetic_floor_linear_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Axis (B n).Link)]
    (Nbr : ∀ n, Axis (B n).Link → Finset (Axis (B n).Link))
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      Vacuum.Magnetic.Match B (Vacuum.detector Q.sector h))
    (p : (magneticFamily Q total B read).Predictions)
    {spacing : ℕ → ℝ} {δ c C_dyn : ℝ}
    (hδ : 0 < δ) (hc_nn : 0 ≤ c)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ (B n).κ / 2)
    (hlin : Tendsto (fun n => (B n).κ * spacing n) atTop (𝓝 c))
    (hlocal : ∀ x, ∀ hx : x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (c / 4) * (second (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, LocalMagneticPass ((read x hx h).probe n) (Nbr n) t C_dyn) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := by
  refine mass_gap_of_dynamical_surplus_linear_window (C_dyn := C_dyn) Q
    (magneticFamily Q total B read) p hδ hc_nn hpos hlin ?_
  intro x hx h
  refine (hlocal x hx h).mono ?_
  rintro t ⟨ht, hmargin, hfreq_n⟩
  refine ⟨ht, hmargin, hfreq_n.mono fun n hn => ?_⟩
  have hlow := localMagneticPass_net_lower ((read x hx h).probe n) (Nbr n)
    (by rw [((read x hx h).probe n).zero]; exact ht) hn
  dsimp only [magneticFamily, Vacuum.Magnetic.Match.experiment]
  linarith

theorem mass_gap_of_nonmeagre_local_magnetic_floor
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0,
      SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Axis (B n).Link)]
    (Nbr : ∀ n, Axis (B n).Link → Finset (Axis (B n).Link))
    (hlocal : ∀ u ∈ U, ∃ h : Q.sector.center (A u) ≠ 0,
      ∃ M : Vacuum.Magnetic.Match B (detector Q.sector h), ∃ δ_u > 0,
        ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
          LocalMagneticPass (M.probe n) (Nbr n) t r) :
    ∃! m : ℝ, Final.AtMass Q m := by
  refine mass_gap_of_nonmeagre_dynamical_surplus Q hc ht hu hm ?_
  intro u huU
  obtain ⟨h, M, δ_u, hδ_u, hM⟩ := hlocal u huU
  refine ⟨h, M.experiment, δ_u, hδ_u, fun r hr => ?_⟩
  refine ((hM r hr).and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro t ⟨hfreq_n, ht0⟩
  exact hfreq_n.mono fun n hn => by
    have hlow := localMagneticPass_net_lower (M.probe n) (Nbr n)
      (by rw [(M.probe n).zero]; exact ht0) hn
    dsimp only [Vacuum.Magnetic.Match.experiment]
    linarith

theorem nonabelian_matrix_valley_vs_abelian_collapse
    (ψ : Conf9 → ℝ)
    (hdiff : ∀ X k, DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update X k t)) (X k))
    (hcomp : Integrable (fun X => ∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
        norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) leb9)
    (hsos : Integrable (fun X => (1 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2)) leb9)
    (hflux : ∀ i : Fin 3, ∀ j ∈ Finset.univ.erase i, ∀ a : Fin 3,
        Integrable (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) leb9)
    (hdflux : ∀ i : Fin 3, ∀ j ∈ Finset.univ.erase i, ∀ a : Fin 3,
        Integrable (pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2)) leb9) :
    (∫ X, (∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
        norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) ∂leb9 ≤
      ∫ X, ((1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
        (1 / 2 : ℝ) * WVal X * (ψ X) ^ 2) ∂leb9) ∧
    (∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∀ {v v' : ℝ → ℝ}, (∀ r ∈ uIcc a b, HasDerivAt v (v' r) r) →
        ContinuousOn v' (uIcc a b) → v a = 0 → v b = 0 →
        (10 / 3 : ℝ) * (∫ r in a..b, (v r) ^ 2) ≤
          ∫ r in a..b, ((v' r) ^ 2 + (((ℓ * (ℓ + 1) : ℕ) : ℝ) / r ^ 2 + r) * (v r) ^ 2)) ∧
    (∀ X : Conf9,
      (∃ (e c : Fin 3 → ℝ), ∀ i : Fin 3, vec3 X i = fun a => c i * e a) →
      (1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
        (1 / 2 : ℝ) * WVal X * (ψ X) ^ 2 =
      (1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2)) := by
  refine ⟨(matrix_sos_integral_and_lower_bound ψ hdiff hcomp hsos hflux hdflux).2,
    fun {ℓ} hℓ {a b} ha hab {v v'} hv hv' hva hvb => angular_L_lower_bound hℓ ha hab hv hv' hva hvb,
    fun X ⟨e, c, hX⟩ => ?_⟩
  have hcross : ∀ i j : Fin 3, cross3 (vec3 X i) (vec3 X j) = fun _ => 0 := by
    intro i j; funext a; rw [hX i, hX j]; fin_cases a <;> simp [cross3] <;> ring
  have hW0 : WVal X = 0 := by
    unfold WVal; rw [hcross 0 1, hcross 0 2, hcross 1 2]; simp [normSq3, dot3]
  rw [hW0]; ring

theorem nonabelian_infrared_vs_abelian_curl :
    ((1 / 432 : ℝ) ≤ gaugeReducedInf noncommProfile ∧
     ∀ lam > 0, (1 / 432 : ℝ) * lam⁻¹ ≤ gaugeReducedInf (scaleField lam noncommProfile)) ∧
    (∀ (A : YMField 3 3) (e : Vec 3) (c : Vec 3 → Fin 3 → ℝ),
      (∀ x i a, A x i a = c x i * e a) →
      ∀ x i j a, ymCurv3 A x i j a = fieldDeriv A i j x a - fieldDeriv A j i x a) := by
  refine ⟨⟨continuum_noncommuting_survives_gauge_reduction.2.1,
    continuum_noncommuting_survives_gauge_reduction.2.2⟩,
    fun A e c hAb x i j a => ?_⟩
  unfold ymCurv3 fieldStrengthVec
  have hbr : su2Bracket (A x i) (A x j) a = 0 := by
    fin_cases a <;> simp [su2Bracket, hAb] <;> ring
  rw [hbr, add_zero]

theorem critical_window_phase_diagram
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) :
    (∀ (p : F.Predictions) (spacing : ℕ → ℝ) (δ : ℝ),
      Tendsto F.κ atTop atTop →
      Tendsto (fun n => F.κ n * spacing n ^ 2) atTop atTop →
      (∃ x ∈ F.probes, S.center x ≠ 0) → ¬ F.PredictionTest p spacing δ) ∧
    (∀ (p : SemigroupPredictions F) (spacing : ℕ → ℝ) (δ α : ℝ),
      0 < δ → 0 < α →
      Tendsto F.κ atTop atTop →
      (∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2) →
      Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α) →
      (F.PredictionTest p.toPredictions spacing δ →
        ∀ x ∈ F.probes, ∀ h : S.center x ≠ 0,
          δ ≤ (detector S h).edge - (α / 6) * (detector S h).edge ^ 2 ∧ δ ≤ 3 / (2 * α)) ∧
      ((∀ x ∈ F.probes, ∀ h : S.center x ≠ 0,
          δ < (detector S h).edge - (α / 6) * (detector S h).edge ^ 2) →
        F.PredictionTest p.toPredictions spacing δ)) ∧
    (∀ (p : SemigroupPredictions F) (spacing : ℕ → ℝ) (δ δ' : ℝ),
      F.Survives δ → 0 ≤ δ' → δ' < δ →
      Tendsto F.κ atTop atTop →
      (∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2) →
      Tendsto spacing atTop (𝓝 0) →
      Tendsto (fun n => F.κ n * spacing n) atTop atTop →
      Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 0) →
      ∀ x₀ ∈ F.probes, ∀ h₀ : S.center x₀ ≠ 0,
        (∀ᶠ t : ℝ in atTop,
          (detector S h₀).M t ^ 2 < second (detector S h₀) t / (detector S h₀).D t) →
        (∀ δ_adv : ℝ, ¬ F.PredictionTest (adversarialPredictions F) spacing δ_adv) ∧
        F.PredictionTest p.toPredictions spacing δ') ∧
    (∀ (p : F.Predictions) (spacing : ℕ → ℝ) (δ δ' : ℝ),
      F.Survives δ → 0 ≤ δ' → δ' < δ →
      (∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2) →
      Tendsto (fun n => F.κ n * spacing n) atTop (𝓝 0) →
      F.PredictionTest p spacing δ') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p spacing δ hk hdiv hex
    exact PredictionTest.not_of_divergent F p δ hk hdiv hex
  · intro p spacing δ α hδ hα hk hpos hquad
    refine ⟨fun htest x hx h => ?_, fun hband =>
      predictionTest_of_semigroup_critical_window F p hδ.le hα.le hk hpos hquad hband⟩
    have h0 : Tendsto spacing atTop (𝓝 0) := by
      have hsq0 : Tendsto (fun n => spacing n ^ 2) atTop (𝓝 0) := by
        have hdiv := hquad.div_atTop hk
        refine hdiv.congr' ?_
        filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hkn
        field_simp [hkn.ne']
      have habs : Tendsto (fun n => |spacing n|) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr' (Eventually.of_forall fun n => Real.sqrt_sq_eq_abs (spacing n))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using habs)
    have hbelow : ∀ b < α, ∀ᶠ n in atTop, b ≤ F.κ n * spacing n ^ 2 := fun b hb =>
      (hquad.eventually (lt_mem_nhds hb)).mono fun _ hn => hn.le
    have hpen := F.edge_penalty p.toPredictions hδ htest h0 hbelow hx h
    have hceil : δ ≤ 3 / (2 * α) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * α)]
      have hsq : 0 ≤ (α * (detector S h).edge - 3) ^ 2 := sq_nonneg _
      have hmul : 6 * α * δ ≤ 6 * α * (detector S h).edge - α ^ 2 * (detector S h).edge ^ 2 := by
        nlinarith [hpen]
      nlinarith
    exact ⟨by linarith, hceil⟩
  · intro p spacing δ δ' hsurv hδ'_nn hδ' hk hpos h0 hlin hquad x₀ hx₀ h₀ hvar
    exact intermediate_window_separates_semigroup_from_adversarial F p hsurv hδ'_nn hδ'
      hk hpos h0 hlin hquad hx₀ h₀ hvar
  · intro p spacing δ δ' hsurv hδ'_nn hδ' hpos hlin
    exact PredictionTest.of_survives_of_linear_zero F p hsurv hδ'_nn hδ' hpos hlin

end YMMassGap.RotationShear
