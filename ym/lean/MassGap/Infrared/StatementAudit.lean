import MassGap.Infrared

noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.SelfRotor YMMassGap.Vacuum
  YMMassGap.Final YMMassGap.Infrared

example (a b : Fin 3) :
    Matrix.trace (hermGen a * hermGen b) = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 :=
  trace_hermGen_mul a b

example (v : Vec 3) :
    -Matrix.trace (antiHermMat v * antiHermMat v) = Matrix.trace (hermMat v * hermMat v) :=
  trace_antiHermMat_sq v

example (dA_ij dA_ji A_i A_j : Vec 3) :
    -Matrix.trace (fieldStrengthAntiHerm dA_ij dA_ji A_i A_j *
        fieldStrengthAntiHerm dA_ij dA_ji A_i A_j) =
      Matrix.trace (fieldStrengthHerm dA_ij dA_ji A_i A_j *
        fieldStrengthHerm dA_ij dA_ji A_i A_j) ∧
    Matrix.trace (fieldStrengthHerm dA_ij dA_ji A_i A_j *
        fieldStrengthHerm dA_ij dA_ji A_i A_j) =
      (((1 / 2 : ℝ) * ∑ a : Fin 3, (fieldStrengthVec dA_ij dA_ji A_i A_j a) ^ 2 : ℝ) : ℂ) :=
  fieldStrength_trace_translation dA_ij dA_ji A_i A_j

example {N : ℕ} (U dU V dV dVstar A : Matrix (Fin N) (Fin N) ℂ)
    (hV : Vᴴ * V = 1) (hV_prod : V * dVstar + dV * Vᴴ = 0) :
    (V * U)ᴴ * ((dV * U + V * dU) + (V * A * Vᴴ + V * dVstar) * (V * U)) =
      Uᴴ * (dU + A * U) :=
  gnls_current_gauge_invariant U dU V dV dVstar A hV hV_prod

example {N : ℕ} (U dU dUstar A : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ = -A) (hdUstar : dUᴴ = dUstar) (hU_prod : Uᴴ * dU + dUstar * U = 0) :
    let J := Uᴴ * (dU + A * U)
    Jᴴ = -J ∧
    (-Matrix.trace (J * J)).re = ∑ p : Fin N, ∑ q : Fin N, ‖J p q‖ ^ 2 ∧
    0 ≤ (-Matrix.trace (J * J)).re :=
  gnls_integrand_antiHerm_nonneg U dU dUstar A hA hdUstar hU_prod

example {M g m3 g3 : ℝ} (hM : 0 < M) (hg : 0 < g) (hm3 : 0 < m3) (hg3 : 0 < g3)
    (hMass : 2 * M / g ^ 2 = m3 ^ 2 / g3 ^ 2)
    (hMag : 1 / (2 * M * g ^ 2) = 1 / (2 * g3 ^ 2)) :
    g3 ^ 2 = M * g ^ 2 ∧ m3 = Real.sqrt 2 * M :=
  cornwall_strict_expansion_mass hM hg hm3 hg3 hMass hMag

example {M g Z m3 g3 : ℝ} (hM : 0 < M) (hg : 0 < g) (hZ : 0 < Z) (hm3 : 0 < m3) (hg3 : 0 < g3) :
    (2 * Z * M / g ^ 2 = m3 ^ 2 / g3 ^ 2 ∧ Z / (M * g ^ 2) = 1 / (2 * g3 ^ 2)) ↔
      (Z * M / g ^ 2 = m3 ^ 2 / (2 * g3 ^ 2) ∧ g ^ 2 = 2 * Z * g3 ^ 2 / M) :=
  cornwall_Z_matching_eq43 hM hg hZ hm3 hg3

example {M g Z m3 g3 : ℝ} (hM : 0 < M) (hg : 0 < g) (hZ : 0 < Z) (hm3 : 0 < m3) (hg3 : 0 < g3)
    (h43 : Z * M / g ^ 2 = m3 ^ 2 / (2 * g3 ^ 2) ∧ g ^ 2 = 2 * Z * g3 ^ 2 / M) :
    m3 = M ∧ g ^ 2 = 2 * Z * g3 ^ 2 / m3 :=
  cornwall_Z_implies_m3_eq_M hM hg hZ hm3 hg3 h43

example {M Z : ℝ} (hM : 0 < M) :
    ¬ (Z * M = M ∧ Z / M = 1 / (2 * M)) ∧
    ¬ (Z ^ 2 * M ^ 2 = M ^ 2 ∧ 2 * Z ^ 2 = 1) :=
  cornwall_Z_cannot_match_taylor hM

example {M Z k : ℝ} (hM : M ≠ 0) :
    (M + k ^ 2 / (2 * M)) ^ 2 - (M ^ 2 + k ^ 2) = k ^ 4 / (4 * M ^ 2) ∧
    (Z / M * (M ^ 2 + k ^ 2)) ^ 2 - (M ^ 2 + k ^ 2) =
      (Z ^ 2 - 1) * M ^ 2 + (2 * Z ^ 2 - 1) * k ^ 2 + Z ^ 2 / M ^ 2 * k ^ 4 :=
  cornwall_abelian_fse_defects hM

example {κ : ℝ} {d g U : ℝ → ℝ} {t a b p : ℝ}
    (hd : HasDerivAt d a t) (hg : HasDerivAt g (2 * b) t) (hU : HasDerivAt U p t)
    (hvac : HasDerivAt (fun r => -κ * (d r + g r) + U r) 0 t) :
    κ * (a + 2 * b) = p :=
  killing_first_response hd hg hU hvac

example {κ : ℝ} {dx gx px : ℝ → ℝ} {t a q c u2 : ℝ}
    (hdx : HasDerivAt dx a t) (hgx : HasDerivAt gx (q + c) t) (hpx : HasDerivAt px u2 t)
    (hresp : HasDerivAt (fun r => κ * (dx r + 2 * gx r) - px r) 0 t) :
    -κ * (a + 2 * c) = -u2 + 2 * κ * q :=
  killing_second_response hdx hgx hpx hresp

example {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    (g : Gauge) (y : X → Vec g.d) (u : X → Fin g.d → Fin 6 → Vec g.d) (E : X → ℝ)
    (hlaw : ∀ x, SiteLaw g.alg (y x) (u x))
    (helec : ∀ x, price (u x) ≤ E x)
    (hy : Integrable (fun x => y x ⬝ᵥ y x) ρ)
    (hE : Integrable E ρ) :
    (g.ca / 6) * ∫ x, (y x ⬝ᵥ y x) ∂ρ ≤ ∫ x, E x ∂ρ :=
  charged_site_coercivity ρ g y u E hlaw helec hy hE

example {κ cA uNorm gradNorm fNorm pairing : ℝ}
    (hκ : 0 < κ) (hcA : 0 < cA)
    (hu : 0 ≤ uNorm) (hgrad : 0 ≤ gradNorm) (hf : 0 ≤ fNorm)
    (hcasimir : cA / 6 * uNorm ^ 2 ≤ gradNorm ^ 2)
    (hweak : κ * gradNorm ^ 2 = -pairing)
    (hcs : |pairing| ≤ uNorm * fNorm) :
    uNorm ≤ 6 / (κ * cA) * fNorm ∧
    gradNorm ≤ Real.sqrt 6 / (κ * Real.sqrt cA) * fNorm :=
  charged_response_bounds hκ hcA hu hgrad hf hcasimir hweak hcs

example {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) {Y F : ℝ → H} {E : ℝ → ℝ}
    (hc : ContinuousOn Y (Icc 0 R))
    (hdY : ∀ s ∈ Ioo 0 R, HasDerivAt Y (-F s) s)
    (hiF : IntervalIntegrable F volume 0 R)
    (hnorm : ∀ s ∈ Ioo 0 R, HasDerivAt (fun t => ‖Y t‖ ^ 2) (-2 * κ * E s) s)
    (hcas : ∀ s ∈ Ioo 0 R, ‖Y s‖ ^ 2 / 3 ≤ E s) :
    ‖Y 0 - ∫ s in (0 : ℝ)..R, F s‖ ≤ Real.exp (-(κ * R / 3)) * ‖Y 0‖ :=
  charged_duhamel_tail hκ hR hc hdY hiF hnorm hcas

example {κ b hessSq gradLinkSq : ℝ} {P : Fin 4 → ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hP : ∀ k, P k ≤ 1)
    (hvirial : 2 * κ * (hessSq + gradLinkSq / 2) = κ * b * ((3 / 4 : ℝ) * ∑ k : Fin 4, P k))
    (hcasimir : gradLinkSq / 3 ≤ hessSq + gradLinkSq / 2) :
    hessSq + gradLinkSq / 2 = (3 / 8 : ℝ) * b * ∑ k : Fin 4, P k ∧
    hessSq + gradLinkSq / 2 ≤ (3 / 2 : ℝ) * b ∧
    gradLinkSq ≤ (9 / 2 : ℝ) * b :=
  virial_wilson_su2_bound hκ hb hP hvirial hcasimir

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A R : H →L[ℝ] H) {δ : ℝ} (hδ : 0 < δ)
    (hsymm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hinv : ∀ x, A (R x) = x) :
    (∀ x, ‖R x‖ ≤ δ⁻¹ * ‖x‖) ↔ (∀ x, δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :=
  singlet_inverse_iff_rayleigh_gap A R hδ hsymm hpos hinv

example (M : ℝ) (hM : 0 < M) :
    let T : ℝ → TwoSectorH →L[ℝ] TwoSectorH :=
      fun t => if ht : 0 ≤ t then twoSectorSemigroup M hM.le t ht else ContinuousLinearMap.id ℝ _
    (∀ t ≥ 0, ∀ ψ : TwoSectorH, (∀ k : ℕ, ψ (2 * k) = 0) →
      ⟪ψ, T t ψ⟫ ≤ Real.exp (-M * t) * ‖ψ‖ ^ 2) ∧
    (∀ Δ : ℝ, ¬ HasContinuousGap T twoSectorVac Δ) :=
  charged_gap_not_singlet_gap M hM

example {g : ℝ} (hg : 0 < g) :
    (∀ μ : ℝ, ¬ Tendsto (fun k : ℝ => (freeMaxwellKernel g k - μ * k ^ 2) / k ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ c0 μ IB : ℝ, 0 < c0 →
      ¬ Tendsto (fun lam : ℝ => (c0 - μ * lam * IB) / lam) (𝓝[>] (0 : ℝ)) (𝓝 0)) :=
  greensite_refuted_free_abelian hg

example {K : Vec 3 → Fin 3 → Fin 3 → ℝ} {ω : ℝ → ℝ}
    (hform : ∀ k : Vec 3, k ≠ 0 → ∀ i j, K k i j = isoTransKernel ω k i j)
    (hcont : ContinuousAt (fun k => K k 0 0) 0) :
    Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  short_range_transverse_vanishes_at_zero hform hcont

example {K R : Vec 3 → Fin 3 → Fin 3 → ℝ} {a b c : ℝ}
    (hexp : ∀ k i j, K k i j =
      a * (if i = j then 1 else 0) +
      b * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * (if i = j then 1 else 0) +
      c * (k i * k j) + R k i j)
    (htrans : ∀ k i, ∑ j : Fin 3, K k i j * k j = 0)
    (hrem : ∀ i j, Tendsto (fun r : ℝ => R ![r, 0, 0] i j / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    a = 0 ∧ c = -b :=
  short_range_c2_forces_magnetic_kernel hexp htrans hrem

example {μ2 μ3 μ4 : ℝ}
    (hinv : ∀ A dA dω, localDim4GaugeVar μ2 μ3 μ4 A dA dω = 0) :
    μ3 = μ2 ∧ μ4 = μ2 ∧
    ∀ A dA, localDim4Density μ2 μ3 μ4 A dA =
      (1 / 2 : ℝ) * μ2 * ∑ i : Fin 3, ∑ j : Fin 3,
        (fieldStrengthVec (dA i j) (dA j i) (A i) (A j)) ⬝ᵥ
          (fieldStrengthVec (dA i j) (dA j i) (A i) (A j)) :=
  nonabelian_ward_single_mu hinv

example (Ue Vp Vq : SU2) :
    (∑ a : Fin 3, su2PlaqDeriv a Ue Vp * su2PlaqDeriv a Ue Vq) =
      (1 / 4 : ℝ) * (SU2.normTrace (Vp * Vq⁻¹) -
        SU2.normTrace (Ue * Vp) * SU2.normTrace (Ue * Vq)) :=
  su2_plaq_grad_inner Ue Vp Vq

example (k : ℝ) :
    let coplanarPar := (2 / 39 : ℝ) * (-(2 + 2 * Real.cos k)) - (1 / 26 : ℝ) * (-2);
    let coplanarPerp := (2 / 39 : ℝ) * (-4) - (1 / 26 : ℝ) * (-2);
    let perpPair := (2 / 39 : ℝ) * (-1) - (1 / 26 : ℝ) * (-1);
    (-2 / 9 : ℝ) * ((1 / 4 : ℝ) + 2 * coplanarPar + 2 * coplanarPerp + 16 * perpPair) =
      (73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos k) :=
  su2_strong_coupling_b2_dispersion k

example (α : ℝ) :
    1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) =
      2 * (Real.sin (α / 2)) ^ 4 ∧
    (0 < α →
      1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) <
        α ^ 4 / 8) :=
  greensite_fixed_amplitude_fails α

example {Z M g c : ℝ} (hZ : 0 < Z) (hM : 0 < M) (hg : 0 < g) (hc : c ≠ 0) :
    let A0 : Fin 3 → Vec 3 := fun _ => 0
    let A1 : Fin 3 → Vec 3 := fun i => if i = 0 then fun a => if a = 0 then c else 0 else 0
    (∀ i j, fieldStrengthVec 0 0 (A1 i) (A1 j) = 0) ∧
    ((Z * M / g ^ 2) * ∑ i : Fin 3, (A0 i ⬝ᵥ A0 i) = 0) ∧
    (0 < (Z * M / g ^ 2) * ∑ i : Fin 3, (A1 i ⬝ᵥ A1 i)) :=
  cornwall_fixed_U_breaks_gauge_invariance hZ hM hg hc

example {K : Vec 3 → Fin 3 → Fin 3 → ℝ} {Meff : ℝ} (hM : 0 < Meff)
    (hform : ∀ k : Vec 3, k ≠ 0 → ∀ i j, K k i j = isoTransKernel (fun _ => Meff) k i j) :
    ¬ ContinuousAt (fun k => K k 0 0) 0 :=
  cornwall_abelian_kernel_discontinuous hM hform

example {N : ℕ} (A ω dω : Matrix (Fin N) (Fin N) ℂ) :
    let Dω := dω + (A * ω - ω * A);
    -(Matrix.trace (Dω * Dω) - Matrix.trace (A * (ω * Dω - Dω * ω))) =
      -Matrix.trace (dω * Dω) :=
  cornwall_gnls_second_variation_fp A ω dω

example {α L : ℝ} (hL : 0 < L) (hα : 2 * Real.pi / L < α) :
    let k := 2 * Real.pi / L
    let A1 : Vec 3 := ![α, 0, 0]
    (∀ x1 : ℝ, gribovMode k (x1 + L) = gribovMode k x1) ∧
    (∀ x1 : ℝ,
      let dω := gribovModeDeriv1 k x1
      let Dω : Vec 3 := fun a => dω a + su2Bracket A1 (gribovMode k x1) a
      (dω ⬝ᵥ Dω) = k * (k - α) ∧ dω ⬝ᵥ Dω < 0) :=
  cornwall_gribov_instability hL hα

example (μ : Measure SU2) [Measure.IsMulLeftInvariant μ]
    (γ : ℝ) (U0 U1 U2 U3 h0 h1 h2 h3 : SU2) :
    ∫ g0, ∫ g1, ∫ g2, ∫ g3,
      Real.exp (γ * plaqGNLS (h0 * U0 * h1⁻¹) (h1 * U1 * h2⁻¹)
        (h2 * U2 * h3⁻¹) (h3 * U3 * h0⁻¹) g0 g1 g2 g3) ∂μ ∂μ ∂μ ∂μ =
    ∫ g0, ∫ g1, ∫ g2, ∫ g3,
      Real.exp (γ * plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ∂μ ∂μ ∂μ ∂μ :=
  gnls_haar_integral_gauge_invariant μ γ U0 U1 U2 U3 h0 h1 h2 h3

example (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hc : ∀ i : Fin 4, Integrable (fun g : SU2 => (g.1 i) ^ 2) μ)
    (hcross : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i * g.1 j) μ)
    (U0 U1 U2 U3 : SU2) :
    (∫ g0, ∫ g1, SU2.normTrace (g0⁻¹ * U0 * g1) ∂μ ∂μ = 0) ∧
    (∫ g0, ∫ g1, (SU2.normTrace (g0⁻¹ * U0 * g1)) ^ 2 ∂μ ∂μ = 1 / 4) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3,
      SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2) *
      SU2.normTrace (g2⁻¹ * U2 * g3) * SU2.normTrace (g3⁻¹ * U3 * g0) ∂μ ∂μ ∂μ ∂μ =
      (1 / 64 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3)) :=
  su2_haar_plaquette_screening μ hc hcross U0 U1 U2 U3

example {Z M β0 Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun a : ℝ => 2 * Z * M * β0 * (a * Real.log (1 / (a * Λ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  cornwall_lattice_sigma_coupling_vanishes hΛ

example {ω rG rC : ℝ → ℝ} {μ μC Meff : ℝ} (hM : 0 < Meff)
    (hG : ∀ k > 0, |ω k - μ * k ^ 2| ≤ rG k)
    (hC : ∀ k > 0, |ω k - (Meff + μC * k ^ 2)| ≤ rC k) :
    (∀ k > 0, Meff - |μ - μC| * k ^ 2 ≤ rG k + rC k) ∧
    ¬ Tendsto (fun k => rG k + rC k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  transverse_k_to_zero_incompatibility hM hG hC

example {lam : ℝ} (hlam : 0 < lam) (A : YMField 3 3)
    (hdiff : ∀ k a, Differentiable ℝ (fun y : Vec 3 => A y k a)) :
    magneticIntegral3 (scaleField lam A) = lam * magneticIntegral3 A :=
  scaleField_magnetic_integral hlam A hdiff

example {lam : ℝ} (hlam : 0 < lam) (A : YMField 3 3) :
    localMassIntegral3 (scaleField lam A) = lam⁻¹ * localMassIntegral3 A :=
  scaleField_l2_integral hlam A

example {lam : ℝ} (hlam : 0 < lam) (A : YMField 3 3) :
    gaugeReducedInf (scaleField lam A) = lam⁻¹ * gaugeReducedInf A :=
  scaleField_gauge_reduced_inf hlam A

example (U0 U1 U2 U3 g0 g1 g2 g3 : SU2) :
    1 - SU2.normTrace (U0 * U1 * U2 * U3) ≤
      4 * ((1 - SU2.normTrace (g0 * U0 * g1⁻¹)) + (1 - SU2.normTrace (g1 * U1 * g2⁻¹)) +
           (1 - SU2.normTrace (g2 * U2 * g3⁻¹)) + (1 - SU2.normTrace (g3 * U3 * g0⁻¹))) :=
  lattice_plaquette_survives_gauge_reduction U0 U1 U2 U3 g0 g1 g2 g3

example :
    (∀ i a, ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec 3 => noncommProfile p i a)) ∧
    (∀ p : Vec 3, (∃ k, p k ∉ Icc (-1 : ℝ) 3) → ∀ i a, noncommProfile p i a = 0) ∧
    su2Bracket (noncommProfile ![5 / 8, 7 / 8, 1 / 4] 0)
      (noncommProfile ![5 / 8, 7 / 8, 1 / 4] 1) 2 ≠ 0 :=
  noncommProfile_smooth_and_noncommuting

example :
    (∀ g : GaugeMap3, AdmissibleGauge noncommProfile g →
      (1 / 432 : ℝ) ≤ localMassIntegral3 (gaugeTransform3 g noncommProfile)) ∧
    (1 / 432 : ℝ) ≤ gaugeReducedInf noncommProfile ∧
    ∀ lam > 0, (1 / 432 : ℝ) * lam⁻¹ ≤ gaugeReducedInf (scaleField lam noncommProfile) :=
  continuum_noncommuting_survives_gauge_reduction

example {W rG rC : ℝ → ℝ} {μ μC ν IB M : ℝ} (hν : 0 < ν) (hM : 0 < M) (hIB : 0 ≤ IB)
    (hG : ∀ lam > 0, |W lam - μ * lam * IB| ≤ rG lam)
    (hC : ∀ lam > 0, |W lam - (ν * lam⁻¹ * M + μC * lam * IB)| ≤ rC lam) :
    (∀ lam > 0, ν * M * lam⁻¹ - |μ - μC| * IB * lam ≤ rG lam + rC lam) ∧
    ¬ Tendsto (fun lam => lam * (rG lam + rC lam)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  scaling_incompatibility_with_remainders hν hM hIB hG hC

example {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ (r r' r'' : ℝ → ℝ),
      (∀ x, HasDerivAt r (r' x) x) ∧ (∀ x, HasDerivAt r' (r'' x) x) ∧
      (∀ x, |r x| ≤ ε) ∧ (∀ x, |r' x| ≤ ε) ∧
      (∃ xPos, M < -2 * r'' xPos) ∧ (∃ xNeg, -2 * r'' xNeg < -M) :=
  asymptotic_loses_hessian_control hε hM

example {g : Vec 3} (hg : g ≠ 0) :
    (∃ ωu ωv : Vec 3, 0 < g ⬝ᵥ su2Bracket ωu ωv) ∧
    (∃ ωu ωv : Vec 3, g ⬝ᵥ su2Bracket ωu ωv < 0) :=
  nonabelian_gauge_orbit_hessian_both_signs hg

example {μ α : ℝ} (hμ : 0 < μ) (hα : α ≠ 0) :
    (∀ a : Fin 3, (∑ i : Fin 3, su2Bracket (noncommBg α i) (noncommHorizDir i) a) = 0) ∧
    (∀ i j a : Fin 3,
      su2Bracket (noncommBg α i) (noncommHorizDir j) a -
      su2Bracket (noncommBg α j) (noncommHorizDir i) a = 0) ∧
    (∀ t : ℝ,
      let At : Fin 3 → Vec 3 := fun i a => noncommBg α i a + t * noncommHorizDir i a
      μ * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (fieldStrengthVec 0 0 (At i) (At j)) ⬝ᵥ (fieldStrengthVec 0 0 (At i) (At j))) =
      μ * (α ^ 2 - t ^ 2) ^ 2) ∧
    HasDerivAt (fun t : ℝ => -4 * μ * t * (α ^ 2 - t ^ 2)) (-4 * μ * α ^ 2) 0 ∧
    -4 * μ * α ^ 2 < 0 :=
  greensite_noncommuting_negative_hessian hμ hα

example {κ V Hcross Lcross B M2 Qmix ε1 ε2 : ℝ}
    (hκ : 0 < κ) (hε1 : 0 < ε1) (hε2 : 0 < ε2)
    (hB : 0 ≤ B) (hM2 : 0 ≤ M2) (hQ : 0 ≤ Qmix)
    (hibp : V = 2 * κ ^ 2 * (Hcross + Lcross))
    (hH : (κ ^ 2 * Hcross) ^ 2 ≤ B * (κ ^ 2 * Qmix))
    (hL : (κ ^ 2 * Lcross) ^ 2 ≤ M2 * (κ ^ 2 * Qmix)) :
    |V| ≤ ε1 * B + ε2 * M2 + κ ^ 2 * (ε1⁻¹ + ε2⁻¹) * Qmix :=
  vacuum_hessian_ibp_bound hκ hε1 hε2 hB hM2 hQ hibp hH hL

example {g : Gauge} {R : Reference g} (Q : Theory R) (F : Vacuum.Family Q.sector)
    (p : F.Predictions) {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (clock : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (model rem floor : ∀ x, ∀ _ : x ∈ F.probes, ∀ _ : Q.sector.center x ≠ 0, ℕ → ℝ → ℝ)
    (decomp : ∀ x hx h n t, 0 < t →
      (F.read x hx h).split.vacuum n t = model x hx h n t + rem x hx h n t)
    (rem_bound : ∀ x hx h n t, 0 < t → floor x hx h n t ≤ rem x hx h n t)
    (signed_test : ∀ x hx h, ∃ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ᶠ n in atTop,
      0 ≤ (F.read x hx h).split.bend n t + model x hx h n t + floor x hx h n t +
        (F.κ n / 2 - δ) * (p x hx h n t ht).rate (s n)) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m :=
  from_infrared_decomposition Q F p hδ clock model rem floor decomp rem_bound signed_test

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (hk : Tendsto F.κ atTop atTop)
    {x : Q.H} (hx : x ∈ F.probes) (h : Q.sector.center x ≠ 0) {t : ℝ} (ht : 0 < t)
    {model rem : ℕ → ℝ}
    (hdecomp : ∀ n, (F.read x hx h).split.vacuum n t = model n + rem n)
    (hmodel : ∀ n, 0 ≤ model n) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, rem n / F.κ n < -(detector Q.sector h).M t / 2 + ε) ∧
    (∀ᶠ n in atTop, rem n < -(F.κ n * (detector Q.sector h).M t) / 4) :=
  positive_model_forces_diverging_negative_remainder Q F hk hx h ht hdecomp hmodel
