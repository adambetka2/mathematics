module

public import MassGap.Lattice.Excitation.OneStep
public import MassGap.PlaquetteDecay.SpectralMeasure

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory Topology Set YMMassGap.Excitation

namespace YMMassGap.PlaquetteDecay

@[ext]
structure PlaqZ4 where
  site : SiteZ4
  μ : Fin 4
  ν : Fin 4
  hlt : μ < ν
  deriving DecidableEq

def originSpatialPlaq : PlaqZ4 := ⟨(0, 0, 0, 0), 0, 1, by decide⟩

def originTemporalPlaq : PlaqZ4 := ⟨(0, 0, 0, 0), 0, 3, by decide⟩

def plaqNormTraceZ4 (p : PlaqZ4) (U : ConfigZ4) : ℝ :=
  SU2.normTrace (plaquetteHolZ4 U p.site p.μ p.ν)

def plaqTraceZ4 (p : PlaqZ4) (U : ConfigZ4) : ℝ :=
  2 * plaqNormTraceZ4 p U

lemma plaqNormTraceZ4_origin : plaqNormTraceZ4 originSpatialPlaq = spatialPlaqObs := rfl

lemma plaqNormTraceZ4_abs_le_one (p : PlaqZ4) (U : ConfigZ4) : |plaqNormTraceZ4 p U| ≤ 1 :=
  SU2.abs_normTrace_le_one _

lemma plaqTraceZ4_abs_le_two (p : PlaqZ4) (U : ConfigZ4) : |plaqTraceZ4 p U| ≤ 2 := by
  unfold plaqTraceZ4
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [plaqNormTraceZ4_abs_le_one p U]

lemma plaqNormTraceZ4_gauge_invariant (p : PlaqZ4) (g : SiteZ4 → SU2) (U : ConfigZ4) :
    plaqNormTraceZ4 p (gaugeTransformZ4 g U) = plaqNormTraceZ4 p U := by
  unfold plaqNormTraceZ4
  rw [plaquetteHolZ4_gaugeTransformZ4, SU2.normTrace_conj]

lemma plaqTraceZ4_gauge_invariant (p : PlaqZ4) (g : SiteZ4 → SU2) (U : ConfigZ4) :
    plaqTraceZ4 p (gaugeTransformZ4 g U) = plaqTraceZ4 p U := by
  unfold plaqTraceZ4
  rw [plaqNormTraceZ4_gauge_invariant]

lemma plaqNormTraceZ4_measurable (p : PlaqZ4) : Measurable (plaqNormTraceZ4 p) :=
  SU2.continuous_normTrace.measurable.comp (measurable_plaquetteHolZ4 p.site p.μ p.ν)

lemma plaqTraceZ4_measurable (p : PlaqZ4) : Measurable (plaqTraceZ4 p) :=
  measurable_const.mul (plaqNormTraceZ4_measurable p)

lemma plaqNormTraceZ4_continuous (p : PlaqZ4) : Continuous (plaqNormTraceZ4 p) := by
  unfold plaqNormTraceZ4 plaquetteHolZ4
  refine SU2.continuous_normTrace.comp ?_
  have hc : ∀ e : LinkZ4, Continuous (fun U : ConfigZ4 => U e) := fun e => continuous_apply e
  exact (((hc (p.site, p.μ)).mul (hc (stepSiteZ4 p.site p.μ, p.ν))).mul
    (continuous_inv.comp (hc (stepSiteZ4 p.site p.ν, p.μ)))).mul
    (continuous_inv.comp (hc (p.site, p.ν)))

lemma plaqTraceZ4_continuous (p : PlaqZ4) : Continuous (plaqTraceZ4 p) :=
  continuous_const.mul (plaqNormTraceZ4_continuous p)

lemma siteZ4Norm_stepSiteZ4_le (z : SiteZ4) (α : Fin 4) :
    siteZ4Norm (stepSiteZ4 z α) ≤ siteZ4Norm z + 1 := by
  rcases z with ⟨x0, x1, x2, x3⟩
  fin_cases α <;> simp only [stepSiteZ4, siteZ4Norm] <;> omega

lemma plaqNormTraceZ4_dep (p : PlaqZ4) (U V : ConfigZ4)
    (hUV : ∀ e : LinkZ4, siteZ4Norm e.1 ≤ siteZ4Norm p.site + 1 → U e = V e) :
    plaqNormTraceZ4 p U = plaqNormTraceZ4 p V := by
  unfold plaqNormTraceZ4 plaquetteHolZ4
  have h1 := hUV (p.site, p.μ) (by dsimp only; omega)
  have h2 := hUV (stepSiteZ4 p.site p.μ, p.ν) (siteZ4Norm_stepSiteZ4_le p.site p.μ)
  have h3 := hUV (stepSiteZ4 p.site p.ν, p.μ) (siteZ4Norm_stepSiteZ4_le p.site p.ν)
  have h4 := hUV (p.site, p.ν) (by dsimp only; omega)
  rw [h1, h2, h3, h4]

lemma plaqNormTraceZ4_isLocalObs4 (p : PlaqZ4) : IsLocalObs4 (plaqNormTraceZ4 p) :=
  ⟨siteZ4Norm p.site + 1, 1, plaqNormTraceZ4_measurable p, plaqNormTraceZ4_abs_le_one p,
    plaqNormTraceZ4_dep p⟩

lemma plaqTraceZ4_isLocalObs4 (p : PlaqZ4) : IsLocalObs4 (plaqTraceZ4 p) :=
  ⟨siteZ4Norm p.site + 1, 2, plaqTraceZ4_measurable p, plaqTraceZ4_abs_le_two p,
    fun U V h => by unfold plaqTraceZ4; rw [plaqNormTraceZ4_dep p U V h]⟩

def chatterjeeAction4 {L T : ℕ} [NeZero L] [NeZero T] (β_Ch : ℝ) (U : Config4 L T) : ℝ :=
  β_Ch * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
    (2 - 2 * SU2.normTrace (plaquetteHol4 U x p.1 p.2))

def chatterjeeWeight4 {L T : ℕ} [NeZero L] [NeZero T] (β_Ch : ℝ) (U : Config4 L T) : ℝ :=
  Real.exp (-chatterjeeAction4 β_Ch U)

def chatterjeePartition4 (L T : ℕ) [NeZero L] [NeZero T] (β_Ch : ℝ) : ℝ :=
  ∫ U, chatterjeeWeight4 β_Ch U ∂configHaar4 L T

def chatterjeeExpect4 (L T : ℕ) [NeZero L] [NeZero T] (β_Ch : ℝ) (F : Config4 L T → ℝ) : ℝ :=
  (chatterjeePartition4 L T β_Ch)⁻¹ * ∫ U, F U * chatterjeeWeight4 β_Ch U ∂configHaar4 L T

theorem chatterjeeWeight4_eq_const_mul_wilsonWeight4 {L T : ℕ} [NeZero L] [NeZero T]
    (β_Ch : ℝ) (U : Config4 L T) :
    chatterjeeWeight4 β_Ch U =
      Real.exp (-2 * β_Ch * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ)) *
        wilsonWeight4 (2 * β_Ch) U := by
  unfold chatterjeeWeight4 chatterjeeAction4 wilsonWeight4 wilsonAction4
  rw [← Real.exp_add]
  congr 1
  have hsum : ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        (2 - 2 * SU2.normTrace (plaquetteHol4 U x p.1 p.2)) =
      2 * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ) -
        2 * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hsum]
  ring

theorem chatterjeeExpect4_eq_wilsonExpect4 (L T : ℕ) [NeZero L] [NeZero T]
    (β_Ch : ℝ) (F : Config4 L T → ℝ) :
    chatterjeeExpect4 L T β_Ch F = wilsonExpect4 L T (2 * β_Ch) F := by
  unfold chatterjeeExpect4 chatterjeePartition4 wilsonExpect4 wilsonPartition4
  set c : ℝ := Real.exp (-2 * β_Ch * ((Fintype.card (Site4 L T) * plaqPairs4.card : ℕ) : ℝ))
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hw : ∀ U, chatterjeeWeight4 β_Ch U = c * wilsonWeight4 (2 * β_Ch) U :=
    chatterjeeWeight4_eq_const_mul_wilsonWeight4 β_Ch
  simp_rw [hw]
  have hmul : (fun U : Config4 L T => F U * (c * wilsonWeight4 (2 * β_Ch) U)) =
      fun U => c * (F U * wilsonWeight4 (2 * β_Ch) U) := by funext U; ring
  rw [hmul, integral_const_mul, integral_const_mul, mul_inv]
  field_simp [hc]

def chatterjeeCubeAction (K : ℕ) (β_Ch : ℝ) (W : CubeLink K → SU2) : ℝ :=
  ∑ c : CubeSite K, ∑ p ∈ plaqPairs4,
    if isCubePlaq K (cubeToZ4 K c) p then
      β_Ch * (2 - 2 * SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K c) p.1 p.2))
    else 0

def chatterjeeCubeExpect (K : ℕ) (β_Ch : ℝ) (F : ConfigZ4 → ℝ) : ℝ :=
  gibbsExpect (fun W => -chatterjeeCubeAction K β_Ch W) (fun W => F (extendCubeConfig K W))

theorem chatterjeeCubeExpect_eq_wilsonCubeExpect (K : ℕ) (β_Ch : ℝ) (F : ConfigZ4 → ℝ) :
    chatterjeeCubeExpect K β_Ch F = wilsonCubeExpect K (2 * β_Ch) F := by
  unfold chatterjeeCubeExpect wilsonCubeExpect gibbsExpect gibbsPartition gibbsWeight
  set Np : ℝ := ∑ c : CubeSite K, ∑ p ∈ plaqPairs4, if isCubePlaq K (cubeToZ4 K c) p then (1 : ℝ) else 0
  set c : ℝ := Real.exp (-2 * β_Ch * Np)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hact : ∀ W : CubeLink K → SU2,
      -chatterjeeCubeAction K β_Ch W = -2 * β_Ch * Np + wilsonCubeAction K (2 * β_Ch) W := by
    intro W
    unfold chatterjeeCubeAction wilsonCubeAction
    have hsplit : ∑ c : CubeSite K, ∑ p ∈ plaqPairs4,
          (if isCubePlaq K (cubeToZ4 K c) p then
            β_Ch * (2 - 2 * SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K c) p.1 p.2))
          else 0) =
        2 * β_Ch * Np -
          ∑ c : CubeSite K, ∑ p ∈ plaqPairs4,
            if isCubePlaq K (cubeToZ4 K c) p then
              2 * β_Ch * SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K c) p.1 p.2)
            else 0 := by
      have hterm : ∀ (cs : CubeSite K) (p : Fin 4 × Fin 4),
          (if isCubePlaq K (cubeToZ4 K cs) p then
            β_Ch * (2 - 2 * SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K cs) p.1 p.2))
          else 0) =
          (2 * β_Ch) * (if isCubePlaq K (cubeToZ4 K cs) p then (1 : ℝ) else 0) -
            (if isCubePlaq K (cubeToZ4 K cs) p then
              2 * β_Ch * SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K cs) p.1 p.2)
            else 0) := fun cs p => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hsplit]
    ring
  have hw : ∀ W, Real.exp (-chatterjeeCubeAction K β_Ch W) =
      c * Real.exp (wilsonCubeAction K (2 * β_Ch) W) := fun W => by
    rw [hact W, Real.exp_add]
  simp_rw [hw]
  have hmul : (fun W : CubeLink K → SU2 =>
      F (extendCubeConfig K W) * (c * Real.exp (wilsonCubeAction K (2 * β_Ch) W))) =
      fun W => c * (F (extendCubeConfig K W) * Real.exp (wilsonCubeAction K (2 * β_Ch) W)) := by
    funext W; ring
  rw [hmul, integral_const_mul, integral_const_mul, mul_inv]
  field_simp [hc]

def wilson4DInfCov (β : ℝ) (hβ : 0 < β ∧ β < 1 / 72) (p q : PlaqZ4) : ℝ :=
  wilson4DInfExpect β hβ (fun U => plaqNormTraceZ4 p U * plaqNormTraceZ4 q U) -
    wilson4DInfExpect β hβ (plaqNormTraceZ4 p) * wilson4DInfExpect β hβ (plaqNormTraceZ4 q)

def chatterjeeInfCov (β_Ch : ℝ) (hβ : 0 < 2 * β_Ch ∧ 2 * β_Ch < 1 / 72) (p q : PlaqZ4) : ℝ :=
  wilson4DInfExpect (2 * β_Ch) hβ (fun U => plaqTraceZ4 p U * plaqTraceZ4 q U) -
    wilson4DInfExpect (2 * β_Ch) hβ (plaqTraceZ4 p) *
      wilson4DInfExpect (2 * β_Ch) hβ (plaqTraceZ4 q)

theorem chatterjeeInfCov_eq_four_mul (β_Ch : ℝ) (hβ : 0 < 2 * β_Ch ∧ 2 * β_Ch < 1 / 72)
    (p q : PlaqZ4) :
    chatterjeeInfCov β_Ch hβ p q = 4 * wilson4DInfCov (2 * β_Ch) hβ p q := by
  unfold chatterjeeInfCov wilson4DInfCov plaqTraceZ4
  have hprod : (fun U => (2 * plaqNormTraceZ4 p U) * (2 * plaqNormTraceZ4 q U)) =
      fun U => 4 * (plaqNormTraceZ4 p U * plaqNormTraceZ4 q U) := by funext U; ring
  rw [hprod,
    wilson4DInfExpect_const_mul hβ 4
      (isLocalObs4_mul (plaqNormTraceZ4_isLocalObs4 p) (plaqNormTraceZ4_isLocalObs4 q)),
    wilson4DInfExpect_const_mul hβ 2 (plaqNormTraceZ4_isLocalObs4 p),
    wilson4DInfExpect_const_mul hβ 2 (plaqNormTraceZ4_isLocalObs4 q)]
  ring

def euclDistSq4 (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (x i - y i) ^ 2

def euclNorm4 (x : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 4, (x i) ^ 2)

theorem euclNorm4_eq_euclideanSpace_norm (x : Fin 4 → ℝ) :
    euclNorm4 x = ‖WithLp.toLp 2 x‖ := by
  unfold euclNorm4
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma euclDistSq4_nonneg (x y : Fin 4 → ℝ) : 0 ≤ euclDistSq4 x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclDistSq4_self (x : Fin 4 → ℝ) : euclDistSq4 x x = 0 := by
  simp [euclDistSq4]

lemma euclDistSq4_eq_zero_iff (x y : Fin 4 → ℝ) : euclDistSq4 x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i - y i) ^ 2 = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - y j))).mp h
        i (Finset.mem_univ i)
      exact h0
    linarith [sq_eq_zero_iff.mp hi]
  · rintro rfl; exact euclDistSq4_self x

def siteToR4 (z : SiteZ4) : Fin 4 → ℝ :=
  ![(z.1 : ℝ), (z.2.1 : ℝ), (z.2.2.1 : ℝ), (z.2.2.2 : ℝ)]

def siteCoordZ4 (z : SiteZ4) (i : Fin 4) : ℤ :=
  match i with
  | ⟨0, _⟩ => z.1
  | ⟨1, _⟩ => z.2.1
  | ⟨2, _⟩ => z.2.2.1
  | ⟨3, _⟩ => z.2.2.2

lemma siteToR4_apply (z : SiteZ4) (i : Fin 4) : siteToR4 z i = (siteCoordZ4 z i : ℝ) := by
  fin_cases i <;> rfl

lemma siteCoordZ4_ext {z w : SiteZ4} (h : ∀ i : Fin 4, siteCoordZ4 z i = siteCoordZ4 w i) :
    z = w := by
  rcases z with ⟨z0, z1, z2, z3⟩
  rcases w with ⟨w0, w1, w2, w3⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [siteCoordZ4] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3; rfl

def plaqCenter (p : PlaqZ4) : Fin 4 → ℝ :=
  fun i => siteToR4 p.site i + (if i = p.μ then (1 / 2 : ℝ) else 0) +
    (if i = p.ν then (1 / 2 : ℝ) else 0)

def plaqSquare (p : PlaqZ4) : Set (Fin 4 → ℝ) :=
  { y : Fin 4 → ℝ | ∀ i : Fin 4,
      if i = p.μ ∨ i = p.ν then
        siteToR4 p.site i ≤ y i ∧ y i ≤ siteToR4 p.site i + 1
      else
        y i = siteToR4 p.site i }

lemma plaqCenter_mem_plaqSquare (p : PlaqZ4) : plaqCenter p ∈ plaqSquare p := by
  intro i
  unfold plaqCenter
  have hne : p.μ ≠ p.ν := ne_of_lt p.hlt
  by_cases h1 : i = p.μ
  · subst h1
    simp only [true_or, ↓reduceIte, hne, add_zero]
    constructor <;> linarith
  · by_cases h2 : i = p.ν
    · subst h2
      simp only [or_true, ↓reduceIte, h1, add_zero]
      constructor <;> linarith
    · simp [h1, h2]

private lemma int_add_half_ne_int (a b : ℤ) : (a : ℝ) + 1 / 2 ≠ (b : ℝ) := by
  intro h
  have h2 : (2 * a + 1 : ℤ) = 2 * b := by
    have hr : ((2 * a + 1 : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  omega

private lemma plaqCenter_apply_of_mem (p : PlaqZ4) {i : Fin 4} (hi : i = p.μ ∨ i = p.ν) :
    plaqCenter p i = (siteCoordZ4 p.site i : ℝ) + 1 / 2 := by
  unfold plaqCenter
  rw [siteToR4_apply]
  have hne : p.μ ≠ p.ν := ne_of_lt p.hlt
  rcases hi with rfl | rfl
  · simp [hne]
  · simp [hne.symm]

private lemma plaqCenter_apply_of_not_mem (p : PlaqZ4) {i : Fin 4} (hi : ¬ (i = p.μ ∨ i = p.ν)) :
    plaqCenter p i = (siteCoordZ4 p.site i : ℝ) := by
  unfold plaqCenter
  rw [siteToR4_apply]
  push Not at hi
  simp [hi.1, hi.2]

theorem plaqCenter_mem_plaqSquare_iff (p q : PlaqZ4) :
    plaqCenter p ∈ plaqSquare q ↔ q = p := by
  constructor
  · intro hmem
    have hsub : ∀ i : Fin 4, (i = p.μ ∨ i = p.ν) → (i = q.μ ∨ i = q.ν) := by
      intro i hi
      by_contra hnot
      have hq := hmem i
      simp only [hnot, ↓reduceIte, siteToR4_apply] at hq
      rw [plaqCenter_apply_of_mem p hi] at hq
      exact int_add_half_ne_int (siteCoordZ4 p.site i) (siteCoordZ4 q.site i) hq
    have hμ_mem := hsub p.μ (Or.inl rfl)
    have hν_mem := hsub p.ν (Or.inr rfl)
    have hdir : q.μ = p.μ ∧ q.ν = p.ν := by
      have hp := p.hlt
      have hq := q.hlt
      rcases hμ_mem with h1 | h1 <;> rcases hν_mem with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt hp)
      · exact ⟨h1.symm, h2.symm⟩
      · exfalso; rw [h1, h2] at hp; exact (lt_asymm hp hq)
      · exact absurd (h1.trans h2.symm) (ne_of_lt hp)
    have hsite : q.site = p.site := by
      refine siteCoordZ4_ext fun i => ?_
      have hi := hmem i
      rw [hdir.1, hdir.2] at hi
      by_cases h : i = p.μ ∨ i = p.ν
      · simp only [h, ↓reduceIte, siteToR4_apply] at hi
        rw [plaqCenter_apply_of_mem p h] at hi
        have h1 : (siteCoordZ4 q.site i : ℝ) ≤ (siteCoordZ4 p.site i : ℝ) + 1 / 2 := hi.1
        have h2 : (siteCoordZ4 p.site i : ℝ) + 1 / 2 ≤ (siteCoordZ4 q.site i : ℝ) + 1 := hi.2
        have hz1 : siteCoordZ4 q.site i ≤ siteCoordZ4 p.site i := by
          by_contra hgt
          have : (siteCoordZ4 p.site i + 1 : ℤ) ≤ siteCoordZ4 q.site i := by omega
          have : ((siteCoordZ4 p.site i + 1 : ℤ) : ℝ) ≤ (siteCoordZ4 q.site i : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
        have hz2 : siteCoordZ4 p.site i ≤ siteCoordZ4 q.site i := by
          by_contra hgt
          have : (siteCoordZ4 q.site i + 1 : ℤ) ≤ siteCoordZ4 p.site i := by omega
          have : ((siteCoordZ4 q.site i + 1 : ℤ) : ℝ) ≤ (siteCoordZ4 p.site i : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
        omega
      · simp only [h, ↓reduceIte, siteToR4_apply] at hi
        rw [plaqCenter_apply_of_not_mem p h] at hi
        exact_mod_cast hi.symm
    exact PlaqZ4.ext hsite hdir.1 hdir.2
  · rintro rfl; exact plaqCenter_mem_plaqSquare q

theorem plaqCenter_injective : Function.Injective plaqCenter := by
  intro p q h
  have hmem : plaqCenter p ∈ plaqSquare q := by rw [h]; exact plaqCenter_mem_plaqSquare q
  exact ((plaqCenter_mem_plaqSquare_iff p q).mp hmem).symm

def IsNearestCenterRule (pick : (Fin 4 → ℝ) → PlaqZ4) : Prop :=
  ∀ (x : Fin 4 → ℝ) (q : PlaqZ4), euclDistSq4 x (plaqCenter (pick x)) ≤ euclDistSq4 x (plaqCenter q)

def IsNearestSquareRule (pick : (Fin 4 → ℝ) → PlaqZ4) : Prop :=
  ∀ (x : Fin 4 → ℝ) (q : PlaqZ4), ∀ y ∈ plaqSquare q,
    ∃ y₀ ∈ plaqSquare (pick x), euclDistSq4 x y₀ ≤ euclDistSq4 x y

def IsValidNearestRule (pick : (Fin 4 → ℝ) → PlaqZ4) : Prop :=
  IsNearestCenterRule pick ∨ IsNearestSquareRule pick

theorem nearestCenterRule_at_center {pick : (Fin 4 → ℝ) → PlaqZ4}
    (hpick : IsNearestCenterRule pick) (p : PlaqZ4) :
    pick (plaqCenter p) = p := by
  have hle := hpick (plaqCenter p) p
  rw [euclDistSq4_self] at hle
  have h0 : euclDistSq4 (plaqCenter p) (plaqCenter (pick (plaqCenter p))) = 0 :=
    le_antisymm hle (euclDistSq4_nonneg _ _)
  exact plaqCenter_injective ((euclDistSq4_eq_zero_iff _ _).mp h0).symm

theorem nearestSquareRule_at_center {pick : (Fin 4 → ℝ) → PlaqZ4}
    (hpick : IsNearestSquareRule pick) (p : PlaqZ4) :
    pick (plaqCenter p) = p := by
  obtain ⟨y₀, hy₀_mem, hy₀_le⟩ := hpick (plaqCenter p) p (plaqCenter p) (plaqCenter_mem_plaqSquare p)
  rw [euclDistSq4_self] at hy₀_le
  have h0 : euclDistSq4 (plaqCenter p) y₀ = 0 := le_antisymm hy₀_le (euclDistSq4_nonneg _ _)
  have hy₀_eq : plaqCenter p = y₀ := (euclDistSq4_eq_zero_iff _ _).mp h0
  rw [← hy₀_eq] at hy₀_mem
  exact (plaqCenter_mem_plaqSquare_iff p (pick (plaqCenter p))).mp hy₀_mem

theorem validNearestRule_at_center {pick : (Fin 4 → ℝ) → PlaqZ4}
    (hpick : IsValidNearestRule pick) (p : PlaqZ4) :
    pick (plaqCenter p) = p :=
  hpick.elim (fun h => nearestCenterRule_at_center h p) (fun h => nearestSquareRule_at_center h p)

def HasHonestRadialDecay (f : (Fin 4 → ℝ) → ℝ) (ξ : ℝ) : Prop :=
  0 < ξ ∧
    (∃ R : ℝ, ∀ x : Fin 4 → ℝ, R ≤ euclNorm4 x → 0 < f x) ∧
    Tendsto (fun x : Fin 4 → ℝ => Real.log (f x) / euclNorm4 x)
      (Filter.comap euclNorm4 atTop) (𝓝 (-(1 / ξ)))

def HasTotalLogRadialDecay (f : (Fin 4 → ℝ) → ℝ) (ξ : ℝ) : Prop :=
  0 < ξ ∧
    Tendsto (fun x : Fin 4 → ℝ => Real.log (f x) / euclNorm4 x)
      (Filter.comap euclNorm4 atTop) (𝓝 (-(1 / ξ)))

theorem lean_real_log_eq_log_abs (y : ℝ) : Real.log y = Real.log |y| :=
  (Real.log_abs y).symm

theorem HasHonestRadialDecay.toTotalLog {f : (Fin 4 → ℝ) → ℝ} {ξ : ℝ}
    (h : HasHonestRadialDecay f ξ) : HasTotalLogRadialDecay f ξ :=
  ⟨h.1, h.2.2⟩

def timeShiftPlaq (k : ℤ) (p : PlaqZ4) : PlaqZ4 :=
  ⟨(p.site.1, p.site.2.1, p.site.2.2.1, p.site.2.2.2 + k), p.μ, p.ν, p.hlt⟩

lemma plaqNormTraceZ4_timeShiftZ4 (k : ℤ) (p : PlaqZ4) (U : ConfigZ4) :
    plaqNormTraceZ4 p (timeShiftZ4 k U) = plaqNormTraceZ4 (timeShiftPlaq k p) U := by
  unfold plaqNormTraceZ4 plaquetteHolZ4 timeShiftZ4 timeShiftPlaq
  have hstep : ∀ (z : SiteZ4) (α : Fin 4),
      ((stepSiteZ4 z α).1, (stepSiteZ4 z α).2.1, (stepSiteZ4 z α).2.2.1,
        (stepSiteZ4 z α).2.2.2 + k) =
      stepSiteZ4 (z.1, z.2.1, z.2.2.1, z.2.2.2 + k) α := by
    intro ⟨a, b, c, d⟩ α
    fin_cases α
    · simp [stepSiteZ4]
    · simp [stepSiteZ4]
    · simp [stepSiteZ4]
    · simp [stepSiteZ4]; ring
  simp only [hstep]

theorem plaqNormTraceZ4_thetaSiteZ4_spatial (p : PlaqZ4) (hμ : p.μ.val < 3) (hν : p.ν.val < 3)
    (U : ConfigZ4) :
    plaqNormTraceZ4 p (thetaSiteZ4 U) =
      plaqNormTraceZ4 ⟨(p.site.1, p.site.2.1, p.site.2.2.1, -p.site.2.2.2), p.μ, p.ν, p.hlt⟩ U := by
  unfold plaqNormTraceZ4 plaquetteHolZ4 thetaSiteZ4
  have hst : ∀ (w : SiteZ4) (α : Fin 4), α.val < 3 →
      ((stepSiteZ4 w α).1, (stepSiteZ4 w α).2.1, (stepSiteZ4 w α).2.2.1, -(stepSiteZ4 w α).2.2.2) =
      stepSiteZ4 (w.1, w.2.1, w.2.2.1, -w.2.2.2) α := by
    intro ⟨a, b, c, d⟩ α hα
    fin_cases α
    · rfl
    · rfl
    · rfl
    · exact absurd hα (by decide)
  simp only [hμ, hν, ↓reduceIte, hst p.site p.μ hμ, hst p.site p.ν hν]

theorem plaqNormTraceZ4_thetaSiteZ4_temporal (p : PlaqZ4) (hν : p.ν = 3) (U : ConfigZ4) :
    plaqNormTraceZ4 p (thetaSiteZ4 U) =
      plaqNormTraceZ4 ⟨(p.site.1, p.site.2.1, p.site.2.2.1, -p.site.2.2.2 - 1), p.μ, 3,
        by rw [← hν]; exact p.hlt⟩ U := by
  rcases p with ⟨⟨x, y, z, t⟩, μ, ν, hlt⟩
  dsimp only at hν
  subst hν
  have hμ : μ.val < 3 := hlt
  have h3 : ¬((3 : Fin 4).val < 3) := by decide
  unfold plaqNormTraceZ4 plaquetteHolZ4 thetaSiteZ4
  simp only [hμ, h3, ↓reduceIte]
  have hstepμ : ∀ (s : ℤ),
      stepSiteZ4 (x, y, z, s) μ =
        ((stepSiteZ4 (x, y, z, t) μ).1, (stepSiteZ4 (x, y, z, t) μ).2.1,
          (stepSiteZ4 (x, y, z, t) μ).2.2.1, s) := by
    intro s
    fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact absurd hlt (by decide)
  have hstepμ_t : (stepSiteZ4 (x, y, z, t) μ).2.2.2 = t := by
    fin_cases μ
    · rfl
    · rfl
    · rfl
    · exact absurd hlt (by decide)
  have hstep3_t : stepSiteZ4 (x, y, z, t) 3 = (x, y, z, t + 1) := rfl
  have hstep3_neg : stepSiteZ4 (x, y, z, -t - 1) 3 = (x, y, z, -t) := by
    simp only [stepSiteZ4]; congr 1; congr 1; congr 1; omega
  have hneg1 : -(t + 1) = -t - 1 := by omega
  let qBase : SiteZ4 := (x, y, z, -t - 1)
  let e1 : SU2 := U (qBase, μ)
  let e2 : SU2 := U (stepSiteZ4 qBase μ, 3)
  let e3 : SU2 := U (stepSiteZ4 qBase 3, μ)
  let e4 : SU2 := U (qBase, 3)
  have hA : U ((x, y, z, -t), μ) = e3 := by simp [e3, qBase, hstep3_neg]
  have hB : (U (((stepSiteZ4 (x, y, z, t) μ).1, (stepSiteZ4 (x, y, z, t) μ).2.1,
      (stepSiteZ4 (x, y, z, t) μ).2.2.1, -((stepSiteZ4 (x, y, z, t) μ).2.2.2 + 1)), 3))⁻¹ = e2⁻¹ := by
    rw [hstepμ_t, hneg1]; congr 1; dsimp only [e2, qBase]; rw [hstepμ (-t - 1)]
  have hC : (U (((stepSiteZ4 (x, y, z, t) 3).1, (stepSiteZ4 (x, y, z, t) 3).2.1,
      (stepSiteZ4 (x, y, z, t) 3).2.2.1, -(stepSiteZ4 (x, y, z, t) 3).2.2.2), μ))⁻¹ = e1⁻¹ := by
    rw [hstep3_t]; simp [e1, qBase, hneg1]
  have hD : ((U ((x, y, z, -(t + 1)), 3))⁻¹)⁻¹ = e4 := by rw [hneg1]; simp [e4, qBase]
  rw [hA, hB, hC, hD]
  have hinv : (e3 * e2⁻¹ * e1⁻¹ * e4)⁻¹ = e4⁻¹ * e1 * e2 * e3⁻¹ := by group
  rw [← SU2.normTrace_inv, hinv, show e4⁻¹ * e1 * e2 * e3⁻¹ = e4⁻¹ * (e1 * e2 * e3⁻¹) by group,
    SU2.normTrace_mul_comm]

private lemma osTransfer_iterate_embed (S : DiscreteOSSystem) (F : S.Obs) (k : ℕ) :
    (osTransfer S)^[k] (osEmbed S F) = osEmbed S (S.shift^[k] F) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, osTransfer_embed]

lemma osEmbed_center_iter_eq (S : DiscreteOSSystem) (F : S.Obs) (k : ℕ) :
    inner ℝ (osEmbed S (osCenter S F)) ((osTransfer S)^[k] (osEmbed S (osCenter S F))) =
      OSConnectedTwoPoint S F F k := by
  rw [osTransfer_iterate_embed, osEmbed_inner]
  have hvac_k : S.osForm S.vac (S.shift^[k] F) = S.osForm F S.vac := by
    induction k with
    | zero => simpa using S.osForm_symm S.vac F
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← S.shift_symm, S.shift_vac, ih]
  have hsh : S.shift^[k] (osCenter S F) = S.shift^[k] F - S.osForm F S.vac • S.vac := by
    clear hvac_k
    unfold osCenter
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_sub, map_smul,
        S.shift_vac]
  rw [hsh]
  unfold osCenter OSConnectedTwoPoint
  have h1 := psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left
    F (S.osForm F S.vac • S.vac) (S.shift^[k] F - S.osForm F S.vac • S.vac)
  have h2 := psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    F (S.shift^[k] F) (S.osForm F S.vac • S.vac)
  have h3 := psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm
    (S.osForm F S.vac • S.vac) (S.shift^[k] F) (S.osForm F S.vac • S.vac)
  rw [h1, h2, h3, S.osForm_smul_left, S.osForm_smul_left,
    psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
    psdBilin_smul_right S.osForm S.osForm_smul_left S.osForm_symm,
    hvac_k, S.osForm_vac, S.osForm_symm S.vac F]
  ring

theorem wilson4DInfOS_spatial_offset_zero {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72) (k : ℕ) :
    inner ℝ (plaqExcitedVec β hβ)
        ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)) =
      wilson4DInfCov β hβ originSpatialPlaq (timeShiftPlaq (k : ℤ) originSpatialPlaq) := by
  rw [plaqExcitedVec, centeredPlaqObs,
    osEmbed_center_iter_eq (wilson4DInfiniteOS β hβ) spatialPlaqPosObs k]
  unfold OSConnectedTwoPoint wilson4DInfCov
  have hvacR : (wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs (wilson4DInfiniteOS β hβ).vac =
      wilson4DInfExpect β hβ spatialPlaqObs := osForm_spatialPlaqPosObs_vac hβ
  have hvacL : (wilson4DInfiniteOS β hβ).osForm (wilson4DInfiniteOS β hβ).vac spatialPlaqPosObs =
      wilson4DInfExpect β hβ spatialPlaqObs :=
    ((wilson4DInfiniteOS β hβ).osForm_symm _ _).trans hvacR
  have hshift_mean :
      wilson4DInfExpect β hβ (plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq)) =
        wilson4DInfExpect β hβ spatialPlaqObs := by
    have hfun : plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) =
        fun U => spatialPlaqObs (timeShiftZ4 (k : ℤ) U) := by
      funext U; rw [← plaqNormTraceZ4_origin, plaqNormTraceZ4_timeShiftZ4]
    rw [hfun]
    exact wilson4DInfExpect_timeShift hβ (k : ℤ) spatialPlaqObs_isLocalObs4
  have hprod : (wilson4DInfiniteOS β hβ).osForm spatialPlaqPosObs
      ((wilson4DInfiniteOS β hβ).shift^[k] spatialPlaqPosObs) =
      wilson4DInfExpect β hβ (fun U => plaqNormTraceZ4 originSpatialPlaq U *
        plaqNormTraceZ4 (timeShiftPlaq (k : ℤ) originSpatialPlaq) U) := by
    change wilson4DInfExpect β hβ
      (fun U => spatialPlaqObs (thetaSiteZ4 U) * (posLocalGaugeShift4^[k] spatialPlaqPosObs).1 U) = _
    congr 1; funext U
    rw [spatialPlaqObs_thetaSiteZ4, posLocalGaugeShift4_iterate]
    change spatialPlaqObs U * spatialPlaqObs (timeShiftZ4 (k : ℤ) U) = _
    rw [← plaqNormTraceZ4_origin, plaqNormTraceZ4_timeShiftZ4]
  rw [hprod, hvacR, hvacL, plaqNormTraceZ4_origin, hshift_mean]

def q8Carrier : Finset SU2 :=
  {1, SU2.negOne, su2I, SU2.negOne * su2I, su2J, SU2.negOne * su2J, su2K, SU2.negOne * su2K}

private lemma su2_ext_coords {a b : SU2} (h0 : a.1 0 = b.1 0) (h1 : a.1 1 = b.1 1)
    (h2 : a.1 2 = b.1 2) (h3 : a.1 3 = b.1 3) : a = b := by
  apply Subtype.ext; funext i; fin_cases i <;> assumption

private lemma su2I_mul_su2I : su2I * su2I = SU2.negOne := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2I, SU2.negOne]

private lemma su2J_mul_su2J : su2J * su2J = SU2.negOne := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2J, SU2.negOne]

private lemma su2K_mul_su2K : su2K * su2K = SU2.negOne := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2K, SU2.negOne]

private lemma su2I_mul_su2J : su2I * su2J = su2K := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2I, su2J, su2K]

private lemma su2J_mul_su2I : su2J * su2I = SU2.negOne * su2K := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2I, su2J, su2K, SU2.negOne]

private lemma su2J_mul_su2K : su2J * su2K = su2I := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2I, su2J, su2K]

private lemma su2K_mul_su2J : su2K * su2J = SU2.negOne * su2I := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2I, su2J, su2K, SU2.negOne]

private lemma su2K_mul_su2I : su2K * su2I = su2J := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2I, su2J, su2K]

private lemma su2I_mul_su2K : su2I * su2K = SU2.negOne * su2J := by
  apply su2_ext_coords <;> simp [su2_mul_val, SU2.qmul, su2I, su2J, su2K, SU2.negOne]

private lemma su2I_inv : su2I⁻¹ = SU2.negOne * su2I := by
  apply su2_ext_coords <;> simp [su2_inv_val, su2_mul_val, SU2.qconj, SU2.qmul, su2I, SU2.negOne]

private lemma su2J_inv : su2J⁻¹ = SU2.negOne * su2J := by
  apply su2_ext_coords <;> simp [su2_inv_val, su2_mul_val, SU2.qconj, SU2.qmul, su2J, SU2.negOne]

private lemma su2K_inv : su2K⁻¹ = SU2.negOne * su2K := by
  apply su2_ext_coords <;> simp [su2_inv_val, su2_mul_val, SU2.qconj, SU2.qmul, su2K, SU2.negOne]

private lemma mul_negOne_eq (g : SU2) : g * SU2.negOne = SU2.negOne * g :=
  (SU2.negOne_mul_comm g).symm

private lemma negOne_mul_negOne_mul (g : SU2) : SU2.negOne * (SU2.negOne * g) = g := by
  rw [← mul_assoc, SU2.negOne_mul_negOne, one_mul]

private lemma q8Carrier_mul_negOne {g : SU2} (hg : g ∈ q8Carrier) :
    SU2.negOne * g ∈ q8Carrier := by
  simp only [q8Carrier, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SU2.negOne_mul_negOne, negOne_mul_negOne_mul]

lemma q8Carrier_mul_mem {a b : SU2} (ha : a ∈ q8Carrier) (hb : b ∈ q8Carrier) :
    a * b ∈ q8Carrier := by
  have hneg_l : ∀ x y : SU2, (SU2.negOne * x) * y = SU2.negOne * (x * y) := fun x y => by group
  have hneg_r : ∀ x y : SU2, x * (SU2.negOne * y) = SU2.negOne * (x * y) := fun x y => by
    rw [← mul_assoc, mul_negOne_eq x, mul_assoc]
  simp only [q8Carrier, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [one_mul]; simp only [q8Carrier, Finset.mem_insert, Finset.mem_singleton]; exact hb
  · exact q8Carrier_mul_negOne (by simp only [q8Carrier, Finset.mem_insert, Finset.mem_singleton]; exact hb)
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [q8Carrier, hneg_r, mul_negOne_eq, su2I_mul_su2I, su2I_mul_su2J, su2I_mul_su2K,
        SU2.negOne_mul_negOne, negOne_mul_negOne_mul]
  · rw [hneg_l]; refine q8Carrier_mul_negOne ?_
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [q8Carrier, hneg_r, mul_negOne_eq, su2I_mul_su2I, su2I_mul_su2J, su2I_mul_su2K,
        SU2.negOne_mul_negOne, negOne_mul_negOne_mul]
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [q8Carrier, hneg_r, mul_negOne_eq, su2J_mul_su2I, su2J_mul_su2J, su2J_mul_su2K,
        SU2.negOne_mul_negOne, negOne_mul_negOne_mul]
  · rw [hneg_l]; refine q8Carrier_mul_negOne ?_
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [q8Carrier, hneg_r, mul_negOne_eq, su2J_mul_su2I, su2J_mul_su2J, su2J_mul_su2K,
        SU2.negOne_mul_negOne, negOne_mul_negOne_mul]
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [q8Carrier, hneg_r, mul_negOne_eq, su2K_mul_su2I, su2K_mul_su2J, su2K_mul_su2K,
        SU2.negOne_mul_negOne, negOne_mul_negOne_mul]
  · rw [hneg_l]; refine q8Carrier_mul_negOne ?_
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [q8Carrier, hneg_r, mul_negOne_eq, su2K_mul_su2I, su2K_mul_su2J, su2K_mul_su2K,
        SU2.negOne_mul_negOne, negOne_mul_negOne_mul]

lemma q8Carrier_inv_mem {a : SU2} (ha : a ∈ q8Carrier) : a⁻¹ ∈ q8Carrier := by
  simp only [q8Carrier, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp [SU2.negOne_inv]
  · simp [su2I_inv]
  · simp [mul_inv_rev, SU2.negOne_inv, su2I_inv, mul_negOne_eq, negOne_mul_negOne_mul]
  · simp [su2J_inv]
  · simp [mul_inv_rev, SU2.negOne_inv, su2J_inv, mul_negOne_eq, negOne_mul_negOne_mul]
  · simp [su2K_inv]
  · simp [mul_inv_rev, SU2.negOne_inv, su2K_inv, mul_negOne_eq, negOne_mul_negOne_mul]

def Q8 : Subgroup SU2 where
  carrier := (q8Carrier : Set SU2)
  mul_mem' ha hb := q8Carrier_mul_mem ha hb
  one_mem' := by simp [q8Carrier]
  inv_mem' ha := q8Carrier_inv_mem ha

theorem Q8_scope_properties :
    Finite Q8 ∧ CompactSpace Q8 ∧
      (∃ a b : Q8, a * b ≠ b * a) ∧
      (∀ g : Q8, g ≠ 1 → (1 : ℝ) ≤ 1 - SU2.normTrace (g : SU2)) := by
  have hfin : Finite Q8 := Set.Finite.to_subtype q8Carrier.finite_toSet
  have hcomp : CompactSpace Q8 := @Finite.compactSpace Q8 _ hfin
  refine ⟨hfin, hcomp, ?_, ?_⟩
  · refine ⟨⟨su2I, by simp [Q8, q8Carrier]⟩, ⟨su2J, by simp [Q8, q8Carrier]⟩, fun h => ?_⟩
    have hval : su2I * su2J = su2J * su2I := congrArg Subtype.val h
    rw [su2I_mul_su2J, su2J_mul_su2I] at hval
    have hc := congrArg (fun g : SU2 => g.1 3) hval
    simp [su2K, SU2.negOne_mul_coord] at hc
    norm_num at hc
  · intro ⟨g, hg⟩ hne
    have hne1 : g ≠ 1 := fun h => hne (Subtype.ext h)
    have hg' : g ∈ q8Carrier := hg
    simp only [q8Carrier, Finset.mem_insert, Finset.mem_singleton] at hg'
    rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne1
    · change (1 : ℝ) ≤ 1 - SU2.normTrace SU2.negOne
      norm_num [SU2.normTrace, SU2.negOne]
    · change (1 : ℝ) ≤ 1 - SU2.normTrace su2I
      norm_num [SU2.normTrace, su2I]
    · change (1 : ℝ) ≤ 1 - SU2.normTrace (SU2.negOne * su2I)
      rw [SU2.normTrace_negOne_mul]; norm_num [SU2.normTrace, su2I]
    · change (1 : ℝ) ≤ 1 - SU2.normTrace su2J
      norm_num [SU2.normTrace, su2J]
    · change (1 : ℝ) ≤ 1 - SU2.normTrace (SU2.negOne * su2J)
      rw [SU2.normTrace_negOne_mul]; norm_num [SU2.normTrace, su2J]
    · change (1 : ℝ) ≤ 1 - SU2.normTrace su2K
      norm_num [SU2.normTrace, su2K]
    · change (1 : ℝ) ≤ 1 - SU2.normTrace (SU2.negOne * su2K)
      rw [SU2.normTrace_negOne_mul]; norm_num [SU2.normTrace, su2K]

theorem finite_group_linear_decay_refutes_diverging_xi {ξ : ℝ → ℝ} {c β₀ : ℝ}
    (hc : 0 < c) (hpos : ∀ β, β₀ ≤ β → 0 < ξ β)
    (hlin : ∀ β, β₀ ≤ β → c * β ≤ 1 / ξ β) :
    Tendsto ξ atTop (𝓝 0) ∧ ¬ Tendsto ξ atTop atTop := by
  have htend : Tendsto ξ atTop (𝓝 0) := by
    have hupper : Tendsto (fun β : ℝ => 1 / (c * β)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact Tendsto.const_mul_atTop hc tendsto_id
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop β₀] with β hβ using (hpos β hβ).le
    · filter_upwards [eventually_ge_atTop (max β₀ 1)] with β hβ
      have hβ0 : β₀ ≤ β := (le_max_left _ _).trans hβ
      have hβ1 : (0 : ℝ) < β := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hβ)
      have hξ := hpos β hβ0
      have hcb : 0 < c * β := mul_pos hc hβ1
      have h1 := hlin β hβ0
      rw [le_div_iff₀ hξ] at h1
      rw [le_div_iff₀ hcb]
      linarith
  refine ⟨htend, fun hdiv => ?_⟩
  have hlt1 : ∀ᶠ β in atTop, ξ β < 1 := htend.eventually (Iio_mem_nhds zero_lt_one)
  have hge1 : ∀ᶠ β in atTop, (1 : ℝ) ≤ ξ β := hdiv.eventually (eventually_ge_atTop 1)
  obtain ⟨β, h1, h2⟩ := (hlt1.and hge1).exists
  linarith

end YMMassGap.PlaquetteDecay
end
