module

public import ym_mass_gap.quantum_rigidity.su2_vmf_poincare
public import ym_mass_gap.nonabelian_rigidity.su2_chordal_w1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Item 1A: Exact All-Angle `B⁴` Beckmann Chordal `W₁ ≤ 1/4` Transport on Literal `su2Haar`

Bridges `ym_mass_gap.nonabelian_rigidity.su2_chordal_w1` directly onto the literal compact group
`YMMassGap.SU2` with its normalized bi-invariant Haar probability measure `YMMassGap.su2Haar`
(`su2Expect`), upgrading `su2_vmf_poincare.lean`'s `1 / (2 √3)` chordal `W₁` bound to the sharp
`1 / 4` bound (`su2_boltzmann_chordal_w1_quarter`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators
open MeasureTheory Set Real Filter Topology intervalIntegral
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare
open YMMassGap.NonabelianRigidity

namespace YMMassGap.FrontierVerified

/-! ## Section 1: Elementary Helpers & 2D Polar Half-Disc Identity -/

section PolarHalfDisc

private lemma qdot_comm (a b : Fin 4 → ℝ) : qdot a b = qdot b a := by
  unfold qdot; ring

private lemma qnormSq_eq_sum (v : Fin 4 → ℝ) :
    qnormSq v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  unfold qnormSq qdot; ring

private lemma continuous_qdot_su2_local (v : Fin 4 → ℝ) :
    Continuous (fun u : SU2 => qdot u.1 v) := by
  unfold qdot
  exact (((((continuous_su2_coord 0).mul continuous_const).add
    ((continuous_su2_coord 1).mul continuous_const)).add
    ((continuous_su2_coord 2).mul continuous_const)).add
    ((continuous_su2_coord 3).mul continuous_const))

private lemma su2Z_pos_local (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq V)) ≤ Real.exp (qdot u.1 V) := fun u => by
    apply Real.exp_monotone
    have hsq : (qdot u.1 V) ^ 2 ≤ qnormSq V := by simpa [qnormSq_su2] using qdot_sq_le u.1 V
    exact neg_le_of_abs_le ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg V)).mpr (by rwa [sq_abs]))
  have hle := integral_mono (integrable_const (μ := su2Haar) (Real.exp (-Real.sqrt (qnormSq V))))
    ((continuous_qdot_su2_local V).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hM
  rw [MeasureTheory.integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma intervalIntegral_swap_contOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : IntegrableOn (Function.uncurry F) (Ioc a b ×ˢ Ioc c d) (volume.prod volume) :=
    (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hf' : Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact MeasureTheory.integral_integral_swap hf'

private lemma diff_param_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {H H' : ℝ → ℝ → ℝ}
    (hH_cont : Continuous (fun p : ℝ × ℝ => H p.1 p.2))
    (hH'_cont : Continuous (fun p : ℝ × ℝ => H' p.1 p.2))
    (hderiv : ∀ t x, x ∈ Icc a b → HasDerivAt (fun s => H s x) (H' t x) t) (t₀ : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, H s x) (∫ x in a..b, H' t₀ x) t₀ := by
  have hcomp : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn
    (⟨(t₀, a), ⟨by linarith, by linarith⟩, ⟨le_rfl, hab⟩⟩) hH'_cont.norm.continuousOn
  set B : ℝ := ‖H' p₀.1 p₀.2‖
  have hball : Metric.ball t₀ 1 ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ one_pos
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (x₀ := t₀) (F := H) (F' := H') (bound := fun _ => B)
    hball
    (Eventually.of_forall fun s =>
      (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hH_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((hH'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x hx s hs => by
      rw [uIoc_of_le hab] at hx
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs' : s ∈ Icc (t₀ - 1) (t₀ + 1) := by
        have habs := abs_lt.mp hs; exact ⟨by linarith, by linarith⟩
      exact hp₀ (a := (s, x)) ⟨hs', ⟨hx.1.le, hx.2⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x hx s _ => by
      rw [uIoc_of_le hab] at hx
      exact hderiv s x ⟨hx.1.le, hx.2⟩)
  exact h.2

private lemma integral_eq_zero_on_uIcc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_zero]

private lemma continuousOn_Icc_intervalIntegral {a b c d : ℝ} (hab : a ≤ b) (_hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc c d ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ y in a..b, F x y) (Icc c d) := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨1, one_pos, fun x _ _ => by simpa [Real.dist_eq] using hε⟩
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc c d ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (b - a))) (by positivity)
  refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
  rw [Real.dist_eq]
  have hint1 : IntervalIntegrable (F x) volume a b :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hx, by rwa [uIcc_of_le hab] at hy⟩)).intervalIntegrable
  have hint2 : IntervalIntegrable (F x₀) volume a b :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hx₀, by rwa [uIcc_of_le hab] at hy⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hle : |∫ y in a..b, (F x y - F x₀ y)| ≤ (ε / (2 * (b - a))) * (b - a) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    have h2 : (∫ y in a..b, |F x y - F x₀ y|) ≤ ∫ _ in a..b, (ε / (2 * (b - a))) := by
      refine intervalIntegral.integral_mono_on hab (hint1.sub hint2).abs intervalIntegrable_const ?_
      intro y hy
      have hpd : dist (x, y) (x₀, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have := hδ (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hpd
      rw [Real.dist_eq] at this
      exact this.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  have heq : (ε / (2 * (b - a))) * (b - a) = ε / 2 := by field_simp [hba.ne']
  linarith

private def posPow32 (t : ℝ) : ℝ := max 0 t * Real.sqrt (max 0 t)

private lemma continuous_posPow32 : Continuous posPow32 := by
  unfold posPow32; fun_prop

private lemma hasDerivAt_posPow32 (t : ℝ) :
    HasDerivAt posPow32 ((3 / 2 : ℝ) * Real.sqrt (max 0 t)) t := by
  by_cases ht : 0 < t
  · have hev : posPow32 =ᶠ[𝓝 t] fun u => u * Real.sqrt u := by
      filter_upwards [lt_mem_nhds ht] with u hu
      simp [posPow32, max_eq_right hu.le]
    have hd1 : HasDerivAt (fun u : ℝ => u * Real.sqrt u)
        (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t))) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht.ne')
    have heq : 1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t)) = (3 / 2 : ℝ) * Real.sqrt (max 0 t) := by
      rw [max_eq_right ht.le]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      field_simp [hs.ne']; nlinarith
    exact (hd1.congr_of_eventuallyEq hev).congr_deriv heq
  · by_cases ht0 : t < 0
    · have hev : posPow32 =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [gt_mem_nhds ht0] with u hu
        simp [posPow32, max_eq_left hu.le]
      have h0 : (3 / 2 : ℝ) * Real.sqrt (max 0 t) = 0 := by
        rw [max_eq_left ht0.le, Real.sqrt_zero, mul_zero]
      rw [h0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hteq : t = 0 := by linarith
      subst hteq
      rw [max_self, Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ u : ℝ, u ≠ 0 → ‖u⁻¹ * (posPow32 (0 + u) - posPow32 0)‖ ≤ Real.sqrt |u| := fun u hu => by
        simp only [zero_add, posPow32, max_self, Real.sqrt_zero, mul_zero, sub_zero, Real.norm_eq_abs]
        by_cases hu0 : 0 ≤ u
        · rw [max_eq_right hu0, abs_mul, abs_inv, abs_mul, abs_of_nonneg hu0,
            abs_of_nonneg (Real.sqrt_nonneg u)]
          rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
        · push Not at hu0
          rw [max_eq_left hu0.le, Real.sqrt_zero, mul_zero, mul_zero, abs_zero]
          exact Real.sqrt_nonneg _
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => hbound u hu) ?_
      have hcont : ContinuousAt (fun u : ℝ => Real.sqrt |u|) 0 :=
        (Real.continuous_sqrt.comp continuous_abs).continuousAt
      simpa [Real.sqrt_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Exact 2D Polar Half-Disc Identity (`polar_halfdisc_eq`)**:
For every continuous `F : ℝ → ℝ` and `R ≥ 0`:
`∫ r in 0..R, r³ * ∫ θ in 0..π, sin² θ * F(r cos θ) = (1 / 3) * ∫ x in (-R)..R, (R² - x²) √(R² - x²) F(x)`. -/
theorem polar_halfdisc_eq {F : ℝ → ℝ} (hF : Continuous F) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (r * Real.cos θ)) =
    (1 / 3 : ℝ) * ∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * F x := by
  let L : ℝ → ℝ := fun s =>
    ∫ r in (0 : ℝ)..s, r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (r * Real.cos θ)
  let G : ℝ → ℝ := fun s =>
    (1 / 3 : ℝ) * ∫ x in (-s)..s, (s ^ 2 - x ^ 2) * Real.sqrt (s ^ 2 - x ^ 2) * F x
  have hL0 : L 0 = 0 := by simp [L]
  have hG0 : G 0 = 0 := by simp [G]
  let Gext : ℝ → ℝ := fun s => (1 / 3 : ℝ) * ∫ x in (-R)..R, posPow32 (s ^ 2 - x ^ 2) * F x
  have hGext_eq : ∀ s ∈ Icc (0 : ℝ) R, Gext s = G s := by
    intro s hs
    unfold Gext G
    congr 1
    have hint_g : Continuous (fun x => posPow32 (s ^ 2 - x ^ 2) * F x) :=
      (continuous_posPow32.comp (continuous_const.sub (continuous_id.pow 2))).mul hF
    have hsplit1 : (∫ x in (-R)..R, posPow32 (s ^ 2 - x ^ 2) * F x) =
        (∫ x in (-R)..(-s), posPow32 (s ^ 2 - x ^ 2) * F x) +
        (∫ x in (-s)..R, posPow32 (s ^ 2 - x ^ 2) * F x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_g.intervalIntegrable _ _) (hint_g.intervalIntegrable _ _)).symm
    have hsplit2 : (∫ x in (-s)..R, posPow32 (s ^ 2 - x ^ 2) * F x) =
        (∫ x in (-s)..s, posPow32 (s ^ 2 - x ^ 2) * F x) +
        (∫ x in s..R, posPow32 (s ^ 2 - x ^ 2) * F x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_g.intervalIntegrable _ _) (hint_g.intervalIntegrable _ _)).symm
    have hzero1 : (∫ x in (-R)..(-s), posPow32 (s ^ 2 - x ^ 2) * F x) = 0 := by
      apply integral_eq_zero_on_uIcc
      intro x hx; rw [uIcc_of_le (by linarith [hs.2])] at hx
      have hle : s ^ 2 - x ^ 2 ≤ 0 := by nlinarith [hs.1, hx.2]
      simp [posPow32, max_eq_left hle]
    have hzero2 : (∫ x in s..R, posPow32 (s ^ 2 - x ^ 2) * F x) = 0 := by
      apply integral_eq_zero_on_uIcc
      intro x hx; rw [uIcc_of_le hs.2] at hx
      have hle : s ^ 2 - x ^ 2 ≤ 0 := by nlinarith [hs.1, hx.1]
      simp [posPow32, max_eq_left hle]
    rw [hsplit1, hsplit2, hzero1, hzero2, zero_add, add_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [hs.1])] at hx
    have hnn : 0 ≤ s ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    simp [posPow32, max_eq_right hnn]
  have hGext_deriv : ∀ s ∈ Icc (0 : ℝ) R,
      HasDerivAt Gext (s ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (s * Real.cos θ)) s := by
    intro s hs
    have hH_cont : Continuous (fun p : ℝ × ℝ => posPow32 (p.1 ^ 2 - p.2 ^ 2) * F p.2) :=
      (continuous_posPow32.comp ((continuous_fst.pow 2).sub (continuous_snd.pow 2))).mul (hF.comp continuous_snd)
    have hH'_cont : Continuous (fun p : ℝ × ℝ => (3 * p.1 * Real.sqrt (max 0 (p.1 ^ 2 - p.2 ^ 2))) * F p.2) :=
      (((continuous_const.mul continuous_fst).mul
        (Real.continuous_sqrt.comp (continuous_const.max ((continuous_fst.pow 2).sub (continuous_snd.pow 2))))).mul
        (hF.comp continuous_snd))
    have hd := (diff_param_intervalIntegral (a := -R) (b := R) (by linarith)
      (H := fun t x => posPow32 (t ^ 2 - x ^ 2) * F x)
      (H' := fun t x => (3 * t * Real.sqrt (max 0 (t ^ 2 - x ^ 2))) * F x)
      hH_cont hH'_cont
      (fun t x _ => by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - x ^ 2) (2 * t) t := by
          simpa using ((hasDerivAt_pow 2 t).sub_const (x ^ 2))
        have h2 := ((hasDerivAt_posPow32 (t ^ 2 - x ^ 2)).comp t h1).mul_const (F x)
        exact h2.congr_deriv (by ring)) s).const_mul (1 / 3 : ℝ)
    convert hd using 1
    have hcont_s : Continuous (fun x => (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) :=
      hH'_cont.comp (continuous_const.prodMk continuous_id)
    have hsplit1 : (∫ x in (-R)..R, (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) =
        (∫ x in (-R)..(-s), (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) +
        (∫ x in (-s)..R, (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_s.intervalIntegrable _ _) (hcont_s.intervalIntegrable _ _)).symm
    have hsplit2 : (∫ x in (-s)..R, (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) =
        (∫ x in (-s)..s, (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) +
        (∫ x in s..R, (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_s.intervalIntegrable _ _) (hcont_s.intervalIntegrable _ _)).symm
    have hzero1 : (∫ x in (-R)..(-s), (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) = 0 := by
      apply integral_eq_zero_on_uIcc
      intro x hx; rw [uIcc_of_le (by linarith [hs.2])] at hx
      have hle : s ^ 2 - x ^ 2 ≤ 0 := by nlinarith [hs.1, hx.2]
      simp [max_eq_left hle]
    have hzero2 : (∫ x in s..R, (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) = 0 := by
      apply integral_eq_zero_on_uIcc
      intro x hx; rw [uIcc_of_le hs.2] at hx
      have hle : s ^ 2 - x ^ 2 ≤ 0 := by nlinarith [hs.1, hx.1]
      simp [max_eq_left hle]
    rw [hsplit1, hsplit2, hzero1, hzero2, zero_add, add_zero]
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp
    · have hsub := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := Real.pi)
        (g := fun x : ℝ => (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x)
        (f := fun θ : ℝ => s * Real.cos θ) (f' := fun θ => -(s * Real.sin θ))
        (fun θ _ => by
          have h := (Real.hasDerivAt_cos θ).const_mul s
          convert h using 1; ring)
        (continuous_const.mul Real.continuous_sin).neg.continuousOn
        hcont_s
      rw [Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one, intervalIntegral.integral_symm (-s) s] at hsub
      have hneg : (∫ x in (-s)..s, (3 * s * Real.sqrt (max 0 (s ^ 2 - x ^ 2))) * F x) =
          ∫ θ in (0 : ℝ)..Real.pi,
            (3 * s * Real.sqrt (max 0 (s ^ 2 - (s * Real.cos θ) ^ 2))) * F (s * Real.cos θ) *
              (s * Real.sin θ) := by
        have h1 : (∫ θ in (0 : ℝ)..Real.pi,
            (3 * s * Real.sqrt (max 0 (s ^ 2 - (s * Real.cos θ) ^ 2))) * F (s * Real.cos θ) *
              -(s * Real.sin θ)) =
            -(∫ θ in (0 : ℝ)..Real.pi,
              (3 * s * Real.sqrt (max 0 (s ^ 2 - (s * Real.cos θ) ^ 2))) * F (s * Real.cos θ) *
                (s * Real.sin θ)) := by
          rw [← intervalIntegral.integral_neg]
          apply intervalIntegral.integral_congr; intro θ _; ring
        simp only [Function.comp_def] at hsub
        linarith
      rw [hneg]
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
          (3 * s * Real.sqrt (max 0 (s ^ 2 - (s * Real.cos θ) ^ 2))) * F (s * Real.cos θ) *
            (s * Real.sin θ)) =
          3 * s ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (s * Real.cos θ) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro θ hθ
        dsimp only
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
        have h1 : s ^ 2 - (s * Real.cos θ) ^ 2 = (s * Real.sin θ) ^ 2 := by
          linear_combination -(s ^ 2) * Real.sin_sq_add_cos_sq θ
        rw [h1, max_eq_right (sq_nonneg _), Real.sqrt_sq (mul_nonneg hs_pos.le hsin_nn)]
        ring
      rw [hcongr]; ring
  have hL_cont_integrand : Continuous (fun r : ℝ =>
      r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (r * Real.cos θ)) := by
    have hinner : Continuous (fun r : ℝ =>
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (r * Real.cos θ)) := by
      refine continuous_iff_continuousAt.mpr fun r₀ => ?_
      have hcont2 : Continuous (fun p : ℝ × ℝ => Real.sin p.2 ^ 2 * F (p.1 * Real.cos p.2)) := by
        fun_prop
      have hcomp : IsCompact (Icc (r₀ - 1) (r₀ + 1) ×ˢ Icc (0 : ℝ) Real.pi) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn
        (⟨(r₀, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩) hcont2.norm.continuousOn
      exact (intervalIntegral.continuousAt_of_dominated_interval (a := (0 : ℝ)) (b := Real.pi)
        (F := fun r θ => Real.sin θ ^ 2 * F (r * Real.cos θ))
        (bound := fun _ => ‖Real.sin p₀.2 ^ 2 * F (p₀.1 * Real.cos p₀.2)‖)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds r₀ one_pos) fun r _ =>
          (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds r₀ one_pos) fun r hr =>
          Eventually.of_forall fun θ hθ => by
            rw [uIoc_of_le Real.pi_pos.le] at hθ
            rw [Metric.mem_ball, Real.dist_eq] at hr
            have hr' : r ∈ Icc (r₀ - 1) (r₀ + 1) := by
              have := abs_lt.mp hr; exact ⟨by linarith, by linarith⟩
            exact hp₀ (a := (r, θ)) ⟨hr', ⟨hθ.1.le, hθ.2⟩⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun θ _ =>
          (hcont2.comp (continuous_id.prodMk continuous_const)).continuousAt))
    exact (continuous_id.pow 3).mul hinner
  have hL_deriv : ∀ s : ℝ,
      HasDerivAt L (s ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * F (s * Real.cos θ)) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hL_cont_integrand.intervalIntegrable _ _)
      (hL_cont_integrand.stronglyMeasurableAtFilter volume (𝓝 s)) hL_cont_integrand.continuousAt
  have hzero_int : (∫ _t in (0 : ℝ)..R, (0 : ℝ)) = (L R - Gext R) - (L 0 - Gext 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [uIcc_of_le hR] at ht
        have hd := (hL_deriv t).sub (hGext_deriv t ht)
        rwa [sub_self] at hd)
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hL0, hGext_eq 0 ⟨le_rfl, hR⟩, hG0, hGext_eq R ⟨hR, le_rfl⟩] at hzero_int
  dsimp only [L, G] at hzero_int
  linarith

end PolarHalfDisc

/-! ## Section 2: Exact 3D Spherical-Box Divergence Identity & `R ↑ 1` Beckmann Bound -/

section SphericalBoxBeckmann

def beckmannAr (κ φ₀ r θ φ : ℝ) : ℝ :=
  let x := r * Real.cos θ
  r ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
    (Real.cos φ₀ * (su2BeckmannA κ x * Real.cos θ + su2BeckmannB κ x * r * Real.sin θ ^ 2) +
      Real.sin φ₀ * Real.exp (κ * x) * Real.sin θ * Real.cos φ)

def beckmannAθ (κ φ₀ r θ φ : ℝ) : ℝ :=
  let x := r * Real.cos θ
  r ^ 2 * Real.sin θ ^ 2 * Real.sin φ *
    (Real.cos φ₀ * (-su2BeckmannA κ x * Real.sin θ + su2BeckmannB κ x * r * Real.sin θ * Real.cos θ) +
      Real.sin φ₀ * Real.exp (κ * x) * Real.cos θ * Real.cos φ)

def beckmannAφ (κ φ₀ r θ φ : ℝ) : ℝ :=
  -(r ^ 2 * Real.sin θ * Real.sin φ ^ 2 * Real.exp (κ * (r * Real.cos θ)) * Real.sin φ₀)

def beckmannBDeriv (κ x : ℝ) : ℝ :=
  ((Real.exp (κ * x) + (x - su2MeanCos κ) * (Real.exp (κ * x) * κ) -
    (su2BeckmannA κ x + x * (-(3 * su2BeckmannB κ x)))) * (1 - x ^ 2) -
    ((x - su2MeanCos κ) * Real.exp (κ * x) - x * su2BeckmannA κ x) * (-(2 * x))) /
    (1 - x ^ 2) ^ 2

def beckmannArDerivR (κ φ₀ r θ φ : ℝ) : ℝ :=
  let x := r * Real.cos θ
  let b' := beckmannBDeriv κ x
  3 * r ^ 2 * Real.sin θ ^ 2 * Real.sin φ *
    (Real.cos φ₀ * (su2BeckmannA κ x * Real.cos θ + su2BeckmannB κ x * r * Real.sin θ ^ 2) +
      Real.sin φ₀ * Real.exp (κ * x) * Real.sin θ * Real.cos φ) +
  r ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
    (Real.cos φ₀ * ((-(3 * su2BeckmannB κ x) * Real.cos θ) * Real.cos θ +
      ((b' * Real.cos θ) * r + su2BeckmannB κ x * 1) * Real.sin θ ^ 2) +
      Real.sin φ₀ * (Real.exp (κ * x) * (κ * Real.cos θ)) * Real.sin θ * Real.cos φ)

def beckmannAθDerivθ (κ φ₀ r θ φ : ℝ) : ℝ :=
  let x := r * Real.cos θ
  let b' := beckmannBDeriv κ x
  r ^ 2 * (2 * Real.sin θ * Real.cos θ) * Real.sin φ *
    (Real.cos φ₀ * (-su2BeckmannA κ x * Real.sin θ + su2BeckmannB κ x * r * Real.sin θ * Real.cos θ) +
      Real.sin φ₀ * Real.exp (κ * x) * Real.cos θ * Real.cos φ) +
  r ^ 2 * Real.sin θ ^ 2 * Real.sin φ *
    (Real.cos φ₀ * (((-(-(3 * su2BeckmannB κ x) * -(r * Real.sin θ))) * Real.sin θ +
        (-su2BeckmannA κ x) * Real.cos θ) +
      (((b' * -(r * Real.sin θ) * r) * Real.sin θ + (su2BeckmannB κ x * r) * Real.cos θ) * Real.cos θ +
        (su2BeckmannB κ x * r * Real.sin θ) * (-Real.sin θ))) +
      (((Real.sin φ₀ * (Real.exp (κ * x) * (κ * -(r * Real.sin θ)))) * Real.cos θ +
        (Real.sin φ₀ * Real.exp (κ * x)) * (-Real.sin θ)) * Real.cos φ))

def beckmannAφDerivφ (κ φ₀ r θ φ : ℝ) : ℝ :=
  -(r ^ 2 * Real.sin θ * (2 * Real.sin φ * Real.cos φ) * Real.exp (κ * (r * Real.cos θ)) * Real.sin φ₀)

private lemma hasDerivAt_su2BeckmannB {κ x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (su2BeckmannB κ) (beckmannBDeriv κ x) x := by
  have h1 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hdA := (su2Beckmann_div_free (κ := κ) hx1 hx2).1
  have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * x) * κ) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul κ).exp
  have hd_num1 : HasDerivAt (fun t : ℝ => (t - su2MeanCos κ) * Real.exp (κ * t))
      (1 * Real.exp (κ * x) + (x - su2MeanCos κ) * (Real.exp (κ * x) * κ)) x :=
    ((hasDerivAt_id x).sub_const _).mul hd_exp
  have hd_num2 : HasDerivAt (fun t : ℝ => t * su2BeckmannA κ t)
      (1 * su2BeckmannA κ x + x * (-(3 * su2BeckmannB κ x))) x :=
    (hasDerivAt_id x).mul hdA
  have hd_den : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    have h := (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    convert h using 1; ring
  change HasDerivAt
    (fun t => ((t - su2MeanCos κ) * Real.exp (κ * t) - t * su2BeckmannA κ t) / (1 - t ^ 2))
    (beckmannBDeriv κ x) x
  unfold beckmannBDeriv
  convert (hd_num1.sub hd_num2).div hd_den h1 using 1
  simp only [Pi.sub_apply]
  ring

private lemma continuousOn_su2BeckmannA (κ : ℝ) : ContinuousOn (su2BeckmannA κ) (Ioo (-1 : ℝ) 1) :=
  fun _ hx => ((su2Beckmann_div_free (κ := κ) hx.1 hx.2).1.continuousAt).continuousWithinAt

private lemma continuousOn_su2BeckmannB (κ : ℝ) : ContinuousOn (su2BeckmannB κ) (Ioo (-1 : ℝ) 1) :=
  fun _ hx => ((hasDerivAt_su2BeckmannB (κ := κ) hx.1 hx.2).continuousAt).continuousWithinAt

private lemma continuousOn_beckmannBDeriv (κ : ℝ) : ContinuousOn (beckmannBDeriv κ) (Ioo (-1 : ℝ) 1) := by
  unfold beckmannBDeriv
  refine ContinuousOn.div ?_ ?_ (fun x hx => pow_ne_zero 2 (by nlinarith [hx.1, hx.2]))
  · exact (((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.add
      (((continuous_id.sub continuous_const).continuousOn).mul
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn))).sub
      ((continuousOn_su2BeckmannA κ).add
        (continuous_id.continuousOn.mul ((continuousOn_su2BeckmannB κ).const_mul 3).neg))).mul
      (continuous_const.sub (continuous_id.pow 2)).continuousOn).sub
      (((((continuous_id.sub continuous_const).continuousOn).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub
        (continuous_id.continuousOn.mul (continuousOn_su2BeckmannA κ))).mul
        ((continuous_const.mul continuous_id).neg).continuousOn))
  · exact ((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousOn

theorem beckmann_spherical_div_free (κ φ₀ : ℝ) {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) (θ φ : ℝ) :
    HasDerivAt (fun s => beckmannAr κ φ₀ s θ φ) (beckmannArDerivR κ φ₀ r θ φ) r ∧
    HasDerivAt (fun t => beckmannAθ κ φ₀ r t φ) (beckmannAθDerivθ κ φ₀ r θ φ) θ ∧
    HasDerivAt (fun u => beckmannAφ κ φ₀ r θ u) (beckmannAφDerivφ κ φ₀ r θ φ) φ ∧
    beckmannArDerivR κ φ₀ r θ φ + beckmannAθDerivθ κ φ₀ r θ φ + beckmannAφDerivφ κ φ₀ r θ φ = 0 := by
  set x := r * Real.cos θ
  have habs : |x| < 1 := by
    dsimp only [x]
    rw [abs_mul]
    have hr_lt : |r| < 1 := abs_lt.mpr ⟨hr1, hr2⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one θ)) hr_lt
  have hx1 : -1 < x := (abs_lt.mp habs).1
  have hx2 : x < 1 := (abs_lt.mp habs).2
  have hdA := (su2Beckmann_div_free (κ := κ) hx1 hx2).1
  have hdB : HasDerivAt (su2BeckmannB κ) (beckmannBDeriv κ x) x :=
    hasDerivAt_su2BeckmannB (κ := κ) hx1 hx2
  have hdr_x : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
  have hdr_A := hdA.comp r hdr_x
  have hdr_B := hdB.comp r hdr_x
  have hdr_exp : HasDerivAt (fun s => Real.exp (κ * (s * Real.cos θ)))
      (Real.exp (κ * x) * (κ * Real.cos θ)) r := by
    simpa [mul_comm, mul_assoc] using (hdr_x.const_mul κ).exp
  have hdr_in := (((hdr_A.mul_const (Real.cos θ)).add
    ((hdr_B.mul (hasDerivAt_id r)).mul_const (Real.sin θ ^ 2))).const_mul (Real.cos φ₀)).add
    (((hdr_exp.const_mul (Real.sin φ₀)).mul_const (Real.sin θ)).mul_const (Real.cos φ))
  have hdr_pre : HasDerivAt (fun s => s ^ 3 * Real.sin θ ^ 2 * Real.sin φ)
      (3 * r ^ 2 * Real.sin θ ^ 2 * Real.sin φ) r := by
    have h := ((hasDerivAt_pow 3 r).mul_const (Real.sin θ ^ 2)).mul_const (Real.sin φ)
    simpa [Nat.cast_ofNat] using h
  have hdr : HasDerivAt (fun s => beckmannAr κ φ₀ s θ φ) (beckmannArDerivR κ φ₀ r θ φ) r := by
    unfold beckmannAr beckmannArDerivR; exact hdr_pre.mul hdr_in
  have hdθ_x : HasDerivAt (fun t => r * Real.cos t) (-(r * Real.sin θ)) θ := by
    have h := (Real.hasDerivAt_cos θ).const_mul r; convert h using 1; ring
  have hdθ_A := hdA.comp θ hdθ_x
  have hdθ_B := hdB.comp θ hdθ_x
  have hdθ_exp : HasDerivAt (fun t => Real.exp (κ * (r * Real.cos t)))
      (Real.exp (κ * x) * (κ * -(r * Real.sin θ))) θ := by
    simpa [mul_comm, mul_assoc] using (hdθ_x.const_mul κ).exp
  have hdθ_t1 := (hdθ_A.neg).mul (Real.hasDerivAt_sin θ)
  have hdθ_t2 := ((hdθ_B.mul_const r).mul (Real.hasDerivAt_sin θ)).mul (Real.hasDerivAt_cos θ)
  have hdθ_t3 := ((hdθ_exp.const_mul (Real.sin φ₀)).mul (Real.hasDerivAt_cos θ)).mul_const (Real.cos φ)
  have hdθ_in := ((hdθ_t1.add hdθ_t2).const_mul (Real.cos φ₀)).add hdθ_t3
  have hdθ_pre : HasDerivAt (fun t => r ^ 2 * Real.sin t ^ 2 * Real.sin φ)
      (r ^ 2 * (2 * Real.sin θ * Real.cos θ) * Real.sin φ) θ := by
    have h := (((Real.hasDerivAt_sin θ).pow 2).const_mul (r ^ 2)).mul_const (Real.sin φ)
    convert h using 1; ring
  have hdθ : HasDerivAt (fun t => beckmannAθ κ φ₀ r t φ) (beckmannAθDerivθ κ φ₀ r θ φ) θ := by
    unfold beckmannAθ beckmannAθDerivθ; exact hdθ_pre.mul hdθ_in
  have hdφ : HasDerivAt (fun u => beckmannAφ κ φ₀ r θ u) (beckmannAφDerivφ κ φ₀ r θ φ) φ := by
    unfold beckmannAφ beckmannAφDerivφ
    have h := (((((Real.hasDerivAt_sin φ).pow 2).const_mul (r ^ 2 * Real.sin θ)).mul_const
      (Real.exp (κ * x))).mul_const (Real.sin φ₀)).neg
    convert h using 1; ring
  refine ⟨hdr, hdθ, hdφ, ?_⟩
  unfold beckmannArDerivR beckmannAθDerivθ beckmannAφDerivφ
  linear_combination
    2 * r ^ 2 * Real.sin θ * Real.sin φ * Real.cos φ * Real.sin φ₀ * Real.exp (κ * (r * Real.cos θ)) *
      Real.sin_sq_add_cos_sq θ

private lemma mul_cos_mem_Ioo {R : ℝ} (hR1 : R < 1) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (θ : ℝ) :
    r * Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
  have hc1 := Real.neg_one_le_cos θ
  have hc2 := Real.cos_le_one θ
  exact ⟨by nlinarith, by nlinarith⟩

/-- Continuity of `beckmannAr`, `beckmannAθ`, `beckmannAφ` and their derivatives on `[0, R] × [0, π] × [0, π]`. -/
private lemma continuousOn_beckmann_box (κ φ₀ : ℝ) {R : ℝ} (_hR0 : 0 ≤ R) (hR1 : R < 1) :
    let B : Set ((ℝ × ℝ) × ℝ) := (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => beckmannAr κ φ₀ p.1.1 p.1.2 p.2) B ∧
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => beckmannAθ κ φ₀ p.1.1 p.1.2 p.2) B ∧
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => beckmannAφ κ φ₀ p.1.1 p.1.2 p.2) B ∧
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => beckmannArDerivR κ φ₀ p.1.1 p.1.2 p.2) B ∧
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => beckmannAθDerivθ κ φ₀ p.1.1 p.1.2 p.2) B ∧
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => beckmannAφDerivφ κ φ₀ p.1.1 p.1.2 p.2) B := by
  intro B
  have hmaps : MapsTo (fun p : (ℝ × ℝ) × ℝ => p.1.1 * Real.cos p.1.2) B (Ioo (-1 : ℝ) 1) :=
    fun p hp => mul_cos_mem_Ioo hR1 hp.1.1.1 hp.1.1.2 p.1.2
  have hx_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 * Real.cos p.1.2) := by fun_prop
  have hA : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => su2BeckmannA κ (p.1.1 * Real.cos p.1.2)) B :=
    (continuousOn_su2BeckmannA κ).comp hx_cont.continuousOn hmaps
  have hB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => su2BeckmannB κ (p.1.1 * Real.cos p.1.2)) B :=
    (continuousOn_su2BeckmannB κ).comp hx_cont.continuousOn hmaps
  have hB' : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => beckmannBDeriv κ (p.1.1 * Real.cos p.1.2)) B :=
    (continuousOn_beckmannBDeriv κ).comp hx_cont.continuousOn hmaps
  have hr : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.1.1) B := (continuous_fst.comp continuous_fst).continuousOn
  have hsθ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Real.sin p.1.2) B := (by fun_prop : Continuous _).continuousOn
  have hcθ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Real.cos p.1.2) B := (by fun_prop : Continuous _).continuousOn
  have hsφ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Real.sin p.2) B := (by fun_prop : Continuous _).continuousOn
  have hcφ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Real.cos p.2) B := (by fun_prop : Continuous _).continuousOn
  have hexp : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (κ * (p.1.1 * Real.cos p.1.2))) B :=
    (by fun_prop : Continuous _).continuousOn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold beckmannAr
    exact ((((hr.pow 3).mul (hsθ.pow 2)).mul hsφ).mul
      ((((hA.mul hcθ).add ((hB.mul hr).mul (hsθ.pow 2))).const_mul _).add
        (((hexp.const_mul _).mul hsθ).mul hcφ)))
  · unfold beckmannAθ
    exact ((((hr.pow 2).mul (hsθ.pow 2)).mul hsφ).mul
      ((((hA.neg.mul hsθ).add (((hB.mul hr).mul hsθ).mul hcθ)).const_mul _).add
        (((hexp.const_mul _).mul hcθ).mul hcφ)))
  · unfold beckmannAφ
    exact ((((((hr.pow 2).mul hsθ).mul (hsφ.pow 2)).mul hexp).mul continuousOn_const).neg)
  · unfold beckmannArDerivR
    refine ContinuousOn.add ?_ ?_
    · exact (((((hr.pow 2).const_mul 3).mul (hsθ.pow 2)).mul hsφ).mul
        ((((hA.mul hcθ).add ((hB.mul hr).mul (hsθ.pow 2))).const_mul _).add
          (((hexp.const_mul _).mul hsθ).mul hcφ)))
    · exact ((((hr.pow 3).mul (hsθ.pow 2)).mul hsφ).mul
        ((((((hB.const_mul 3).neg.mul hcθ).mul hcθ).add
          ((((hB'.mul hcθ).mul hr).add (hB.mul continuousOn_const)).mul (hsθ.pow 2))).const_mul _).add
          ((((hexp.mul (hcθ.const_mul κ)).const_mul _).mul hsθ).mul hcφ)))
  · unfold beckmannAθDerivθ
    refine ContinuousOn.add ?_ ?_
    · exact ((((hr.pow 2).mul ((hsθ.const_mul 2).mul hcθ)).mul hsφ).mul
        ((((hA.neg.mul hsθ).add (((hB.mul hr).mul hsθ).mul hcθ)).const_mul _).add
          (((hexp.const_mul _).mul hcθ).mul hcφ)))
    · exact ((((hr.pow 2).mul (hsθ.pow 2)).mul hsφ).mul
        (((((((hB.const_mul 3).neg.mul (hr.mul hsθ).neg).neg.mul hsθ).add
            (hA.neg.mul hcθ)).add
          (((((hB'.mul (hr.mul hsθ).neg).mul hr).mul hsθ).add
            ((hB.mul hr).mul hcθ)).mul hcθ |>.add
            (((hB.mul hr).mul hsθ).mul hsθ.neg))).const_mul _).add
          (((((hexp.mul ((hr.mul hsθ).neg.const_mul κ)).const_mul _).mul hcθ).add
            ((hexp.const_mul _).mul hsθ.neg)).mul hcφ)))
  · unfold beckmannAφDerivφ
    exact ((((((hr.pow 2).mul hsθ).mul ((hsφ.const_mul 2).mul hcφ)).mul hexp).mul continuousOn_const).neg)

private lemma continuousOn_box_φ {R : ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi))
    {r θ : ℝ} (hr : r ∈ Icc (0 : ℝ) R) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    ContinuousOn (fun φ => G r θ φ) (Icc (0 : ℝ) Real.pi) :=
  hG.comp ((continuousOn_const (c := (r, θ))).prodMk continuousOn_id)
    (fun _φ hφ => ⟨⟨hr, hθ⟩, hφ⟩)

private lemma intervalIntegrable_box_φ {R : ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi))
    {r θ : ℝ} (hr : r ∈ Icc (0 : ℝ) R) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    IntervalIntegrable (fun φ => G r θ φ) volume 0 Real.pi :=
  (continuousOn_box_φ hG hr hθ).intervalIntegrable_of_Icc Real.pi_pos.le

private lemma continuousOn_box_θφ {R : ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    ContinuousOn (fun p : ℝ × ℝ => G r p.1 p.2) (Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi) :=
  hG.comp (((continuousOn_const (c := r)).prodMk continuousOn_fst).prodMk continuousOn_snd)
    (fun _p hp => ⟨⟨hr, hp.1⟩, hp.2⟩)

private lemma continuousOn_box_int_φ {R : ℝ} (hR0 : 0 ≤ R) {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ φ in (0 : ℝ)..Real.pi, G p.1 p.2 φ)
      (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) := by
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  have huc := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * Real.pi)) (by positivity)
  refine ⟨δ, hδ_pos, fun p hp hdist => ?_⟩
  rw [Real.dist_eq]
  have hi1 := intervalIntegrable_box_φ hG hp.1 hp.2
  have hi2 := intervalIntegrable_box_φ hG hp₀.1 hp₀.2
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hle : |∫ φ in (0 : ℝ)..Real.pi, (G p.1 p.2 φ - G p₀.1 p₀.2 φ)| ≤ (ε / (2 * Real.pi)) * Real.pi := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    have h2 : (∫ φ in (0 : ℝ)..Real.pi, |G p.1 p.2 φ - G p₀.1 p₀.2 φ|) ≤
        ∫ _ in (0 : ℝ)..Real.pi, (ε / (2 * Real.pi)) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le (hi1.sub hi2).abs intervalIntegrable_const ?_
      intro φ hφ
      have hdp : dist (p, φ) (p₀, φ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have := hδ (p, φ) ⟨hp, hφ⟩ (p₀, φ) ⟨hp₀, hφ⟩ hdp
      rw [Real.dist_eq] at this; exact this.le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2; linarith
  have heq : (ε / (2 * Real.pi)) * Real.pi = ε / 2 := by field_simp [Real.pi_ne_zero]
  have _ := hR0
  linarith

private lemma intervalIntegrable_box_outer {R : ℝ} (hR0 : 0 ≤ R) {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi)) :
    IntervalIntegrable (fun r => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, G r θ φ) volume 0 R :=
  (continuousOn_Icc_intervalIntegral Real.pi_pos.le hR0 (continuousOn_box_int_φ hR0 hG)).intervalIntegrable_of_Icc hR0

private lemma intervalIntegrable_box_mid {R : ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..Real.pi, G r θ φ) volume 0 Real.pi :=
  (continuousOn_Icc_intervalIntegral Real.pi_pos.le Real.pi_pos.le
    (continuousOn_box_θφ hG hr)).intervalIntegrable_of_Icc Real.pi_pos.le

private lemma hasDerivAt_comp3 {h hx hy hρ : ℝ → ℝ → ℝ → ℝ}
    (hhx_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hx p.1.1 p.1.2 p.2))
    (hhy_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hy p.1.1 p.1.2 p.2))
    (hd_x : ∀ x y ρ, HasDerivAt (fun s => h s y ρ) (hx x y ρ) x)
    (hd_y : ∀ x y ρ, HasDerivAt (fun s => h x s ρ) (hy x y ρ) y)
    (hd_ρ : ∀ x y ρ, HasDerivAt (fun s => h x y s) (hρ x y ρ) ρ)
    (γx γy γρ : ℝ → ℝ) (γx' γy' γρ' t : ℝ)
    (hgx : HasDerivAt γx γx' t) (hgy : HasDerivAt γy γy' t) (hgρ : HasDerivAt γρ γρ' t) :
    HasDerivAt (fun s => h (γx s) (γy s) (γρ s))
      (hx (γx t) (γy t) (γρ t) * γx' + hy (γx t) (γy t) (γρ t) * γy' +
        hρ (γx t) (γy t) (γρ t) * γρ') t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hshift : Tendsto (fun s : ℝ => t + s) (𝓝[≠] 0) (𝓝 t) := by
    simpa using ((show Continuous (fun s : ℝ => t + s) by fun_prop).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hstep1 : Tendsto (fun s : ℝ => s⁻¹ * (h (γx (t + s)) (γy (t + s)) (γρ (t + s)) -
      h (γx t) (γy (t + s)) (γρ (t + s)))) (𝓝[≠] 0) (𝓝 (hx (γx t) (γy t) (γρ t) * γx')) := by
    have hcont_at : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => hx p.1.1 p.1.2 p.2) ((γx t, γy t), γρ t) :=
      hhx_cont.continuousAt
    have hslope_x : Tendsto (fun s => s⁻¹ * (γx (t + s) - γx t)) (𝓝[≠] 0) (𝓝 γx') := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hgx
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK : 0 < |γx'| + 1 := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_at (ε / (2 * (|γx'| + 1))) (by positivity)
    have ev1 : ∀ᶠ s in 𝓝[≠] 0, dist (γx (t + s)) (γx t) < δ₁ :=
      (hgx.continuousAt.tendsto.comp hshift) (Metric.ball_mem_nhds _ hδ₁_pos)
    have ev2 : ∀ᶠ s in 𝓝[≠] 0, dist (γy (t + s)) (γy t) < δ₁ :=
      (hgy.continuousAt.tendsto.comp hshift) (Metric.ball_mem_nhds _ hδ₁_pos)
    have ev3 : ∀ᶠ s in 𝓝[≠] 0, dist (γρ (t + s)) (γρ t) < δ₁ :=
      (hgρ.continuousAt.tendsto.comp hshift) (Metric.ball_mem_nhds _ hδ₁_pos)
    have ev4 : ∀ᶠ s in 𝓝[≠] 0, |s⁻¹ * (γx (t + s) - γx t)| < |γx'| + 1 := by
      filter_upwards [hslope_x (Metric.ball_mem_nhds γx' one_pos)] with s hs
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub (s⁻¹ * (γx (t + s) - γx t)) γx']
    have ev5 : ∀ᶠ s in 𝓝[≠] 0, |hx (γx t) (γy t) (γρ t)| * |s⁻¹ * (γx (t + s) - γx t) - γx'| < ε / 2 := by
      have hpos : 0 < |hx (γx t) (γy t) (γρ t)| + 1 := by positivity
      filter_upwards [hslope_x (Metric.ball_mem_nhds γx' (show 0 < ε / (2 * (|hx (γx t) (γy t) (γρ t)| + 1)) by positivity))] with s hs
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hs
      have hmul := mul_lt_mul_of_pos_left hs hpos
      have hr : (|hx (γx t) (γy t) (γρ t)| + 1) * (ε / (2 * (|hx (γx t) (γy t) (γρ t)| + 1))) = ε / 2 := by
        field_simp [hpos.ne']
      nlinarith [abs_nonneg (s⁻¹ * (γx (t + s) - γx t) - γx')]
    filter_upwards [ev1, ev2, ev3, ev4, ev5] with s hs1 hs2 hs3 hs4 hs5
    rw [Real.dist_eq]
    have hmvt : ∃ ξ ∈ uIcc (γx t) (γx (t + s)),
        h (γx (t + s)) (γy (t + s)) (γρ (t + s)) - h (γx t) (γy (t + s)) (γρ (t + s)) =
          hx ξ (γy (t + s)) (γρ (t + s)) * (γx (t + s) - γx t) := by
      rcases lt_trichotomy (γx t) (γx (t + s)) with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => h u (γy (t + s)) (γρ (t + s)))
          (fun u => hx u (γy (t + s)) (γρ (t + s))) hlt
          (fun u _ => (hd_x u _ _).continuousAt.continuousWithinAt) (fun u _ => hd_x u _ _)
        refine ⟨ξ, by rw [uIcc_of_le hlt.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith
      · exact ⟨γx t, left_mem_uIcc, by rw [heq]; ring⟩
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => h u (γy (t + s)) (γρ (t + s)))
          (fun u => hx u (γy (t + s)) (γρ (t + s))) hgt
          (fun u _ => (hd_x u _ _).continuousAt.continuousWithinAt) (fun u _ => hd_x u _ _)
        refine ⟨ξ, by rw [uIcc_of_ge hgt.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope; linarith
    obtain ⟨ξ, hξ, hdiff⟩ := hmvt
    have hdist_ξ : dist ξ (γx t) < δ₁ := by
      rw [Real.dist_eq] at hs1 ⊢
      rcases le_total (γx t) (γx (t + s)) with hle | hle
      · rw [uIcc_of_le hle] at hξ; rw [abs_of_nonneg (sub_nonneg.mpr hξ.1)]
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hs1; linarith [hξ.2]
      · rw [uIcc_of_ge hle] at hξ; rw [abs_of_nonpos (sub_nonpos.mpr hξ.2)]
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hs1; linarith [hξ.1]
    have hhx_close := hδ₁ (show dist ((ξ, γy (t + s)), γρ (t + s)) ((γx t, γy t), γρ t) < δ₁ by
      simp only [Prod.dist_eq, max_lt_iff]; exact ⟨⟨hdist_ξ, hs2⟩, hs3⟩)
    rw [Real.dist_eq] at hhx_close
    rw [hdiff]
    have hsplit : s⁻¹ * (hx ξ (γy (t + s)) (γρ (t + s)) * (γx (t + s) - γx t)) - hx (γx t) (γy t) (γρ t) * γx' =
        (hx ξ (γy (t + s)) (γρ (t + s)) - hx (γx t) (γy t) (γρ t)) * (s⁻¹ * (γx (t + s) - γx t)) +
        hx (γx t) (γy t) (γρ t) * (s⁻¹ * (γx (t + s) - γx t) - γx') := by ring
    rw [hsplit]
    have h1 : |(hx ξ (γy (t + s)) (γρ (t + s)) - hx (γx t) (γy t) (γρ t)) * (s⁻¹ * (γx (t + s) - γx t))| < ε / 2 := by
      rw [abs_mul]
      have hlt := mul_lt_mul'' hhx_close hs4 (abs_nonneg _) (abs_nonneg _)
      have hr : (ε / (2 * (|γx'| + 1))) * (|γx'| + 1) = ε / 2 := by field_simp [hK.ne']
      linarith
    calc _ ≤ |(hx ξ (γy (t + s)) (γρ (t + s)) - hx (γx t) (γy t) (γρ t)) * (s⁻¹ * (γx (t + s) - γx t))| +
            |hx (γx t) (γy t) (γρ t) * (s⁻¹ * (γx (t + s) - γx t) - γx')| := abs_add_le _ _
      _ = |(hx ξ (γy (t + s)) (γρ (t + s)) - hx (γx t) (γy t) (γρ t)) * (s⁻¹ * (γx (t + s) - γx t))| +
            |hx (γx t) (γy t) (γρ t)| * |s⁻¹ * (γx (t + s) - γx t) - γx'| := by congr 1; exact abs_mul _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 hs5
      _ = ε := by ring
  have hstep2 : Tendsto (fun s : ℝ => s⁻¹ * (h (γx t) (γy (t + s)) (γρ (t + s)) -
      h (γx t) (γy t) (γρ (t + s)))) (𝓝[≠] 0) (𝓝 (hy (γx t) (γy t) (γρ t) * γy')) := by
    have hcont_at : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => hy p.1.1 p.1.2 p.2) ((γx t, γy t), γρ t) :=
      hhy_cont.continuousAt
    have hslope_y : Tendsto (fun s => s⁻¹ * (γy (t + s) - γy t)) (𝓝[≠] 0) (𝓝 γy') := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hgy
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK : 0 < |γy'| + 1 := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_at (ε / (2 * (|γy'| + 1))) (by positivity)
    have ev2 : ∀ᶠ s in 𝓝[≠] 0, dist (γy (t + s)) (γy t) < δ₁ :=
      (hgy.continuousAt.tendsto.comp hshift) (Metric.ball_mem_nhds _ hδ₁_pos)
    have ev3 : ∀ᶠ s in 𝓝[≠] 0, dist (γρ (t + s)) (γρ t) < δ₁ :=
      (hgρ.continuousAt.tendsto.comp hshift) (Metric.ball_mem_nhds _ hδ₁_pos)
    have ev4 : ∀ᶠ s in 𝓝[≠] 0, |s⁻¹ * (γy (t + s) - γy t)| < |γy'| + 1 := by
      filter_upwards [hslope_y (Metric.ball_mem_nhds γy' one_pos)] with s hs
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub (s⁻¹ * (γy (t + s) - γy t)) γy']
    have ev5 : ∀ᶠ s in 𝓝[≠] 0, |hy (γx t) (γy t) (γρ t)| * |s⁻¹ * (γy (t + s) - γy t) - γy'| < ε / 2 := by
      have hpos : 0 < |hy (γx t) (γy t) (γρ t)| + 1 := by positivity
      filter_upwards [hslope_y (Metric.ball_mem_nhds γy' (show 0 < ε / (2 * (|hy (γx t) (γy t) (γρ t)| + 1)) by positivity))] with s hs
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hs
      have hmul := mul_lt_mul_of_pos_left hs hpos
      have hr : (|hy (γx t) (γy t) (γρ t)| + 1) * (ε / (2 * (|hy (γx t) (γy t) (γρ t)| + 1))) = ε / 2 := by
        field_simp [hpos.ne']
      nlinarith [abs_nonneg (s⁻¹ * (γy (t + s) - γy t) - γy')]
    filter_upwards [ev2, ev3, ev4, ev5] with s hs2 hs3 hs4 hs5
    rw [Real.dist_eq]
    have hmvt : ∃ ξ ∈ uIcc (γy t) (γy (t + s)),
        h (γx t) (γy (t + s)) (γρ (t + s)) - h (γx t) (γy t) (γρ (t + s)) =
          hy (γx t) ξ (γρ (t + s)) * (γy (t + s) - γy t) := by
      rcases lt_trichotomy (γy t) (γy (t + s)) with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => h (γx t) u (γρ (t + s)))
          (fun u => hy (γx t) u (γρ (t + s))) hlt
          (fun u _ => (hd_y _ u _).continuousAt.continuousWithinAt) (fun u _ => hd_y _ u _)
        refine ⟨ξ, by rw [uIcc_of_le hlt.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith
      · exact ⟨γy t, left_mem_uIcc, by rw [heq]; ring⟩
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => h (γx t) u (γρ (t + s)))
          (fun u => hy (γx t) u (γρ (t + s))) hgt
          (fun u _ => (hd_y _ u _).continuousAt.continuousWithinAt) (fun u _ => hd_y _ u _)
        refine ⟨ξ, by rw [uIcc_of_ge hgt.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope; linarith
    obtain ⟨ξ, hξ, hdiff⟩ := hmvt
    have hdist_ξ : dist ξ (γy t) < δ₁ := by
      rw [Real.dist_eq] at hs2 ⊢
      rcases le_total (γy t) (γy (t + s)) with hle | hle
      · rw [uIcc_of_le hle] at hξ; rw [abs_of_nonneg (sub_nonneg.mpr hξ.1)]
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hs2; linarith [hξ.2]
      · rw [uIcc_of_ge hle] at hξ; rw [abs_of_nonpos (sub_nonpos.mpr hξ.2)]
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hs2; linarith [hξ.1]
    have hhy_close := hδ₁ (show dist ((γx t, ξ), γρ (t + s)) ((γx t, γy t), γρ t) < δ₁ by
      simp only [Prod.dist_eq, max_lt_iff, dist_self]; exact ⟨⟨hδ₁_pos, hdist_ξ⟩, hs3⟩)
    rw [Real.dist_eq] at hhy_close
    rw [hdiff]
    have hsplit : s⁻¹ * (hy (γx t) ξ (γρ (t + s)) * (γy (t + s) - γy t)) - hy (γx t) (γy t) (γρ t) * γy' =
        (hy (γx t) ξ (γρ (t + s)) - hy (γx t) (γy t) (γρ t)) * (s⁻¹ * (γy (t + s) - γy t)) +
        hy (γx t) (γy t) (γρ t) * (s⁻¹ * (γy (t + s) - γy t) - γy') := by ring
    rw [hsplit]
    have h1 : |(hy (γx t) ξ (γρ (t + s)) - hy (γx t) (γy t) (γρ t)) * (s⁻¹ * (γy (t + s) - γy t))| < ε / 2 := by
      rw [abs_mul]
      have hlt := mul_lt_mul'' hhy_close hs4 (abs_nonneg _) (abs_nonneg _)
      have hr : (ε / (2 * (|γy'| + 1))) * (|γy'| + 1) = ε / 2 := by field_simp [hK.ne']
      linarith
    calc _ ≤ |(hy (γx t) ξ (γρ (t + s)) - hy (γx t) (γy t) (γρ t)) * (s⁻¹ * (γy (t + s) - γy t))| +
            |hy (γx t) (γy t) (γρ t) * (s⁻¹ * (γy (t + s) - γy t) - γy')| := abs_add_le _ _
      _ = |(hy (γx t) ξ (γρ (t + s)) - hy (γx t) (γy t) (γρ t)) * (s⁻¹ * (γy (t + s) - γy t))| +
            |hy (γx t) (γy t) (γρ t)| * |s⁻¹ * (γy (t + s) - γy t) - γy'| := by congr 1; exact abs_mul _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 hs5
      _ = ε := by ring
  have hstep3 : Tendsto (fun s : ℝ => s⁻¹ * (h (γx t) (γy t) (γρ (t + s)) -
      h (γx t) (γy t) (γρ t))) (𝓝[≠] 0) (𝓝 (hρ (γx t) (γy t) (γρ t) * γρ')) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp ((hd_ρ (γx t) (γy t) (γρ t)).comp t hgρ)
  have hsum := (hstep1.add hstep2).add hstep3
  refine hsum.congr fun s => ?_
  simp only [smul_eq_mul]; ring

/-- **Exact Spherical-Box Integration-by-Parts Identity (`spherical_beckmann_box_ibp`)**:
For any `C¹` function `h(x, y, ρ)` on `ℝ³` with continuous partial derivatives `(hx, hy, hρ)`,
defining `H(r, θ, φ) = h(r cos θ, r sin θ cos φ, r sin θ sin φ)` and its spherical derivatives,
the boundary integral at `r = R ∈ (0, 1)` equals the 3D box pairing with `(A_r, A_θ, A_φ)`. -/
theorem spherical_beckmann_box_ibp (κ φ₀ : ℝ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (h hx hy hρ : ℝ → ℝ → ℝ → ℝ)
    (hh_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => h p.1.1 p.1.2 p.2))
    (hhx_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hx p.1.1 p.1.2 p.2))
    (hhy_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hy p.1.1 p.1.2 p.2))
    (hhρ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hρ p.1.1 p.1.2 p.2))
    (hd_x : ∀ x y ρ, HasDerivAt (fun s => h s y ρ) (hx x y ρ) x)
    (hd_y : ∀ x y ρ, HasDerivAt (fun s => h x s ρ) (hy x y ρ) y)
    (hd_ρ : ∀ x y ρ, HasDerivAt (fun s => h x y s) (hρ x y ρ) ρ) :
    let H := fun r θ φ => h (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ)
    let Hr := fun r θ φ =>
      hx (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * Real.cos θ +
      hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (Real.sin θ * Real.cos φ) +
      hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (Real.sin θ * Real.sin φ)
    let Hθ := fun r θ φ =>
      hx (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (-(r * Real.sin θ)) +
      hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.cos θ * Real.cos φ) +
      hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.cos θ * Real.sin φ)
    let Hφ := fun r θ φ =>
      hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (-(r * Real.sin θ * Real.sin φ)) +
      hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.sin θ * Real.cos φ)
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, H R θ φ * beckmannAr κ φ₀ R θ φ) =
    ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
      (Hr r θ φ * beckmannAr κ φ₀ r θ φ + Hθ r θ φ * beckmannAθ κ φ₀ r θ φ +
        Hφ r θ φ * beckmannAφ κ φ₀ r θ φ) := by
  intro H Hr Hθ Hφ
  have hchain := hasDerivAt_comp3 hhx_cont hhy_cont hd_x hd_y hd_ρ
  -- Spherical partial derivatives of `H`
  have hHr : ∀ r θ φ, HasDerivAt (fun s => H s θ φ) (Hr r θ φ) r := fun r θ φ => by
    have h1 : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) r := by
      simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
    have h2 : HasDerivAt (fun s => s * Real.sin θ * Real.cos φ) (Real.sin θ * Real.cos φ) r := by
      have := ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.cos φ); simpa using this
    have h3 : HasDerivAt (fun s => s * Real.sin θ * Real.sin φ) (Real.sin θ * Real.sin φ) r := by
      have := ((hasDerivAt_id r).mul_const (Real.sin θ)).mul_const (Real.sin φ); simpa using this
    exact hchain _ _ _ _ _ _ r h1 h2 h3
  have hHθ : ∀ r θ φ, HasDerivAt (fun t => H r t φ) (Hθ r θ φ) θ := fun r θ φ => by
    have h1 : HasDerivAt (fun t => r * Real.cos t) (-(r * Real.sin θ)) θ := by
      have := (Real.hasDerivAt_cos θ).const_mul r; convert this using 1; ring
    have h2 : HasDerivAt (fun t => r * Real.sin t * Real.cos φ) (r * Real.cos θ * Real.cos φ) θ := by
      have := ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ); convert this using 1
    have h3 : HasDerivAt (fun t => r * Real.sin t * Real.sin φ) (r * Real.cos θ * Real.sin φ) θ := by
      have := ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ); convert this using 1
    exact hchain _ _ _ _ _ _ θ h1 h2 h3
  have hHφ : ∀ r θ φ, HasDerivAt (fun u => H r θ u) (Hφ r θ φ) φ := fun r θ φ => by
    have h1 : HasDerivAt (fun _ : ℝ => r * Real.cos θ) 0 φ := hasDerivAt_const φ _
    have h2 : HasDerivAt (fun u => r * Real.sin θ * Real.cos u) (-(r * Real.sin θ * Real.sin φ)) φ := by
      have := (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ); convert this using 1; ring
    have h3 : HasDerivAt (fun u => r * Real.sin θ * Real.sin u) (r * Real.sin θ * Real.cos φ) φ := by
      have := (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ); convert this using 1
    have hc := hchain _ _ _ _ _ _ φ h1 h2 h3
    convert hc using 1; dsimp only [Hφ]; ring
  -- Continuity on the box `B = ([0, R] × [0, π]) × [0, π]`
  set B : Set ((ℝ × ℝ) × ℝ) := (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi
  obtain ⟨hcAr, hcAθ, hcAφ, hcAr', hcAθ', hcAφ'⟩ := continuousOn_beckmann_box κ φ₀ hR0.le hR1
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ((p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2 * Real.cos p.2),
        p.1.1 * Real.sin p.1.2 * Real.sin p.2)) := by fun_prop
  have hcH : Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2) := hh_cont.comp hmap
  have hcHr : Continuous (fun p : (ℝ × ℝ) × ℝ => Hr p.1.1 p.1.2 p.2) := by
    dsimp only [Hr]
    exact (((hhx_cont.comp hmap).mul (by fun_prop)).add ((hhy_cont.comp hmap).mul (by fun_prop))).add
      ((hhρ_cont.comp hmap).mul (by fun_prop))
  have hcHθ : Continuous (fun p : (ℝ × ℝ) × ℝ => Hθ p.1.1 p.1.2 p.2) := by
    dsimp only [Hθ]
    exact (((hhx_cont.comp hmap).mul (by fun_prop)).add ((hhy_cont.comp hmap).mul (by fun_prop))).add
      ((hhρ_cont.comp hmap).mul (by fun_prop))
  have hcHφ : Continuous (fun p : (ℝ × ℝ) × ℝ => Hφ p.1.1 p.1.2 p.2) := by
    dsimp only [Hφ]
    exact ((hhy_cont.comp hmap).mul (by fun_prop)).add ((hhρ_cont.comp hmap).mul (by fun_prop))
  -- Three 1D IBP identities!
  -- 1. Radial IBP (`r ∈ [0, R]`): `A_r(0, θ, φ) = 0`
  have hibp_r : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      (∫ r in (0 : ℝ)..R, (Hr r θ φ * beckmannAr κ φ₀ r θ φ + H r θ φ * beckmannArDerivR κ φ₀ r θ φ)) =
      H R θ φ * beckmannAr κ φ₀ R θ φ := by
    intro θ hθ φ hφ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := R)
      (f := fun r => H r θ φ * beckmannAr κ φ₀ r θ φ)
      (f' := fun r => Hr r θ φ * beckmannAr κ φ₀ r θ φ + H r θ φ * beckmannArDerivR κ φ₀ r θ φ)
      (fun r hr => by
        rw [uIcc_of_le hR0.le] at hr
        exact (hHr r θ φ).mul (beckmann_spherical_div_free κ φ₀ (by linarith [hr.1]) (by linarith [hr.2]) θ φ).1)
      (by
        have h1 : ContinuousOn (fun r => Hr r θ φ * beckmannAr κ φ₀ r θ φ +
            H r θ φ * beckmannArDerivR κ φ₀ r θ φ) (Icc 0 R) :=
          ((hcHr.continuousOn.mul hcAr).add (hcH.continuousOn.mul hcAr')).comp
            ((continuousOn_id.prodMk (continuousOn_const (c := θ))).prodMk (continuousOn_const (c := φ)))
            (fun r hr => ⟨⟨hr, hθ⟩, hφ⟩)
        exact h1.intervalIntegrable_of_Icc hR0.le)
    have h0 : beckmannAr κ φ₀ 0 θ φ = 0 := by unfold beckmannAr; simp
    rw [hftc, h0, mul_zero, sub_zero]
  -- 2. Polar IBP (`θ ∈ [0, π]`): `A_θ(r, 0, φ) = A_θ(r, π, φ) = 0`
  have hibp_θ : ∀ r ∈ Icc (0 : ℝ) R, ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      (∫ θ in (0 : ℝ)..Real.pi, (Hθ r θ φ * beckmannAθ κ φ₀ r θ φ + H r θ φ * beckmannAθDerivθ κ φ₀ r θ φ)) = 0 := by
    intro r hr φ hφ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi)
      (f := fun θ => H r θ φ * beckmannAθ κ φ₀ r θ φ)
      (f' := fun θ => Hθ r θ φ * beckmannAθ κ φ₀ r θ φ + H r θ φ * beckmannAθDerivθ κ φ₀ r θ φ)
      (fun θ _ => (hHθ r θ φ).mul (beckmann_spherical_div_free κ φ₀ (by linarith [hr.1]) (by linarith [hr.2]) θ φ).2.1)
      (by
        have h1 : ContinuousOn (fun θ => Hθ r θ φ * beckmannAθ κ φ₀ r θ φ +
            H r θ φ * beckmannAθDerivθ κ φ₀ r θ φ) (Icc 0 Real.pi) :=
          ((hcHθ.continuousOn.mul hcAθ).add (hcH.continuousOn.mul hcAθ')).comp
            (((continuousOn_const (c := r)).prodMk continuousOn_id).prodMk (continuousOn_const (c := φ)))
            (fun θ hθ => ⟨⟨hr, hθ⟩, hφ⟩)
        exact h1.intervalIntegrable_of_Icc Real.pi_pos.le)
    have h0 : beckmannAθ κ φ₀ r 0 φ = 0 := by unfold beckmannAθ; simp
    have hpi : beckmannAθ κ φ₀ r Real.pi φ = 0 := by unfold beckmannAθ; simp
    rw [hftc, h0, hpi, mul_zero, mul_zero, sub_self]
  -- 3. Azimuthal IBP (`φ ∈ [0, π]`): `A_φ(r, θ, 0) = A_φ(r, θ, π) = 0`
  have hibp_φ : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      (∫ φ in (0 : ℝ)..Real.pi, (Hφ r θ φ * beckmannAφ κ φ₀ r θ φ + H r θ φ * beckmannAφDerivφ κ φ₀ r θ φ)) = 0 := by
    intro r hr θ hθ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi)
      (f := fun φ => H r θ φ * beckmannAφ κ φ₀ r θ φ)
      (f' := fun φ => Hφ r θ φ * beckmannAφ κ φ₀ r θ φ + H r θ φ * beckmannAφDerivφ κ φ₀ r θ φ)
      (fun φ _ => (hHφ r θ φ).mul (beckmann_spherical_div_free κ φ₀ (by linarith [hr.1]) (by linarith [hr.2]) θ φ).2.2.1)
      (by
        have hc_φ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Hφ p.1.1 p.1.2 p.2 * beckmannAφ κ φ₀ p.1.1 p.1.2 p.2 +
            H p.1.1 p.1.2 p.2 * beckmannAφDerivφ κ φ₀ p.1.1 p.1.2 p.2) B :=
          (hcHφ.continuousOn.mul hcAφ).add (hcH.continuousOn.mul hcAφ')
        exact intervalIntegrable_box_φ
          (G := fun r θ φ => Hφ r θ φ * beckmannAφ κ φ₀ r θ φ + H r θ φ * beckmannAφDerivφ κ φ₀ r θ φ)
          hc_φ hr hθ)
    have h0 : beckmannAφ κ φ₀ r θ 0 = 0 := by unfold beckmannAφ; simp
    have hpi : beckmannAφ κ φ₀ r θ Real.pi = 0 := by unfold beckmannAφ; simp
    rw [hftc, h0, hpi, mul_zero, mul_zero, sub_self]
  -- Combine via Fubini swaps on the fixed box `[0, R] × [0, π] × [0, π]`!
  let Fr : ℝ → ℝ → ℝ → ℝ := fun r θ φ => Hr r θ φ * beckmannAr κ φ₀ r θ φ + H r θ φ * beckmannArDerivR κ φ₀ r θ φ
  let Fθ : ℝ → ℝ → ℝ → ℝ := fun r θ φ => Hθ r θ φ * beckmannAθ κ φ₀ r θ φ + H r θ φ * beckmannAθDerivθ κ φ₀ r θ φ
  let Fφ : ℝ → ℝ → ℝ → ℝ := fun r θ φ => Hφ r θ φ * beckmannAφ κ φ₀ r θ φ + H r θ φ * beckmannAφDerivφ κ φ₀ r θ φ
  have hcFr : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Fr p.1.1 p.1.2 p.2) B :=
    (hcHr.continuousOn.mul hcAr).add (hcH.continuousOn.mul hcAr')
  have hcFθ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Fθ p.1.1 p.1.2 p.2) B :=
    (hcHθ.continuousOn.mul hcAθ).add (hcH.continuousOn.mul hcAθ')
  have hcFφ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Fφ p.1.1 p.1.2 p.2) B :=
    (hcHφ.continuousOn.mul hcAφ).add (hcH.continuousOn.mul hcAφ')
  -- Term 1: `∫ θ, ∫ φ, H R θ φ * Ar R θ φ = ∫ r, ∫ θ, ∫ φ, Fr r θ φ`
  have hterm_r : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, H R θ φ * beckmannAr κ φ₀ R θ φ) =
      ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, Fr r θ φ := by
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, H R θ φ * beckmannAr κ φ₀ R θ φ) =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R, Fr r θ φ := by
      refine intervalIntegral.integral_congr fun θ hθ => intervalIntegral.integral_congr fun φ hφ => ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ hφ
      exact (hibp_r θ hθ φ hφ).symm
    rw [h1]
    have h2 : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
        (∫ φ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R, Fr r θ φ) =
        ∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..Real.pi, Fr r θ φ := fun θ hθ =>
      intervalIntegral_swap_contOn Real.pi_pos.le hR0.le
        (hcFr.comp ((continuousOn_snd.prodMk (continuousOn_const (c := θ))).prodMk continuousOn_fst)
          (fun p hp => ⟨⟨hp.2, hθ⟩, hp.1⟩))
    have h3 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R, Fr r θ φ) =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..Real.pi, Fr r θ φ :=
      intervalIntegral.integral_congr fun θ hθ => h2 θ (by rwa [uIcc_of_le Real.pi_pos.le] at hθ)
    rw [h3]
    exact intervalIntegral_swap_contOn Real.pi_pos.le hR0.le
      ((continuousOn_box_int_φ hR0.le hcFr).comp (continuousOn_snd.prodMk continuousOn_fst)
        (fun p hp => ⟨hp.2, hp.1⟩))
  -- Term 2: `∫ r, ∫ θ, ∫ φ, Fθ r θ φ = 0`
  have hterm_θ : (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, Fθ r θ φ) = 0 := by
    apply integral_eq_zero_on_uIcc
    intro r hr; rw [uIcc_of_le hR0.le] at hr
    rw [intervalIntegral_swap_contOn Real.pi_pos.le Real.pi_pos.le (continuousOn_box_θφ hcFθ hr)]
    apply integral_eq_zero_on_uIcc
    intro φ hφ; rw [uIcc_of_le Real.pi_pos.le] at hφ
    exact hibp_θ r hr φ hφ
  -- Term 3: `∫ r, ∫ θ, ∫ φ, Fφ r θ φ = 0`
  have hterm_φ : (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, Fφ r θ φ) = 0 := by
    apply integral_eq_zero_on_uIcc
    intro r hr; rw [uIcc_of_le hR0.le] at hr
    apply integral_eq_zero_on_uIcc
    intro θ hθ; rw [uIcc_of_le Real.pi_pos.le] at hθ
    exact hibp_φ r hr θ hθ
  -- Sum the 3 triple integrals and cancel `H * (∂_r A_r + ∂_θ A_θ + ∂_φ A_φ) = 0`!
  have hadd_all :
      (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, Fr r θ φ) +
      (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, Fθ r θ φ) +
      (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, Fφ r θ φ) =
      ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        (Hr r θ φ * beckmannAr κ φ₀ r θ φ + Hθ r θ φ * beckmannAθ κ φ₀ r θ φ +
          Hφ r θ φ * beckmannAφ κ φ₀ r θ φ) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_box_outer hR0.le hcFr)
        (intervalIntegrable_box_outer hR0.le hcFθ),
      ← intervalIntegral.integral_add ((intervalIntegrable_box_outer hR0.le hcFr).add
        (intervalIntegrable_box_outer hR0.le hcFθ)) (intervalIntegrable_box_outer hR0.le hcFφ)]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hR0.le] at hr
    rw [← intervalIntegral.integral_add (intervalIntegrable_box_mid hcFr hr)
        (intervalIntegrable_box_mid hcFθ hr),
      ← intervalIntegral.integral_add ((intervalIntegrable_box_mid hcFr hr).add
        (intervalIntegrable_box_mid hcFθ hr)) (intervalIntegrable_box_mid hcFφ hr)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hif1 := intervalIntegrable_box_φ hcFr hr hθ
    have hif2 := intervalIntegrable_box_φ hcFθ hr hθ
    have hif3 := intervalIntegrable_box_φ hcFφ hr hθ
    rw [← intervalIntegral.integral_add hif1 hif2, ← intervalIntegral.integral_add (hif1.add hif2) hif3]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hdiv := (beckmann_spherical_div_free κ φ₀ (r := r) (by linarith [hr.1]) (by linarith [hr.2]) θ φ).2.2.2
    dsimp only [Fr, Fθ, Fφ]
    linear_combination H r θ φ * hdiv
  linarith

/-- **Finite-Radius Weighted Cauchy–Schwarz Bound on `[0, R] × [0, π] × [0, π]`**:
For any `κ > 0`, `φ₀`, `0 < R < 1`, and `C¹` 1-Lipschitz `h(x, y, ρ)` (`hx² + hy² + hρ² ≤ 1`):
`|(1 / (2 * su2Z1 κ)) * ∫ θ in 0..π, ∫ φ in 0..π, H R θ φ * beckmannAr κ φ₀ R θ φ| ≤ su2CPerp κ`. -/
theorem spherical_beckmann_box_bound {κ : ℝ} (hκ : 0 < κ) (φ₀ : ℝ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (h hx hy hρ : ℝ → ℝ → ℝ → ℝ)
    (hh_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => h p.1.1 p.1.2 p.2))
    (hhx_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hx p.1.1 p.1.2 p.2))
    (hhy_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hy p.1.1 p.1.2 p.2))
    (hhρ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hρ p.1.1 p.1.2 p.2))
    (hd_x : ∀ x y ρ, HasDerivAt (fun s => h s y ρ) (hx x y ρ) x)
    (hd_y : ∀ x y ρ, HasDerivAt (fun s => h x s ρ) (hy x y ρ) y)
    (hd_ρ : ∀ x y ρ, HasDerivAt (fun s => h x y s) (hρ x y ρ) ρ)
    (hlip : ∀ x y ρ, hx x y ρ ^ 2 + hy x y ρ ^ 2 + hρ x y ρ ^ 2 ≤ 1) :
    |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
      h (R * Real.cos θ) (R * Real.sin θ * Real.cos φ) (R * Real.sin θ * Real.sin φ) *
        beckmannAr κ φ₀ R θ φ| ≤ su2CPerp κ := by
  have hibp := spherical_beckmann_box_ibp κ φ₀ hR0 hR1 h hx hy hρ hh_cont hhx_cont hhy_cont hhρ_cont
    hd_x hd_y hd_ρ
  dsimp only at hibp
  rw [hibp]
  have hZpos : 0 < su2Z1 κ := su2Z1_pos κ
  obtain ⟨hcp_pos, _⟩ := su2CPerp_lt_quarter hκ
  obtain ⟨hif_nn, _⟩ := su2IFull_lt_su2CPerp hκ
  -- Define pointwise squared norm `N(r, θ, φ) = ‖J_{φ₀}(r cos θ, r sin θ cos φ, r sin θ sin φ, 0)‖²`
  let N : ℝ → ℝ → ℝ → ℝ := fun r θ φ =>
    let x := r * Real.cos θ
    let y := r * Real.sin θ * Real.cos φ
    let ρ := r * Real.sin θ * Real.sin φ
    (su2BeckmannField κ φ₀ x y ρ 0 0) ^ 2 +
    (su2BeckmannField κ φ₀ x y ρ 0 1) ^ 2 +
    (su2BeckmannField κ φ₀ x y ρ 0 2) ^ 2 +
    (su2BeckmannField κ φ₀ x y ρ 0 3) ^ 2
  -- Pointwise orthonormal-frame Cauchy–Schwarz bound:
  -- `|Hr * Ar + Hθ * Aθ + Hφ * Aφ| ≤ (r³ sin² θ sin φ) * √(N r θ φ)`
  have hpt_cs : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      let x := r * Real.cos θ; let y := r * Real.sin θ * Real.cos φ; let ρ := r * Real.sin θ * Real.sin φ
      let Hr := hx x y ρ * Real.cos θ + hy x y ρ * (Real.sin θ * Real.cos φ) + hρ x y ρ * (Real.sin θ * Real.sin φ)
      let Hθ := hx x y ρ * (-(r * Real.sin θ)) + hy x y ρ * (r * Real.cos θ * Real.cos φ) + hρ x y ρ * (r * Real.cos θ * Real.sin φ)
      let Hφ := hy x y ρ * (-(r * Real.sin θ * Real.sin φ)) + hρ x y ρ * (r * Real.sin θ * Real.cos φ)
      |Hr * beckmannAr κ φ₀ r θ φ + Hθ * beckmannAθ κ φ₀ r θ φ + Hφ * beckmannAφ κ φ₀ r θ φ| ≤
      r ^ 3 * Real.sin θ ^ 2 * Real.sin φ * Real.sqrt (N r θ φ) := by
    intro r hr θ hθ φ hφ
    dsimp only
    set x := r * Real.cos θ; set y := r * Real.sin θ * Real.cos φ; set ρ := r * Real.sin θ * Real.sin φ
    have hsinθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hsinφ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
    -- Exact algebraic identity:
    -- `Hr * Ar + Hθ * Aθ + Hφ * Aφ = (r³ sin² θ sin φ) * (hx * J₀ + hy * J₁ + hρ * J₂)`!
    have hident :
        (hx x y ρ * Real.cos θ + hy x y ρ * (Real.sin θ * Real.cos φ) + hρ x y ρ * (Real.sin θ * Real.sin φ)) *
          beckmannAr κ φ₀ r θ φ +
        (hx x y ρ * (-(r * Real.sin θ)) + hy x y ρ * (r * Real.cos θ * Real.cos φ) + hρ x y ρ * (r * Real.cos θ * Real.sin φ)) *
          beckmannAθ κ φ₀ r θ φ +
        (hy x y ρ * (-(r * Real.sin θ * Real.sin φ)) + hρ x y ρ * (r * Real.sin θ * Real.cos φ)) *
          beckmannAφ κ φ₀ r θ φ =
        (r ^ 3 * Real.sin θ ^ 2 * Real.sin φ) *
          (hx x y ρ * su2BeckmannField κ φ₀ x y ρ 0 0 +
           hy x y ρ * su2BeckmannField κ φ₀ x y ρ 0 1 +
           hρ x y ρ * su2BeckmannField κ φ₀ x y ρ 0 2) := by
      unfold beckmannAr beckmannAθ beckmannAφ su2BeckmannField
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      dsimp only [x, y, ρ]
      linear_combination
        (r ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
          (hx (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) *
            su2BeckmannA κ (r * Real.cos θ) * Real.cos φ₀ +
           hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) *
            (su2BeckmannB κ (r * Real.cos θ) * r * Real.sin θ * Real.cos φ * Real.cos φ₀ +
              Real.exp (κ * (r * Real.cos θ)) * Real.sin φ₀ * Real.cos φ ^ 2) +
           hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) *
            (su2BeckmannB κ (r * Real.cos θ) * r * Real.sin θ * Real.sin φ * Real.cos φ₀ +
              Real.exp (κ * (r * Real.cos θ)) * Real.sin φ₀ * Real.sin φ * Real.cos φ))) *
          (Real.sin_sq_add_cos_sq θ) +
        (r ^ 3 * Real.sin θ ^ 2 * Real.sin φ * Real.exp (κ * (r * Real.cos θ)) * Real.sin φ₀ *
          hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ)) *
          (Real.sin_sq_add_cos_sq φ)
    have hr0_nn : 0 ≤ r := hr.1
    rw [hident, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set j0 := su2BeckmannField κ φ₀ x y ρ 0 0
    set j1 := su2BeckmannField κ φ₀ x y ρ 0 1
    set j2 := su2BeckmannField κ φ₀ x y ρ 0 2
    have hcs3 : (hx x y ρ * j0 + hy x y ρ * j1 + hρ x y ρ * j2) ^ 2 ≤
        (hx x y ρ ^ 2 + hy x y ρ ^ 2 + hρ x y ρ ^ 2) * (j0 ^ 2 + j1 ^ 2 + j2 ^ 2) := by
      nlinarith [sq_nonneg (hx x y ρ * j1 - hy x y ρ * j0),
        sq_nonneg (hx x y ρ * j2 - hρ x y ρ * j0),
        sq_nonneg (hy x y ρ * j2 - hρ x y ρ * j1)]
    have hj_le : j0 ^ 2 + j1 ^ 2 + j2 ^ 2 ≤ N r θ φ := by
      dsimp only [N, j0, j1, j2]; nlinarith [sq_nonneg (su2BeckmannField κ φ₀ x y ρ 0 3)]
    have hsq : (hx x y ρ * j0 + hy x y ρ * j1 + hρ x y ρ * j2) ^ 2 ≤ N r θ φ :=
      hcs3.trans ((mul_le_mul_of_nonneg_right (hlip x y ρ) (by positivity)).trans (by linarith))
    have hN_nn : 0 ≤ N r θ φ := by dsimp only [N]; positivity
    exact (Real.le_sqrt (abs_nonneg _) hN_nn).mpr (by rwa [sq_abs])
  -- Now apply AM-GM with weight `w = exp(κ r cos θ)` for ANY `t > 0`!
  -- `(1/(2 Z₁)) * ∫∫∫ r³ sin²θ sin φ √N ≤ (t/2) * su2CPerp κ + (1/(2t)) * (cos²φ₀ * su2IFull κ + sin²φ₀ * su2CPerp κ)`
  have hamgm_bound : ∀ t : ℝ, 0 < t →
      |(1 / (2 * su2Z1 κ)) * ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        ((hx (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * Real.cos θ +
          hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (Real.sin θ * Real.cos φ) +
          hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (Real.sin θ * Real.sin φ)) *
            beckmannAr κ φ₀ r θ φ +
         (hx (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (-(r * Real.sin θ)) +
          hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.cos θ * Real.cos φ) +
          hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.cos θ * Real.sin φ)) *
            beckmannAθ κ φ₀ r θ φ +
         (hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (-(r * Real.sin θ * Real.sin φ)) +
          hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.sin θ * Real.cos φ)) *
            beckmannAφ κ φ₀ r θ φ)| ≤
      (t / 2) * su2CPerp κ +
      (1 / (2 * t)) * (Real.cos φ₀ ^ 2 * su2IFull κ + Real.sin φ₀ ^ 2 * su2CPerp κ) := by
    intro t ht
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * su2Z1 κ))]
    -- Pointwise AM-GM + `su2BeckmannField_norm_sq_le`:
    -- `r³ sin²θ sin φ √N ≤ (t/2) * r³ sin²θ sin φ e^{κx} + (1/(2t)) * r³ sin²θ sin φ e^{-κx} * N_ub`
    let B : Set ((ℝ × ℝ) × ℝ) := (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) Real.pi
    obtain ⟨hcAr, hcAθ, hcAφ, _, _, _⟩ := continuousOn_beckmann_box κ φ₀ hR0.le hR1
    have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        ((p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2 * Real.cos p.2),
          p.1.1 * Real.sin p.1.2 * Real.sin p.2)) := by fun_prop
    -- Upper bound integrand:
    let U1 : ℝ → ℝ → ℝ → ℝ := fun r θ φ =>
      (t / 2) * (r ^ 3 * Real.sin θ ^ 2 * Real.sin φ * Real.exp (κ * (r * Real.cos θ)))
    let U2 : ℝ → ℝ → ℝ → ℝ := fun r θ φ =>
      let x := r * Real.cos θ
      (1 / (2 * t)) * (r ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
        (Real.exp (κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
         2 * su2BeckmannB κ x * (r * Real.sin θ * Real.cos φ) * Real.cos φ₀ * Real.sin φ₀ +
         Real.exp (κ * x) * Real.sin φ₀ ^ 2))
    have hpt_amgm : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ φ ∈ Icc (0 : ℝ) Real.pi,
        r ^ 3 * Real.sin θ ^ 2 * Real.sin φ * Real.sqrt (N r θ φ) ≤ U1 r θ φ + U2 r θ φ := by
      intro r hr θ hθ φ hφ
      have hsinθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
      have hsinφ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
      set x := r * Real.cos θ; set y := r * Real.sin θ * Real.cos φ; set ρ := r * Real.sin θ * Real.sin φ
      have hx_ioo := mul_cos_mem_Ioo hR1 hr.1 hr.2 θ
      have hb4 : x ^ 2 + y ^ 2 + ρ ^ 2 + 0 ^ 2 ≤ 1 := by
        have hsum : x ^ 2 + y ^ 2 + ρ ^ 2 + 0 ^ 2 = r ^ 2 := by
          dsimp only [x, y, ρ]
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ +
            r ^ 2 * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ
        rw [hsum]; nlinarith [hr.1, hr.2]
      have hN_le := su2BeckmannField_norm_sq_le (κ := κ) (φ := φ₀) hx_ioo.1 hx_ioo.2 hb4
      have hN_nn : 0 ≤ N r θ φ := by dsimp only [N]; positivity
      have hexp_pos : 0 < Real.exp (κ * x) := Real.exp_pos _
      -- AM-GM: `√N ≤ (t/2) e^{κx} + (1/(2t)) e^{-κx} N`
      have ham : Real.sqrt (N r θ φ) ≤ (t / 2) * Real.exp (κ * x) + (1 / (2 * t)) * (Real.exp (-(κ * x)) * N r θ φ) := by
        have hsq_nn : 0 ≤ (Real.sqrt (t * Real.exp (κ * x)) - Real.sqrt (N r θ φ / (t * Real.exp (κ * x)))) ^ 2 :=
          sq_nonneg _
        have h1 : Real.sqrt (t * Real.exp (κ * x)) ^ 2 = t * Real.exp (κ * x) :=
          Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (N r θ φ / (t * Real.exp (κ * x))) ^ 2 = N r θ φ / (t * Real.exp (κ * x)) :=
          Real.sq_sqrt (by positivity)
        have h3 : Real.sqrt (t * Real.exp (κ * x)) * Real.sqrt (N r θ φ / (t * Real.exp (κ * x))) =
            Real.sqrt (N r θ φ) := by
          rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
        have hdiv : N r θ φ / (t * Real.exp (κ * x)) = (1 / t) * (Real.exp (-(κ * x)) * N r θ φ) := by
          rw [Real.exp_neg]; field_simp [ht.ne', hexp_pos.ne']
        have hexp_sq : (Real.sqrt (t * Real.exp (κ * x)) - Real.sqrt (N r θ φ / (t * Real.exp (κ * x)))) ^ 2 =
            t * Real.exp (κ * x) - 2 * Real.sqrt (N r θ φ) + N r θ φ / (t * Real.exp (κ * x)) := by
          linear_combination h1 + h2 - 2 * h3
        have hstep : 2 * Real.sqrt (N r θ φ) ≤ t * Real.exp (κ * x) + (1 / t) * (Real.exp (-(κ * x)) * N r θ φ) := by
          linarith
        have ht2 : 1 / (2 * t) = (1 / 2 : ℝ) * (1 / t) := by field_simp [ht.ne']
        rw [ht2]; linarith
      have hN_mul : Real.exp (-(κ * x)) * N r θ φ ≤
          Real.exp (κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
          2 * su2BeckmannB κ x * y * Real.cos φ₀ * Real.sin φ₀ +
          Real.exp (κ * x) * Real.sin φ₀ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hN_le (Real.exp_pos (-(κ * x))).le
        have h2e : Real.exp (-(κ * x)) * Real.exp (2 * κ * x) = Real.exp (κ * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1e : Real.exp (-(κ * x)) * Real.exp (κ * x) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have heq : Real.exp (-(κ * x)) *
            (Real.exp (2 * κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
             2 * su2BeckmannB κ x * y * Real.exp (κ * x) * Real.cos φ₀ * Real.sin φ₀ +
             Real.exp (2 * κ * x) * Real.sin φ₀ ^ 2) =
            Real.exp (κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
            2 * su2BeckmannB κ x * y * Real.cos φ₀ * Real.sin φ₀ +
            Real.exp (κ * x) * Real.sin φ₀ ^ 2 := by
          calc _ = (Real.exp (-(κ * x)) * Real.exp (2 * κ * x)) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
                2 * su2BeckmannB κ x * y * (Real.exp (-(κ * x)) * Real.exp (κ * x)) * Real.cos φ₀ * Real.sin φ₀ +
                (Real.exp (-(κ * x)) * Real.exp (2 * κ * x)) * Real.sin φ₀ ^ 2 := by ring
            _ = _ := by rw [h2e, h1e]; ring
        linarith
      have hr0_nn : 0 ≤ r := hr.1
      have hfac_nn : 0 ≤ r ^ 3 * Real.sin θ ^ 2 * Real.sin φ := by positivity
      have hcomb_pt : Real.sqrt (N r θ φ) ≤ (t / 2) * Real.exp (κ * x) +
          (1 / (2 * t)) * (Real.exp (κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
            2 * su2BeckmannB κ x * y * Real.cos φ₀ * Real.sin φ₀ +
            Real.exp (κ * x) * Real.sin φ₀ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hN_mul (by positivity : 0 ≤ 1 / (2 * t))
        linarith
      have hmul_pt := mul_le_mul_of_nonneg_left hcomb_pt hfac_nn
      have hrhs_rew : r ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
          ((t / 2) * Real.exp (κ * x) +
           (1 / (2 * t)) * (Real.exp (κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
            2 * su2BeckmannB κ x * y * Real.cos φ₀ * Real.sin φ₀ +
            Real.exp (κ * x) * Real.sin φ₀ ^ 2)) = U1 r θ φ + U2 r θ φ := by
        dsimp only [U1, U2, x, y]; ring
      linarith
    -- Integrate `U1` and `U2` explicitly over `[0, R] × [0, π] × [0, π]`!
    -- Helper: `∫ φ in 0..π, sin φ = 2` and `∫ φ in 0..π, sin φ * cos φ = 0`
    have hint_sin : (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ) = 2 := by
      rw [integral_sin, Real.cos_pi, Real.cos_zero]; ring
    have hint_sincos : (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * Real.cos φ) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi)
        (f := fun φ => (1 / 2 : ℝ) * Real.sin φ ^ 2) (f' := fun φ => Real.sin φ * Real.cos φ)
        (fun φ _ => by
          have hd := ((Real.hasDerivAt_sin φ).pow 2).const_mul (1 / 2 : ℝ)
          convert hd using 1; ring)
        ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)
      rw [h, Real.sin_pi, Real.sin_zero]; ring
    -- Evaluate `∫∫∫ U1 ≤ t * Z₁ * su2CPerp κ`
    have hU1_eval : (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U1 r θ φ) ≤
        t * su2Z1 κ * su2CPerp κ := by
      have heq1 : (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U1 r θ φ) =
          t * ∫ r in (0 : ℝ)..R, r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (κ * (r * Real.cos θ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ => ?_
        have h1 : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, U1 r θ φ) =
            t * r ^ 3 * (Real.sin θ ^ 2 * Real.exp (κ * (r * Real.cos θ))) := fun θ => by
          have : (fun φ => U1 r θ φ) = fun φ => ((t / 2) * r ^ 3 * Real.sin θ ^ 2 * Real.exp (κ * (r * Real.cos θ))) * Real.sin φ := by
            funext φ; dsimp only [U1]; ring
          rw [this, intervalIntegral.integral_const_mul, hint_sin]; ring
        simp_rw [h1]
        rw [intervalIntegral.integral_const_mul]; ring
      rw [heq1, polar_halfdisc_eq (F := fun x => Real.exp (κ * x)) (by fun_prop) hR0.le]
      -- Compare `∫_{-R}^R (R² - x²)^{3/2} e^{κx} ≤ ∫_{-1}^1 (1 - x²)^{3/2} e^{κx} = 3 Z₁ su2CPerp`
      have hmono : (∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * Real.exp (κ * x)) ≤
          ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
        have hstep1 : (∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * Real.exp (κ * x)) ≤
            ∫ x in (-R)..R, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx => ?_
          have hnn : 0 ≤ R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
          have hle : R ^ 2 - x ^ 2 ≤ 1 - x ^ 2 := by nlinarith
          have hsq := Real.sqrt_le_sqrt hle
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hle hsq (Real.sqrt_nonneg _) (by linarith)) (Real.exp_pos _).le
        let fE : ℝ → ℝ := fun x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
        have hfE_cont : Continuous fE := by unfold fE; fun_prop
        have hsplit1 : (∫ x in (-1 : ℝ)..1, fE x) = (∫ x in (-1 : ℝ)..(-R), fE x) + ∫ x in (-R)..1, fE x :=
          (intervalIntegral.integral_add_adjacent_intervals (hfE_cont.intervalIntegrable _ _)
            (hfE_cont.intervalIntegrable _ _)).symm
        have hsplit2 : (∫ x in (-R)..1, fE x) = (∫ x in (-R)..R, fE x) + ∫ x in R..1, fE x :=
          (intervalIntegral.integral_add_adjacent_intervals (hfE_cont.intervalIntegrable _ _)
            (hfE_cont.intervalIntegrable _ _)).symm
        have hnn1 : 0 ≤ ∫ x in (-1 : ℝ)..(-R), fE x :=
          intervalIntegral.integral_nonneg (by linarith) fun x hx =>
            mul_nonneg (mul_nonneg (by nlinarith [hx.1, hx.2]) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        have hnn2 : 0 ≤ ∫ x in R..1, fE x :=
          intervalIntegral.integral_nonneg hR1.le fun x hx =>
            mul_nonneg (mul_nonneg (by nlinarith [hx.1, hx.2]) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        dsimp only [fE] at hsplit1 hsplit2 hnn1 hnn2
        linarith
      have hcperp_eq : (1 / 3 : ℝ) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
          su2Z1 κ * su2CPerp κ := by
        unfold su2CPerp
        set I := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
        field_simp [hZpos.ne']
      nlinarith
    -- Evaluate `∫∫∫ U2 ≤ (1/t) * Z₁ * (cos²φ₀ * su2IFull κ + sin²φ₀ * su2CPerp κ)`
    have hU2_eval : (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U2 r θ φ) ≤
        (1 / t) * su2Z1 κ * (Real.cos φ₀ ^ 2 * su2IFull κ + Real.sin φ₀ ^ 2 * su2CPerp κ) := by
      -- First integrate out `φ ∈ [0, π]`: the cross-term has `sin φ * cos φ` and vanishes identically!
      have hφ_out : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
          (∫ φ in (0 : ℝ)..Real.pi, U2 r θ φ) =
          (1 / t) * r ^ 3 * Real.sin θ ^ 2 *
            (Real.exp (κ * (r * Real.cos θ)) / (1 - (r * Real.cos θ) ^ 2) *
              su2Q (r * Real.cos θ) (su2MeanCos κ) (su2TildeA κ (r * Real.cos θ)) * Real.cos φ₀ ^ 2 +
             Real.exp (κ * (r * Real.cos θ)) * Real.sin φ₀ ^ 2) := by
        intro r _ θ _
        set x := r * Real.cos θ
        set A1 : ℝ := (1 / (2 * t)) * r ^ 3 * Real.sin θ ^ 2 *
          (Real.exp (κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.cos φ₀ ^ 2 +
           Real.exp (κ * x) * Real.sin φ₀ ^ 2)
        set A2 : ℝ := (1 / (2 * t)) * r ^ 3 * Real.sin θ ^ 2 *
          (2 * su2BeckmannB κ x * (r * Real.sin θ) * Real.cos φ₀ * Real.sin φ₀)
        have hpt : (fun φ => U2 r θ φ) = fun φ => A1 * Real.sin φ + A2 * (Real.sin φ * Real.cos φ) := by
          funext φ; dsimp only [U2, A1, A2, x]; ring
        rw [hpt, intervalIntegral.integral_add
          ((by fun_prop : Continuous (fun φ => A1 * Real.sin φ)).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun φ => A2 * (Real.sin φ * Real.cos φ))).intervalIntegrable _ _)]
        simp_rw [intervalIntegral.integral_const_mul]
        rw [hint_sin, hint_sincos]
        dsimp only [A1, x]; ring
      -- Split into `cos² φ₀` and `sin² φ₀` pieces and apply `polar_halfdisc_eq`!
      -- Notice `F_Q(x) = exp(κx) / (1 - x²) * Q(x)` is continuous on `[-R, R]`, extend continuously to `ℝ` via clamping to `[-R, R]`!
      let clampR : ℝ → ℝ := fun x => max (-R) (min R x)
      have hclamp_cont : Continuous clampR := by unfold clampR; fun_prop
      have hclamp_mem : ∀ x, clampR x ∈ Ioo (-1 : ℝ) 1 := fun x => by
        unfold clampR; exact ⟨by linarith [le_max_left (-R) (min R x)],
          by linarith [max_le (by linarith : -R ≤ R) (min_le_left R x)]⟩
      have hclamp_id : ∀ x ∈ Icc (-R) R, clampR x = x := fun x hx => by
        unfold clampR; rw [min_eq_right hx.2, max_eq_right hx.1]
      let FQ : ℝ → ℝ := fun x =>
        let y := clampR x
        Real.exp (κ * y) / (1 - y ^ 2) * su2Q y (su2MeanCos κ) (su2TildeA κ y)
      have hFQ_cont : Continuous FQ := by
        unfold FQ
        have hAtilde : Continuous (fun x => su2TildeA κ (clampR x)) := by
          have heq : (fun x => su2TildeA κ (clampR x)) =
              fun x => Real.exp (-(κ * clampR x)) * su2BeckmannA κ (clampR x) := by
            funext x; unfold su2BeckmannA
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          rw [heq]
          exact (by fun_prop : Continuous _).mul
            ((continuousOn_su2BeckmannA κ).comp_continuous hclamp_cont hclamp_mem)
        have hQ : Continuous (fun x => su2Q (clampR x) (su2MeanCos κ) (su2TildeA κ (clampR x))) := by
          unfold su2Q; fun_prop
        exact (((by fun_prop : Continuous _).div (by fun_prop : Continuous _)
          (fun x => by have hm := hclamp_mem x; nlinarith [hm.1, hm.2])).mul hQ)
      have hU2_eq : (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U2 r θ φ) =
          (1 / t) * Real.cos φ₀ ^ 2 *
            (∫ r in (0 : ℝ)..R, r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * FQ (r * Real.cos θ)) +
          (1 / t) * Real.sin φ₀ ^ 2 *
            (∫ r in (0 : ℝ)..R, r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (κ * (r * Real.cos θ))) := by
        have hcont_Q : Continuous (fun r => r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * FQ (r * Real.cos θ)) :=
          (continuous_id.pow 3).mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (show Continuous (Function.uncurry fun r θ => Real.sin θ ^ 2 * FQ (r * Real.cos θ)) from by
              unfold Function.uncurry; fun_prop) 0 Real.pi)
        have hcont_E : Continuous (fun r => r ^ 3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (κ * (r * Real.cos θ))) :=
          (continuous_id.pow 3).mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (show Continuous (Function.uncurry fun r θ => Real.sin θ ^ 2 * Real.exp (κ * (r * Real.cos θ))) from by
              unfold Function.uncurry; fun_prop) 0 Real.pi)
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add
            ((hcont_Q.const_mul _).intervalIntegrable _ _) ((hcont_E.const_mul _).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hR0.le] at hr
        have hrew : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U2 r θ φ) =
            ∫ θ in (0 : ℝ)..Real.pi,
              ((1 / t) * Real.cos φ₀ ^ 2 * r ^ 3 * (Real.sin θ ^ 2 * FQ (r * Real.cos θ)) +
               (1 / t) * Real.sin φ₀ ^ 2 * r ^ 3 * (Real.sin θ ^ 2 * Real.exp (κ * (r * Real.cos θ)))) := by
          refine intervalIntegral.integral_congr fun θ hθ => ?_
          rw [uIcc_of_le Real.pi_pos.le] at hθ
          rw [hφ_out r hr θ hθ]
          have hmem : r * Real.cos θ ∈ Icc (-R) R := by
            have := Real.neg_one_le_cos θ; have := Real.cos_le_one θ; exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
          dsimp only [FQ]; rw [hclamp_id _ hmem]; ring
        rw [hrew, intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      rw [hU2_eq, polar_halfdisc_eq hFQ_cont hR0.le,
        polar_halfdisc_eq (F := fun x => Real.exp (κ * x)) (by fun_prop) hR0.le]
      -- Bound the `FQ` integral by `3 * Z₁ * su2IFull κ`!
      have hQ_le : (1 / 3 : ℝ) * (∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * FQ x) ≤
          su2Z1 κ * su2IFull κ := by
        have hpt_Q : ∀ x ∈ Icc (-R) R,
            (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * FQ x ≤
            su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
          intro x hx
          dsimp only [FQ]; rw [hclamp_id x hx]
          have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
          have hRx : 0 ≤ R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
          have hle : R ^ 2 - x ^ 2 ≤ 1 - x ^ 2 := by nlinarith
          have hq_nn : 0 ≤ su2Q x (su2MeanCos κ) (su2TildeA κ x) := su2Q_nonneg (by nlinarith)
          have hdiv_le : (R ^ 2 - x ^ 2) / (1 - x ^ 2) ≤ 1 := (div_le_one h1x).mpr hle
          have hsq_le : Real.sqrt (R ^ 2 - x ^ 2) ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_le_sqrt hle
          have hrew : (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) *
              (Real.exp (κ * x) / (1 - x ^ 2) * su2Q x (su2MeanCos κ) (su2TildeA κ x)) =
              ((R ^ 2 - x ^ 2) / (1 - x ^ 2)) *
                (su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (R ^ 2 - x ^ 2) * Real.exp (κ * x)) := by ring
          rw [hrew]
          have h2 : su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (R ^ 2 - x ^ 2) * Real.exp (κ * x) ≤
              su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hq_nn) (Real.exp_pos _).le
          have h3 : 0 ≤ su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (R ^ 2 - x ^ 2) * Real.exp (κ * x) :=
            mul_nonneg (mul_nonneg hq_nn (Real.sqrt_nonneg _)) (Real.exp_pos _).le
          nlinarith
        -- Notice `su2Q * √(1-x²) * e^{κx}` is integrable on `[-1, 1]` (continuous on `(-1, 1)`, bounded by `4 e^κ`)!
        have hQ_bound : ∀ x ∈ Ioo (-1 : ℝ) 1,
            0 ≤ su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := fun x hx =>
          mul_nonneg (mul_nonneg (su2Q_nonneg (by nlinarith [hx.1, hx.2])) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        have hQ_int_Icc : IntervalIntegrable
            (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
            volume (-1) 1 := by
          have hcont_ioo : ContinuousOn
              (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
              (Ioo (-1 : ℝ) 1) := by
            have hAtilde : ContinuousOn (su2TildeA κ) (Ioo (-1 : ℝ) 1) := by
              have heq : su2TildeA κ = fun x => Real.exp (-(κ * x)) * su2BeckmannA κ x := by
                funext x; unfold su2BeckmannA
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
              rw [heq]; exact (by fun_prop : Continuous _).continuousOn.mul (continuousOn_su2BeckmannA κ)
            have hQc : ContinuousOn (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x)) (Ioo (-1 : ℝ) 1) := by
              unfold su2Q
              exact ((hAtilde.pow 2).sub
                ((((continuous_id.const_mul 2).mul (continuous_id.sub continuous_const)).continuousOn).mul hAtilde)).add
                ((continuous_id.sub continuous_const).pow 2).continuousOn
            exact (hQc.mul (by fun_prop : Continuous _).continuousOn).mul (by fun_prop : Continuous _).continuousOn
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          have hmeas := hcont_ioo.aestronglyMeasurable (μ := volume) measurableSet_Ioo
          have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
          refine Integrable.of_bound hmeas (16 * Real.exp |κ|) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          obtain ⟨hm0, hm1⟩ := su2MeanCos_pos_and_lt_one hκ
          obtain ⟨hlo, hhi⟩ := su2TildeA_enclosure hκ hx.1 hx.2
          have hu_bd : |su2TildeA κ x| ≤ 2 := abs_le.mpr ⟨by linarith, by nlinarith [hx.1, hx.2]⟩
          have hQ_bd : su2Q x (su2MeanCos κ) (su2TildeA κ x) ≤ 16 := by
            unfold su2Q
            have hx_bd : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
            have hxm_bd : |x - su2MeanCos κ| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have h1 : su2TildeA κ x ^ 2 ≤ 4 := by nlinarith [abs_le.mp hu_bd]
            have h2 : (x - su2MeanCos κ) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hxm_bd]
            have h3 : |2 * x * (x - su2MeanCos κ) * su2TildeA κ x| ≤ 8 := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have h12 : |x| * |x - su2MeanCos κ| ≤ 2 := by nlinarith [abs_nonneg x, abs_nonneg (x - su2MeanCos κ)]
              nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg (x - su2MeanCos κ)), abs_nonneg (su2TildeA κ x)]
            linarith [(abs_le.mp h3).1]
          have hsq1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
            rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
          have hexp_le : Real.exp (κ * x) ≤ Real.exp |κ| := Real.exp_le_exp.mpr (by
            have : |κ * x| ≤ |κ| := by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg κ) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
            exact (le_abs_self _).trans this)
          rw [Real.norm_eq_abs, abs_of_nonneg (hQ_bound x hx)]
          have hQsq : su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) ≤ 16 := by
            simpa using mul_le_mul hQ_bd hsq1 (Real.sqrt_nonneg _) (by norm_num)
          exact mul_le_mul hQsq hexp_le (Real.exp_pos _).le (by norm_num)
        have hstep1 : (∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * FQ x) ≤
            ∫ x in (-R)..R, su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) :=
          intervalIntegral.integral_mono_on (by linarith)
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
            (hQ_int_Icc.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩)
              (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩)))
            hpt_Q
        have hsub1 : IntervalIntegrable
            (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
            volume (-1) (-R) :=
          hQ_int_Icc.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩))
        have hsub2 : IntervalIntegrable
            (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
            volume (-R) R :=
          hQ_int_Icc.mono_set (uIcc_subset_uIcc
            (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩)
            (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩))
        have hsub3 : IntervalIntegrable
            (fun x => su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
            volume R 1 :=
          hQ_int_Icc.mono_set (uIcc_subset_uIcc
            (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, by linarith⟩) right_mem_uIcc)
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hsub1 (hsub2.trans hsub3)).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals hsub2 hsub3).symm
        have hnn1 : 0 ≤ ∫ x in (-1 : ℝ)..(-R),
            su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) :=
          intervalIntegral.integral_nonneg (by linarith) fun x hx =>
            mul_nonneg (mul_nonneg (su2Q_nonneg (by nlinarith [hx.1, hx.2])) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        have hnn3 : 0 ≤ ∫ x in R..1,
            su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) :=
          intervalIntegral.integral_nonneg hR1.le fun x hx =>
            mul_nonneg (mul_nonneg (su2Q_nonneg (by nlinarith [hx.1, hx.2])) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        have hif_eq : (1 / 3 : ℝ) * (∫ x in (-1 : ℝ)..1,
            su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) =
            su2Z1 κ * su2IFull κ := by
          unfold su2IFull
          set I := ∫ x in (-1 : ℝ)..1, su2Q x (su2MeanCos κ) (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
          field_simp [hZpos.ne']
        linarith
      -- Bound the `sin² φ₀` integral by `su2Z1 κ * su2CPerp κ` (same as in `hU1_eval`)
      have hE_le : (1 / 3 : ℝ) * (∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * Real.exp (κ * x)) ≤
          su2Z1 κ * su2CPerp κ := by
        let fE : ℝ → ℝ := fun x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
        have hfE_cont : Continuous fE := by unfold fE; fun_prop
        have hstep1 : (∫ x in (-R)..R, (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) * Real.exp (κ * x)) ≤
            ∫ x in (-R)..R, fE x :=
          intervalIntegral.integral_mono_on (by linarith)
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
            (hfE_cont.intervalIntegrable _ _) fun x hx => by
              have hle : R ^ 2 - x ^ 2 ≤ 1 - x ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hle (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (by nlinarith [hx.1, hx.2]))
                (Real.exp_pos _).le
        have hsplit1 : (∫ x in (-1 : ℝ)..1, fE x) = (∫ x in (-1 : ℝ)..(-R), fE x) + ∫ x in (-R)..1, fE x :=
          (intervalIntegral.integral_add_adjacent_intervals (hfE_cont.intervalIntegrable _ _)
            (hfE_cont.intervalIntegrable _ _)).symm
        have hsplit2 : (∫ x in (-R)..1, fE x) = (∫ x in (-R)..R, fE x) + ∫ x in R..1, fE x :=
          (intervalIntegral.integral_add_adjacent_intervals (hfE_cont.intervalIntegrable _ _)
            (hfE_cont.intervalIntegrable _ _)).symm
        have hnn1 : 0 ≤ ∫ x in (-1 : ℝ)..(-R), fE x :=
          intervalIntegral.integral_nonneg (by linarith) fun x hx =>
            mul_nonneg (mul_nonneg (by nlinarith [hx.1, hx.2]) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        have hnn2 : 0 ≤ ∫ x in R..1, fE x :=
          intervalIntegral.integral_nonneg hR1.le fun x hx =>
            mul_nonneg (mul_nonneg (by nlinarith [hx.1, hx.2]) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        have hcperp_eq : (1 / 3 : ℝ) * (∫ x in (-1 : ℝ)..1, fE x) =
            su2Z1 κ * su2CPerp κ := by
          unfold su2CPerp fE
          set I := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
          field_simp [hZpos.ne']
        linarith
      have hm1 := mul_le_mul_of_nonneg_left hQ_le (by positivity : 0 ≤ (1 / t) * Real.cos φ₀ ^ 2)
      have hm2 := mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ (1 / t) * Real.sin φ₀ ^ 2)
      linarith
    -- Combine triple-integral monotonicity with `hU1_eval` + `hU2_eval`!
    let Gtot : ℝ → ℝ → ℝ → ℝ := fun r θ φ =>
      (hx (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * Real.cos θ +
       hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (Real.sin θ * Real.cos φ) +
       hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (Real.sin θ * Real.sin φ)) *
        beckmannAr κ φ₀ r θ φ +
      (hx (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (-(r * Real.sin θ)) +
       hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.cos θ * Real.cos φ) +
       hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.cos θ * Real.sin φ)) *
        beckmannAθ κ φ₀ r θ φ +
      (hy (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (-(r * Real.sin θ * Real.sin φ)) +
       hρ (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) * (r * Real.sin θ * Real.cos φ)) *
        beckmannAφ κ φ₀ r θ φ
    have hcGtot : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Gtot p.1.1 p.1.2 p.2) B := by
      have hcHr : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          hx (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * Real.cos p.1.2 +
          hy (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * (Real.sin p.1.2 * Real.cos p.2) +
          hρ (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * (Real.sin p.1.2 * Real.sin p.2)) :=
        (((hhx_cont.comp hmap).mul (by fun_prop)).add ((hhy_cont.comp hmap).mul (by fun_prop))).add
          ((hhρ_cont.comp hmap).mul (by fun_prop))
      have hcHθ : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          hx (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * (-(p.1.1 * Real.sin p.1.2)) +
          hy (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * (p.1.1 * Real.cos p.1.2 * Real.cos p.2) +
          hρ (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * (p.1.1 * Real.cos p.1.2 * Real.sin p.2)) :=
        (((hhx_cont.comp hmap).mul (by fun_prop)).add ((hhy_cont.comp hmap).mul (by fun_prop))).add
          ((hhρ_cont.comp hmap).mul (by fun_prop))
      have hcHφ : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          hy (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * (-(p.1.1 * Real.sin p.1.2 * Real.sin p.2)) +
          hρ (p.1.1 * Real.cos p.1.2) (p.1.1 * Real.sin p.1.2 * Real.cos p.2) (p.1.1 * Real.sin p.1.2 * Real.sin p.2) * (p.1.1 * Real.sin p.1.2 * Real.cos p.2)) :=
        ((hhy_cont.comp hmap).mul (by fun_prop)).add ((hhρ_cont.comp hmap).mul (by fun_prop))
      exact ((hcHr.continuousOn.mul hcAr).add (hcHθ.continuousOn.mul hcAθ)).add (hcHφ.continuousOn.mul hcAφ)
    have hcU1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => U1 p.1.1 p.1.2 p.2) B := (by fun_prop : Continuous _).continuousOn
    have hcU2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => U2 p.1.1 p.1.2 p.2) B := by
      have hmaps : MapsTo (fun p : (ℝ × ℝ) × ℝ => p.1.1 * Real.cos p.1.2) B (Ioo (-1 : ℝ) 1) :=
        fun p hp => mul_cos_mem_Ioo hR1 hp.1.1.1 hp.1.1.2 p.1.2
      have hA : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => su2BeckmannA κ (p.1.1 * Real.cos p.1.2)) B :=
        (continuousOn_su2BeckmannA κ).comp (by fun_prop : Continuous _).continuousOn hmaps
      have hB : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => su2BeckmannB κ (p.1.1 * Real.cos p.1.2)) B :=
        (continuousOn_su2BeckmannB κ).comp (by fun_prop : Continuous _).continuousOn hmaps
      have hAtilde : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => su2TildeA κ (p.1.1 * Real.cos p.1.2)) B := by
        have heq : (fun p : (ℝ × ℝ) × ℝ => su2TildeA κ (p.1.1 * Real.cos p.1.2)) =
            fun p => Real.exp (-(κ * (p.1.1 * Real.cos p.1.2))) * su2BeckmannA κ (p.1.1 * Real.cos p.1.2) := by
          funext p; unfold su2BeckmannA; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        rw [heq]; exact (by fun_prop : Continuous _).continuousOn.mul hA
      have hQc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
          su2Q (p.1.1 * Real.cos p.1.2) (su2MeanCos κ) (su2TildeA κ (p.1.1 * Real.cos p.1.2))) B := by
        unfold su2Q
        exact ((hAtilde.pow 2).sub
          (((by fun_prop : Continuous _).continuousOn).mul hAtilde)).add (by fun_prop : Continuous _).continuousOn
      unfold U2
      have hdiv_c : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (κ * (p.1.1 * Real.cos p.1.2)) /
          (1 - (p.1.1 * Real.cos p.1.2) ^ 2)) B :=
        (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => Real.exp (κ * (p.1.1 * Real.cos p.1.2)))).continuousOn.div
          (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => 1 - (p.1.1 * Real.cos p.1.2) ^ 2)).continuousOn
          (fun p hp => by have hm := hmaps hp; nlinarith [hm.1, hm.2])
      exact (((by fun_prop : Continuous _).continuousOn).mul
        (((hdiv_c.mul hQc).mul continuousOn_const).add
          ((((hB.const_mul 2).mul (by fun_prop : Continuous _).continuousOn).mul continuousOn_const).mul continuousOn_const) |>.add
          (by fun_prop : Continuous _).continuousOn)).const_mul _
    have habs_triple : |∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, Gtot r θ φ| ≤
        (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U1 r θ φ) +
        (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U2 r θ φ) := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_box_outer hR0.le hcU1)
        (intervalIntegrable_box_outer hR0.le hcU2)]
      refine (intervalIntegral.abs_integral_le_integral_abs hR0.le).trans ?_
      refine intervalIntegral.integral_mono_on hR0.le (intervalIntegrable_box_outer hR0.le hcGtot).abs
        ((intervalIntegrable_box_outer hR0.le hcU1).add (intervalIntegrable_box_outer hR0.le hcU2)) fun r hr => ?_
      rw [← intervalIntegral.integral_add (intervalIntegrable_box_mid hcU1 hr) (intervalIntegrable_box_mid hcU2 hr)]
      refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on Real.pi_pos.le (intervalIntegrable_box_mid hcGtot hr).abs
        ((intervalIntegrable_box_mid hcU1 hr).add (intervalIntegrable_box_mid hcU2 hr)) fun θ hθ => ?_
      have hi1 := intervalIntegrable_box_φ hcU1 hr hθ
      have hi2 := intervalIntegrable_box_φ hcU2 hr hθ
      have hig := intervalIntegrable_box_φ hcGtot hr hθ
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on Real.pi_pos.le hig.abs (hi1.add hi2) fun φ hφ => ?_
      exact (hpt_cs r hr θ hθ φ hφ).trans (hpt_amgm r hr θ hθ φ hφ)
    have hmul := mul_le_mul_of_nonneg_left habs_triple (by positivity : 0 ≤ 1 / (2 * su2Z1 κ))
    have hsum_le : (1 / (2 * su2Z1 κ)) *
        ((∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U1 r θ φ) +
         (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi, U2 r θ φ)) ≤
        (1 / (2 * su2Z1 κ)) * (t * su2Z1 κ * su2CPerp κ +
          (1 / t) * su2Z1 κ * (Real.cos φ₀ ^ 2 * su2IFull κ + Real.sin φ₀ ^ 2 * su2CPerp κ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hU1_eval hU2_eval) (by positivity)
    have hrhs_eq : (1 / (2 * su2Z1 κ)) * (t * su2Z1 κ * su2CPerp κ +
        (1 / t) * su2Z1 κ * (Real.cos φ₀ ^ 2 * su2IFull κ + Real.sin φ₀ ^ 2 * su2CPerp κ)) =
        (t / 2) * su2CPerp κ +
        (1 / (2 * t)) * (Real.cos φ₀ ^ 2 * su2IFull κ + Real.sin φ₀ ^ 2 * su2CPerp κ) := by
      field_simp [hZpos.ne', ht.ne']
    linarith
  -- Optimize `t = 1`! Wait: `cos² φ₀ * su2IFull κ + sin² φ₀ * su2CPerp κ ≤ su2CPerp κ`, so `t = 1` ALREADY gives `≤ su2CPerp κ`!!
  have hcomb : Real.cos φ₀ ^ 2 * su2IFull κ + Real.sin φ₀ ^ 2 * su2CPerp κ ≤ su2CPerp κ := by
    have hlt := (su2IFull_lt_su2CPerp hκ).2
    have h1 := mul_le_mul_of_nonneg_left hlt.le (sq_nonneg (Real.cos φ₀))
    have hsc := Real.sin_sq_add_cos_sq φ₀
    nlinarith
  have ht1 := hamgm_bound 1 one_pos
  linarith

/-- **Canonical `C¹` 1-Lipschitz Beckmann Bound (`R ↑ 1` limit)**:
For every `κ > 0`, `φ₀`, and `C¹` 1-Lipschitz `h(x, y, ρ)` on `ℝ³`:
`|(1 / (2 * su2Z1 κ)) * ∫ θ in 0..π, ∫ φ in 0..π, h(cos θ, sin θ cos φ, sin θ sin φ) *
  ((cos θ - su2MeanCos κ) cos φ₀ + sin θ cos φ sin φ₀) * exp(κ cos θ) * sin² θ * sin φ| ≤ su2CPerp κ`. -/
theorem canonical_c1_beckmann_le_cperp {κ : ℝ} (hκ : 0 < κ) (φ₀ : ℝ)
    (h hx hy hρ : ℝ → ℝ → ℝ → ℝ)
    (hh_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => h p.1.1 p.1.2 p.2))
    (hhx_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hx p.1.1 p.1.2 p.2))
    (hhy_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hy p.1.1 p.1.2 p.2))
    (hhρ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => hρ p.1.1 p.1.2 p.2))
    (hd_x : ∀ x y ρ, HasDerivAt (fun s => h s y ρ) (hx x y ρ) x)
    (hd_y : ∀ x y ρ, HasDerivAt (fun s => h x s ρ) (hy x y ρ) y)
    (hd_ρ : ∀ x y ρ, HasDerivAt (fun s => h x y s) (hρ x y ρ) ρ)
    (hlip : ∀ x y ρ, hx x y ρ ^ 2 + hy x y ρ ^ 2 + hρ x y ρ ^ 2 ≤ 1) :
    |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
      h (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
        ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
        Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ| ≤ su2CPerp κ := by
  -- Send `R_n = 1 - 1 / (n + 2) ↑ 1` in `spherical_beckmann_box_bound` using dominated convergence!
  let Rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hRn_pos : ∀ n, 0 < Rn n := fun n => by
    dsimp only [Rn]; have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hRn_lt1 : ∀ n, Rn n < 1 := fun n => by
    dsimp only [Rn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hRn_lim : Tendsto Rn atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Rn] using tendsto_const_nhds.sub h0
  -- Uniform bound `M_h` for `|h|` on the compact ball `[-1, 1]³`
  have hcomp3 : IsCompact ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨pM, _, hpM⟩ := hcomp3.exists_isMaxOn
    (⟨((0, 0), 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, by norm_num⟩⟩)
    hh_cont.abs.continuousOn
  set Mh : ℝ := |h pM.1.1 pM.1.2 pM.2|
  -- Exact identity for `beckmannAr κ φ₀ R θ φ` at `0 < R < 1`:
  -- `R * (a(R cos θ) cos θ + b(R cos θ) R sin² θ) = (R cos θ - m) e^{κ R cos θ} - (1 - R²) b(R cos θ)`!
  have hAr_split : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ θ φ : ℝ,
      R * beckmannAr κ φ₀ R θ φ =
      R ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
        (Real.cos φ₀ * ((R * Real.cos θ - su2MeanCos κ) * Real.exp (κ * (R * Real.cos θ)) -
          (1 - R ^ 2) * su2BeckmannB κ (R * Real.cos θ)) +
         R * Real.sin φ₀ * Real.exp (κ * (R * Real.cos θ)) * Real.sin θ * Real.cos φ) := by
    intro R hR0 hR1 θ φ
    set x := R * Real.cos θ
    have hx_ne : 1 - x ^ 2 ≠ 0 := by
      have hm := mul_cos_mem_Ioo hR1 hR0.le le_rfl θ; nlinarith [hm.1, hm.2]
    have hkey : R * (su2BeckmannA κ x * Real.cos θ + su2BeckmannB κ x * R * Real.sin θ ^ 2) =
        (x - su2MeanCos κ) * Real.exp (κ * x) - (1 - R ^ 2) * su2BeckmannB κ x := by
      have h1 : R ^ 2 * Real.sin θ ^ 2 = (1 - x ^ 2) - (1 - R ^ 2) := by
        dsimp only [x]; linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ
      have h2 : su2BeckmannA κ x * x + su2BeckmannB κ x * (1 - x ^ 2) =
          (x - su2MeanCos κ) * Real.exp (κ * x) := by
        unfold su2BeckmannB; field_simp [hx_ne]; ring
      calc R * (su2BeckmannA κ x * Real.cos θ + su2BeckmannB κ x * R * Real.sin θ ^ 2)
          = su2BeckmannA κ x * x + su2BeckmannB κ x * (R ^ 2 * Real.sin θ ^ 2) := by dsimp only [x]; ring
        _ = su2BeckmannA κ x * x + su2BeckmannB κ x * ((1 - x ^ 2) - (1 - R ^ 2)) := by rw [h1]
        _ = (su2BeckmannA κ x * x + su2BeckmannB κ x * (1 - x ^ 2)) - (1 - R ^ 2) * su2BeckmannB κ x := by ring
        _ = _ := by rw [h2]
    unfold beckmannAr
    dsimp only [x] at hkey ⊢
    linear_combination R ^ 3 * Real.sin θ ^ 2 * Real.sin φ * Real.cos φ₀ * hkey
  -- Uniform bound `|(1 - R²) * su2BeckmannB κ (R * cos θ)| ≤ 4 * exp κ` for ALL `0 < R < 1`, `θ`!
  have hrem_bd : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ θ : ℝ,
      |(1 - R ^ 2) * su2BeckmannB κ (R * Real.cos θ)| ≤ 4 * Real.exp κ := by
    intro R hR0 hR1 θ
    set x := R * Real.cos θ
    have hm := mul_cos_mem_Ioo hR1 hR0.le le_rfl θ
    obtain ⟨hm0, hm1⟩ := su2MeanCos_pos_and_lt_one hκ
    obtain ⟨hlo, hhi⟩ := su2TildeA_enclosure hκ hm.1 hm.2
    have h1R : 0 < 1 - R ^ 2 := by nlinarith
    have h1x : 1 - R ^ 2 ≤ 1 - x ^ 2 := by
      dsimp only [x]; have : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
      nlinarith
    have h1x_pos : 0 < 1 - x ^ 2 := lt_of_lt_of_le h1R h1x
    have hfrac : (1 - R ^ 2) / (1 - x ^ 2) ≤ 1 := (div_le_one h1x_pos).mpr h1x
    have hnum_bd : |(x - su2MeanCos κ) - x * su2TildeA κ x| ≤ 4 := by
      have ha_bd : |su2TildeA κ x| ≤ 2 := abs_le.mpr ⟨by linarith, by nlinarith [hm.1, hm.2]⟩
      have hx_bd : |x| ≤ 1 := abs_le.mpr ⟨hm.1.le, hm.2.le⟩
      have h1 : |x - su2MeanCos κ| ≤ 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have h2 : |x * su2TildeA κ x| ≤ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg (su2TildeA κ x)]
      calc |(x - su2MeanCos κ) - x * su2TildeA κ x| ≤ |x - su2MeanCos κ| + |x * su2TildeA κ x| := abs_sub _ _
        _ ≤ 4 := by linarith
    have hrew : (1 - R ^ 2) * su2BeckmannB κ x =
        ((1 - R ^ 2) / (1 - x ^ 2)) * ((x - su2MeanCos κ) - x * su2TildeA κ x) * Real.exp (κ * x) := by
      unfold su2BeckmannB su2BeckmannA; field_simp [h1x_pos.ne']
    rw [hrew, abs_mul, abs_mul, abs_of_pos (div_pos h1R h1x_pos), abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (κ * x) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith [hm.2])
    have hmul1 : (1 - R ^ 2) / (1 - x ^ 2) * |(x - su2MeanCos κ) - x * su2TildeA κ x| ≤ 4 := by
      nlinarith [abs_nonneg ((x - su2MeanCos κ) - x * su2TildeA κ x)]
    exact mul_le_mul hmul1 hexp_le (Real.exp_pos _).le (by norm_num)
  -- Pointwise limit of `(1 - Rn^2) * su2BeckmannB κ (Rn * cos θ)` for every `θ ∈ (0, π)`:
  have hrem_tendsto : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      Tendsto (fun n => (1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ)) atTop (𝓝 0) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have h1c_pos : 0 < 1 - Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ; nlinarith
    have hbd : ∀ n, |(1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ)| ≤
        ((1 - Rn n ^ 2) / (1 - Real.cos θ ^ 2)) * (4 * Real.exp κ) := fun n => by
      set x := Rn n * Real.cos θ
      have hm := mul_cos_mem_Ioo (hRn_lt1 n) (hRn_pos n).le le_rfl θ
      obtain ⟨hm0, hm1⟩ := su2MeanCos_pos_and_lt_one hκ
      obtain ⟨hlo, hhi⟩ := su2TildeA_enclosure hκ hm.1 hm.2
      have h1x_ge : 1 - Real.cos θ ^ 2 ≤ 1 - x ^ 2 := by
        dsimp only [x]; have : Rn n ^ 2 ≤ 1 := by nlinarith [hRn_pos n, hRn_lt1 n]
        nlinarith [sq_nonneg (Real.cos θ)]
      have h1x_pos : 0 < 1 - x ^ 2 := lt_of_lt_of_le h1c_pos h1x_ge
      have hnum_bd : |(x - su2MeanCos κ) - x * su2TildeA κ x| ≤ 4 := by
        have ha_bd : |su2TildeA κ x| ≤ 2 := abs_le.mpr ⟨by linarith, by nlinarith [hm.1, hm.2]⟩
        have hx_bd : |x| ≤ 1 := abs_le.mpr ⟨hm.1.le, hm.2.le⟩
        have h1 : |x - su2MeanCos κ| ≤ 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have h2 : |x * su2TildeA κ x| ≤ 2 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg (su2TildeA κ x)]
        exact (abs_sub _ _).trans (by linarith)
      have hrew : (1 - Rn n ^ 2) * su2BeckmannB κ x =
          ((1 - Rn n ^ 2) / (1 - x ^ 2)) * ((x - su2MeanCos κ) - x * su2TildeA κ x) * Real.exp (κ * x) := by
        unfold su2BeckmannB su2BeckmannA; field_simp [h1x_pos.ne']
      have h1R_pos : 0 < 1 - Rn n ^ 2 := by nlinarith [hRn_pos n, hRn_lt1 n]
      rw [hrew, abs_mul, abs_mul, abs_of_pos (div_pos h1R_pos h1x_pos),
        abs_of_pos (Real.exp_pos _)]
      have hfrac : (1 - Rn n ^ 2) / (1 - x ^ 2) ≤ (1 - Rn n ^ 2) / (1 - Real.cos θ ^ 2) :=
        div_le_div_of_nonneg_left h1R_pos.le h1c_pos h1x_ge
      have hexp_le : Real.exp (κ * x) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith [hm.2])
      have h1 := mul_le_mul hfrac hnum_bd (abs_nonneg _) (div_nonneg h1R_pos.le h1c_pos.le)
      have h2 := mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
      linarith
    refine squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hbd n) ?_
    have h0 : Tendsto (fun n => ((1 - Rn n ^ 2) / (1 - Real.cos θ ^ 2)) * (4 * Real.exp κ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n => 1 - Rn n ^ 2) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hRn_lim.pow 2)
        simpa using h
      simpa using (hnum.div_const (1 - Real.cos θ ^ 2)).mul_const (4 * Real.exp κ)
    exact h0
  -- Apply dominated convergence on `θ ∈ [0, π]` to the `φ`-integrated boundary term!
  let I_n : ℕ → ℝ → ℝ := fun n θ =>
    ∫ φ in (0 : ℝ)..Real.pi,
      h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ) (Rn n * Real.sin θ * Real.sin φ) *
        (Rn n * beckmannAr κ φ₀ (Rn n) θ φ)
  let I_lim : ℝ → ℝ := fun θ =>
    ∫ φ in (0 : ℝ)..Real.pi,
      h (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
        ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
        Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ
  have hpt_bd : ∀ n, ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ φ ∈ Icc (0 : ℝ) Real.pi,
      |h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ) (Rn n * Real.sin θ * Real.sin φ) *
        (Rn n * beckmannAr κ φ₀ (Rn n) θ φ)| ≤ Mh * (7 * Real.exp κ) := by
    intro n θ _ φ _
    rw [abs_mul, hAr_split (hRn_pos n) (hRn_lt1 n) θ φ]
    have hR0 := hRn_pos n; have hR1 := hRn_lt1 n
    have hp_mem : ((Rn n * Real.cos θ, Rn n * Real.sin θ * Real.cos φ), Rn n * Real.sin θ * Real.sin φ) ∈
        (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1 := by
      have hc1 := abs_cos_le_one θ; have hs1 := abs_sin_le_one θ
      have hc2 := abs_cos_le_one φ; have hs2 := abs_sin_le_one φ
      have h1 : |Rn n * Real.cos θ| ≤ 1 := by rw [abs_mul, abs_of_pos hR0]; nlinarith
      have hRsin : Rn n * |Real.sin θ| ≤ 1 := by nlinarith [abs_nonneg (Real.sin θ)]
      have h2 : |Rn n * Real.sin θ * Real.cos φ| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hR0]; nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.cos φ)]
      have h3 : |Rn n * Real.sin θ * Real.sin φ| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hR0]; nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.sin φ)]
      exact ⟨⟨abs_le.mp h1, abs_le.mp h2⟩, abs_le.mp h3⟩
    have hh_le : |h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ) (Rn n * Real.sin θ * Real.sin φ)| ≤ Mh :=
      hpM hp_mem
    have hpre_le : |Rn n ^ 3 * Real.sin θ ^ 2 * Real.sin φ| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hR0]
      have hsqR : Rn n ^ 2 ≤ 1 := by nlinarith
      have hR3 : Rn n ^ 3 ≤ 1 := by nlinarith
      have hst2 : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_sin_le_one θ, abs_nonneg (Real.sin θ)]
      have hsp1 : |Real.sin φ| ≤ 1 := abs_sin_le_one φ
      have h12 : Rn n ^ 3 * |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [pow_nonneg hR0.le 3, sq_nonneg |Real.sin θ|]
      nlinarith [mul_nonneg (pow_nonneg hR0.le 3) (sq_nonneg |Real.sin θ|), abs_nonneg (Real.sin φ)]
    obtain ⟨hm0, hm1⟩ := su2MeanCos_pos_and_lt_one hκ
    have hexp_le : Real.exp (κ * (Rn n * Real.cos θ)) ≤ Real.exp κ := by
      apply Real.exp_le_exp.mpr
      have : Rn n * Real.cos θ ≤ 1 := by nlinarith [Real.cos_le_one θ]
      nlinarith
    have h1 : |(Rn n * Real.cos θ - su2MeanCos κ) * Real.exp (κ * (Rn n * Real.cos θ))| ≤ 2 * Real.exp κ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have : |Rn n * Real.cos θ - su2MeanCos κ| ≤ 2 := abs_le.mpr ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩
      exact mul_le_mul this hexp_le (Real.exp_pos _).le (by norm_num)
    have h2 : |(1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ)| ≤ 4 * Real.exp κ :=
      hrem_bd hR0 hR1 θ
    have h3 : |Rn n * Real.sin φ₀ * Real.exp (κ * (Rn n * Real.cos θ)) * Real.sin θ * Real.cos φ| ≤ Real.exp κ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hR0, abs_of_pos (Real.exp_pos _)]
      have hsc : Rn n * |Real.sin φ₀| ≤ 1 := by nlinarith [abs_sin_le_one φ₀, abs_nonneg (Real.sin φ₀)]
      have hsc2 : |Real.sin θ| * |Real.cos φ| ≤ 1 := by nlinarith [abs_sin_le_one θ, abs_cos_le_one φ, abs_nonneg (Real.sin θ), abs_nonneg (Real.cos φ)]
      have ha : Rn n * |Real.sin φ₀| * Real.exp (κ * (Rn n * Real.cos θ)) ≤ Real.exp κ :=
        (mul_le_of_le_one_left (Real.exp_pos _).le hsc).trans hexp_le
      have hrew3 : Rn n * |Real.sin φ₀| * Real.exp (κ * (Rn n * Real.cos θ)) * |Real.sin θ| * |Real.cos φ| =
          (Rn n * |Real.sin φ₀| * Real.exp (κ * (Rn n * Real.cos θ))) * (|Real.sin θ| * |Real.cos φ|) := by ring
      rw [hrew3]
      exact (mul_le_of_le_one_right (by positivity) hsc2).trans ha
    have hbr_le : |Real.cos φ₀ * ((Rn n * Real.cos θ - su2MeanCos κ) * Real.exp (κ * (Rn n * Real.cos θ)) -
        (1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ)) +
        Rn n * Real.sin φ₀ * Real.exp (κ * (Rn n * Real.cos θ)) * Real.sin θ * Real.cos φ| ≤ 7 * Real.exp κ := by
      have hsub : |(Rn n * Real.cos θ - su2MeanCos κ) * Real.exp (κ * (Rn n * Real.cos θ)) -
          (1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ)| ≤ 6 * Real.exp κ :=
        (abs_sub _ _).trans (by linarith)
      have hc : |Real.cos φ₀ * ((Rn n * Real.cos θ - su2MeanCos κ) * Real.exp (κ * (Rn n * Real.cos θ)) -
          (1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ))| ≤ 6 * Real.exp κ := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one φ₀)).trans hsub
      exact (abs_add_le _ _).trans (by linarith)
    have hAr_le : |Rn n ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
        (Real.cos φ₀ * ((Rn n * Real.cos θ - su2MeanCos κ) * Real.exp (κ * (Rn n * Real.cos θ)) -
          (1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ)) +
         Rn n * Real.sin φ₀ * Real.exp (κ * (Rn n * Real.cos θ)) * Real.sin θ * Real.cos φ)| ≤ 7 * Real.exp κ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hpre_le).trans hbr_le
    exact mul_le_mul hh_le hAr_le (abs_nonneg _) (abs_nonneg _)
  have hIn_tendsto : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, Tendsto (fun n => I_n n θ) atTop (𝓝 (I_lim θ)) := by
    intro θ hθ
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ => Mh * (7 * Real.exp κ)) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      have hcAr := (continuousOn_beckmann_box κ φ₀ (hRn_pos n).le (hRn_lt1 n)).1
      have hch_φ : Continuous (fun φ : ℝ => h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ)
          (Rn n * Real.sin θ * Real.sin φ)) :=
        hh_cont.comp (show Continuous (fun φ : ℝ =>
          ((Rn n * Real.cos θ, Rn n * Real.sin θ * Real.cos φ), Rn n * Real.sin θ * Real.sin φ)) by fun_prop)
      have hc : ContinuousOn (fun φ =>
          h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ) (Rn n * Real.sin θ * Real.sin φ) *
            (Rn n * beckmannAr κ φ₀ (Rn n) θ φ)) (Icc 0 Real.pi) :=
        hch_φ.continuousOn.mul
          ((continuousOn_box_φ hcAr ⟨(hRn_pos n).le, le_rfl⟩ ⟨hθ.1.le, hθ.2.le⟩).const_mul (Rn n))
      rw [uIoc_of_le Real.pi_pos.le]
      exact (hc.intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun φ hφ => ?_
      rw [uIoc_of_le Real.pi_pos.le] at hφ
      simpa [Real.norm_eq_abs] using hpt_bd n θ ⟨hθ.1.le, hθ.2.le⟩ φ ⟨hφ.1.le, hφ.2⟩
    · refine Eventually.of_forall fun φ _ => ?_
      simp_rw [hAr_split (hRn_pos _) (hRn_lt1 _) θ φ]
      have hh_lim : Tendsto (fun n =>
          h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ) (Rn n * Real.sin θ * Real.sin φ))
          atTop (𝓝 (h (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ))) := by
        have hc : Continuous (fun r : ℝ => h (r * Real.cos θ) (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ)) :=
          hh_cont.comp (show Continuous (fun r : ℝ =>
            ((r * Real.cos θ, r * Real.sin θ * Real.cos φ), r * Real.sin θ * Real.sin φ)) by fun_prop)
        simpa [Function.comp_def] using (hc.continuousAt (x := 1)).tendsto.comp hRn_lim
      have hexp_lim : Tendsto (fun n => Real.exp (κ * (Rn n * Real.cos θ))) atTop (𝓝 (Real.exp (κ * Real.cos θ))) := by
        have hc : Continuous (fun r : ℝ => Real.exp (κ * (r * Real.cos θ))) := by fun_prop
        simpa [Function.comp_def] using (hc.continuousAt (x := 1)).tendsto.comp hRn_lim
      have hterm_lim : Tendsto (fun n =>
          Rn n ^ 3 * Real.sin θ ^ 2 * Real.sin φ *
            (Real.cos φ₀ * ((Rn n * Real.cos θ - su2MeanCos κ) * Real.exp (κ * (Rn n * Real.cos θ)) -
              (1 - Rn n ^ 2) * su2BeckmannB κ (Rn n * Real.cos θ)) +
             Rn n * Real.sin φ₀ * Real.exp (κ * (Rn n * Real.cos θ)) * Real.sin θ * Real.cos φ))
          atTop (𝓝 (((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
            Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ)) := by
        have h1 := (((hRn_lim.pow 3).mul_const (Real.sin θ ^ 2)).mul_const (Real.sin φ)).mul
          (((((hRn_lim.mul_const (Real.cos θ)).sub_const (su2MeanCos κ)).mul hexp_lim).sub
            (hrem_tendsto θ hθ)).const_mul (Real.cos φ₀) |>.add
            ((((hRn_lim.mul_const (Real.sin φ₀)).mul hexp_lim).mul_const (Real.sin θ)).mul_const (Real.cos φ)))
        convert h1 using 1; ring
      have hprod := hh_lim.mul hterm_lim
      convert hprod using 1; ring
  have houter_tendsto : Tendsto (fun n => ∫ θ in (0 : ℝ)..Real.pi, I_n n θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..Real.pi, I_lim θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ => Real.pi * (Mh * (7 * Real.exp κ))) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      have hcAr := (continuousOn_beckmann_box κ φ₀ (hRn_pos n).le (hRn_lt1 n)).1
      have hch_2 : Continuous (fun p : ℝ × ℝ => h (Rn n * Real.cos p.1) (Rn n * Real.sin p.1 * Real.cos p.2)
          (Rn n * Real.sin p.1 * Real.sin p.2)) :=
        hh_cont.comp (show Continuous (fun p : ℝ × ℝ =>
          ((Rn n * Real.cos p.1, Rn n * Real.sin p.1 * Real.cos p.2), Rn n * Real.sin p.1 * Real.sin p.2)) by fun_prop)
      have hc2 : ContinuousOn (fun p : ℝ × ℝ =>
          h (Rn n * Real.cos p.1) (Rn n * Real.sin p.1 * Real.cos p.2) (Rn n * Real.sin p.1 * Real.sin p.2) *
            (Rn n * beckmannAr κ φ₀ (Rn n) p.1 p.2)) (Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi) :=
        hch_2.continuousOn.mul ((continuousOn_box_θφ hcAr ⟨(hRn_pos n).le, le_rfl⟩).const_mul (Rn n))
      rw [uIoc_of_le Real.pi_pos.le]
      exact ((continuousOn_Icc_intervalIntegral Real.pi_pos.le Real.pi_pos.le
        (F := fun θ φ => h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ)
          (Rn n * Real.sin θ * Real.sin φ) * (Rn n * beckmannAr κ φ₀ (Rn n) θ φ))
        hc2).intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ hθ => ?_
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      rw [Real.norm_eq_abs]
      refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
      have hcAr := (continuousOn_beckmann_box κ φ₀ (hRn_pos n).le (hRn_lt1 n)).1
      have hch_φ : Continuous (fun φ : ℝ => h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ)
          (Rn n * Real.sin θ * Real.sin φ)) :=
        hh_cont.comp (show Continuous (fun φ : ℝ =>
          ((Rn n * Real.cos θ, Rn n * Real.sin θ * Real.cos φ), Rn n * Real.sin θ * Real.sin φ)) by fun_prop)
      have hi : IntervalIntegrable (fun φ =>
          h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ) (Rn n * Real.sin θ * Real.sin φ) *
            (Rn n * beckmannAr κ φ₀ (Rn n) θ φ)) volume 0 Real.pi :=
        (hch_φ.continuousOn.mul
          ((continuousOn_box_φ hcAr ⟨(hRn_pos n).le, le_rfl⟩ ⟨hθ.1.le, hθ.2⟩).const_mul (Rn n))).intervalIntegrable_of_Icc
          Real.pi_pos.le
      have h2 := intervalIntegral.integral_mono_on Real.pi_pos.le hi.abs intervalIntegrable_const
        (fun φ hφ => hpt_bd n θ ⟨hθ.1.le, hθ.2⟩ φ hφ)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2; exact h2
    · -- `I_n n θ → I_lim θ` a.e. on `Ioc 0 π` (everywhere except `θ = π`!)
      have hae : ∀ᵐ θ ∂volume, θ ∈ Ioc (0 : ℝ) Real.pi → θ ∈ Ioo (0 : ℝ) Real.pi := by
        have hsing : volume ({Real.pi} : Set ℝ) = 0 := Real.volume_singleton
        rw [ae_iff]
        refine measure_mono_null (fun θ h => ?_) hsing
        simp only [Set.mem_ofPred_eq, not_imp] at h
        exact Set.mem_singleton_iff.mpr (le_antisymm h.1.2 (not_lt.mp (fun hlt => h.2 ⟨h.1.1, hlt⟩)))
      filter_upwards [hae] with θ hθ_imp hθ_mem
      rw [uIoc_of_le Real.pi_pos.le] at hθ_mem
      exact hIn_tendsto θ (hθ_imp hθ_mem)
  -- Each `n` obeys `|(1/(2 Z₁)) * (1/Rn n) * ∫ I_n| ≤ su2CPerp κ`, so `|(1/(2 Z₁)) * ∫ I_n| ≤ Rn n * su2CPerp κ`!
  have hle_n : ∀ n, |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, I_n n θ| ≤ Rn n * su2CPerp κ := fun n => by
    have hb := spherical_beckmann_box_bound hκ φ₀ (hRn_pos n) (hRn_lt1 n) h hx hy hρ
      hh_cont hhx_cont hhy_cont hhρ_cont hd_x hd_y hd_ρ hlip
    set J := ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
      h (Rn n * Real.cos θ) (Rn n * Real.sin θ * Real.cos φ) (Rn n * Real.sin θ * Real.sin φ) *
        beckmannAr κ φ₀ (Rn n) θ φ
    have hfac : (∫ θ in (0 : ℝ)..Real.pi, I_n n θ) = Rn n * J := by
      dsimp only [J]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [I_n]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => by ring
    rw [hfac, show (1 / (2 * su2Z1 κ)) * (Rn n * J) = Rn n * ((1 / (2 * su2Z1 κ)) * J) by ring,
      abs_mul, abs_of_pos (hRn_pos n)]
    exact mul_le_mul_of_nonneg_left hb (hRn_pos n).le
  have hlim_lhs : Tendsto (fun n => |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, I_n n θ|)
      atTop (𝓝 |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, I_lim θ|) :=
    (houter_tendsto.const_mul (1 / (2 * su2Z1 κ))).abs
  have hlim_rhs : Tendsto (fun n => Rn n * su2CPerp κ) atTop (𝓝 (su2CPerp κ)) := by
    simpa using hRn_lim.mul_const (su2CPerp κ)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_n)

end SphericalBoxBeckmann

/-! ## Section 3: `rot23` Averaging, McShane Extension, 3D `C¹` Bump Mollifier, & Canonical `Lip₁` Bound -/

section CanonicalLip1Beckmann

/-- Rotation of coordinates `(2, 3)` of `u ∈ SU2` by angle `ψ`. -/
def rot23 (ψ : ℝ) (u : SU2) : SU2 :=
  ⟨![u.1 0, u.1 1, u.1 2 * Real.cos ψ - u.1 3 * Real.sin ψ,
     u.1 2 * Real.sin ψ + u.1 3 * Real.cos ψ], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hu := u.2
    linear_combination hu + (u.1 2 ^ 2 + u.1 3 ^ 2) * Real.sin_sq_add_cos_sq ψ⟩

private lemma continuous_rot23 : Continuous (fun p : ℝ × SU2 => rot23 p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  fin_cases k
  · exact (continuous_su2_coord 0).comp continuous_snd
  · exact (continuous_su2_coord 1).comp continuous_snd
  · exact (((continuous_su2_coord 2).comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)).sub
      (((continuous_su2_coord 3).comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst))
  · exact (((continuous_su2_coord 2).comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)).add
      (((continuous_su2_coord 3).comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst))

private lemma rot23_add (ψ₁ ψ₂ : ℝ) (u : SU2) :
    rot23 ψ₁ (rot23 ψ₂ u) = rot23 (ψ₁ + ψ₂) u := by
  apply Subtype.ext; funext k; fin_cases k
  · simp [rot23]
  · simp [rot23]
  · simp only [rot23, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_add, Real.sin_add]; ring
  · simp only [rot23, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_add, Real.sin_add]; ring

private lemma rot23_su2Sph (ψ₀ θ φ ψ : ℝ) :
    rot23 ψ₀ (su2Sph θ φ ψ) = su2Sph θ φ (ψ + ψ₀) := by
  apply Subtype.ext; funext k; fin_cases k
  · simp [rot23, su2Sph]
  · simp [rot23, su2Sph]
  · simp only [rot23, su2Sph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_add, Real.sin_add]; ring
  · simp only [rot23, su2Sph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.cos_add, Real.sin_add]; ring

private lemma su2ChordDist_rot23 (ψ : ℝ) (u v : SU2) :
    su2ChordDist (rot23 ψ u) (rot23 ψ v) = su2ChordDist u v := by
  unfold su2ChordDist su2ChordSq
  congr 1
  unfold qnormSq qdot
  simp only [Pi.sub_apply, rot23, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((u.1 2 - v.1 2) ^ 2 + (u.1 3 - v.1 3) ^ 2) * Real.sin_sq_add_cos_sq ψ

private lemma continuous_of_isChordalLip1' {f : SU2 → ℝ} (hf : IsChordalLip1 f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro u ε hε
  have hcd : Continuous (fun v : SU2 => su2ChordDist u v) := by
    unfold su2ChordDist su2ChordSq
    have hq : Continuous (fun v : SU2 => qnormSq (u.1 - v.1)) := by
      unfold qnormSq qdot; simp only [Pi.sub_apply]
      have hc : ∀ k : Fin 4, Continuous (fun v : SU2 => (u.1 k - v.1 k) * (u.1 k - v.1 k)) := fun k =>
        (continuous_const.sub (continuous_su2_coord k)).mul (continuous_const.sub (continuous_su2_coord k))
      exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
    exact Real.continuous_sqrt.comp hq
  have h0 : su2ChordDist u u = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
  have hnhds : {v : SU2 | su2ChordDist u v < ε} ∈ 𝓝 u :=
    (isOpen_lt hcd continuous_const).mem_nhds (by simpa [h0] using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hsym : su2ChordDist v u = su2ChordDist u v := by
    unfold su2ChordDist su2ChordSq; congr 1
    unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
  exact (hf v u).trans_lt (by rw [hsym]; exact hball hv)

/-- `rot23`-averaged observable `fBar f u = (1/(2π)) ∫_0^{2π} f(rot23 ψ u) dψ`. -/
def fBar (f : SU2 → ℝ) (u : SU2) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), f (rot23 ψ u)

private lemma fBar_isChordalLip1 {f : SU2 → ℝ} (hf : IsChordalLip1 f) : IsChordalLip1 (fBar f) := by
  have hf_c := continuous_of_isChordalLip1' hf
  intro u v
  unfold fBar
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hi1 : IntervalIntegrable (fun ψ => f (rot23 ψ u)) volume 0 (2 * Real.pi) :=
    (hf_c.comp (continuous_rot23.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ψ => f (rot23 ψ v)) volume 0 (2 * Real.pi) :=
    (hf_c.comp (continuous_rot23.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hle : |∫ ψ in (0 : ℝ)..(2 * Real.pi), (f (rot23 ψ u) - f (rot23 ψ v))| ≤
      (2 * Real.pi) * su2ChordDist u v := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    have h2 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hi1.sub hi2).abs intervalIntegrable_const fun ψ _ => by
        simpa [su2ChordDist_rot23] using hf (rot23 ψ u) (rot23 ψ v)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2; exact h2
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (2 * Real.pi))
  have hcancel : (1 / (2 * Real.pi)) * ((2 * Real.pi) * su2ChordDist u v) = su2ChordDist u v := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma fBar_rot23 (f : SU2 → ℝ) (ψ₀ : ℝ) (u : SU2) : fBar f (rot23 ψ₀ u) = fBar f u := by
  unfold fBar; congr 1
  simp_rw [rot23_add]
  have hper : Function.Periodic (fun ψ => f (rot23 ψ u)) (2 * Real.pi) := fun ψ => by
    change f (rot23 (ψ + 2 * Real.pi) u) = f (rot23 ψ u)
    congr 1; apply Subtype.ext; funext k; fin_cases k <;>
      simp [rot23, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := intervalIntegral.integral_comp_add_right (fun ψ => f (rot23 ψ u)) ψ₀ (a := 0) (b := 2 * Real.pi)
  rw [zero_add] at hshift
  rw [hshift, add_comm (2 * Real.pi) ψ₀, hper.intervalIntegral_add_eq ψ₀ 0, zero_add]

private lemma fBar_lip_cyl {f : SU2 → ℝ} (hf : IsChordalLip1 f) (u v : SU2) :
    |fBar f u - fBar f v| ≤
      Real.sqrt ((u.1 0 - v.1 0) ^ 2 + (u.1 1 - v.1 1) ^ 2 +
        (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2) - Real.sqrt (v.1 2 ^ 2 + v.1 3 ^ 2)) ^ 2) := by
  have hlip := fBar_isChordalLip1 hf
  set ρu := Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2)
  set ρv := Real.sqrt (v.1 2 ^ 2 + v.1 3 ^ 2)
  have hρu_sq : ρu ^ 2 = u.1 2 ^ 2 + u.1 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hρv_sq : ρv ^ 2 = v.1 2 ^ 2 + v.1 3 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hu0 : ρu = 0
  · have hu23 : u.1 2 = 0 ∧ u.1 3 = 0 := by
      have h0 : u.1 2 ^ 2 + u.1 3 ^ 2 = 0 := by nlinarith [hρu_sq]
      exact ⟨by nlinarith [sq_nonneg (u.1 2), sq_nonneg (u.1 3)],
             by nlinarith [sq_nonneg (u.1 2), sq_nonneg (u.1 3)]⟩
    refine (hlip u v).trans (le_of_eq ?_)
    unfold su2ChordDist su2ChordSq qnormSq qdot; simp only [Pi.sub_apply]
    congr 1; rw [hu0, hu23.1, hu23.2]; linear_combination -hρv_sq
  · by_cases hv0 : ρv = 0
    · have hv23 : v.1 2 = 0 ∧ v.1 3 = 0 := by
        have h0 : v.1 2 ^ 2 + v.1 3 ^ 2 = 0 := by nlinarith [hρv_sq]
        exact ⟨by nlinarith [sq_nonneg (v.1 2), sq_nonneg (v.1 3)],
               by nlinarith [sq_nonneg (v.1 2), sq_nonneg (v.1 3)]⟩
      refine (hlip u v).trans (le_of_eq ?_)
      unfold su2ChordDist su2ChordSq qnormSq qdot; simp only [Pi.sub_apply]
      congr 1; rw [hv0, hv23.1, hv23.2]; linear_combination -hρu_sq
    · have hρu_pos : 0 < ρu := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hu0)
      have hρv_pos : 0 < ρv := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv0)
      set c : ℝ := (u.1 2 * v.1 2 + u.1 3 * v.1 3) / (ρu * ρv)
      set s : ℝ := (u.1 3 * v.1 2 - u.1 2 * v.1 3) / (ρu * ρv)
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]; field_simp [hρu_pos.ne', hρv_pos.ne']
        linear_combination -(v.1 2 ^ 2 + v.1 3 ^ 2) * hρu_sq - ρu ^ 2 * hρv_sq
      have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
      have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
      let ψ₀ : ℝ := if 0 ≤ s then Real.arccos c else -Real.arccos c
      have hcosψ : Real.cos ψ₀ = c := by
        dsimp only [ψ₀]; split_ifs <;> simp [Real.cos_arccos hc1 hc2]
      have hsinψ : Real.sin ψ₀ = s := by
        have hsq : Real.sqrt (1 - c ^ 2) = |s| := by
          rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
        dsimp only [ψ₀]; split_ifs with hs
        · rw [Real.sin_arccos, hsq, abs_of_nonneg hs]
        · push Not at hs; rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg hs, neg_neg]
      rw [← fBar_rot23 f ψ₀ v]
      refine (hlip u (rot23 ψ₀ v)).trans (le_of_eq ?_)
      unfold su2ChordDist su2ChordSq qnormSq qdot
      simp only [Pi.sub_apply, rot23, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hcosψ, hsinψ]
      congr 1
      have hr2 : v.1 2 * c - v.1 3 * s = (ρv / ρu) * u.1 2 := by
        dsimp only [c, s]; field_simp [hρu_pos.ne', hρv_pos.ne']
        linear_combination -u.1 2 * hρv_sq
      have hr3 : v.1 2 * s + v.1 3 * c = (ρv / ρu) * u.1 3 := by
        dsimp only [c, s]; field_simp [hρu_pos.ne', hρv_pos.ne']
        linear_combination -u.1 3 * hρv_sq
      rw [hr2, hr3]
      have hcomb : (u.1 2 - ρv / ρu * u.1 2) * (u.1 2 - ρv / ρu * u.1 2) +
          (u.1 3 - ρv / ρu * u.1 3) * (u.1 3 - ρv / ρu * u.1 3) = (ρu - ρv) ^ 2 := by
        have hfac : (u.1 2 - ρv / ρu * u.1 2) * (u.1 2 - ρv / ρu * u.1 2) +
            (u.1 3 - ρv / ρu * u.1 3) * (u.1 3 - ρv / ρu * u.1 3) =
            (1 - ρv / ρu) ^ 2 * (u.1 2 ^ 2 + u.1 3 ^ 2) := by ring
        rw [hfac, ← hρu_sq]; field_simp [hρu_pos.ne']
      linarith

/-- 3D Euclidean distance helper. -/
private def dist3 (x₁ y₁ ρ₁ x₂ y₂ ρ₂ : ℝ) : ℝ :=
  Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (ρ₁ - ρ₂) ^ 2)

private lemma dist3_triangle (x₁ y₁ ρ₁ x₂ y₂ ρ₂ x₃ y₃ ρ₃ : ℝ) :
    dist3 x₁ y₁ ρ₁ x₃ y₃ ρ₃ ≤ dist3 x₁ y₁ ρ₁ x₂ y₂ ρ₂ + dist3 x₂ y₂ ρ₂ x₃ y₃ ρ₃ := by
  unfold dist3
  set a₁ := x₁ - x₂; set a₂ := y₁ - y₂; set a₃ := ρ₁ - ρ₂
  set b₁ := x₂ - x₃; set b₂ := y₂ - y₃; set b₃ := ρ₂ - ρ₃
  have hcs : (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁), sq_nonneg (a₂ * b₃ - a₃ * b₂)]
  have hdot : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans ((Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rwa [sq_abs]))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsqA : Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hsqB : Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) ^ 2 = b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hsum : (x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2 + (ρ₁ - ρ₃) ^ 2 =
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) + (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) + 2 * (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) := by
    dsimp only [a₁, a₂, a₃, b₁, b₂, b₃]; ring
  nlinarith

/-- McShane 1-Lipschitz extension of `fBar f` to all of `ℝ³`. -/
private def mcshane3 (f : SU2 → ℝ) (x y ρ : ℝ) : ℝ :=
  ⨅ u : SU2, (fBar f u + dist3 x y ρ (u.1 0) (u.1 1) (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2)))

private lemma mcshane3_lip {f : SU2 → ℝ} (hf : IsChordalLip1 f) (x₁ y₁ ρ₁ x₂ y₂ ρ₂ : ℝ) :
    |mcshane3 f x₁ y₁ ρ₁ - mcshane3 f x₂ y₂ ρ₂| ≤ dist3 x₁ y₁ ρ₁ x₂ y₂ ρ₂ := by
  have hfbar_c : Continuous (fBar f) := continuous_of_isChordalLip1' (fBar_isChordalLip1 hf)
  have hbdd : ∀ x y ρ, BddBelow (Set.range fun u : SU2 =>
      fBar f u + dist3 x y ρ (u.1 0) (u.1 1) (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2))) := fun x y ρ => by
    obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfbar_c.continuousOn
    refine ⟨fBar f u0, ?_⟩
    rintro _ ⟨u, rfl⟩
    have h1 : fBar f u0 ≤ fBar f u := hu0 (Set.mem_univ u)
    have h2 : 0 ≤ dist3 x y ρ (u.1 0) (u.1 1) (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2)) := Real.sqrt_nonneg _
    linarith
  have hone : ∀ a₁ b₁ c₁ a₂ b₂ c₂,
      mcshane3 f a₁ b₁ c₁ - mcshane3 f a₂ b₂ c₂ ≤ dist3 a₁ b₁ c₁ a₂ b₂ c₂ := fun a₁ b₁ c₁ a₂ b₂ c₂ => by
    have hle : mcshane3 f a₁ b₁ c₁ ≤ mcshane3 f a₂ b₂ c₂ + dist3 a₁ b₁ c₁ a₂ b₂ c₂ := by
      unfold mcshane3
      have h1 : ∀ u : SU2,
          (⨅ v : SU2, (fBar f v + dist3 a₁ b₁ c₁ (v.1 0) (v.1 1) (Real.sqrt (v.1 2 ^ 2 + v.1 3 ^ 2)))) -
            dist3 a₁ b₁ c₁ a₂ b₂ c₂ ≤
          fBar f u + dist3 a₂ b₂ c₂ (u.1 0) (u.1 1) (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2)) := fun u => by
        have hci := ciInf_le (hbdd a₁ b₁ c₁) u
        have htri := dist3_triangle a₁ b₁ c₁ a₂ b₂ c₂ (u.1 0) (u.1 1) (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2))
        linarith
      linarith [le_ciInf h1]
    linarith
  have hsym : dist3 x₂ y₂ ρ₂ x₁ y₁ ρ₁ = dist3 x₁ y₁ ρ₁ x₂ y₂ ρ₂ := by
    unfold dist3; congr 1; ring
  exact abs_le.mpr ⟨by linarith [hone x₂ y₂ ρ₂ x₁ y₁ ρ₁], hone x₁ y₁ ρ₁ x₂ y₂ ρ₂⟩

private lemma mcshane3_on_su2Sph {f : SU2 → ℝ} (hf : IsChordalLip1 f)
    {θ φ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) (hφ : φ ∈ Icc (0 : ℝ) Real.pi) :
    mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) =
      fBar f (su2Sph θ φ 0) := by
  have hfbar_c : Continuous (fBar f) := continuous_of_isChordalLip1' (fBar_isChordalLip1 hf)
  have hbdd : BddBelow (Set.range fun u : SU2 =>
      fBar f u + dist3 (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ)
        (u.1 0) (u.1 1) (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2))) := by
    obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfbar_c.continuousOn
    refine ⟨fBar f u0, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only; unfold dist3
    have hle : fBar f u0 ≤ fBar f u := hu0 (Set.mem_univ u)
    linarith [Real.sqrt_nonneg ((Real.cos θ - u.1 0) ^ 2 + (Real.sin θ * Real.cos φ - u.1 1) ^ 2 + (Real.sin θ * Real.sin φ - Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2)) ^ 2)]
  have hnn : 0 ≤ Real.sin θ * Real.sin φ :=
    mul_nonneg (Real.sin_nonneg_of_mem_Icc hθ) (Real.sin_nonneg_of_mem_Icc hφ)
  have hρ_eq : Real.sqrt ((su2Sph θ φ 0).1 2 ^ 2 + (su2Sph θ φ 0).1 3 ^ 2) = Real.sin θ * Real.sin φ := by
    simp only [su2Sph, Matrix.cons_val, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sq, add_zero]
    rw [← sq, Real.sqrt_sq hnn]
  apply le_antisymm
  · have hle := ciInf_le hbdd (su2Sph θ φ 0)
    have h0 : dist3 (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ)
        ((su2Sph θ φ 0).1 0) ((su2Sph θ φ 0).1 1) (Real.sqrt ((su2Sph θ φ 0).1 2 ^ 2 + (su2Sph θ φ 0).1 3 ^ 2)) = 0 := by
      rw [hρ_eq]; unfold dist3 su2Sph; simp
    unfold mcshane3; linarith
  · refine le_ciInf fun u => ?_
    have hlip := fBar_lip_cyl hf (su2Sph θ φ 0) u
    have hdist_eq : dist3 (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ)
        (u.1 0) (u.1 1) (Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2)) =
        Real.sqrt (((su2Sph θ φ 0).1 0 - u.1 0) ^ 2 + ((su2Sph θ φ 0).1 1 - u.1 1) ^ 2 +
          (Real.sqrt ((su2Sph θ φ 0).1 2 ^ 2 + (su2Sph θ φ 0).1 3 ^ 2) - Real.sqrt (u.1 2 ^ 2 + u.1 3 ^ 2)) ^ 2) := by
      rw [hρ_eq]; unfold dist3 su2Sph; simp
    rw [hdist_eq]
    linarith [(abs_le.mp hlip).2]

/-- 1D `C¹` compactly supported bump kernel `bump1(t) = (15/16) (max 0 (1 - t²))²`. -/
private def bump1 (t : ℝ) : ℝ := (15 / 16 : ℝ) * (max 0 (1 - t ^ 2)) ^ 2
private def bump1' (t : ℝ) : ℝ := -(15 / 4 : ℝ) * t * max 0 (1 - t ^ 2)

private lemma bump1_nonneg (t : ℝ) : 0 ≤ bump1 t := by unfold bump1; positivity
private lemma continuous_bump1 : Continuous bump1 := by unfold bump1; fun_prop
private lemma continuous_bump1' : Continuous bump1' := by unfold bump1'; fun_prop

private lemma bump1_eq_zero_of_abs_ge_one {t : ℝ} (ht : 1 ≤ |t|) : bump1 t = 0 := by
  have hle : 1 - t ^ 2 ≤ 0 := by nlinarith [sq_abs t]
  unfold bump1; rw [max_eq_left hle]; ring

private lemma bump1_integral : (∫ t in (-1 : ℝ)..1, bump1 t) = 1 := by
  have hcongr : (∫ t in (-1 : ℝ)..1, bump1 t) = ∫ t in (-1 : ℝ)..1, (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    unfold bump1; rw [max_eq_right (by nlinarith [ht.1, ht.2])]
  rw [hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun t => (15 / 16 : ℝ) * (t - (2 / 3 : ℝ) * t ^ 3 + (1 / 5 : ℝ) * t ^ 5))
    (f' := fun t => (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2)
    (fun t _ => by
      have hd := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))).add
        ((hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ))).const_mul (15 / 16 : ℝ)
      exact hd.congr_deriv (by push_cast; ring))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [hftc]; norm_num

private lemma hasDerivAt_bump1 (t : ℝ) : HasDerivAt bump1 (bump1' t) t := by
  by_cases hlt : |t| < 1
  · have hopen : {u : ℝ | |u| < 1} ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hev : bump1 =ᶠ[𝓝 t] fun u => (15 / 16 : ℝ) * (1 - u ^ 2) ^ 2 := by
      filter_upwards [hopen] with u hu
      have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_lt.mp hu]
      unfold bump1; rw [max_eq_right h1]
    have hd : HasDerivAt (fun u => (15 / 16 : ℝ) * (1 - u ^ 2) ^ 2) (bump1' t) t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * t)) t := by
        have h := (hasDerivAt_pow 2 t).const_sub (1 : ℝ); convert h using 1; ring
      have h2 := (h1.pow 2).const_mul (15 / 16 : ℝ)
      convert h2 using 1
      unfold bump1'; rw [max_eq_right (by nlinarith [abs_lt.mp hlt])]; ring
    exact hd.congr_of_eventuallyEq hev
  · by_cases hgt : 1 < |t|
    · have hopen : {u : ℝ | 1 < |u|} ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have hev : bump1 =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen] with u hu
        exact bump1_eq_zero_of_abs_ge_one hu.le
      have h0 : bump1' t = 0 := by
        unfold bump1'; rw [max_eq_left (by nlinarith [sq_abs t])]; ring
      rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, habs1]; norm_num
      have h0 : bump1' t = 0 := by unfold bump1'; rw [ht2]; simp
      have hb0 : bump1 t = 0 := by unfold bump1; rw [ht2]; simp
      rw [h0, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ * (bump1 (t + s) - bump1 t)‖ ≤ (15 / 16 : ℝ) * (2 + |s|) ^ 2 * |s| := fun s hs => by
        rw [hb0, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (bump1_nonneg _)]
        have h1 : max 0 (1 - (t + s) ^ 2) ≤ (2 + |s|) * |s| := by
          refine max_le (by positivity) ?_
          have heq : 1 - (t + s) ^ 2 = -(2 * t + s) * s := by nlinarith [ht2]
          rw [heq]
          have h2 : |-(2 * t + s) * s| ≤ (2 + |s|) * |s| := by
            rw [abs_mul, abs_neg]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)
            calc |2 * t + s| ≤ |2 * t| + |s| := abs_add_le _ _
              _ = 2 * |t| + |s| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ = 2 + |s| := by rw [habs1]; ring
          exact (le_abs_self _).trans h2
        have hsq := pow_le_pow_left₀ (le_max_left 0 _) h1 2
        unfold bump1
        have h3 : |s|⁻¹ * ((15 / 16 : ℝ) * max 0 (1 - (t + s) ^ 2) ^ 2) ≤
            |s|⁻¹ * ((15 / 16 : ℝ) * ((2 + |s|) * |s|) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
        have h4 : |s|⁻¹ * ((15 / 16 : ℝ) * ((2 + |s|) * |s|) ^ 2) = (15 / 16 : ℝ) * (2 + |s|) ^ 2 * |s| := by
          have ha : |s| ≠ 0 := abs_ne_zero.mpr hs
          field_simp [ha]
        linarith
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => hbd s hs) ?_
      have hc : Continuous (fun s : ℝ => (15 / 16 : ℝ) * (2 + |s|) ^ 2 * |s|) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- 1D bump convolution `conv1 ε g x = ∫ u in (-1)..1, bump1 u * g (x - ε * u)` is `C¹` for ANY continuous `g`! -/
private lemma hasDerivAt_conv1 {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun s => ∫ u in (-1 : ℝ)..1, bump1 u * g (s - ε * u))
      ((1 / ε) * ∫ u in (-1 : ℝ)..1, bump1' u * g (x - ε * u)) x := by
  set M : ℝ := |x| + ε + 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  -- On `Metric.ball x 1`, `∫_{-1}^1 bump1 u * g (s - ε u) = (1/ε) ∫_{-M}^M bump1 ((s - y)/ε) * g y`!
  have hrew : ∀ s ∈ Metric.ball x 1,
      (∫ u in (-1 : ℝ)..1, bump1 u * g (s - ε * u)) =
      (1 / ε) * ∫ y in (-M)..M, bump1 ((s - y) / ε) * g y := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_bd : |s| < |x| + 1 := by linarith [abs_sub_abs_le_abs_sub s x]
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (-1 : ℝ)) (b := 1)
      (g := fun y => bump1 ((s - y) / ε) * g y)
      (f := fun u => s - ε * u) (f' := fun _ => -ε)
      (fun u _ => (((hasDerivAt_id u).const_mul ε).const_sub s).congr_deriv (by ring))
      continuous_const.continuousOn
      ((continuous_bump1.comp ((continuous_const.sub continuous_id).div_const ε)).mul hg)
    have hpt : (∫ u in (-1 : ℝ)..1, ((fun y => bump1 ((s - y) / ε) * g y) ∘ fun u => s - ε * u) u * -ε) =
        (-ε) * ∫ u in (-1 : ℝ)..1, bump1 u * g (s - ε * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Function.comp_def]
      have harg : (s - (s - ε * u)) / ε = u := by field_simp [hε.ne']; ring
      rw [harg]; ring
    rw [hpt, show s - ε * (-1 : ℝ) = s + ε by ring, show s - ε * (1 : ℝ) = s - ε by ring,
      intervalIntegral.integral_symm (s - ε) (s + ε)] at hsub
    have hcore : (∫ u in (-1 : ℝ)..1, bump1 u * g (s - ε * u)) =
        (1 / ε) * ∫ y in (s - ε)..(s + ε), bump1 ((s - y) / ε) * g y := by
      have : ε * (∫ u in (-1 : ℝ)..1, bump1 u * g (s - ε * u)) =
          ∫ y in (s - ε)..(s + ε), bump1 ((s - y) / ε) * g y := by linarith
      rw [← this]; field_simp [hε.ne']
    rw [hcore]; congr 1
    have hc_y : Continuous (fun y => bump1 ((s - y) / ε) * g y) :=
      (continuous_bump1.comp ((continuous_const.sub continuous_id).div_const ε)).mul hg
    have hlt1 : -M ≤ s - ε := by dsimp only [M]; linarith [(abs_lt.mp hs_bd).1]
    have hlt2 : s + ε ≤ M := by dsimp only [M]; linarith [(abs_lt.mp hs_bd).2]
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      (hc_y.intervalIntegrable (μ := volume) (-M) (s - ε)) (hc_y.intervalIntegrable (μ := volume) (s - ε) M)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc_y.intervalIntegrable (μ := volume) (s - ε) (s + ε)) (hc_y.intervalIntegrable (μ := volume) (s + ε) M)).symm
    have hz1 : (∫ y in (-M)..(s - ε), bump1 ((s - y) / ε) * g y) = 0 := by
      refine integral_eq_zero_on_uIcc fun y hy => ?_
      rw [uIcc_of_le hlt1] at hy
      have habs : 1 ≤ |(s - y) / ε| := by
        rw [abs_div, abs_of_pos hε, one_le_div hε, abs_of_nonneg (by linarith [hy.2])]; linarith [hy.2]
      rw [bump1_eq_zero_of_abs_ge_one habs, zero_mul]
    have hz2 : (∫ y in (s + ε)..M, bump1 ((s - y) / ε) * g y) = 0 := by
      refine integral_eq_zero_on_uIcc fun y hy => ?_
      rw [uIcc_of_le hlt2] at hy
      have habs : 1 ≤ |(s - y) / ε| := by
        rw [abs_div, abs_of_pos hε, one_le_div hε, abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1]
      rw [bump1_eq_zero_of_abs_ge_one habs, zero_mul]
    linarith
  have hd_M := (diff_param_intervalIntegral (a := -M) (b := M) (by linarith)
    (H := fun s y => bump1 ((s - y) / ε) * g y)
    (H' := fun s y => (bump1' ((s - y) / ε) * (1 / ε)) * g y)
    ((continuous_bump1.comp (((continuous_fst.sub continuous_snd).div_const ε))).mul (hg.comp continuous_snd))
    (show Continuous (fun p : ℝ × ℝ => bump1' ((p.1 - p.2) / ε) * (1 / ε) * g p.2) from
      (((continuous_bump1'.comp ((continuous_fst.sub continuous_snd).div_const ε)).mul (continuous_const (y := (1 / ε)))).mul
        (hg.comp continuous_snd)))
    (fun s y _ => by
      have hlin : HasDerivAt (fun t => (t - y) / ε) (1 / ε) s := by
        simpa using ((hasDerivAt_id s).sub_const y).div_const ε
      exact ((hasDerivAt_bump1 ((s - y) / ε)).comp s hlin).mul_const (g y)) x).const_mul (1 / ε)
  have hev : (fun s => ∫ u in (-1 : ℝ)..1, bump1 u * g (s - ε * u)) =ᶠ[𝓝 x]
      fun s => (1 / ε) * ∫ y in (-M)..M, bump1 ((s - y) / ε) * g y := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with s hs
    exact hrew s hs
  refine (hd_M.congr_of_eventuallyEq hev).congr_deriv ?_
  -- Reverse substitution on the derivative integral at `s = x`!
  have hsub' := intervalIntegral.integral_comp_mul_deriv (a := (-1 : ℝ)) (b := 1)
    (g := fun y => (bump1' ((x - y) / ε) * (1 / ε)) * g y)
    (f := fun u => x - ε * u) (f' := fun _ => -ε)
    (fun u _ => (((hasDerivAt_id u).const_mul ε).const_sub x).congr_deriv (by ring))
    continuous_const.continuousOn
    (((continuous_bump1'.comp ((continuous_const.sub continuous_id).div_const ε)).mul continuous_const).mul hg)
  have hpt' : (∫ u in (-1 : ℝ)..1, ((fun y => (bump1' ((x - y) / ε) * (1 / ε)) * g y) ∘ fun u => x - ε * u) u * -ε) =
      -(∫ u in (-1 : ℝ)..1, bump1' u * g (x - ε * u)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Function.comp_def]
    have harg : (x - (x - ε * u)) / ε = u := by field_simp [hε.ne']; ring
    rw [harg]; field_simp [hε.ne']
  rw [hpt', show x - ε * (-1 : ℝ) = x + ε by ring, show x - ε * (1 : ℝ) = x - ε by ring,
    intervalIntegral.integral_symm (x - ε) (x + ε)] at hsub'
  have hc_y' : Continuous (fun y => (bump1' ((x - y) / ε) * (1 / ε)) * g y) :=
    ((continuous_bump1'.comp ((continuous_const.sub continuous_id).div_const ε)).mul continuous_const).mul hg
  have hlt1 : -M ≤ x - ε := by dsimp only [M]; linarith [neg_abs_le x]
  have hlt2 : x + ε ≤ M := by dsimp only [M]; linarith [le_abs_self x]
  have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
    (hc_y'.intervalIntegrable (μ := volume) (-M) (x - ε)) (hc_y'.intervalIntegrable (μ := volume) (x - ε) M)).symm
  have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
    (hc_y'.intervalIntegrable (μ := volume) (x - ε) (x + ε)) (hc_y'.intervalIntegrable (μ := volume) (x + ε) M)).symm
  have hb'_zero : ∀ t, 1 ≤ |t| → bump1' t = 0 := fun t ht => by
    unfold bump1'; rw [max_eq_left (by nlinarith [sq_abs t])]; ring
  have hz1 : (∫ y in (-M)..(x - ε), (bump1' ((x - y) / ε) * (1 / ε)) * g y) = 0 := by
    refine integral_eq_zero_on_uIcc fun y hy => ?_
    rw [uIcc_of_le hlt1] at hy
    have habs : 1 ≤ |(x - y) / ε| := by
      rw [abs_div, abs_of_pos hε, one_le_div hε, abs_of_nonneg (by linarith [hy.2])]; linarith [hy.2]
    rw [hb'_zero _ habs]; ring
  have hz2 : (∫ y in (x + ε)..M, (bump1' ((x - y) / ε) * (1 / ε)) * g y) = 0 := by
    refine integral_eq_zero_on_uIcc fun y hy => ?_
    rw [uIcc_of_le hlt2] at hy
    have habs : 1 ≤ |(x - y) / ε| := by
      rw [abs_div, abs_of_pos hε, one_le_div hε, abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1]
    rw [hb'_zero _ habs]; ring
  have heq_int : (∫ y in (-M)..M, (bump1' ((x - y) / ε) * (1 / ε)) * g y) =
      ∫ u in (-1 : ℝ)..1, bump1' u * g (x - ε * u) := by linarith
  rw [heq_int]

/-- 3D separable `C¹` bump mollifier of `g : ℝ → ℝ → ℝ → ℝ`. -/
private def moll3 (ε : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (x y ρ : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
    bump1 u * bump1 v * bump1 w * g (x - ε * u) (y - ε * v) (ρ - ε * w)

private def moll3_dx (ε : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (x y ρ : ℝ) : ℝ :=
  (1 / ε) * ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
    bump1' u * bump1 v * bump1 w * g (x - ε * u) (y - ε * v) (ρ - ε * w)

private def moll3_dy (ε : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (x y ρ : ℝ) : ℝ :=
  (1 / ε) * ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
    bump1 u * bump1' v * bump1 w * g (x - ε * u) (y - ε * v) (ρ - ε * w)

private def moll3_dρ (ε : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (x y ρ : ℝ) : ℝ :=
  (1 / ε) * ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
    bump1 u * bump1 v * bump1' w * g (x - ε * u) (y - ε * v) (ρ - ε * w)

private lemma continuous_moll3_gen {k1 k2 k3 : ℝ → ℝ} (hk1 : Continuous k1) (hk2 : Continuous k2) (hk3 : Continuous k3)
    (ε : ℝ) {g : ℝ → ℝ → ℝ → ℝ} (hg : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)) :
    Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
        k1 u * k2 v * k3 w * g (p.1.1 - ε * u) (p.1.2 - ε * v) (p.2 - ε * w)) := by
  have h1 : Continuous (Function.uncurry fun (q : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ) (w : ℝ) =>
      k1 q.1.2 * k2 q.2 * k3 w * g (q.1.1.1.1 - ε * q.1.2) (q.1.1.1.2 - ε * q.2) (q.1.1.2 - ε * w)) :=
    (((hk1.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul
      (hk2.comp (continuous_snd.comp continuous_fst))).mul
      (hk3.comp continuous_snd)).mul
      (hg.comp (show Continuous (fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ =>
        ((p.1.1.1.1.1 - ε * p.1.1.2, p.1.1.1.1.2 - ε * p.1.2), p.1.1.1.2 - ε * p.2)) by fun_prop))
  have h2 : Continuous (Function.uncurry fun (q : ((ℝ × ℝ) × ℝ) × ℝ) (v : ℝ) =>
      ∫ w in (-1 : ℝ)..1, k1 q.2 * k2 v * k3 w * g (q.1.1.1 - ε * q.2) (q.1.1.2 - ε * v) (q.1.2 - ε * w)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-1) 1
  have h3 : Continuous (Function.uncurry fun (q : (ℝ × ℝ) × ℝ) (u : ℝ) =>
      ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, k1 u * k2 v * k3 w *
        g (q.1.1 - ε * u) (q.1.2 - ε * v) (q.2 - ε * w)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-1) 1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h3 (-1) 1

private lemma moll3_props {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ → ℝ → ℝ}
    (hg_lip : ∀ x₁ y₁ ρ₁ x₂ y₂ ρ₂, |g x₁ y₁ ρ₁ - g x₂ y₂ ρ₂| ≤ dist3 x₁ y₁ ρ₁ x₂ y₂ ρ₂) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => moll3 ε g p.1.1 p.1.2 p.2) ∧
    Continuous (fun p : (ℝ × ℝ) × ℝ => moll3_dx ε g p.1.1 p.1.2 p.2) ∧
    Continuous (fun p : (ℝ × ℝ) × ℝ => moll3_dy ε g p.1.1 p.1.2 p.2) ∧
    Continuous (fun p : (ℝ × ℝ) × ℝ => moll3_dρ ε g p.1.1 p.1.2 p.2) ∧
    (∀ x y ρ, HasDerivAt (fun s => moll3 ε g s y ρ) (moll3_dx ε g x y ρ) x) ∧
    (∀ x y ρ, HasDerivAt (fun s => moll3 ε g x s ρ) (moll3_dy ε g x y ρ) y) ∧
    (∀ x y ρ, HasDerivAt (fun s => moll3 ε g x y s) (moll3_dρ ε g x y ρ) ρ) ∧
    (∀ x y ρ, moll3_dx ε g x y ρ ^ 2 + moll3_dy ε g x y ρ ^ 2 + moll3_dρ ε g x y ρ ^ 2 ≤ 1) ∧
    (∀ x y ρ, |moll3 ε g x y ρ - g x y ρ| ≤ Real.sqrt 3 * ε) := by
  have hg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2) := by
    rw [Metric.continuous_iff]; intro p δ hδ
    refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
    rw [Real.dist_eq]
    refine (hg_lip _ _ _ _ _ _).trans_lt ?_
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
    unfold dist3; rw [Real.sqrt_lt' hδ]
    have h1 : (q.1.1 - p.1.1) ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_lt.mp hq.1.1]
    have h2 : (q.1.2 - p.1.2) ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_lt.mp hq.1.2]
    have h3 : (q.2 - p.2) ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_lt.mp hq.2]
    nlinarith
  have hc0 : Continuous (fun p : (ℝ × ℝ) × ℝ => moll3 ε g p.1.1 p.1.2 p.2) :=
    continuous_moll3_gen continuous_bump1 continuous_bump1 continuous_bump1 ε hg_cont
  have hcx : Continuous (fun p : (ℝ × ℝ) × ℝ => moll3_dx ε g p.1.1 p.1.2 p.2) :=
    continuous_const.mul (continuous_moll3_gen continuous_bump1' continuous_bump1 continuous_bump1 ε hg_cont)
  have hcy : Continuous (fun p : (ℝ × ℝ) × ℝ => moll3_dy ε g p.1.1 p.1.2 p.2) :=
    continuous_const.mul (continuous_moll3_gen continuous_bump1 continuous_bump1' continuous_bump1 ε hg_cont)
  have hcρ : Continuous (fun p : (ℝ × ℝ) × ℝ => moll3_dρ ε g p.1.1 p.1.2 p.2) :=
    continuous_const.mul (continuous_moll3_gen continuous_bump1 continuous_bump1 continuous_bump1' ε hg_cont)
  -- Helper: triple integral of `bump1 u * bump1 v * bump1 w * H u v w` bounded by `B` if `|H| ≤ B`
  have htriple_bd : ∀ {H : ℝ → ℝ → ℝ → ℝ} (_hH : Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2))
      {B : ℝ} (hB : 0 ≤ B)
      (hle : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1, |H u v w| ≤ B),
      |∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H u v w| ≤ B := by
    intro H hH B hB hle
    have h1 : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
        |∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H u v w| ≤ bump1 u * bump1 v * B := fun u hu v hv => by
      have hcW : Continuous (fun w => bump1 u * bump1 v * bump1 w * H u v w) :=
        ((continuous_const.mul continuous_bump1).mul
          (hH.comp (show Continuous (fun w : ℝ => ((u, v), w)) by fun_prop)))
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (hcW.abs.intervalIntegrable (μ := volume) _ _) ((continuous_bump1.const_mul (bump1 u * bump1 v * B)).intervalIntegrable (μ := volume) _ _)
        fun w hw => by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (bump1_nonneg u) (bump1_nonneg v)) (bump1_nonneg w))]
          have := mul_le_mul_of_nonneg_left (hle u hu v hv w hw)
            (mul_nonneg (mul_nonneg (bump1_nonneg u) (bump1_nonneg v)) (bump1_nonneg w))
          linarith
      rw [intervalIntegral.integral_const_mul, bump1_integral, mul_one] at hm; exact hm
    have hc_mid : Continuous (Function.uncurry fun u v => ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H u v w) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun (p : ℝ × ℝ) w => bump1 p.1 * bump1 p.2 * bump1 w * H p.1 p.2 w) from
          (((continuous_bump1.comp (continuous_fst.comp continuous_fst)).mul
            (continuous_bump1.comp (continuous_snd.comp continuous_fst))).mul
            (continuous_bump1.comp continuous_snd)).mul hH) (-1) 1
    have h2 : ∀ u ∈ Icc (-1 : ℝ) 1,
        |∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H u v w| ≤ bump1 u * B := fun u hu => by
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        ((hc_mid.comp ((continuous_const (y := u)).prodMk continuous_id)).abs.intervalIntegrable (μ := volume) _ _)
        (((continuous_const.mul continuous_bump1).mul continuous_const).intervalIntegrable (μ := volume) _ _)
        fun v hv => h1 u hu v hv
      dsimp only [Function.comp_def, Function.uncurry, id_eq, Pi.mul_apply] at hm
      have hr : (∫ v in (-1 : ℝ)..1, bump1 u * bump1 v * B) = bump1 u * B := by
        have : (fun v => bump1 u * bump1 v * B) = fun v => (bump1 u * B) * bump1 v := funext fun v => by ring
        rw [this, intervalIntegral.integral_const_mul, bump1_integral, mul_one]
      linarith
    have hc_out : Continuous (fun u => ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H u v w) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_mid (-1) 1
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hc_out.abs.intervalIntegrable (μ := volume) _ _)
      ((continuous_bump1.mul continuous_const).intervalIntegrable (μ := volume) _ _) h2
    dsimp only [Pi.mul_apply] at hm
    rw [intervalIntegral.integral_mul_const, bump1_integral, one_mul] at hm; exact hm
  -- Helper: `moll3 ε g` is 1-Lipschitz on `ℝ³` and `√3 * ε`-close to `g`!
  have hmoll_sub : ∀ (H₁ H₂ : ℝ → ℝ → ℝ → ℝ),
      Continuous (fun p : (ℝ × ℝ) × ℝ => H₁ p.1.1 p.1.2 p.2) →
      Continuous (fun p : (ℝ × ℝ) × ℝ => H₂ p.1.1 p.1.2 p.2) →
      (∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H₁ u v w) -
      (∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H₂ u v w) =
      ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * (H₁ u v w - H₂ u v w) := by
    intro H₁ H₂ hH₁ hH₂
    have hcm : ∀ (H : ℝ → ℝ → ℝ → ℝ), Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2) →
        Continuous (Function.uncurry fun u v => ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H u v w) := fun H hH =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun (p : ℝ × ℝ) w => bump1 p.1 * bump1 p.2 * bump1 w * H p.1 p.2 w) from
          (((continuous_bump1.comp (continuous_fst.comp continuous_fst)).mul
            (continuous_bump1.comp (continuous_snd.comp continuous_fst))).mul
            (continuous_bump1.comp continuous_snd)).mul hH) (-1) 1
    have hco : ∀ (H : ℝ → ℝ → ℝ → ℝ), Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.1.2 p.2) →
        Continuous (fun u => ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H u v w) := fun H hH =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcm H hH) (-1) 1
    rw [← intervalIntegral.integral_sub ((hco H₁ hH₁).intervalIntegrable _ _) ((hco H₂ hH₂).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hi_m1 : IntervalIntegrable (fun v => ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H₁ u v w) volume (-1) 1 :=
      ((hcm H₁ hH₁).comp ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable _ _
    have hi_m2 : IntervalIntegrable (fun v => ∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * H₂ u v w) volume (-1) 1 :=
      ((hcm H₂ hH₂).comp ((continuous_const (y := u)).prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi_m1 hi_m2]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hi1 : IntervalIntegrable (fun w => bump1 u * bump1 v * bump1 w * H₁ u v w) volume (-1) 1 :=
      ((continuous_const.mul continuous_bump1).mul
        (hH₁.comp (show Continuous (fun w : ℝ => ((u, v), w)) by fun_prop))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun w => bump1 u * bump1 v * bump1 w * H₂ u v w) volume (-1) 1 :=
      ((continuous_const.mul continuous_bump1).mul
        (hH₂.comp (show Continuous (fun w : ℝ => ((u, v), w)) by fun_prop))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun w _ => by ring
  have hmoll_lip : ∀ x₁ y₁ ρ₁ x₂ y₂ ρ₂,
      |moll3 ε g x₁ y₁ ρ₁ - moll3 ε g x₂ y₂ ρ₂| ≤ dist3 x₁ y₁ ρ₁ x₂ y₂ ρ₂ := fun x₁ y₁ ρ₁ x₂ y₂ ρ₂ => by
    unfold moll3
    rw [hmoll_sub (fun u v w => g (x₁ - ε * u) (y₁ - ε * v) (ρ₁ - ε * w))
      (fun u v w => g (x₂ - ε * u) (y₂ - ε * v) (ρ₂ - ε * w))
      (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x₁ - ε * p.1.1, y₁ - ε * p.1.2), ρ₁ - ε * p.2)) by fun_prop))
      (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x₂ - ε * p.1.1, y₂ - ε * p.1.2), ρ₂ - ε * p.2)) by fun_prop))]
    refine htriple_bd (H := fun u v w => g (x₁ - ε * u) (y₁ - ε * v) (ρ₁ - ε * w) - g (x₂ - ε * u) (y₂ - ε * v) (ρ₂ - ε * w))
      ((hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x₁ - ε * p.1.1, y₁ - ε * p.1.2), ρ₁ - ε * p.2)) by fun_prop)).sub
       (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x₂ - ε * p.1.1, y₂ - ε * p.1.2), ρ₂ - ε * p.2)) by fun_prop)))
      (Real.sqrt_nonneg _) fun u _ v _ w _ => ?_
    have h := hg_lip (x₁ - ε * u) (y₁ - ε * v) (ρ₁ - ε * w) (x₂ - ε * u) (y₂ - ε * v) (ρ₂ - ε * w)
    have hd : dist3 (x₁ - ε * u) (y₁ - ε * v) (ρ₁ - ε * w) (x₂ - ε * u) (y₂ - ε * v) (ρ₂ - ε * w) =
        dist3 x₁ y₁ ρ₁ x₂ y₂ ρ₂ := by unfold dist3; congr 1; ring
    rwa [hd] at h
  have hmoll_approx : ∀ x y ρ, |moll3 ε g x y ρ - g x y ρ| ≤ Real.sqrt 3 * ε := fun x y ρ => by
    have hconst : g x y ρ = ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
        bump1 u * bump1 v * bump1 w * g x y ρ := by
      have h1 : ∀ u v, (∫ w in (-1 : ℝ)..1, bump1 u * bump1 v * bump1 w * g x y ρ) =
          (bump1 u * bump1 v * g x y ρ) := fun u v => by
        have : (fun w => bump1 u * bump1 v * bump1 w * g x y ρ) = fun w => (bump1 u * bump1 v * g x y ρ) * bump1 w :=
          funext fun w => by ring
        rw [this, intervalIntegral.integral_const_mul, bump1_integral, mul_one]
      simp_rw [h1]
      have h2 : ∀ u, (∫ v in (-1 : ℝ)..1, bump1 u * bump1 v * g x y ρ) = bump1 u * g x y ρ := fun u => by
        have : (fun v => bump1 u * bump1 v * g x y ρ) = fun v => (bump1 u * g x y ρ) * bump1 v :=
          funext fun v => by ring
        rw [this, intervalIntegral.integral_const_mul, bump1_integral, mul_one]
      simp_rw [h2, intervalIntegral.integral_mul_const, bump1_integral, one_mul]
    rw [hconst]; unfold moll3
    rw [hmoll_sub (fun u v w => g (x - ε * u) (y - ε * v) (ρ - ε * w)) (fun _ _ _ => g x y ρ)
      (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x - ε * p.1.1, y - ε * p.1.2), ρ - ε * p.2)) by fun_prop))
      continuous_const]
    refine htriple_bd (H := fun u v w => g (x - ε * u) (y - ε * v) (ρ - ε * w) - g x y ρ)
      ((hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x - ε * p.1.1, y - ε * p.1.2), ρ - ε * p.2)) by fun_prop)).sub
        continuous_const)
      (by positivity) fun u hu v hv w hw => ?_
    refine (hg_lip (x - ε * u) (y - ε * v) (ρ - ε * w) x y ρ).trans ?_
    unfold dist3
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hexp : (x - ε * u - x) ^ 2 + (y - ε * v - y) ^ 2 + (ρ - ε * w - ρ) ^ 2 =
        ε ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2) := by ring
    rw [hexp]; nlinarith [sq_nonneg ε]
  -- Partial derivatives `hd_x`, `hd_y`, `hd_ρ` via `hasDerivAt_conv1`!
  have hd_x : ∀ x y ρ, HasDerivAt (fun s => moll3 ε g s y ρ) (moll3_dx ε g x y ρ) x := fun x y ρ => by
    let G1 : ℝ → ℝ := fun s => ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 v * bump1 w * g s (y - ε * v) (ρ - ε * w)
    have hG1_cont : Continuous G1 := by
      have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (w : ℝ) => bump1 p.2 * bump1 w * g p.1 (y - ε * p.2) (ρ - ε * w)) :=
        ((continuous_bump1.comp (continuous_snd.comp continuous_fst)).mul (continuous_bump1.comp continuous_snd)).mul
          (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, y - ε * p.1.2), ρ - ε * p.2)) by fun_prop))
      have h2 : Continuous (Function.uncurry fun s v => ∫ w in (-1 : ℝ)..1, bump1 v * bump1 w * g s (y - ε * v) (ρ - ε * w)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-1) 1
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-1) 1
    have hfun : (fun s => moll3 ε g s y ρ) = fun s => ∫ u in (-1 : ℝ)..1, bump1 u * G1 (s - ε * u) := by
      funext s; unfold moll3 G1
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by ring
    have hder : moll3_dx ε g x y ρ = (1 / ε) * ∫ u in (-1 : ℝ)..1, bump1' u * G1 (x - ε * u) := by
      unfold moll3_dx G1; congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by ring
    rw [hfun, hder]; exact hasDerivAt_conv1 hε hG1_cont x
  have hd_y : ∀ x y ρ, HasDerivAt (fun s => moll3 ε g x s ρ) (moll3_dy ε g x y ρ) y := fun x y ρ => by
    let G2 : ℝ → ℝ := fun s => ∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, bump1 u * bump1 w * g (x - ε * u) s (ρ - ε * w)
    have hG2_cont : Continuous G2 := by
      have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (w : ℝ) => bump1 p.2 * bump1 w * g (x - ε * p.2) p.1 (ρ - ε * w)) :=
        ((continuous_bump1.comp (continuous_snd.comp continuous_fst)).mul (continuous_bump1.comp continuous_snd)).mul
          (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x - ε * p.1.2, p.1.1), ρ - ε * p.2)) by fun_prop))
      have h2 : Continuous (Function.uncurry fun s u => ∫ w in (-1 : ℝ)..1, bump1 u * bump1 w * g (x - ε * u) s (ρ - ε * w)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-1) 1
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-1) 1
    have hswap : ∀ (k : ℝ → ℝ) (hk : Continuous k) (s : ℝ),
        (∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          bump1 u * k v * bump1 w * g (x - ε * u) (s - ε * v) (ρ - ε * w)) =
        ∫ v in (-1 : ℝ)..1, k v * G2 (s - ε * v) := fun k hk s => by
      have hcm : Continuous (fun p : ℝ × ℝ => ∫ w in (-1 : ℝ)..1,
          bump1 p.1 * k p.2 * bump1 w * g (x - ε * p.1) (s - ε * p.2) (ρ - ε * w)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (show Continuous (Function.uncurry fun (p : ℝ × ℝ) w =>
              bump1 p.1 * k p.2 * bump1 w * g (x - ε * p.1) (s - ε * p.2) (ρ - ε * w)) from
            (((continuous_bump1.comp (continuous_fst.comp continuous_fst)).mul
              (hk.comp (continuous_snd.comp continuous_fst))).mul (continuous_bump1.comp continuous_snd)).mul
              (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
                ((x - ε * p.1.1, s - ε * p.1.2), ρ - ε * p.2)) by fun_prop))) (-1) 1
      rw [intervalIntegral_swap_contOn (by norm_num) (by norm_num) hcm.continuousOn]
      refine intervalIntegral.integral_congr fun v _ => ?_
      dsimp only [G2]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by ring
    have hfun : (fun s => moll3 ε g x s ρ) = fun s => ∫ v in (-1 : ℝ)..1, bump1 v * G2 (s - ε * v) :=
      funext fun s => hswap bump1 continuous_bump1 s
    have hder : moll3_dy ε g x y ρ = (1 / ε) * ∫ v in (-1 : ℝ)..1, bump1' v * G2 (y - ε * v) := by
      unfold moll3_dy; rw [hswap bump1' continuous_bump1' y]
    rw [hfun, hder]; exact hasDerivAt_conv1 hε hG2_cont y
  have hd_ρ : ∀ x y ρ, HasDerivAt (fun s => moll3 ε g x y s) (moll3_dρ ε g x y ρ) ρ := fun x y ρ => by
    let G3 : ℝ → ℝ := fun s => ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, bump1 u * bump1 v * g (x - ε * u) (y - ε * v) s
    have hG3_cont : Continuous G3 := by
      have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (v : ℝ) => bump1 p.2 * bump1 v * g (x - ε * p.2) (y - ε * v) p.1) :=
        ((continuous_bump1.comp (continuous_snd.comp continuous_fst)).mul (continuous_bump1.comp continuous_snd)).mul
          (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((x - ε * p.1.2, y - ε * p.2), p.1.1)) by fun_prop))
      have h2 : Continuous (Function.uncurry fun s u => ∫ v in (-1 : ℝ)..1, bump1 u * bump1 v * g (x - ε * u) (y - ε * v) s) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 (-1) 1
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-1) 1
    have hswap : ∀ (k : ℝ → ℝ) (hk : Continuous k) (s : ℝ),
        (∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          bump1 u * bump1 v * k w * g (x - ε * u) (y - ε * v) (s - ε * w)) =
        ∫ w in (-1 : ℝ)..1, k w * G3 (s - ε * w) := fun k hk s => by
      have h1 : ∀ u, (∫ v in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
            bump1 u * bump1 v * k w * g (x - ε * u) (y - ε * v) (s - ε * w)) =
          ∫ w in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1,
            bump1 u * bump1 v * k w * g (x - ε * u) (y - ε * v) (s - ε * w) := fun u =>
        intervalIntegral_swap_contOn (by norm_num) (by norm_num)
          ((((continuous_const.mul (continuous_bump1.comp continuous_fst)).mul (hk.comp continuous_snd)).mul
            (hg_cont.comp (show Continuous (fun p : ℝ × ℝ => ((x - ε * u, y - ε * p.1), s - ε * p.2)) by fun_prop))).continuousOn)
      simp_rw [h1]
      have hcm : Continuous (fun p : ℝ × ℝ => ∫ v in (-1 : ℝ)..1,
          bump1 p.1 * bump1 v * k p.2 * g (x - ε * p.1) (y - ε * v) (s - ε * p.2)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (show Continuous (Function.uncurry fun (p : ℝ × ℝ) v =>
              bump1 p.1 * bump1 v * k p.2 * g (x - ε * p.1) (y - ε * v) (s - ε * p.2)) from
            (((continuous_bump1.comp (continuous_fst.comp continuous_fst)).mul
              (continuous_bump1.comp continuous_snd)).mul (hk.comp (continuous_snd.comp continuous_fst))).mul
              (hg_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
                ((x - ε * p.1.1, y - ε * p.2), s - ε * p.1.2)) by fun_prop))) (-1) 1
      rw [intervalIntegral_swap_contOn (by norm_num) (by norm_num) hcm.continuousOn]
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp only [G3]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by ring
    have hfun : (fun s => moll3 ε g x y s) = fun s => ∫ w in (-1 : ℝ)..1, bump1 w * G3 (s - ε * w) :=
      funext fun s => hswap bump1 continuous_bump1 s
    have hder : moll3_dρ ε g x y ρ = (1 / ε) * ∫ w in (-1 : ℝ)..1, bump1' w * G3 (ρ - ε * w) := by
      unfold moll3_dρ; rw [hswap bump1' continuous_bump1' ρ]
    rw [hfun, hder]; exact hasDerivAt_conv1 hε hG3_cont ρ
  -- Gradient norm `≤ 1` from 1-Lipschitz along `(x + t dx, y + t dy, ρ + t dρ)`!
  have hgrad_le : ∀ x y ρ, moll3_dx ε g x y ρ ^ 2 + moll3_dy ε g x y ρ ^ 2 + moll3_dρ ε g x y ρ ^ 2 ≤ 1 := by
    intro x y ρ
    set dx := moll3_dx ε g x y ρ; set dy := moll3_dy ε g x y ρ; set dρ := moll3_dρ ε g x y ρ
    have hd_line : HasDerivAt (fun t => moll3 ε g (x + t * dx) (y + t * dy) (ρ + t * dρ))
        (dx ^ 2 + dy ^ 2 + dρ ^ 2) 0 := by
      have hc := hasDerivAt_comp3 hcx hcy hd_x hd_y hd_ρ
        (fun t => x + t * dx) (fun t => y + t * dy) (fun t => ρ + t * dρ) dx dy dρ 0
        (by simpa using ((hasDerivAt_id 0).mul_const dx).const_add x)
        (by simpa using ((hasDerivAt_id 0).mul_const dy).const_add y)
        (by simpa using ((hasDerivAt_id 0).mul_const dρ).const_add ρ)
      simpa [dx, dy, dρ, sq] using hc
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd_line).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (fun _ ht => ne_of_gt ht))
    have hle_t : ∀ t : ℝ, 0 < t →
        t⁻¹ • (moll3 ε g (x + (0 + t) * dx) (y + (0 + t) * dy) (ρ + (0 + t) * dρ) - moll3 ε g x y ρ) ≤
          Real.sqrt (dx ^ 2 + dy ^ 2 + dρ ^ 2) := fun t ht => by
      rw [zero_add, smul_eq_mul]
      have h1 := hmoll_lip (x + t * dx) (y + t * dy) (ρ + t * dρ) x y ρ
      have h2 : dist3 (x + t * dx) (y + t * dy) (ρ + t * dρ) x y ρ =
          t * Real.sqrt (dx ^ 2 + dy ^ 2 + dρ ^ 2) := by
        unfold dist3
        rw [show (x + t * dx - x) ^ 2 + (y + t * dy - y) ^ 2 + (ρ + t * dρ - ρ) ^ 2 =
            t ^ 2 * (dx ^ 2 + dy ^ 2 + dρ ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
      rw [h2] at h1
      have h3 := (le_abs_self _).trans h1
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr ht.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h4
    have hlim_le : dx ^ 2 + dy ^ 2 + dρ ^ 2 ≤ Real.sqrt (dx ^ 2 + dy ^ 2 + dρ ^ 2) :=
      le_of_tendsto hslope (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
        simpa [zero_mul, add_zero] using hle_t t ht)
    have hnn : 0 ≤ dx ^ 2 + dy ^ 2 + dρ ^ 2 := by positivity
    have hsq := pow_le_pow_left₀ hnn hlim_le 2
    rw [Real.sq_sqrt hnn] at hsq
    nlinarith
  exact ⟨hc0, hcx, hcy, hcρ, hd_x, hd_y, hd_ρ, hgrad_le, hmoll_approx⟩

/-- Exact spherical identity relating `su2Z (κ • e0Vec)` and `su2Z1 κ`:
`su2Z (κ • e0Vec) = (2 / π) * su2Z1 κ`. -/
private lemma su2Z_e0_eq (κ : ℝ) :
    su2Z (fun k => κ * e0Vec k) = (2 / Real.pi) * su2Z1 κ := by
  have h1 : su2Z (fun k => κ * e0Vec k) = sphInt (fun u => Real.exp (κ * u.1 0)) := by
    unfold su2Z
    have hpt : (fun u : SU2 => Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
        fun u => Real.exp (κ * u.1 0) := funext fun u => by unfold qdot e0Vec; simp; ring
    rw [hpt]
    exact su2Haar_sph_eq (Real.continuous_exp.comp (continuous_const.mul (continuous_su2_coord 0)))
  rw [h1]; unfold sphInt su2Z1
  have hinner : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ _ψ in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * (su2Sph θ φ _ψ).1 0)) =
      4 * Real.pi * Real.exp (κ * Real.cos θ) := fun θ => by
    simp only [su2Sph, Matrix.cons_val_zero]
    simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hrew : (fun φ => Real.sin φ * (2 * Real.pi * Real.exp (κ * Real.cos θ))) =
        fun φ => (2 * Real.pi * Real.exp (κ * Real.cos θ)) * Real.sin φ := funext fun φ => by ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]; ring
  simp_rw [hinner]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
    (g := fun x => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (fun θ _ => Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn
    (by fun_prop : Continuous _)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi, ((fun x => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) ∘ Real.cos) θ * -Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    simp only [Function.comp_def]
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]; ring
  have hint_eq : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) =
      ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by linarith
  have hfac : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (4 * Real.pi * Real.exp (κ * Real.cos θ))) =
      4 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [hfac, hint_eq]
  set Iz := ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
  field_simp [Real.pi_ne_zero]; ring

/-- Exact spherical identity for the canonical expectation of `⟨u, (cos φ₀, sin φ₀, 0, 0)⟩`:
`su2Expect (κ • e0Vec) (fun u => u₀ cos φ₀ + u₁ sin φ₀) = su2MeanCos κ * cos φ₀`. -/
private lemma su2Expect_canonical_dir (κ φ₀ : ℝ) :
    su2Expect (fun k => κ * e0Vec k) (fun u => u.1 0 * Real.cos φ₀ + u.1 1 * Real.sin φ₀) =
      su2MeanCos κ * Real.cos φ₀ := by
  unfold su2Expect
  rw [su2Z_e0_eq]
  have hpt : (fun u : SU2 => (u.1 0 * Real.cos φ₀ + u.1 1 * Real.sin φ₀) *
      Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
      fun u => (u.1 0 * Real.cos φ₀ + u.1 1 * Real.sin φ₀) * Real.exp (κ * u.1 0) :=
    funext fun u => by congr 1; congr 1; unfold qdot e0Vec; simp; ring
  rw [hpt, su2Haar_sph_eq (by
    exact (((continuous_su2_coord 0).mul continuous_const).add ((continuous_su2_coord 1).mul continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_su2_coord 0))))]
  unfold sphInt su2MeanCos su2M1
  have hint_sincos : (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * Real.cos φ) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi)
      (f := fun φ => (1 / 2 : ℝ) * Real.sin φ ^ 2) (f' := fun φ => Real.sin φ * Real.cos φ)
      (fun φ _ => by convert ((Real.hasDerivAt_sin φ).pow 2).const_mul (1 / 2 : ℝ) using 1; ring)
      ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)
    rw [h, Real.sin_pi, Real.sin_zero]; ring
  have hinner : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
      ∫ _ψ in (0 : ℝ)..(2 * Real.pi),
        ((su2Sph θ φ _ψ).1 0 * Real.cos φ₀ + (su2Sph θ φ _ψ).1 1 * Real.sin φ₀) *
          Real.exp (κ * (su2Sph θ φ _ψ).1 0)) =
      4 * Real.pi * Real.cos φ₀ * (Real.cos θ * Real.exp (κ * Real.cos θ)) := fun θ => by
    simp only [su2Sph, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    set A := 2 * Real.pi * Real.cos θ * Real.cos φ₀ * Real.exp (κ * Real.cos θ)
    set B := 2 * Real.pi * Real.sin θ * Real.sin φ₀ * Real.exp (κ * Real.cos θ)
    have hrew : (fun φ => Real.sin φ * (2 * Real.pi *
        ((Real.cos θ * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) * Real.exp (κ * Real.cos θ)))) =
        fun φ => A * Real.sin φ + B * (Real.sin φ * Real.cos φ) := funext fun φ => by dsimp only [A, B]; ring
    rw [hrew, intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun φ => A * Real.sin φ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun φ => B * (Real.sin φ * Real.cos φ))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_sin, Real.cos_pi, Real.cos_zero, hint_sincos]
    dsimp only [A]; ring
  simp_rw [hinner]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
    (g := fun x => x * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (fun θ _ => Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn
    (by fun_prop : Continuous _)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi, ((fun x => x * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) ∘ Real.cos) θ * -Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (Real.cos θ * Real.exp (κ * Real.cos θ))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    simp only [Function.comp_def]
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]; ring
  have hint_eq : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (Real.cos θ * Real.exp (κ * Real.cos θ))) =
      ∫ x in (-1 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by linarith
  have hfac : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (4 * Real.pi * Real.cos φ₀ * (Real.cos θ * Real.exp (κ * Real.cos θ)))) =
      4 * Real.pi * Real.cos φ₀ * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * (Real.cos θ * Real.exp (κ * Real.cos θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [hfac, hint_eq]
  set M1 := ∫ x in (-1 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
  have hZpos : 0 < su2Z1 κ := su2Z1_pos κ
  field_simp [Real.pi_ne_zero, hZpos.ne']; ring

/-- **Canonical All-Angle `Lip₁` Beckmann Bound on Literal `su2Haar` (`canonical_lip1_cov_le_quarter`)**:
For EVERY `κ > 0`, EVERY angle `φ₀`, and EVERY chordal 1-Lipschitz `f : SU2 → ℝ` (ZERO `C¹` hypothesis!):
`|su2Expect (κ • e0) (fun u => f u * ((u₀ - m(κ)) cos φ₀ + u₁ sin φ₀))| ≤ su2CPerp κ < 1 / 4`. -/
theorem canonical_lip1_cov_le_quarter {κ : ℝ} (hκ : 0 < κ) (φ₀ : ℝ)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect (fun k => κ * e0Vec k)
      (fun u => f u * ((u.1 0 - su2MeanCos κ) * Real.cos φ₀ + u.1 1 * Real.sin φ₀))| ≤ su2CPerp κ := by
  have hf_c := continuous_of_isChordalLip1' hf
  have hZpos : 0 < su2Z1 κ := su2Z1_pos κ
  -- Step 1: Express LHS via `su2Haar_sph_eq` and `fBar f (su2Sph θ φ 0)`!
  have hcov_eq :
      su2Expect (fun k => κ * e0Vec k)
        (fun u => f u * ((u.1 0 - su2MeanCos κ) * Real.cos φ₀ + u.1 1 * Real.sin φ₀)) =
      (1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
          ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
          Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ := by
    unfold su2Expect
    rw [su2Z_e0_eq]
    have hpt : (fun u : SU2 => f u * ((u.1 0 - su2MeanCos κ) * Real.cos φ₀ + u.1 1 * Real.sin φ₀) *
        Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
        fun u => f u * ((u.1 0 - su2MeanCos κ) * Real.cos φ₀ + u.1 1 * Real.sin φ₀) * Real.exp (κ * u.1 0) :=
      funext fun u => by congr 1; congr 1; unfold qdot e0Vec; simp; ring
    rw [hpt, su2Haar_sph_eq (by
      exact (hf_c.mul ((((continuous_su2_coord 0).sub continuous_const).mul continuous_const).add
        ((continuous_su2_coord 1).mul continuous_const))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_su2_coord 0))))]
    unfold sphInt
    have hψ_out : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ∀ φ ∈ Icc (0 : ℝ) Real.pi,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          f (su2Sph θ φ ψ) *
            (((su2Sph θ φ ψ).1 0 - su2MeanCos κ) * Real.cos φ₀ + (su2Sph θ φ ψ).1 1 * Real.sin φ₀) *
            Real.exp (κ * (su2Sph θ φ ψ).1 0)) =
        (2 * Real.pi) * mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
          ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
          Real.exp (κ * Real.cos θ) := fun θ hθ φ hφ => by
      rw [mcshane3_on_su2Sph hf hθ hφ]
      unfold fBar
      have hrot : ∀ ψ, rot23 ψ (su2Sph θ φ 0) = su2Sph θ φ ψ := fun ψ => by
        rw [rot23_su2Sph, zero_add]
      simp_rw [hrot]
      simp only [su2Sph, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      field_simp [Real.pi_ne_zero]
    have houter : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 *
        ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            f (su2Sph θ φ ψ) *
              (((su2Sph θ φ ψ).1 0 - su2MeanCos κ) * Real.cos φ₀ + (su2Sph θ φ ψ).1 1 * Real.sin φ₀) *
              Real.exp (κ * (su2Sph θ φ ψ).1 0)) =
        (2 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
          mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
            ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
            Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ hφ => ?_
      rw [uIcc_of_le Real.pi_pos.le] at hφ
      rw [hψ_out θ hθ φ hφ]; ring
    rw [houter]
    set I := ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
      mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
        ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
        Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ
    field_simp [Real.pi_ne_zero, hZpos.ne']
  rw [hcov_eq]
  -- Step 2: Approximate `mcshane3 f` by `moll3 ε (mcshane3 f)` for `ε_n = 1 / (n + 1)` and apply `canonical_c1_beckmann_le_cperp`!
  have hmc_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => mcshane3 f p.1.1 p.1.2 p.2) := by
    rw [Metric.continuous_iff]; intro p δ hδ
    refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
    rw [Real.dist_eq]
    refine (mcshane3_lip hf _ _ _ _ _ _).trans_lt ?_
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
    unfold dist3; rw [Real.sqrt_lt' hδ]
    have h1 : (q.1.1 - p.1.1) ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_lt.mp hq.1.1]
    have h2 : (q.1.2 - p.1.2) ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_lt.mp hq.1.2]
    have h3 : (q.2 - p.2) ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_lt.mp hq.2]
    nlinarith
  set W_bd : ℝ := 3 * Real.exp κ * Real.pi ^ 2 / (2 * su2Z1 κ)
  have happrox_eps : ∀ {ε : ℝ}, 0 < ε →
      |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
          ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
          Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ| ≤
      su2CPerp κ + W_bd * (Real.sqrt 3 * ε) := by
    intro ε hε
    obtain ⟨hc0, hcx, hcy, hcρ, hd_x, hd_y, hd_ρ, hgrad, hdiff⟩ := moll3_props hε (mcshane3_lip hf)
    have hbeck := canonical_c1_beckmann_le_cperp hκ φ₀ _ _ _ _ hc0 hcx hcy hcρ hd_x hd_y hd_ρ hgrad
    let w : ℝ → ℝ → ℝ := fun θ φ =>
      ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
        Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ
    have hw_c : Continuous (fun p : ℝ × ℝ => w p.1 p.2) := by unfold w; fun_prop
    have hw_bd : ∀ θ φ, |w θ φ| ≤ 3 * Real.exp κ := fun θ φ => by
      obtain ⟨hm0, hm1⟩ := su2MeanCos_pos_and_lt_one hκ
      unfold w
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
      have h1 : |(Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀| ≤ 3 := by
        have ha : |(Real.cos θ - su2MeanCos κ) * Real.cos φ₀| ≤ 2 := by
          rw [abs_mul]
          have hcm : |Real.cos θ - su2MeanCos κ| ≤ 2 :=
            abs_le.mpr ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one φ₀)).trans hcm
        have hb : |Real.sin θ * Real.cos φ * Real.sin φ₀| ≤ 1 := by
          rw [abs_mul, abs_mul]
          have h12 : |Real.sin θ| * |Real.cos φ| ≤ 1 := by
            nlinarith [abs_sin_le_one θ, abs_cos_le_one φ, abs_nonneg (Real.sin θ), abs_nonneg (Real.cos φ)]
          nlinarith [mul_nonneg (abs_nonneg (Real.sin θ)) (abs_nonneg (Real.cos φ)), abs_sin_le_one φ₀, abs_nonneg (Real.sin φ₀)]
        exact (abs_add_le _ _).trans (by linarith)
      have h2 : Real.exp (κ * Real.cos θ) ≤ Real.exp κ :=
        Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one θ])
      have h3 : |Real.sin θ| ^ 2 ≤ 1 := by nlinarith [abs_sin_le_one θ, abs_nonneg (Real.sin θ)]
      have h4 : |Real.sin φ| ≤ 1 := abs_sin_le_one φ
      have h12 : |(Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀| *
          Real.exp (κ * Real.cos θ) ≤ 3 * Real.exp κ :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      have h123 : |(Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀| *
          Real.exp (κ * Real.cos θ) * |Real.sin θ| ^ 2 ≤ 3 * Real.exp κ :=
        (mul_le_of_le_one_right (by positivity) h3).trans h12
      exact (mul_le_of_le_one_right (by positivity) h4).trans h123
    have hc_mc : Continuous (Function.uncurry fun θ φ =>
        mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ) :=
      (hmc_cont.comp (show Continuous (fun p : ℝ × ℝ =>
        ((Real.cos p.1, Real.sin p.1 * Real.cos p.2), Real.sin p.1 * Real.sin p.2)) by fun_prop)).mul hw_c
    have hc_moll : Continuous (Function.uncurry fun θ φ =>
        moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ) :=
      (hc0.comp (show Continuous (fun p : ℝ × ℝ =>
        ((Real.cos p.1, Real.sin p.1 * Real.cos p.2), Real.sin p.1 * Real.sin p.2)) by fun_prop)).mul hw_c
    have hdiff_int : |(1 / (2 * su2Z1 κ)) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
          mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ) -
        (1 / (2 * su2Z1 κ)) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
          moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ)| ≤
        W_bd * (Real.sqrt 3 * ε) := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * su2Z1 κ))]
      have h1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
            mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ) -
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
            moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ) =
          ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
            (mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) -
              moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ)) * w θ φ := by
        rw [← intervalIntegral.integral_sub
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_mc 0 Real.pi).intervalIntegrable _ _)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_moll 0 Real.pi).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hi_a : IntervalIntegrable (fun φ => mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ) volume 0 Real.pi :=
          (hc_mc.comp ((continuous_const (y := θ)).prodMk continuous_id)).intervalIntegrable _ _
        have hi_b : IntervalIntegrable (fun φ => moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ) volume 0 Real.pi :=
          (hc_moll.comp ((continuous_const (y := θ)).prodMk continuous_id)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_sub hi_a hi_b]
        exact intervalIntegral.integral_congr fun φ _ => by ring
      rw [h1]
      have hbd2 : |∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
            (mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) -
              moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ)) * w θ φ| ≤
          Real.pi ^ 2 * (3 * Real.exp κ * (Real.sqrt 3 * ε)) := by
        have hc_sub : Continuous (Function.uncurry fun θ φ =>
            (mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) -
              moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ)) * w θ φ) :=
          ((hmc_cont.sub hc0).comp (show Continuous (fun p : ℝ × ℝ =>
            ((Real.cos p.1, Real.sin p.1 * Real.cos p.2), Real.sin p.1 * Real.sin p.2)) by fun_prop)).mul hw_c
        refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.pi_pos.le).trans ?_
        have hinner : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
            |∫ φ in (0 : ℝ)..Real.pi,
              (mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) -
                moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ)) * w θ φ| ≤
              Real.pi * (3 * Real.exp κ * (Real.sqrt 3 * ε)) := fun θ _ => by
          refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.pi_pos.le).trans ?_
          have hm2 := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
            ((hc_sub.comp ((continuous_const (y := θ)).prodMk continuous_id)).abs.intervalIntegrable (μ := volume) _ _)
            (intervalIntegrable_const (μ := volume) (c := 3 * Real.exp κ * (Real.sqrt 3 * ε))) fun φ _ => by
              dsimp only [Function.comp_def, Function.uncurry, id_eq]
              rw [abs_mul, abs_sub_comm]
              exact (mul_le_mul (hdiff _ _ _) (hw_bd θ φ) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
          dsimp only [Function.comp_def, Function.uncurry, id_eq] at hm2
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm2; exact hm2
        have hm := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc_sub 0 Real.pi).abs.intervalIntegrable (μ := volume) _ _)
          (intervalIntegrable_const (μ := volume) (c := Real.pi * (3 * Real.exp κ * (Real.sqrt 3 * ε)))) hinner
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbd2 (by positivity : 0 ≤ 1 / (2 * su2Z1 κ))
      have heq : (1 / (2 * su2Z1 κ)) * (Real.pi ^ 2 * (3 * Real.exp κ * (Real.sqrt 3 * ε))) =
          W_bd * (Real.sqrt 3 * ε) := by dsimp only [W_bd]; ring
      linarith
    have htri := abs_sub_abs_le_abs_sub
      ((1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ)
      ((1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ)
    have hbeck' : |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        moll3 ε (mcshane3 f) (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ| ≤ su2CPerp κ := by
      convert hbeck using 2; congr 1
      exact intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => by
        dsimp only [w]; ring
    have hrew_goal : |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) *
          ((Real.cos θ - su2MeanCos κ) * Real.cos φ₀ + Real.sin θ * Real.cos φ * Real.sin φ₀) *
          Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2 * Real.sin φ| =
      |(1 / (2 * su2Z1 κ)) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..Real.pi,
        mcshane3 f (Real.cos θ) (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) * w θ φ| := by
      congr 2; exact intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => by
        dsimp only [w]; ring
    rw [hrew_goal]; linarith
  have hlim : Tendsto (fun n : ℕ => su2CPerp κ + W_bd * (Real.sqrt 3 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (su2CPerp κ)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add ((h0.const_mul (Real.sqrt 3)).const_mul W_bd)
  exact ge_of_tendsto' hlim fun n => happrox_eps (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))

end CanonicalLip1Beckmann

/-! ## Section 4: `SO(4)` Quaternion Alignment & Final Sharp `1 / 4` Chordal `W₁` on Literal `su2Haar` -/

section GlobalQuarterW1

private lemma su2ChordDist_mul_right' (p q a : SU2) : su2ChordDist (p * a) (q * a) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq; congr 1
  unfold qnormSq qdot; simp only [Pi.sub_apply]
  change (SU2.qmul p.1 a.1 0 - SU2.qmul q.1 a.1 0) * (SU2.qmul p.1 a.1 0 - SU2.qmul q.1 a.1 0) +
      (SU2.qmul p.1 a.1 1 - SU2.qmul q.1 a.1 1) * (SU2.qmul p.1 a.1 1 - SU2.qmul q.1 a.1 1) +
      (SU2.qmul p.1 a.1 2 - SU2.qmul q.1 a.1 2) * (SU2.qmul p.1 a.1 2 - SU2.qmul q.1 a.1 2) +
      (SU2.qmul p.1 a.1 3 - SU2.qmul q.1 a.1 3) * (SU2.qmul p.1 a.1 3 - SU2.qmul q.1 a.1 3) = _
  simp only [SU2.qmul]
  linear_combination ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) * a.2

private lemma su2ChordDist_mul_left' (a p q : SU2) : su2ChordDist (a * p) (a * q) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq; congr 1
  unfold qnormSq qdot; simp only [Pi.sub_apply]
  change (SU2.qmul a.1 p.1 0 - SU2.qmul a.1 q.1 0) * (SU2.qmul a.1 p.1 0 - SU2.qmul a.1 q.1 0) +
      (SU2.qmul a.1 p.1 1 - SU2.qmul a.1 q.1 1) * (SU2.qmul a.1 p.1 1 - SU2.qmul a.1 q.1 1) +
      (SU2.qmul a.1 p.1 2 - SU2.qmul a.1 q.1 2) * (SU2.qmul a.1 p.1 2 - SU2.qmul a.1 q.1 2) +
      (SU2.qmul a.1 p.1 3 - SU2.qmul a.1 q.1 3) * (SU2.qmul a.1 p.1 3 - SU2.qmul a.1 q.1 3) = _
  simp only [SU2.qmul]
  linear_combination ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) * a.2

private lemma su2_inv_val (q : SU2) :
    q⁻¹.1 0 = q.1 0 ∧ q⁻¹.1 1 = -q.1 1 ∧ q⁻¹.1 2 = -q.1 2 ∧ q⁻¹.1 3 = -q.1 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact directional covariance bound on literal `su2Haar` for EVERY `V, W : Fin 4 → ℝ` and EVERY `IsChordalLip1 f`:
`|Cov_V(f, qdot · W)| ≤ (1 / 4) * √(qnormSq W)`. -/
theorem su2_boltzmann_cov_le_quarter (V W : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V (fun u => (f u - su2Expect V f) *
      (qdot u.1 W - su2Expect V (fun v => qdot v.1 W)))| ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq W) := by
  have hf_c := continuous_of_isChordalLip1' hf
  -- Helper: Cov_V(f, qdot · W) = su2Expect V (fun u => f u * (qdot u.1 W - su2Expect V (qdot · W)))
  have hcov_simp : ∀ (V₀ W₀ : Fin 4 → ℝ) (g : SU2 → ℝ), Continuous g →
      su2Expect V₀ (fun u => (g u - su2Expect V₀ g) *
        (qdot u.1 W₀ - su2Expect V₀ (fun v => qdot v.1 W₀))) =
      su2Expect V₀ (fun u => g u * (qdot u.1 W₀ - su2Expect V₀ (fun v => qdot v.1 W₀))) := by
    intro V₀ W₀ g hg
    have hZ : 0 < su2Z V₀ := su2Z_pos_local V₀
    set mg := su2Expect V₀ g; set mw := su2Expect V₀ (fun v => qdot v.1 W₀)
    have hmean_w : ∫ u : SU2, (qdot u.1 W₀ - mw) * Real.exp (qdot u.1 V₀) ∂su2Haar = 0 := by
      have hi1 : Integrable (fun u : SU2 => qdot u.1 W₀ * Real.exp (qdot u.1 V₀)) su2Haar :=
        ((continuous_qdot_su2_local W₀).mul (continuous_qdot_su2_local V₀).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mw * Real.exp (qdot u.1 V₀)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2_local V₀).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt : (fun u : SU2 => (qdot u.1 W₀ - mw) * Real.exp (qdot u.1 V₀)) =
          fun u => qdot u.1 W₀ * Real.exp (qdot u.1 V₀) - mw * Real.exp (qdot u.1 V₀) := funext fun u => by ring
      rw [hpt, integral_sub hi1 hi2, MeasureTheory.integral_const_mul]
      change (∫ u : SU2, qdot u.1 W₀ * Real.exp (qdot u.1 V₀) ∂su2Haar) - mw * su2Z V₀ = 0
      dsimp only [mw, su2Expect]; rw [div_mul_cancel₀ _ hZ.ne', sub_self]
    unfold su2Expect; congr 1
    have hi1 : Integrable (fun u : SU2 => g u * (qdot u.1 W₀ - mw) * Real.exp (qdot u.1 V₀)) su2Haar :=
      ((hg.mul ((continuous_qdot_su2_local W₀).sub continuous_const)).mul
        (continuous_qdot_su2_local V₀).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => mg * ((qdot u.1 W₀ - mw) * Real.exp (qdot u.1 V₀))) su2Haar :=
      (continuous_const.mul (((continuous_qdot_su2_local W₀).sub continuous_const).mul
        (continuous_qdot_su2_local V₀).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : (fun u : SU2 => (g u - mg) * (qdot u.1 W₀ - mw) * Real.exp (qdot u.1 V₀)) =
        fun u => g u * (qdot u.1 W₀ - mw) * Real.exp (qdot u.1 V₀) -
          mg * ((qdot u.1 W₀ - mw) * Real.exp (qdot u.1 V₀)) := funext fun u => by ring
    rw [hpt, integral_sub hi1 hi2, MeasureTheory.integral_const_mul, hmean_w, mul_zero, sub_zero]
  -- Core case `κ > 0`, `V = κ • e0Vec`, ANY `W₁ : Fin 4 → ℝ`!
  have hcore_e0 : ∀ {κ : ℝ}, 0 < κ → ∀ (W₁ : Fin 4 → ℝ) {g : SU2 → ℝ}, IsChordalLip1 g →
      |su2Expect (fun k => κ * e0Vec k)
        (fun u => g u * (qdot u.1 W₁ - su2Expect (fun k => κ * e0Vec k) (fun v => qdot v.1 W₁)))| ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq W₁) := by
    intro κ hκ W₁ g hg
    set rW := Real.sqrt (qnormSq W₁)
    by_cases hrW : rW = 0
    · have hW0 : ∀ k : Fin 4, W₁ k = 0 := fun k => by
        have hsq : rW ^ 2 = qnormSq W₁ := Real.sq_sqrt (qnormSq_nonneg W₁)
        have hq0 : qnormSq W₁ = 0 := by rw [hrW] at hsq; linarith
        rw [qnormSq_eq_sum] at hq0
        have h0 : W₁ 0 = 0 := by nlinarith [sq_nonneg (W₁ 0), sq_nonneg (W₁ 1), sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)]
        have h1 : W₁ 1 = 0 := by nlinarith [sq_nonneg (W₁ 0), sq_nonneg (W₁ 1), sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)]
        have h2 : W₁ 2 = 0 := by nlinarith [sq_nonneg (W₁ 0), sq_nonneg (W₁ 1), sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)]
        have h3 : W₁ 3 = 0 := by nlinarith [sq_nonneg (W₁ 0), sq_nonneg (W₁ 1), sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)]
        fin_cases k <;> assumption
      have hdot0 : ∀ u : SU2, qdot u.1 W₁ = 0 := fun u => by unfold qdot; simp [hW0]
      simp [hdot0, su2Expect, hrW]
    · have hrW_pos : 0 < rW := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrW)
      -- Align `(W₁ 1, W₁ 2, W₁ 3)` into `(r_im, 0, 0)` by unit quaternion conjugation `u ↦ q * u * q⁻¹`!
      set rIm := Real.sqrt (W₁ 1 ^ 2 + W₁ 2 ^ 2 + W₁ 3 ^ 2)
      have hrIm_sq : rIm ^ 2 = W₁ 1 ^ 2 + W₁ 2 ^ 2 + W₁ 3 ^ 2 := Real.sq_sqrt (by positivity)
      have halign : ∃ (q : SU2) (w₁ : ℝ), w₁ ^ 2 = W₁ 1 ^ 2 + W₁ 2 ^ 2 + W₁ 3 ^ 2 ∧
          ∀ u : SU2, qdot (q * u * q⁻¹).1 W₁ = u.1 0 * W₁ 0 + u.1 1 * w₁ := by
        by_cases hneg : W₁ 1 + rIm = 0
        · have h23 : W₁ 2 = 0 ∧ W₁ 3 = 0 := by
            have hsq1 : W₁ 1 ^ 2 = rIm ^ 2 := by rw [show W₁ 1 = -rIm by linarith]; ring
            have h0 : W₁ 2 ^ 2 + W₁ 3 ^ 2 = 0 := by linarith
            exact ⟨by nlinarith [sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)],
                   by nlinarith [sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)]⟩
          refine ⟨1, W₁ 1, by rw [h23.1, h23.2]; ring, fun u => by simp [qdot, h23.1, h23.2]⟩
        · have hsum_pos : 0 < W₁ 1 + rIm := by
            have hle : -rIm ≤ W₁ 1 := by
              have : W₁ 1 ^ 2 ≤ rIm ^ 2 := by nlinarith [sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)]
              nlinarith [Real.sqrt_nonneg (W₁ 1 ^ 2 + W₁ 2 ^ 2 + W₁ 3 ^ 2)]
            exact lt_of_le_of_ne (by linarith) (Ne.symm hneg)
          have hrIm_pos : 0 < rIm := by
            by_contra hle; push Not at hle
            have h0 : rIm = 0 := le_antisymm hle (Real.sqrt_nonneg _)
            have : W₁ 1 = 0 := by nlinarith [sq_nonneg (W₁ 1), sq_nonneg (W₁ 2), sq_nonneg (W₁ 3)]
            linarith
          have hsum_pos' : 0 < rIm + W₁ 1 := by linarith
          set N2 := 2 * rIm * (rIm + W₁ 1)
          have hN2_pos : 0 < N2 := by dsimp only [N2]; positivity
          set D := Real.sqrt N2
          have hD_pos : 0 < D := Real.sqrt_pos.mpr hN2_pos
          have hD_sq : D ^ 2 = N2 := Real.sq_sqrt hN2_pos.le
          let q : SU2 := ⟨![0, (W₁ 1 + rIm) / D, W₁ 2 / D, W₁ 3 / D], by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hnum : (W₁ 1 + rIm) ^ 2 + W₁ 2 ^ 2 + W₁ 3 ^ 2 = N2 := by dsimp only [N2]; linarith
            field_simp [hD_pos.ne']
            rw [hD_sq]; linarith⟩
          refine ⟨q, rIm, hrIm_sq, fun u => ?_⟩
          have hqi := su2_inv_val q
          have hqinv : q⁻¹.1 = ![0, -((W₁ 1 + rIm) / D), -(W₁ 2 / D), -(W₁ 3 / D)] := by
            funext k; fin_cases k
            · exact hqi.1
            · exact hqi.2.1
            · exact hqi.2.2.1
            · exact hqi.2.2.2
          change qdot (SU2.qmul (SU2.qmul q.1 u.1) q⁻¹.1) W₁ = u.1 0 * W₁ 0 + u.1 1 * rIm
          rw [hqinv]; unfold qdot SU2.qmul
          simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hD_pos.ne']
          rw [hD_sq]; dsimp only [N2]
          linear_combination -(u.1 0 * W₁ 0 + u.1 1 * (2 * rIm + W₁ 1) + u.1 2 * W₁ 2 + u.1 3 * W₁ 3) * hrIm_sq
      obtain ⟨q, w₁, hw₁_sq, hqdot⟩ := halign
      let g' : SU2 → ℝ := fun u => g (q * u * q⁻¹)
      have hg'_lip : IsChordalLip1 g' := fun u v => by
        simpa [g', su2ChordDist_mul_right', su2ChordDist_mul_left'] using hg (q * u * q⁻¹) (q * v * q⁻¹)
      -- Conjugation `u ↦ q * u * q⁻¹` preserves `su2Haar` and fixes `u.1 0`!
      have hconj_u0 : ∀ u : SU2, (q * u * q⁻¹).1 0 = u.1 0 := fun u => by
        change SU2.qmul (SU2.qmul q.1 u.1) q⁻¹.1 0 = u.1 0
        have hq0 := q.2
        obtain ⟨hinv0, hinv1, hinv2, hinv3⟩ := su2_inv_val q
        simp only [SU2.qmul, hinv0, hinv1, hinv2, hinv3]
        linear_combination u.1 0 * hq0
      have hint_conj : ∀ H : SU2 → ℝ, ∫ u : SU2, H (q * u * q⁻¹) ∂su2Haar = ∫ u : SU2, H u ∂su2Haar := fun H => by
        calc ∫ u : SU2, H (q * u * q⁻¹) ∂su2Haar
            = ∫ u : SU2, H (q * u) ∂su2Haar := by
                have h := integral_su2Haar_mul_right q⁻¹ (fun u => H (q * u))
                simpa [mul_assoc] using h
          _ = ∫ u : SU2, H u ∂su2Haar := integral_su2Haar_mul_left q H
      have hE_conj : ∀ H : SU2 → ℝ,
          su2Expect (fun k => κ * e0Vec k) H =
          su2Expect (fun k => κ * e0Vec k) (fun u => H (q * u * q⁻¹)) := fun H => by
        unfold su2Expect; congr 1
        rw [← hint_conj (fun u => H u * Real.exp (qdot u.1 (fun k => κ * e0Vec k)))]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        have hq0 : qdot (q * u * q⁻¹).1 (fun k => κ * e0Vec k) = qdot u.1 (fun k => κ * e0Vec k) := by
          unfold qdot e0Vec; simp [hconj_u0]
        rw [hq0]
      -- Now `(W₁ 0, w₁)` has norm `rW > 0`, so write `(W₁ 0 / rW, w₁ / rW) = (cos φ₀, sin φ₀)`!
      have hnorm2 : (W₁ 0 / rW) ^ 2 + (w₁ / rW) ^ 2 = 1 := by
        have hqW : rW ^ 2 = W₁ 0 ^ 2 + w₁ ^ 2 := by
          rw [Real.sq_sqrt (qnormSq_nonneg W₁), qnormSq_eq_sum]; linarith
        field_simp [hrW_pos.ne']; linarith
      have hc1 : -1 ≤ W₁ 0 / rW := by nlinarith [sq_nonneg (w₁ / rW)]
      have hc2 : W₁ 0 / rW ≤ 1 := by nlinarith [sq_nonneg (w₁ / rW)]
      let φ₀ : ℝ := if 0 ≤ w₁ / rW then Real.arccos (W₁ 0 / rW) else -Real.arccos (W₁ 0 / rW)
      have hcosφ : Real.cos φ₀ = W₁ 0 / rW := by
        dsimp only [φ₀]; split_ifs <;> simp [Real.cos_arccos hc1 hc2]
      have hsinφ : Real.sin φ₀ = w₁ / rW := by
        have hsq : Real.sqrt (1 - (W₁ 0 / rW) ^ 2) = |w₁ / rW| := by
          rw [show 1 - (W₁ 0 / rW) ^ 2 = (w₁ / rW) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
        dsimp only [φ₀]; split_ifs with hs
        · rw [Real.sin_arccos, hsq, abs_of_nonneg hs]
        · push Not at hs; rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg hs, neg_neg]
      have hW0_eq : W₁ 0 = rW * Real.cos φ₀ := by rw [hcosφ]; field_simp [hrW_pos.ne']
      have hw1_eq : w₁ = rW * Real.sin φ₀ := by rw [hsinφ]; field_simp [hrW_pos.ne']
      have hmean_W : su2Expect (fun k => κ * e0Vec k) (fun v => qdot v.1 W₁) =
          rW * (su2MeanCos κ * Real.cos φ₀) := by
        rw [hE_conj]
        simp_rw [hqdot, hW0_eq, hw1_eq]
        have hsc : su2Expect (fun k => κ * e0Vec k) (fun u => u.1 0 * (rW * Real.cos φ₀) + u.1 1 * (rW * Real.sin φ₀)) =
            rW * su2Expect (fun k => κ * e0Vec k) (fun u => u.1 0 * Real.cos φ₀ + u.1 1 * Real.sin φ₀) := by
          unfold su2Expect
          rw [show (fun u : SU2 => (u.1 0 * (rW * Real.cos φ₀) + u.1 1 * (rW * Real.sin φ₀)) * Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
              fun u => rW * ((u.1 0 * Real.cos φ₀ + u.1 1 * Real.sin φ₀) * Real.exp (qdot u.1 (fun k => κ * e0Vec k))) by
              funext u; ring, MeasureTheory.integral_const_mul, mul_div_assoc]
        rw [hsc, su2Expect_canonical_dir]
      rw [hE_conj, hmean_W]
      simp_rw [hqdot, hW0_eq, hw1_eq]
      have hsc2 : su2Expect (fun k => κ * e0Vec k) (fun u => g (q * u * q⁻¹) *
            (u.1 0 * (rW * Real.cos φ₀) + u.1 1 * (rW * Real.sin φ₀) - rW * (su2MeanCos κ * Real.cos φ₀))) =
          rW * su2Expect (fun k => κ * e0Vec k)
            (fun u => g' u * ((u.1 0 - su2MeanCos κ) * Real.cos φ₀ + u.1 1 * Real.sin φ₀)) := by
        unfold su2Expect g'
        rw [show (fun u : SU2 => g (q * u * q⁻¹) *
              (u.1 0 * (rW * Real.cos φ₀) + u.1 1 * (rW * Real.sin φ₀) - rW * (su2MeanCos κ * Real.cos φ₀)) *
              Real.exp (qdot u.1 (fun k => κ * e0Vec k))) =
            fun u => rW * (g (q * u * q⁻¹) * ((u.1 0 - su2MeanCos κ) * Real.cos φ₀ + u.1 1 * Real.sin φ₀) *
              Real.exp (qdot u.1 (fun k => κ * e0Vec k))) by funext u; ring,
          MeasureTheory.integral_const_mul, mul_div_assoc]
      rw [hsc2, abs_mul, abs_of_pos hrW_pos]
      have hcanon := canonical_lip1_cov_le_quarter hκ φ₀ hg'_lip
      have hcperp_lt := (su2CPerp_lt_quarter hκ).2
      nlinarith
  -- Now reduce arbitrary `V` to `κ • e0Vec`:
  rw [hcov_simp V W f hf_c]
  set κ := Real.sqrt (qnormSq V)
  by_cases hκ0 : κ = 0
  · -- Case `V = 0`: pass to the limit `κ_n = 1 / (n + 1) ↓ 0` in `hcore_e0`!
    have hV0 : V = fun _ => 0 := funext fun k => by
      have hsq : κ ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      have hq0 : qnormSq V = 0 := by rw [hκ0] at hsq; linarith
      rw [qnormSq_eq_sum] at hq0
      have h0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have h3 : V 3 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      fin_cases k <;> assumption
    subst hV0
    have hZ_lim : Tendsto (fun n : ℕ => su2Z (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k)) atTop (𝓝 (su2Z (fun _ => 0))) := by
      unfold su2Z
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp 1) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun n => (continuous_qdot_su2_local _).rexp.aestronglyMeasurable
      · refine Eventually.of_forall fun n => Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have h1 : qdot u.1 (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k) = (1 / ((n : ℝ) + 1)) * u.1 0 := by
          unfold qdot e0Vec; simp; ring
        rw [h1]
        have hu0 : u.1 0 ≤ 1 := by nlinarith [u.2, sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
        have hinv : (1 / ((n : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      · refine Eventually.of_forall fun u => ?_
        have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * u.1 0) atTop (𝓝 0) := by
          have hd : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using hd.mul_const (u.1 0)
        have hpt : (fun n : ℕ => Real.exp (qdot u.1 (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k))) =
            fun n : ℕ => Real.exp ((1 / ((n : ℝ) + 1)) * u.1 0) := funext fun n => by
          congr 1; unfold qdot e0Vec; simp; ring
        rw [hpt, show qdot u.1 (fun _ => 0) = 0 by unfold qdot; simp]
        simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
    have hE_lim : ∀ (h : SU2 → ℝ), Continuous h →
        Tendsto (fun n : ℕ => su2Expect (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k) h)
          atTop (𝓝 (su2Expect (fun _ => 0) h)) := by
      intro h hh
      obtain ⟨uM, _, huM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.abs.continuousOn
      have hnum : Tendsto (fun n : ℕ => ∫ u : SU2, h u * Real.exp (qdot u.1 (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k)) ∂su2Haar)
          atTop (𝓝 (∫ u : SU2, h u * Real.exp (qdot u.1 (fun _ => 0)) ∂su2Haar)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => |h uM| * Real.exp 1) ?_ ?_ (integrable_const _) ?_
        · exact Eventually.of_forall fun n => (hh.mul (continuous_qdot_su2_local _).rexp).aestronglyMeasurable
        · refine Eventually.of_forall fun n => Eventually.of_forall fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul (huM (Set.mem_univ u)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
          have h1 : qdot u.1 (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k) = (1 / ((n : ℝ) + 1)) * u.1 0 := by
            unfold qdot e0Vec; simp; ring
          rw [h1]
          have hu0 : u.1 0 ≤ 1 := by nlinarith [u.2, sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
          have hinv : (1 / ((n : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        · refine Eventually.of_forall fun u => ?_
          have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * u.1 0) atTop (𝓝 0) := by
            have hd : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using hd.mul_const (u.1 0)
          have hpt : (fun n : ℕ => h u * Real.exp (qdot u.1 (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k))) =
              fun n : ℕ => h u * Real.exp ((1 / ((n : ℝ) + 1)) * u.1 0) := funext fun n => by
            congr 1; congr 1; unfold qdot e0Vec; simp; ring
          rw [hpt, show qdot u.1 (fun _ => 0) = 0 by unfold qdot; simp]
          simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp h0).const_mul (h u)
      exact hnum.div hZ_lim (su2Z_pos_local _).ne'
    have hcov_lim : Tendsto (fun n : ℕ =>
        |su2Expect (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k)
          (fun u => f u * (qdot u.1 W - su2Expect (fun k => (1 / ((n : ℝ) + 1)) * e0Vec k) (fun v => qdot v.1 W)))|)
        atTop (𝓝 |su2Expect (fun _ => 0) (fun u => f u * (qdot u.1 W - su2Expect (fun _ => 0) (fun v => qdot v.1 W)))|) := by
      have hsplit : ∀ V₀ : Fin 4 → ℝ,
          su2Expect V₀ (fun u => f u * (qdot u.1 W - su2Expect V₀ (fun v => qdot v.1 W))) =
          su2Expect V₀ (fun u => f u * qdot u.1 W) - su2Expect V₀ f * su2Expect V₀ (fun v => qdot v.1 W) := fun V₀ => by
        set mw := su2Expect V₀ (fun v => qdot v.1 W)
        have hi1 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 V₀)) su2Haar :=
          ((hf_c.mul (continuous_qdot_su2_local W)).mul (continuous_qdot_su2_local V₀).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u : SU2 => mw * (f u * Real.exp (qdot u.1 V₀))) su2Haar :=
          (continuous_const.mul (hf_c.mul (continuous_qdot_su2_local V₀).rexp)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt : (fun u : SU2 => f u * (qdot u.1 W - mw) * Real.exp (qdot u.1 V₀)) =
            fun u => f u * qdot u.1 W * Real.exp (qdot u.1 V₀) - mw * (f u * Real.exp (qdot u.1 V₀)) :=
          funext fun u => by ring
        change (∫ u : SU2, f u * (qdot u.1 W - mw) * Real.exp (qdot u.1 V₀) ∂su2Haar) / su2Z V₀ =
          (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 V₀) ∂su2Haar) / su2Z V₀ -
          ((∫ u : SU2, f u * Real.exp (qdot u.1 V₀) ∂su2Haar) / su2Z V₀) * mw
        rw [hpt, integral_sub hi1 hi2, MeasureTheory.integral_const_mul, sub_div]; ring
      simp_rw [hsplit]
      exact ((hE_lim (fun u => f u * qdot u.1 W) (hf_c.mul (continuous_qdot_su2_local W))).sub
        ((hE_lim f hf_c).mul (hE_lim (fun v => qdot v.1 W) (continuous_qdot_su2_local W)))).abs
    exact le_of_tendsto' hcov_lim fun n => hcore_e0 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) W hf
  · -- Case `κ > 0`: right-multiply by `a = V / κ ∈ SU2` to align `V` with `κ • e0Vec`!
    have hκ_pos : 0 < κ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hκ0)
    have hκ_sq : κ ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
    let a : SU2 := ⟨fun k => V k / κ, by
      have hq : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = κ ^ 2 := by rw [← qnormSq_eq_sum]; exact hκ_sq.symm
      field_simp [hκ_pos.ne']; linarith⟩
    -- Define `W₁` via `qdot (u * a).1 W = qdot u.1 W₁`, i.e., `W₁ = qmul W a⁻¹`!
    let W₁ : Fin 4 → ℝ := SU2.qmul W a⁻¹.1
    have hqdot_a : ∀ u : SU2, qdot (u * a).1 W = qdot u.1 W₁ := fun u => by
      change qdot (SU2.qmul u.1 a.1) W = qdot u.1 (SU2.qmul W a⁻¹.1)
      obtain ⟨h0, h1, h2, h3⟩ := su2_inv_val a
      unfold qdot SU2.qmul; rw [h0, h1, h2, h3]; ring
    have hqdot_V : ∀ u : SU2, qdot (u * a).1 V = qdot u.1 (fun k => κ * e0Vec k) := fun u => by
      have hV_eq : V = fun k => κ * a.1 k := funext fun k => by dsimp only [a]; field_simp [hκ_pos.ne']
      rw [hV_eq]
      change qdot (SU2.qmul u.1 a.1) (fun k => κ * a.1 k) = qdot u.1 (fun k => κ * e0Vec k)
      unfold qdot SU2.qmul e0Vec; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination κ * u.1 0 * a.2
    have hnorm_W₁ : qnormSq W₁ = qnormSq W := by
      dsimp only [W₁]; rw [qnormSq_eq_sum, qnormSq_eq_sum]
      have ha_inv := a⁻¹.2
      unfold SU2.qmul
      linear_combination (W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) * ha_inv
    have hE_rot : ∀ H : SU2 → ℝ,
        su2Expect V H = su2Expect (fun k => κ * e0Vec k) (fun u => H (u * a)) := fun H => by
      unfold su2Expect su2Z
      rw [← integral_su2Haar_mul_right a (fun u => H u * Real.exp (qdot u.1 V)),
        ← integral_su2Haar_mul_right a (fun u => Real.exp (qdot u.1 V))]
      simp_rw [hqdot_V]
    rw [hE_rot, hE_rot (fun v => qdot v.1 W)]
    simp_rw [hqdot_a]
    have hg_lip : IsChordalLip1 (fun u => f (u * a)) := fun u v => by
      simpa [su2ChordDist_mul_right'] using hf (u * a) (v * a)
    rw [← hnorm_W₁]
    exact hcore_e0 hκ_pos W₁ hg_lip

/-- **FLAGSHIP ITEM 1A — Exact All-Angle Sharp `1 / 4` Chordal `W₁` Transport on Literal `su2Haar`**:
For EVERY external fields `V, V' : Fin 4 → ℝ` and EVERY chordal 1-Lipschitz `f : SU2 → ℝ`
(ZERO `C¹` hypothesis, ZERO Bessel functions, ZERO Python/C):
```
  |su2Expect V' f - su2Expect V f| ≤ (1 / 4) * √(qnormSq (V' - V)).
```
Strictly improves `su2_vmf_poincare.lean`'s `1 / (2 √3) ≈ 0.28868` to the sharp `1 / 4 = 0.25000`
(`+15.47%`), bridging `su2_chordal_w1.lean` directly onto literal `su2Haar`! -/
theorem su2_boltzmann_chordal_w1_quarter (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V)) := by
  have hf_cont : Continuous f := continuous_of_isChordalLip1' hf
  set W : Fin 4 → ℝ := V' - V
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
  let Φ : ℝ → ℝ := fun t => su2Expect (Vt t) f
  have hΦ0 : Φ 0 = su2Expect V f := by
    have : Vt 0 = V := funext fun k => by simp [Vt]
    simp [Φ, this]
  have hΦ1 : Φ 1 = su2Expect V' f := by
    have : Vt 1 = V' := funext fun k => by simp [Vt, W]
    simp [Φ, this]
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)))) t := by
    intro t
    have hZ_pos : 0 < su2Z (Vt t) := su2Z_pos_local (Vt t)
    set Mv : ℝ := Real.sqrt (qnormSq V)
    set Mw : ℝ := Real.sqrt (qnormSq W)
    have hdot_le : ∀ (v : Fin 4 → ℝ) (u : SU2), |qdot u.1 v| ≤ Real.sqrt (qnormSq v) := fun v u =>
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 v)
    have hdiff_gen : ∀ (g : SU2 → ℝ) (hg : Continuous g),
        HasDerivAt (fun s => ∫ u : SU2, g u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar)
          (∫ u : SU2, g u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      intro g hg
      obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
      set Kg : ℝ := |g ug|
      let B : ℝ := Kg * Mw * Real.exp (Mv + (|t| + 1) * Mw)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun s u => g u * Real.exp (qdot u.1 (Vt s)))
        (F' := fun s u => g u * qdot u.1 W * Real.exp (qdot u.1 (Vt s)))
        (bound := fun _ => B) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hg.mul (continuous_qdot_su2_local (Vt s)).rexp).aestronglyMeasurable)
        ((hg.mul (continuous_qdot_su2_local (Vt t)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg.mul (continuous_qdot_su2_local W)).mul (continuous_qdot_su2_local (Vt t)).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
          have hVt_le : qdot u.1 (Vt s) ≤ Mv + (|t| + 1) * Mw := by
            have hlin : qdot u.1 (Vt s) = qdot u.1 V + s * qdot u.1 W := by unfold qdot Vt; ring
            rw [hlin]
            have h1 := (le_abs_self _).trans (hdot_le V u)
            have h2 : s * qdot u.1 W ≤ (|t| + 1) * Mw := (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul hs_le (hdot_le W u) (abs_nonneg _) (by positivity))
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (hug (Set.mem_univ u)) (hdot_le W u) (abs_nonneg _) (abs_nonneg _))
            (Real.exp_le_exp.mpr hVt_le) (Real.exp_pos _).le (by positivity))
        (integrable_const B)
        (Eventually.of_forall fun u s _ => by
          have hlin : ∀ x, qdot u.1 (Vt x) = qdot u.1 V + x * qdot u.1 W := fun x => by unfold qdot Vt; ring
          simp_rw [hlin]
          have hd : HasDerivAt (fun x => qdot u.1 V + x * qdot u.1 W) (qdot u.1 W) s := by
            simpa using ((hasDerivAt_id s).mul_const (qdot u.1 W)).const_add (qdot u.1 V)
          convert (hd.exp).const_mul (g u) using 1; ring)).2
    have hnum_d := hdiff_gen f hf_cont
    have hden_d : HasDerivAt (fun s => su2Z (Vt s))
        (∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      simpa [su2Z] using hdiff_gen (fun _ => 1) continuous_const
    have hquot := hnum_d.div hden_d hZ_pos.ne'
    have hΦ_fun : Φ = (fun s => ∫ u : SU2, f u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar) / (fun s => su2Z (Vt s)) :=
      funext fun _ => rfl
    rw [hΦ_fun]
    convert hquot using 1
    set Z := su2Z (Vt t); set mf := su2Expect (Vt t) f; set mw := su2Expect (Vt t) (fun v => qdot v.1 W)
    have h1 : ∫ u : SU2, f u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = mf * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have h2 : ∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = mw * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hexp : ∫ u : SU2, (f u - mf) * (qdot u.1 W - mw) * Real.exp (qdot u.1 (Vt t)) ∂su2Haar =
        (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mf * mw * Z := by
      have hpt : (fun u : SU2 => (f u - mf) * (qdot u.1 W - mw) * Real.exp (qdot u.1 (Vt t))) =
          fun u => ((f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
            mw * (f u * Real.exp (qdot u.1 (Vt t)))) -
            mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) +
            (mf * mw) * Real.exp (qdot u.1 (Vt t)) := funext fun u => by ring
      have hi1 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        ((hf_cont.mul (continuous_qdot_su2_local W)).mul (continuous_qdot_su2_local (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mw * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul (hf_cont.mul (continuous_qdot_su2_local (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul ((continuous_qdot_su2_local W).mul (continuous_qdot_su2_local (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mf * mw) * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2_local (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mw * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => (f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mw * (f u * Real.exp (qdot u.1 (Vt t)))) -
          mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi12.sub hi3
      rw [hpt, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1, h2]
      change (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mw * (mf * Z) -
        mf * (mw * Z) + mf * mw * Z = _
      ring
    unfold su2Expect; rw [hexp, h1, h2]
    change ((∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mf * mw * Z) / Z =
      ((∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) * Z - mf * Z * (mw * Z)) / Z ^ 2
    field_simp [hZ_pos.ne']
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hΦ_deriv t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using su2_boltzmann_cov_le_quarter (Vt t) W hf)
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [Real.norm_eq_abs, hΦ1, hΦ0] using hmvt

/-- Scaled sharp `1 / 4` chordal `W₁` transport bound on literal `su2Haar`. -/
theorem su2_boltzmann_chordal_w1_quarter_scaled (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / 4 : ℝ) * c * Real.sqrt (qnormSq (V' - V)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hf u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hE : ∀ W : Fin 4 → ℝ, su2Expect W (fun _ => f 1) = f 1 := fun W => by
      unfold su2Expect; rw [MeasureTheory.integral_const_mul]; exact mul_div_cancel_right₀ _ (su2Z_pos_local W).ne'
    rw [hE V', hE V, sub_self, abs_zero, mul_zero, zero_mul]
  · let g : SU2 → ℝ := fun u => f u / c
    have hg : IsChordalLip1 g := fun u w => by
      unfold g; rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hf u w
    have h1 := su2_boltzmann_chordal_w1_quarter V V' hg
    have hsc : ∀ W : Fin 4 → ℝ, su2Expect W f = c * su2Expect W g := fun W => by
      unfold su2Expect g
      rw [show (fun u : SU2 => f u * Real.exp (qdot u.1 W)) = fun u => c * (f u / c * Real.exp (qdot u.1 W)) by
        funext u; field_simp [hc_pos.ne'], MeasureTheory.integral_const_mul, mul_div_assoc]
    rw [hsc V', hsc V, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * |su2Expect V' g - su2Expect V g|
        ≤ c * ((1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V))) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = (1 / 4 : ℝ) * c * Real.sqrt (qnormSq (V' - V)) := by ring

end GlobalQuarterW1

end YMMassGap.FrontierVerified
